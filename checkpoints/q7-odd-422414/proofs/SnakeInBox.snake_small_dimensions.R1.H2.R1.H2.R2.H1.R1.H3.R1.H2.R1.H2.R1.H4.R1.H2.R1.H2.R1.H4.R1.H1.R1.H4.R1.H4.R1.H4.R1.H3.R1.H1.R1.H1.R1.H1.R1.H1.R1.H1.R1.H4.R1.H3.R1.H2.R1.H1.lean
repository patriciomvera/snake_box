import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2083819 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7583703081) (lf 127558852821158) (lf 11677491246)) (node (lf 79174434898054) (lf 8120639543) (lf 62129655578672) (lf 16241279066)) (node (lf 33537051025421) (lf 11953940565911115726914) (lf 139104664527037) (lf 33537051025421)) (node (lf 7046832169) (lf 102158438020455122562727954) (lf 133050571571216) (lf 7046832169))) (node (node (lf 4764852231) (lf 63225610002451) (lf 136905372803273) (lf 12214640694)) (node (lf 12013723795) (lf 1116994424494424216) (lf 134706483716307) (lf 136354877866086)) (node (lf 1253521) (lf 126457260597442) (lf 3244315) (lf 1253521)) (node (lf 129205167038635) (lf 47834326425623) (lf 128653061865496) (lf 129205167038635))) (node (node (lf 1138699) (lf 3825639475) (lf 129758144512202) (lf 131953878499386)) (node (lf 5838675991) (lf 4094124085) (lf 139104933028083) (lf 5838675991)) (node (lf 1417385) (lf 6107521035) (lf 3342661) (lf 1417385)) (node (lf 7315365933) (lf 50033282596890) (lf 126454307012636) (lf 7315365933))) (node (node (lf 9887797121270329483274) (lf 30790016974870) (lf 132507057873069) (lf 16644595832)) (node (lf 1946378259) (lf 139100905906333) (lf 66528238960696) (lf 1946378259)) (node (lf 127005875314855) (lf 5436432455) (lf 83572547584016) (lf 127005875314855)) (node (lf 26391433527310) (lf 827491) (lf 737315) (lf 26391433527310)))) (node (node (node (lf 1597575) (lf 97318524493969) (lf 1908841) (lf 11677769774)) (node (lf 26939175854093) (lf 3825541145) (lf 16175169768) (lf 15436914790)) (node (lf 12684861595) (lf 1679561) (lf 16980476092) (lf 12684861595)) (node (lf 15637749927) (lf 5973385299) (lf 10200834072) (lf 15637749927))) (node (node (lf 13355786375) (lf 100617462112403) (lf 9150666052579048063176) (lf 131953610063926)) (node (lf 14161436819) (lf 32989308665898) (lf 134156727894226) (lf 136355146301546)) (node (lf 352291) (lf 5973286983) (lf 3326245) (lf 352291)) (node (lf 129204361715851) (lf 47834259308566) (lf 138548666662936) (lf 129204361715851))) (node (node (lf 2885804043) (lf 7852236853) (lf 129207784521898) (lf 704579)) (node (lf 3691175943) (lf 68723570860061) (lf 139104664576181) (lf 3691175943)) (node (lf 1876141) (lf 129206375243915) (lf 3318163) (lf 1876141)) (node (lf 11611234445) (lf 68725718556701) (lf 136349911810076) (lf 11611234445))) (node (node (lf 3154255887) (lf 101717107957911) (lf 139104396091597) (lf 1876054)) (node (lf 50031738724379) (lf 4026990640) (lf 16712106216) (lf 50031738724379)) (node (lf 127005338427527) (lf 5369315342) (lf 95667175669776) (lf 127005338427527)) (node (lf 792729753094504590) (lf 1876195) (lf 15436374118) (lf 792729753094504590)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 66527500754985) (lf 131953073193006)) (node (lf 1812111379) (lf 136901614297269) (lf 132506990739632) (lf 16241279077)) (node (lf 1745010702) (lf 1876173) (lf 3227907) (lf 1745010702)) (node (lf 15637749897) (lf 7852499029) (lf 102264782405656) (lf 15637749897))) (node (node (lf 11208417415) (lf 102816619585683) (lf 1925227) (lf 12482797626)) (node (lf 810733705035423890) (lf 103916399648939) (lf 133605831098546) (lf 138554572243056)) (node (lf 1400995) (lf 7047159881) (lf 3309867) (lf 1400995)) (node (lf 8633913990596238000266) (lf 48934106505241) (lf 100066027552796) (lf 8633913990596238000266))) (node (node (lf 5033517067) (lf 16443154611) (lf 68726792478797) (lf 1597541)) (node (lf 100615582834823) (lf 8389107741) (lf 139104664330421) (lf 100615582834823)) (node (lf 30239724216359) (lf 6241755211) (lf 3228009) (lf 30239724216359)) (node (lf 12684992653) (lf 63229100089443) (lf 12214255651) (lf 12684992653))) (node (node (lf 122891) (lf 828762948696850582) (lf 9298240007368016167116) (lf 16241279062)) (node (lf 6107127819) (lf 581699) (lf 136905574121656) (lf 6107127819)) (node (lf 8486285992611741450374) (lf 7583965257) (lf 13087408144) (lf 8486285992611741450374)) (node (lf 96218677297294) (lf 1892455) (lf 16241279011) (lf 96218677297294)))) (node (node (node (lf 1006706695) (lf 32439284441139) (lf 132506789404873) (lf 102266795671606)) (node (lf 3422773267) (lf 136901614280857) (lf 63779392733266) (lf 16912449637)) (node (lf 1745010702) (lf 5839069255) (lf 3350935) (lf 1745010702)) (node (lf 90068884478223274941366282) (lf 16443416725) (lf 10201284632) (lf 90068884478223274941366282))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 58830449360938) (lf 12483076154)) (node (lf 1677910035) (lf 103366643826842) (lf 68727329415253) (lf 1677910035)) (node (lf 827445) (lf 1663051) (lf 3350935) (lf 827445)) (node (lf 4094009387) (lf 51133398278171) (lf 10469687324) (lf 4094009387))) (node (node (lf 13624270987) (lf 1499191) (lf 68726792233005) (lf 16107044931)) (node (lf 396347555212083220) (lf 103916399599773) (lf 2039929) (lf 396347555212083220)) (node (lf 100617059377319) (lf 7315496973) (lf 3285391) (lf 100617059377319)) (node (lf 1433647) (lf 133606435250403) (lf 1597475) (lf 1433647))) (node (node (lf 3154239495) (lf 3825655861) (lf 62129722695761) (lf 1876058)) (node (lf 102814874558603) (lf 1630403) (lf 68727262249052) (lf 102814874558603)) (node (lf 3825541159) (lf 63227757764691) (lf 15369109520) (lf 3825541159)) (node (lf 3288719377) (lf 56631426072614) (lf 16912449571) (lf 3288719377))))) (node (node (node (node (lf 1138823) (lf 7583703057) (lf 1044962122311188646) (lf 13087653934)) (node (lf 95667176464522) (lf 66524279136281) (lf 62129655382064) (lf 16643981402)) (node (lf 414364153013288980) (lf 1646787) (lf 16980541676) (lf 414364153013288980)) (node (lf 11879653543) (lf 116562394103954) (lf 136349106503696) (lf 11879653543))) (node (node (lf 2617434119) (lf 92484965266054652776169490) (lf 136905372803241) (lf 15369420854)) (node (lf 14161207443) (lf 1531963) (lf 134706483716275) (lf 138553901154406)) (node (lf 10470228112) (lf 109964519030918) (lf 3178789) (lf 10470228112)) (node (lf 129204227498123) (lf 48384350765126) (lf 131951596797976) (lf 129204227498123))) (node (node (lf 1006739467) (lf 4094107701) (lf 129758144512170) (lf 133053390143546)) (node (lf 47832447000599) (lf 4094124077) (lf 136905641320661) (lf 47832447000599)) (node (lf 1482921) (lf 7181262859) (lf 3342667) (lf 1482921)) (node (lf 7315234829) (lf 68725718605909) (lf 128653330300956) (lf 7315234829))) (node (node (lf 95118293082253) (lf 30790016876566) (lf 139104127639757) (lf 16913031292)) (node (lf 1946378251) (lf 851282596235411612) (lf 66528238829624) (lf 1946378251)) (node (lf 127004935774343) (lf 5436432399) (lf 85771570872336) (lf 127004935774343)) (node (lf 26391433494542) (lf 860261) (lf 1335386) (lf 26391433494542)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 66528037642343) (lf 15369355310)) (node (lf 360314359609671692) (lf 8120639529) (lf 132506990739632) (lf 15705350250)) (node (lf 846763051944411276) (lf 1745097) (lf 139104597409980) (lf 846763051944411276)) (node (lf 12416589993) (lf 6241820755) (lf 10939990040) (lf 12416589993))) (node (node (lf 10134610055) (lf 133602945179827) (lf 8855486620552901755048) (lf 133053121708086)) (node (lf 7748434236364146507923) (lf 32989308665882) (lf 134156727894194) (lf 138554169589866)) (node (lf 417827) (lf 7047028807) (lf 3309863) (lf 417827)) (node (lf 129205167022219) (lf 66526426882133) (lf 10469269532) (lf 129205167022219))) (node (node (lf 5033287691) (lf 7852171285) (lf 1941613) (lf 1597526)) (node (lf 5838659591) (lf 4094074909) (lf 134706483601589) (lf 5838659591)) (node (lf 1876149) (lf 112163810721930) (lf 3162467) (lf 1876149)) (node (lf 15906218155) (lf 68725718491165) (lf 138548935098396) (lf 15906218155))) (node (node (lf 139279) (lf 100617327796375) (lf 139104396091565) (lf 15435874390)) (node (lf 3959644179) (lf 491576) (lf 136905574121656) (lf 3959644179)) (node (lf 127005875298439) (lf 5369282574) (lf 100065222246416) (lf 127005875298439)) (node (lf 96768768688294) (lf 1908965) (lf 15704809578) (lf 96768768688294)))) (node (node (node (lf 1597587) (lf 797232803100295312) (lf 66528037642313) (lf 133052584837166)) (node (lf 1812127763) (lf 101717107875993) (lf 1990771) (lf 16242221170)) (node (lf 213014) (lf 1876181) (lf 3260675) (lf 213014)) (node (lf 1400875) (lf 7852433429) (lf 10201096216) (lf 1400875))) (node (node (lf 13355901063) (lf 133603213631667) (lf 59380809351242) (lf 13087752250)) (node (lf 954862087250813074) (lf 103916399648923) (lf 2007157) (lf 136355683172466)) (node (lf 1466531) (lf 15638012103) (lf 3277107) (lf 1466531)) (node (lf 8633913991695749628042) (lf 66526426882073) (lf 102265050841116) (lf 8633913991695749628042))) (node (node (lf 13624254603) (lf 12685090997) (lf 68726792478765) (lf 1876163)) (node (lf 83573018345606) (lf 95509714816837451367415836) (lf 9150688575524852891828) (lf 83573018345606)) (node (lf 56628540153895) (lf 7315497035) (lf 3342697) (lf 56628540153895)) (node (lf 15906349229) (lf 106993846205060452603936802) (lf 12215148598) (lf 15906349229))) (node (node (lf 3154239499) (lf 101167352037526) (lf 8855504637150434525356) (lf 16643981398)) (node (lf 6107389979) (lf 614467) (lf 2072701) (lf 6107389979)) (node (lf 8486322021408760414342) (lf 7583965201) (lf 9664380944) (lf 8486322021408760414342)) (node (lf 1450033) (lf 57181517660230) (lf 16241680498) (lf 1450033)))) (node (node (node (lf 4764803079) (lf 63225878454323) (lf 132506789404841) (lf 13087719478)) (node (lf 5570256915) (lf 136901614182553) (lf 63779392733234) (lf 16913309820)) (node (lf 10537345169) (lf 6912811079) (lf 3244301) (lf 10537345169)) (node (lf 102816082665643) (lf 134154714497172) (lf 10201374744) (lf 102816082665643))) (node (node (lf 110512261177481) (lf 8929043885775664726162) (lf 130307900334283) (lf 15369453626)) (node (lf 47830433718291) (lf 103366643761306) (lf 68727329415221) (lf 47830433718291)) (node (lf 10773348927599370633250) (lf 6107537483) (lf 3178821) (lf 10773348927599370633250)) (node (lf 7315234859) (lf 50583642456138) (lf 10469720092) (lf 7315234859))) (node (node (lf 11476885643) (lf 31339772796967) (lf 110016824881924623227781164) (lf 16107724912)) (node (lf 396347555212083208) (lf 139100906021037) (lf 66528305946681) (lf 396347555212083208)) (node (lf 96218610196615) (lf 15906480331) (lf 3277173) (lf 96218610196615)) (node (lf 26941189349391) (lf 8634112179769926238370) (lf 1597603) (lf 26941189349391))) (node (node (lf 385039) (lf 31339772813337) (lf 62129722695729) (lf 15435874394)) (node (lf 85772310036618) (lf 1663171) (lf 68727262249020) (lf 85772310036618)) (node (lf 7046766631) (lf 63228026216531) (lf 126453501706256) (lf 7046766631)) (node (lf 7583703087) (lf 128108608643239) (lf 16912769148) (lf 7583703087))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 127558852591782) (lf 11677646894)) (node (lf 95667176464518) (lf 3825639449) (lf 62129386946608) (lf 16912449626)) (node (lf 414364153013288972) (lf 1679555) (lf 139104597409980) (lf 414364153013288972)) (node (lf 12416524455) (lf 133055068520594) (lf 138548129792016) (lf 12416524455))) (node (node (lf 10134560903) (lf 92487031319405306755432466) (lf 132506789159081) (lf 126456051843126)) (node (lf 12013756563) (lf 33539064487979) (lf 134706483585203) (lf 131957099724906)) (node (lf 1335331) (lf 126457193447558) (lf 3227941) (lf 1335331)) (node (lf 102816082649227) (lf 48384350765078) (lf 133051108442136) (lf 102816082649227))) (node (node (lf 1812045835) (lf 7852204085) (lf 129758144315562) (lf 136351925076026)) (node (lf 3691175955) (lf 4094124061) (lf 136905641320629) (lf 3691175955)) (node (lf 1876137) (lf 58829979607051) (lf 3342675) (lf 1876137)) (node (lf 11879686315) (lf 68725718605901) (lf 131951865233436) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 30239925518358) (lf 139104127639725) (lf 737366)) (node (lf 3959660571) (lf 1135011022027194524) (lf 66527433523256) (lf 3959660571)) (node (lf 100617059360903) (lf 5033746447) (lf 9663963152) (lf 100617059360903)) (node (lf 25841342136334) (lf 893029) (lf 1335397) (lf 25841342136334)))) (node (node (node (lf 1335435) (lf 132503030849681) (lf 62129454243913) (lf 126455514972206)) (node (lf 792713258540826760) (lf 8120639513) (lf 16175169712) (lf 16107044965)) (node (lf 1812127759) (lf 1876169) (lf 3162371) (lf 1812127759)) (node (lf 15637815465) (lf 6241853525) (lf 95667712540696) (lf 15637815465))) (node (node (lf 11208351879) (lf 133603213615283) (lf 9150634525732254580904) (lf 136351656640566)) (node (lf 10182981059645284720658) (lf 32989308600346) (lf 134156727763122) (lf 133057014022256)) (node (lf 811043) (lf 5973352521) (lf 3162411) (lf 811043)) (node (lf 6862972516324592599178) (lf 48934106603545) (lf 10940022812) (lf 6862972516324592599178))) (node (node (lf 2885902347) (lf 12416622771) (lf 68727060930667) (lf 737347)) (node (lf 5838921751) (lf 8389107765) (lf 139104933028053) (lf 5838921751)) (node (lf 1026919682631073954) (lf 1679437) (lf 3309923) (lf 1026919682631073954)) (node (lf 12685025453) (lf 12839492372788570325020) (lf 11677319203) (lf 12685025453))) (node (node (lf 3154255887) (lf 101167352135846) (lf 132507057627309) (lf 15704342614)) (node (lf 6107127827) (lf 491568) (lf 16712106168) (lf 6107127827)) (node (lf 6715398561535624495238) (lf 4966629390) (lf 102264245534736) (lf 6715398561535624495238)) (node (lf 96768768688270) (lf 1941733) (lf 16107044899) (lf 96768768688270)))) (node (node (node (lf 873787397950750854) (lf 1080961228892078224) (lf 108807751488355205353373736) (lf 136351119769646)) (node (lf 3422740499) (lf 136901614297257) (lf 64329148555347) (lf 16643981413)) (node (lf 213006) (lf 1026937276964864194) (lf 3293443) (lf 213006)) (node (lf 58827831894059) (lf 16443416787) (lf 13087473688) (lf 58827831894059))) (node (node (lf 13356032135) (lf 133602945163411) (lf 59380809351210) (lf 12482953274)) (node (lf 954862087519248530) (lf 102816351084699) (lf 68727597867123) (lf 138554706460786)) (node (lf 1859747) (lf 15638012041) (lf 3309875) (lf 1859747)) (node (lf 1417261) (lf 66526426865689) (lf 10469531676) (lf 1417261))) (node (node (lf 10403045515) (lf 16443187381) (lf 68727060930637) (lf 15436636262)) (node (lf 100065692762246) (lf 103916399665309) (lf 9298262528114529304756) (lf 100065692762246)) (node (lf 56628540203047) (lf 6241787981) (lf 3244397) (lf 56628540203047)) (node (lf 15906218125) (lf 106994141352965631956762658) (lf 12482723875) (lf 15906218125))) (node (node (lf 3154239495) (lf 100617260679318) (lf 9298226494919463764140) (lf 16912449622)) (node (lf 85232590957988797898440714) (lf 680003) (lf 68727329366109) (lf 85232590957988797898440714)) (node (lf 1384489) (lf 1728595) (lf 9664413712) (lf 1384489)) (node (lf 3288719405) (lf 57181517660198) (lf 16643981347) (lf 3288719405)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 136904835915977) (lf 12214517814)) (node (lf 14161191059) (lf 833265998702641304) (lf 63779392602162) (lf 128658296356966)) (node (lf 1286297) (lf 6912925767) (lf 3227925) (lf 1286297)) (node (lf 129204361732267) (lf 48934106587207) (lf 15369175064) (lf 129204361732267))) (node (node (lf 110512261243017) (lf 8929061900174174208146) (lf 130307900334251) (lf 126456320278586)) (node (lf 1677910023) (lf 102816283967642) (lf 68727597867061) (lf 1677910023)) (node (lf 1384611) (lf 7181279307) (lf 3260741) (lf 1384611)) (node (lf 4094042157) (lf 50583642456090) (lf 10469810204) (lf 4094042157))) (node (node (lf 13624369291) (lf 30239992635415) (lf 139104396091627) (lf 16241279043)) (node (lf 828746454143238280) (lf 139100906021021) (lf 66527500640313) (lf 828746454143238280)) (node (lf 127005338443943) (lf 13758980237) (lf 3252619) (lf 127005338443943)) (node (lf 26941189316623) (lf 8929260084949279064226) (lf 704547) (lf 26941189316623))) (node (node (lf 96216999387275) (lf 3825655849) (lf 62129722499121) (lf 15704342618)) (node (lf 102264984453258) (lf 1728707) (lf 68727262117948) (lf 102264984453258)) (node (lf 3825606697) (lf 50033618214931) (lf 128652524994576) (lf 3825606697)) (node (lf 3288702993) (lf 128108608413863) (lf 100067235512366) (lf 3288702993))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 127008761233574) (lf 11677679662)) (node (lf 95667109314694) (lf 8120639541) (lf 132507057856689) (lf 15435874405)) (node (lf 10537361557) (lf 1745091) (lf 16980541628) (lf 10537361557)) (node (lf 11342766217) (lf 1744981) (lf 85772107743256) (lf 11342766217))) (node (node (lf 11208302727) (lf 102816619602099) (lf 136904835670185) (lf 128655075131446)) (node (lf 14161240211) (lf 33539064487963) (lf 133605898215603) (lf 133056611369066)) (node (lf 319523) (lf 1646665) (lf 3309861) (lf 319523)) (node (lf 129205167055019) (lf 48384350666774) (lf 136349643374616) (lf 129205167055019))) (node (node (lf 1812062219) (lf 4094074901) (lf 1062978719843958954) (lf 138550948364346)) (node (lf 5838659603) (lf 8389107771) (lf 139104664576213) (lf 5838659603)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 3178845) (lf 1482925)) (node (lf 12684992683) (lf 68725718605853) (lf 133051376877596) (lf 12684992683))) (node (node (lf 1171471) (lf 101717107957927) (lf 130307900154029) (lf 827478)) (node (lf 6107144219) (lf 4094107697) (lf 136905641238713) (lf 6107144219)) (node (lf 127005875364007) (lf 5369315398) (lf 10939924496) (lf 127005875364007)) (node (lf 97318524510375) (lf 958565) (lf 15435874339) (lf 97318524510375)))) (node (node (node (lf 1597579) (lf 132503030833297) (lf 62129454243881) (lf 128654538260526)) (node (lf 1204243) (lf 101717107974297) (lf 16175136944) (lf 16108003440)) (node (lf 1745010702) (lf 1745101) (lf 3187075) (lf 1745010702)) (node (lf 15637881001) (lf 7852466261) (lf 100065759117336) (lf 15637881001))) (node (node (lf 13355835527) (lf 133602810945683) (lf 9150666052578913616040) (lf 138550679928886)) (node (lf 10182981059645553156114) (lf 32438948806682) (lf 1099011914909499570) (lf 136355548954736)) (node (lf 1368227) (lf 7047094345) (lf 3244331) (lf 1368227)) (node (lf 8633859947400709554314) (lf 66526426882121) (lf 95667980976156) (lf 8633859947400709554314))) (node (node (lf 5033385995) (lf 12685058227) (lf 62129722712109) (lf 1597530)) (node (lf 100615582834835) (lf 8389107757) (lf 139104933028021) (lf 100615582834835)) (node (lf 1368103) (lf 5436448843) (lf 3342691) (lf 1368103)) (node (lf 15906250925) (lf 1859683) (lf 11678277678) (lf 15906250925))) (node (node (lf 3154239499) (lf 101167352135830) (lf 139104127393965) (lf 16107044950)) (node (lf 3959644171) (lf 458800) (lf 16712007864) (lf 3959644171)) (node (lf 8486322024707362447522) (lf 7583965261) (lf 9664225296) (lf 8486322024707362447522)) (node (lf 96768768655502) (lf 2007269) (lf 16107462768) (lf 96768768655502)))) (node (node (node (lf 1105927) (lf 1466419) (lf 136905372803303) (lf 138550143057966)) (node (lf 5570224147) (lf 136901614297241) (lf 64329148555315) (lf 16644874360)) (node (lf 180238) (lf 1630279) (lf 3326211) (lf 180238)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 10201251864) (lf 90067113590792198824411146))) (node (node (lf 7305658333200028598407) (lf 133603213598867) (lf 59380809154602) (lf 12482986042)) (node (lf 1237015) (lf 103366643826858) (lf 66528306159669) (lf 138555109113976)) (node (lf 434211) (lf 127556839325832) (lf 3178813) (lf 434211)) (node (lf 3288703019) (lf 66526426767385) (lf 13087506460) (lf 3288703019))) (node (node (lf 11476787339) (lf 16443220149) (lf 68727060930605) (lf 15705071722)) (node (lf 48932092846103) (lf 139100906021045) (lf 9298276040562678857908) (lf 48932092846103)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 3342701) (lf 88858040197222780681601030)) (node (lf 8707709976289488486540) (lf 106994141370980030466244642) (lf 12483584058) (lf 8707709976289488486540))) (node (node (lf 122887) (lf 1515577) (lf 9298240007367613317292) (lf 827482)) (node (lf 102814874558611) (lf 811075) (lf 68727329366077) (lf 102814874558611)) (node (lf 3288670247) (lf 50033618231379) (lf 9664503824) (lf 3288670247)) (node (lf 3288719401) (lf 57181517430822) (lf 16644333688) (lf 3288719401)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 136904835915945) (lf 12214550582)) (node (lf 10403111059) (lf 1116994424628740264) (lf 63228495937586) (lf 131956831289446)) (node (lf 1286289) (lf 5839052807) (lf 3277077) (lf 1286289)) (node (lf 102815948431499) (lf 48934106587159) (lf 126454038577176) (lf 102815948431499))) (node (node (lf 900812294652502150) (lf 1482805) (lf 130307900137643) (lf 128655343566906)) (node (lf 3691192343) (lf 1548349) (lf 112434676543674628493180980) (lf 3691192343)) (node (lf 1482915) (lf 7181393995) (lf 3293509) (lf 1482915)) (node (lf 7315267629) (lf 50583642390554) (lf 15369207836) (lf 7315267629))) (node (node (lf 13624500363) (lf 30790016974886) (lf 132507057873101) (lf 16241942642)) (node (lf 1269787) (lf 139100905971869) (lf 66528238960728) (lf 1269787)) (node (lf 100616656707719) (lf 15906480269) (lf 3187075) (lf 100616656707719)) (node (lf 26391433527334) (lf 8929278099347788546210) (lf 1335382) (lf 26391433527334))) (node (node (lf 96216999387271) (lf 3825655833) (lf 62129655578704) (lf 16107044954)) (node (lf 1286173) (lf 1859779) (lf 68726725247036) (lf 1286173)) (node (lf 3288670217) (lf 63227757748243) (lf 131951059927056) (lf 3288670217)) (node (lf 7583703085) (lf 127558852821190) (lf 102266258800686) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae610181fb0ad1 0x1a40f046bb890a 0x1afe07981128d7b 0xae2360c09f0571) (w 0xf641ff46c381be 0x1b1e20584de8d8b 0x149a364c28d09c5 0xc0409d853f0a92)) (q (w 0x1b360c2826e8d97 0x9dc13746cf84ea 0x1b4e0c4842e8da3 0x7c236ac0f30229) (w 0x59413946d7834e 0x8cc15b46d981a2 0x1b760fd82ee8db7 0x5236fc2c50b89))) (q (q (w 0x97a370c133046e 0xb1c17446e38502 0x1b9e12a84d68dcb 0x8e2361c2bf0d85) (w 0x117424446e9849a 0x146c2ae851c8dd7 0x14760b384008a37 0x1bb632585df0029)) (q (w 0x1bbe07b80f90029 0x178e32785e30029 0x198e2fd86630029 0x175e31985d70029) (w 0x1bc61f683ef0a05 0x174e30d85d30029 0x1bce30e82810ce5 0x53237ac16704e9)))) (q (q (q (w 0xa5c13746f78312 0x19a42ef814c8df3 0x1bee29d83008bbf 0x17ee34d85fb0299) (w 0x146609d85190a51 0x13b2294c05503e1 0x131437b46fd8982 0x4bc27684ef07de)) (q (w 0x1bfe1f784aa8def 0xae4380c05b056d 0x1c160d381ea8e07 0xae2383c4c10955) (w 0xf642214709842e 0x19bc20b866a8e17 0x1c3e0b384048e1b 0x172a388c16703e1))) (q (q (w 0xbb2389c2c7058a 0x6940f8471585a2 0x16bc16886168e2f 0xbe417f84068e33) (w 0x69429482ba8e37 0x173c30180148a53 0xfa41f784a88e3b 0x5c609781708e3f)) (q (w 0x13aa390c189091d 0x9ba391c3eb07de 0x1112392c0cf0462 0xbba393c1c703a6) (w 0x63c247472983f2 0x1cb60c582128e57 0xae223ac3ed08e9 0x532397c24d04a6))))) (q (q (q (q (w 0x157c2864731838a 0x4ec00085230e67 0x143c28680008e6b 0x143e25a849c8a1b) (w 0xbaa39bc1c50361 0xa042d34739857e 0x4bc0b7473b84fe 0x19140ca861482df)) (q (w 0x1cfe0aa81e48e7b 0xf723a0c3cf0881 0x11221eec13507d2 0x11223a1c05b00ba) (w 0xbba3a2c05700b2 0x117422147478502 0x12cc15f85068e93 0x1d3622e85028e97))) (q (q (w 0x140a3a7c2510a0d 0x7b23a8c50904ae 0x10da3a9c1c7039a 0x7e42bf4755832a) (w 0x7640fd87578c22 0x1d5e35c87568eb3 0x5c23adc44d0905 0x63421646cd8d9a)) (q (w 0xb8a3aec489091a 0x504150475f839a 0x13bc12a84d48543 0xecc271476189d2) (w 0x1d9620484ee8ec7 0x13a4276818f0855 0x1da636682748ecf 0x162e2ca858b0029)))) (q (q (q (w 0xc0400087330a75 0x86410e87348a77 0x4f609e80148e67 0x1dae27483ef0ec1) (w 0xaf23b6c23304e9 0xfa41ed476f8466 0x13a40c784ec87b7 0xd640e186ca8ee3)) (q (w 0x13fc143828b0726 0xbac081810509fa 0xd6606081128387 0x9ba3b9c2330961) (w 0x12d427147758452 0xcec1a0853a8eef 0xb4407381c28ef3 0x94c0e9814c8387))) (q (q (w 0x1dee27687710a06 0x10ca3bec2d105d5 0x105c247477f889a 0xdf41bb853a8f03) (w 0xfcc20781568f07 0x14542a4852b07f2 0xd0418e80cb0002 0x10343c183a9018e)) (q (w 0xfe41f9836b003e 0x103619d8341063a 0x7cc207c409091d 0xa3417784e50f0b) (w 0xcfc07383be8f0f 0x94412b82b68f13 0x1e3607281128f17 0x12aa3c7c07b0229)))))) (q (q (q (q (q (w 0x140423b47918466 0x5040c182bb091e 0x1e4e128816d0472 0x13bc3cac46509ad) (w 0x1e4c0b08267029a 0x100425484b104a2 0xc8c18583330706 0x10ba3c9c3d90886)) (q (w 0x130c0a6879788c2 0x13b43cb47998996 0x12ac1158267029a 0x1e5e0c483150f32) (w 0x5323cdc6030705 0x12a425882510f2a 0x1e5c185841d0f36 0xffc203818902da))) (q (q (w 0xf64301860b0b9e 0x110c1a4805d0f26 0x180c30585cf0892 0x8e21a4c00b07b2) (w 0x12a425881ab0996 0x2c2e783d90692 0x1e561d983a68f27 0x183405f8605063a)) (q (w 0x1e5e2fe858d0f26 0x45a3cdc2b90bfd 0x1e7e2b4879d80d6 0x1e861b9848f0c21) (w 0x17f406681210f3d 0x5323cbc6050f2e 0x1d9c126879f88c2 0x12b43d1c4ed0ee2)))) (q (q (q (w 0x1e9630585cf0986 0x1e4c3d287970c29 0x1e5e0d5876e8f27 0x5843d3c41b0801) (w 0x131c0a684770f53 0xd2425481a30996 0xc3c30585cf07b2 0x1eae3c987a50347)) (q (w 0xfcc1fc841102ad 0x15242a6852b07ae 0x32c06380010a2a 0x180430380f30226) (w 0x10c424986090b9a 0x181418e85ff0082 0xd541df44118c2a 0x1eb63c1877906ce))) (q (q (w 0x9643cb87ab0821 0x10463c981a30c1a 0x132c263872705c9 0x1bbc11984ad056e) (w 0x14542a4852a8ddf 0xfcc000817b02ae 0x1afc06580c707f2 0x180430386ef0bfe)) (q (w 0x10430185cf0b9a 0x16c22483cf04b2 0x68c3068605063a 0x16ba020c7930822) (w 0xf1c15f81a38216 0x185c208c4f909f6 0x12a425984c70732 0x14c02e843b0c0e))))) (q (q (q (q (w 0x45a020c44b0082 0xc741d3443b80ce 0x12b41ec87a28ddf 0x173c30584c30952) (w 0x12c421e82bc8f27 0xebc3d647978dc2 0xe9c1d4807100ee 0x181c06680f30232)) (q (w 0x18043cb85ff063a 0x23c1c386090b9a 0x18542e78603002a 0x1e0a3cbc6050c1a) (w 0x1dc1d784f9078a 0x4641d383a900e2 0x185c18e8607019a 0x29425684b3098e))) (q (q (w 0x1834302879701be 0x112c30485cd0c02 0x173c3018041002a 0x6b23c9c7930c2a) (w 0x12c422486e10396 0x33c3ca858c8f2f 0x5411a80ab016e 0x1da2055c5cf0c06)) (q (w 0x181418e80ab013e 0x12b426183990c2a 0x18343c985fd046a 0x10400a879707b2) (w 0xd2a055c5cf0c06 0xc3c05587938c06 0xb742d740418082 0x57c14982728157)))) (q (q (q (w 0x132c393814c8f2b 0x10f4256815f056e 0x1e5e3b982330eda 0x5322a0c5410601) (w 0x2dc139846102be 0x1b1c1d382770c22 0x173c25984cb09c6 0x37c08947ab8c16)) (q (w 0x18443ca879e8f5b 0x2dc060840b0b1a 0xf3c11583a707e6 0x173c3d584a9095a) (w 0xb240d1479f8c16 0x185c39381d509f6 0x132c2638399029a 0x112c30585cf0966))) (q (q (w 0x102c23086108347 0xf3c11583f3029a 0x3f40d184a9095a 0x3443ca87970bfe) (w 0x173c3cf83b30b1a 0x3f600280030c16 0x1ac0d1c1210ad1 0xdf42c6877906da)) (q (w 0xe9c1d483af0766 0x181c07e85fd019a 0x1e9430a8605063a 0xe1c30485cd0c02) (w 0x3f63068041002e 0xc07e830f0f25 0x58c3d340fd8082 0x10020b1c14d08ee))))))) (q (q (q (q (q (q (w 0x1e641ff82c9806a 0x132c26381630282 0x3f418783d90952 0x10630585cf0082) (w 0x184407ec40b07e5 0x3341d344cb8c1a 0x1e5e0d586e08f2b 0x1e6611c800b0359)) (q (w 0x17fa3cfc0cd022d 0xcc13947a5856e 0xc40b847a7806a 0x1ebe136826f0f57) (w 0x13e408983b90751 0x3cc15743b9819a 0x17f411987b18bfe 0x112425981930772))) (q (q (w 0x1d9a3d9c2170952 0x3f430a47b58c16 0x1ecc1e784a30f6a 0xfe23d9c60d0c22) (w 0xa5413687b5829e 0x1eaa3dbc4c5029a 0x135c136826f0286 0xee42fe87b70dce)) (q (w 0x12b425884b3079e 0x173c302831d0f66 0x185c233835b0896 0xc5422f860d08c6) (w 0x181c30586030082 0x5843cb87988f57 0x107c1ff8401006a 0x1124128814d09ae)))) (q (q (q (w 0x1eac1ec84a90962 0xc541ad846308ce 0x180c30585cf0082 0xafc16387a48083) (w 0x1e661ca87668f2f 0xc523d2c0cd0225 0xc741d147998f32 0xa34090858c8f57)) (q (w 0x1ece24084e50d72 0x12ac30a83cf01f9 0x27420884b30ece 0xe0c30b80a70152) (w 0x182c187846306be 0x1844020844b0c06 0x1834302831d0c0e 0x7cc3d081a28823))) (q (q (w 0x9ca3d0c47f0902 0x1e842c647b78316 0x10a420583a30766 0x182c20887990c2a) (w 0x1041ba844b0c06 0x1834302831d0c22 0x10a61e783f28823 0x13a43d184090956)) (q (w 0xdb408683c08f33 0xea406580c70ef2 0x18541d183af0f43 0x1734300831d0f32) (w 0xe1c1ba86090b9e 0xc543028607072a 0x182c301841108be 0x9ba208c60d0082))))) (q (q (q (q (w 0xcc13a47998146 0x61427747a3880e 0x1eee20f84010f73 0x131418a84670299) (w 0x6b42244467872a 0x1efe0b084008f7b 0x1f06262822b0955 0x1dee260877b0a0d)) (q (w 0x119a3e1c0cd04c1 0xc8c25583ff083e 0x119e1ec80050152 0x11241a580030691) (w 0xe0c18784770396 0x1dec20883d908ce 0x173c30586030082 0x100401a83228693))) (q (q (w 0x1b4c203446787fe 0x95c15c46d387fe 0x141c15882388ef7 0xd2c0b184ab0892) (w 0x9cc1c1830f072a 0x1401981430282 0x10bc0c4818f0006 0x180c2e784670646)) (q (w 0xf641a486d30082 0x13a20b1c60b0822 0xd2c3de4349882e 0xc8c0b684068f7b) (w 0x8ac11687bd0006 0xf64233841b029a 0x117c18a83950956 0x182c2e7816308c2)))) (q (q (q (w 0x10441ec80410c06 0x58e26085028083 0x13f2208c29704e5 0x58c30b47bd8e32) (w 0x13bc0c4842a8f8b 0xdcc08f85688f8f 0x110419884288f93 0xd9c03b83390ef2)) (q (w 0x11e41dc442986d6 0x15242a683d707e6 0x10a41b883010a7e 0x12cc1d4837d06ee) (w 0x10c406687950ece 0x3cc1df43b9863a 0x11043b983390bfe 0x11e420683668853))) (q (q (w 0x13e421483cf07e6 0xc7430485cd0c02 0x1d0420644298bfa 0x16bc3e483670672) (w 0x1d9c2598429078e 0x1734300831d0772 0xc541a684930c12 0x1844302860b0c06)) (q (w 0x1f14303860d0082 0x14fc18043b98082 0x10a61e784a8881b 0x102c36383f30966) (w 0x12c412884d68d8f 0xc741f947418952 0xbaa3e2c40b0ecf 0xf5c1f947cb851a)))))) (q (q (q (q (q (w 0xc0429f85490a9a 0xc7436383af0756 0x124c30485cd0c02 0x1854205834d0862) (w 0xee4302860d0c22 0xee63058603062a 0xfcc1fc817b0829 0x110c262873082f7)) (q (w 0x108c1f983cf0952 0x1224246831d0812 0x183402085cf0c0a 0x17fa29fc3b90c16) (w 0x2ae07980e70156 0x182c020853f0eb9 0x10243b343b98772 0x130c25483cf09d2))) (q (q (w 0x14fe30686050772 0x110c220805f0695 0x1cc626385028d8f 0x1d74306831d0995) (w 0x180c30586c7079e 0xee418786050c2a 0xd9a1dcc53f0082 0x71c0d6453f863a)) (q (w 0x17c3c947678562 0x6843d84793861e 0x1d04233841f029a 0x182c3c986070a12) (w 0x94410b81930c06 0x110402f87670952 0xee438583d90962 0x12221dcc5cf0082)))) (q (q (q (w 0x1ac08a45cf882e 0x9b23c9c0e70ecf 0x1b1a3d8c26f0062 0xee43018041094e) (w 0xe8c19883f28f9b 0x12ac1e7831d0f42 0xc541c383950f9a 0x182c30485cd0c02)) (q (w 0x18141dc83750c06 0xf723d0c6070c1a 0x4d41ed43dd85fe 0x8f6099823c87b7) (w 0xe0a0b6c12f02d9 0xfbc269438385fa 0x13561f784d489a7 0xc921efc13507bd))) (q (q (w 0xbe4190432585f2 0xc8e17c83228643 0x6b211dc1330475 0x4c40d841ad8262) (w 0x6be09881ae8363 0xe121a5c2fb0695 0x4bc0b9438585fa 0x8e6099823882e7)) (q (w 0x135a373c3ef0dcd 0x4c40d944d787de 0x11ce1f684728367 0x10ba215c3eb0855) (w 0xfb423b442f87d6 0x11c61f6847088ef 0x1ba2216c3eb0859 0x4c439b46e98266))))) (q (q (q (q (w 0x66609481988e6f 0xd1a25fc3e7097d 0xf8c20a434785e6 0x896095822487c7) (w 0x55a111c12b0445 0xf9422d4157824e 0xe0617a8380882b 0xf520cbc129032d)) (q (w 0x4b41e943d5825a 0xf5e09683d687a7 0x1e0a22dc2f30ef1 0x1454000477985ea) (w 0x145e28b80008a2b 0x2288c5110001 0x148c09d40018a26 0x148e292813a8a27))) (q (q (w 0xc0209dc5270275 0x157c2a543018a7a 0x149e2af852c8a4b 0x1442296c55d0aa1) (w 0x157429145118aba 0x62ac80008a47 0x1452180c5590601 0x152420645158a92)) (q (w 0x145e29c8516881b 0x52097c12f0029 0x4d400a413f827e 0x4960928014826b) (w 0x52098c1310029 0x179400a41338266 0x14f62f480148a73 0x522a4c5f30029)))) (q (q (q (w 0x16b400a454b8bde 0x15662fb80148aa3 0x522aec5eb0029 0x1c0a640158ace) (w 0x36006814c800f 0x532008c0110299 0xbdc1ea414d8bb6 0xf4e17b83d287ab)) (q (w 0xf521ebc2f707ad 0xf841e943d587c2 0xf5e1f083d687a7 0xf7a2afc2ff07b5) (w 0xbfc09a43df87d2 0x4962ec8124826b 0x53229cc6510a71 0x195429e414d8ca6))) (q (q (w 0x152632f85488a7b 0x15422a5c65b0a95 0x19842ac45518b6e 0x157632b855c8ab3) (w 0x132a00ac5710029 0x102427486150eba 0x182c25583cf07e6 0x1032265c60d0082)) (q (w 0x17f22b3c3af0756 0x4341b6427184e2 0xce42d6c3c10752 0x10426584a10882) (w 0xe0c054860706ea 0xc741dc87a1061e 0xe0a250c60d0c0a 0x71c00844cb8152)))))))) (q (q (q (q (q (q (q (w 0x139c37382550a12 0x101c0c4816d04de 0x28c05483230956 0xd2c1878383000a) (w 0x1c2c220805f08ce 0x1041dc84a107b2 0x14fa020c60b0c06 0x9c0b844a1867e)) (q (w 0x340038132804f 0x3cc19f83c08a7f 0x176e16282ea8bb3 0x1df2265c4cb0955) (w 0xeea2f2c5af051a 0xcb436545e9867e 0x17be14682ee8bd7 0x13f22f9c1f305d9))) (q (q (w 0x16c0d745f785a2 0x194e28a85348ca3 0xe9232ac0e50555 0x39c3d246e78182) (w 0x1d76234875c8f07 0xe5625583950961 0x48408f85e50b19 0x1ac30b86150ad2)) (q (w 0x12a41b684c70986 0xc7419f85ad06ea 0x1854208858c8bcb 0x17f405b80c1029e) (w 0x1e541d383f709be 0x1dc3bc832d065e 0x12841b684b300e2 0xd342d683750952)))) (q (q (q (w 0x182430585e5062a 0xcfc30183db0b9a 0x181c3068605063a 0x11d21edc0410c1e) (w 0x1046244848f039e 0x1796307877f0c21 0x140c28381d308e5 0x1e8616785188f2b)) (q (w 0xf3c1b383170da5 0xd223e6c60b0bca 0xc6429d47cf8986 0x102423f47d1863e) (w 0x11343e684c309d2 0x1e223e6c60f0c22 0x1f242d78789878e 0xc541ed86110f9a))) (q (q (w 0x181c19f86030c16 0x1e1a3e6c0410c1e 0x4742c687878766 0x1f3c30a87890b5e) (w 0x182c18a83db0f9a 0x183c30386050c06 0xdd421447cd8082 0x2ac22583c10866)) (q (w 0x185c26385070a06 0x180c30583150f9a 0x1043078607067e 0x1f3610184828853) (w 0x1e723e7c7c90b5d 0x16342b487d38182 0x16bc3eac11d023e 0x10430786050f12))))) (q (q (q (q (w 0x1f6628b854e8faf 0x12343edc1f305dd 0x1f7e05f86be8fbb 0x1c723f0c5170a89) (w 0x1c760068011000e 0x1de23f1c3750959 0xe9c03b80710632 0xda23f2c117074a)) (q (w 0xd623f3c06b06e6 0x113c21947e981ce 0x119c20683cf0276 0xa1c20484130716) (w 0x137c1df83c10516 0x142425980ab09c6 0x180430486030a06 0xcfc1a683db0b9a))) (q (q (w 0x10a43eb86170c2a 0x44a1c5c0410c1e 0xe2c05583c1073e 0x185c30886050a12) (w 0x104307833f0fae 0x10242b387b28717 0xf3c1ea84670a9a 0x18441c5844b0866)) (q (w 0x124c30086090c06 0x18141a683db07e2 0x104307833f0c2a 0x63438e40418852) (w 0x123424484c9039a 0x10423485030a12 0x10a43eb86170c16 0xe2e13b87388083)))) (q (q (q (w 0x104260850709da 0x1b42020c7d70c2e 0x1d5c176439f842e 0x106020860687b7) (w 0x7cc27f844b0919 0xecc37344138e2a 0xe8a214c11d0b1a 0x32c1b2845b075e)) (q (w 0xf040898115018e 0x182421485af01ce 0x182c18a83870b9a 0x184c1bd86150c06) (w 0x2dc08944298082 0x137e15f82ec889f 0x13ea214c4290c09 0x112c23b81cb0f2e))) (q (q (w 0x126410b83cf0d8e 0x159e30b8603093a 0x1b4622481cb08ed 0x1262373c02d025d) (w 0x39c08a4797896a 0x1f5e3ec83d28f67 0x1d9a3ecc3750749 0x10a430347eb81be)) (q (w 0x115c22a86ca8853 0x11fc27b82ea88af 0x13b427482770812 0xdec30885670966) (w 0x94c38e46cb89e6 0x13b4281850708ca 0x1fb630584cd0ee2 0x13b43f7c2770ef9)))))) (q (q (q (q (q (w 0x159c3e484b30b5e 0xdec30b86110d96 0x1c641e384128acf 0x159c3ea86170b5e) (w 0xc5421487ed0c0a 0x184c30386030c16 0xdbc35d44138082 0x105c37d811f0c22)) (q (w 0x119c28685af0812 0x183407880ed01ce 0xc7c18e83190782 0xcfc302837b0b5a) (w 0x1824209860f07be 0xc541c385cd0c02 0x181c21486030c16 0x1e52209c0410c26))) (q (q (w 0x105c2334429899a 0x1aee230848a8acf 0xef2365c2c705d9 0x15a23f6c0e7078e) (w 0x17bc2c647f18f26 0x14222f7c11d0d72 0x95c26947f384ae 0x17be08f85ee8feb)) (q (w 0x14223fbc0df0e11 0x1c723fac5030fea 0x1dc29d471d8c16 0x2ae05585088ff3) (w 0x1fee22083390775 0xee61dc83d906ea 0x1b1a2abc5190aad 0x180c1ec83b90612)))) (q (q (q (w 0x1ff61ec87408773 0xc7c1d3801d06d9 0x20061ec84408fff 0x9ca401c4c90955) (w 0xd441b3480582c2 0x7428b435186aa 0x201e1b583670096 0x1552404c54d07a5)) (q (w 0xccc200452d8a5a 0x93c11d4555880e 0xaea405c2bd0576 0x203e0d5880d81f2) (w 0x70a408c0cb08b5 0x3b440841c3878e 0x20461de83a90776 0x11da409c6c50c19))) (q (q (w 0x205622484410342 0x205e1b7845508fd 0x206618484190821 0x16ba40dc0b7022d) (w 0x1fc608e81210fe2 0x121223dc47b05dd 0x9b240ec3730406 0x1fc42c6481f8466)) (q (w 0x181c30286150f0e 0x138c3a582ea8f0f 0x1d9c0d1858c8e97 0x16bc30380e706b2) (w 0x18543c386110bde 0x9dc17541a38c0a 0x185625984ea8bdf 0x666291852f0331))))) (q (q (q (q (w 0x10041ff803502d9 0x9cc126823c8a47 0x31c1d4452f84ea 0x108418a478786fe) (w 0x1fe603887f88fe3 0x208618584210ec1 0x1c72411c45f0911 0x1c9c28448258316)) (q (w 0xb1c175482788ca 0x55c28a852a9053 0x119416d850882af 0x133c16b85068a57) (w 0xaec052823a9057 0x11f427f423b856e 0x65a23ec2d10e2a 0x9d2293c5130a4e))) (q (q (w 0xa44276482d8462 0xb5411382b8905f 0x119417085089063 0x1c741e787ba9067) (w 0x20d625984cf0932 0x107c41bc29509dd 0x110c0e282129073 0x12341e385af023e)) (q (w 0x105c21183dd0ff6 0x104c187845f0ec2 0x185c0d1860b1042 0x1fee303861306f6) (w 0x20ee185830f0825 0xc641d48095100d 0x201e2a6854f081a 0x8c12e834102ad)))) (q (q (q (w 0xfdc1b3809502ee 0x201c1e9831d0752 0x11fc27a8499093a 0xf1c2d787c9090a) (w 0x173430086090786 0x16ba04ac81706f6 0x112c23f87c908fa 0xdc41b0881082af)) (q (w 0xdec1dd85cd0c12 0xea400e836a82ef 0x144c22b850d0632 0x121423f820103fe) (w 0x12e425d809902ee 0x11041e78499093e 0x13c2e686010c12 0xdec1dd8339077a))) (q (q (w 0x1d84204809502ae 0x1fec308883b0c16 0x181c21881a30c2e 0x110a04ac6050c26) (w 0x20d424c81c7079e 0x118c28485030966 0xf3c36341578826 0x12cc41a849908ca)) (q (w 0x55c184841d09d2 0xdec04a81a30c06 0x17f20abc6070c26 0xa440bbc58d0186) (w 0x7fe26784ed0532 0x119420984270e39 0x974138420188c6 0x12cc273849d042e))))))) (q (q (q (q (q (q (w 0x804281814f016e 0x10241fb837b03fe 0xa5414d81768403 0x3a419c83c082ef) (w 0x71c2d785ff088e 0x119428488330a56 0x7fc27781770e3a 0xc741d4820106f6)) (q (w 0xdec0ab860d07ba 0x2540d186130c0e 0xf1c3e740958c0a 0x17a424a84f881d3) (w 0x184c2f2847f01d2 0x18442268607067e 0x102420b80950c1e 0x20ec0d1860b0ec2))) (q (q (w 0xc7430240e98c2e 0xfcc204876a82af 0x3a430683d102ae 0x68c04a860f0c26) (w 0x7fc35f40e99076 0x1c7441586050bfe 0x2ac1e0417788de 0x183c19f861306f6)) (q (w 0x18140748607012a 0x104c30381a302ee 0x68c20f841d01d2 0xafc153879a8157) (w 0x127406f821705d6 0x13a4259837b0782 0x2ac30984ef04ee 0x2543078607067e)))) (q (q (q (w 0x1052055c6050346 0x11e40dd817b0a5a 0x10cc21c832f06ae 0xf440ab836707e6) (w 0x3a427980ab0c1a 0x182404a860f067e 0x184c30381a309b2 0x2ae1bd87aa812b)) (q (w 0x141a074c4c5105d 0x2fc089415783a6 0x5ee11982b882ef 0x204a0ffc2cd05d5) (w 0x1c62100c317063a 0x2092138c6b90236 0xcbe244848f08c2 0xf3c1b0c4cb0951))) (q (q (w 0x20ec302831d07e6 0x104e20e860d0812 0x109e0d180950082 0x11341e786c70c1d) (w 0xc7427c83f30896 0x185c18486030c0a 0x10420e860d0812 0x109c25981a3012a)) (q (w 0x111e11987ae884f 0x15341d480bb0a29 0x7c1eb858d0ef2 0x12141fb83f304e2) (w 0xc9c2e686010c12 0xd9c1b5834108f6 0xee430686050402 0x112c22a844d0c1e))))) (q (q (q (q (w 0x124c30384f909fa 0x9dc27484b30c2e 0x254020842709de 0x47c3de401f8346) (w 0x185c00f83730ad2 0x68c21384e90966 0x13141978410803f 0x184421084e909de)) (q (w 0x2540208309003e 0x1f54302401f8346 0x185c30383c70b5e 0x104c274401f803e) (w 0x254020801f0982 0x72c0d6401f8346 0x2ee2148314812b 0x1fd20d1c2510ef5))) (q (q (w 0x123a100c31508c6 0x33435f42718316 0xcbe40786e0864f 0x13ba1dcc5330445) (w 0x11ca1ebc41f0536 0xdec1d24411861e 0x109e1bd83a28827 0x13aa214c6e10571)) (q (w 0xf64369447984ae 0xc4051812e88f7 0x12160d282ba88fb 0x18b224ac2c505d9) (w 0x69c15e44cb851a 0x14b61ec844889eb 0x7fa299c19303d9 0x91427e41ff850e)))) (q (q (q (w 0x144a122c2cd05d6 0x14522b4c1f503ee 0xbaa2c6c0ed01e2 0x4ea2d7c2c1050a) (w 0xaf22e6c1f503ee 0x174a2f2c2bb049e 0x1c3118011001a 0x17fe03f81ee8bfb)) (q (w 0x7c2300c20703d9 0x141a301c1ef0e6e 0xd6c1a5460985be 0x17f2305c4490886) (w 0x8dc15c45fd8c46 0x7340e785088c1b 0x18460c481728c1f 0x185e40083d90da1))) (q (q (w 0x1ae611684c50955 0xada363c15d03d5 0x1232368c2bb014a 0x9fc1754719840e) (w 0x1d8612782e48e6f 0x8e23b5c0a10265 0x1dee25884a904a2 0x202a3cdc1b90e69)) (q (w 0x59c13947ab834a 0x4c409781f08f5f 0x101c0c4816c8f7b 0x254220416d87fe) (w 0x87c24e40958892 0xbdc1f087348f93 0x1f560e984768f9f 0x1fd6016802f080d)))))) (q (q (q (q (q (w 0x1b223fdc033080d 0x105c20046c98766 0x203e2378508900f 0x1122408c3d10935) (w 0x7821adc44306b6 0xc741b5481383f6 0x209603d8116902f 0x45241ac15503c5)) (q (w 0x3942e2483d80ce 0x1184221483f8c82 0xaec02e834a9083 0xd6c22181d30892) (w 0x1dc4126853f0342 0x12ac05484ed0dd2 0x12a427483eb05fa 0x110c3ea82ba8dd3))) (q (q (w 0x145429847d586b6 0x1c2a44843832e 0x175a422c693001a 0x211e31d800d000e) (w 0x1c098812f03d5 0x1b9a424c14d001a 0x1b9e0f681eb00aa 0x1b9a423c011108d)) (q (w 0x44424484b8da2 0x212e42582ba9093 0x81c373484d8336 0x5940688274909f) (w 0xaf40e382b890a3 0x934133829e90a7 0x1554191429f830a 0x215e1ec840690ab)))) (q (q (q (w 0xada42cc3d90801 0x29c256485b84a6 0x62c0c281ea90bb 0x218616d823a90bf) (w 0x180a0abc1570a05 0x110a431c1f1033a 0x219e0ce886588ca 0x21a60cd87530575)) (q (w 0x7a242dc24d10b5 0x9d2435c18b030a 0x1174245486d825e 0xd9e19f836690df) (w 0xaea438c33f06d1 0x69c305419f833e 0x21d60d3844890e7 0x18323f1c4b30fc5))) (q (q (w 0x5a40f7485d90ba 0x56c2ff48778fea 0xac01881ee82b7 0x9b443dc76b10f3) (w 0x674420487d84e6 0x135418587c690ff 0xd542f547c789da 0x11fc0de817d0486)) (q (w 0x17ae24084fb09f2 0x95c3c5805b0571 0x73c0f5488184a2 0x15c0d848838396) (w 0x128c1ee488583de 0x11743f9874c910f 0x1fce20b848a8e9b 0x222626782d70a09))))) (q (q (q (q (w 0x11fa445c33f077d 0x65421a488d889a 0x224620f8400911f 0x224e200818d03dd) (w 0x225619180050705 0xc5244bc2730471 0xfe244cc45f0832 0xecc2c8489b87a2)) (q (w 0xecc2c7489d8c8a 0xcfc355489f8c5a 0x228e128826c9143 0x8f202bc05703d5) (w 0x2296139826d0142 0x7ba02bc05703dd 0x123a453c18d0312 0xbfc1ef48a98846))) (q (q (w 0x11f617e847c87bf 0x208229fc0110a7d 0x4b43e7430d861a 0x20861f688988f9f) (w 0x210a38fc71f0e81 0xf9422b47418252 0x20c001808488af 0x110c02f834a8107)) (q (w 0x53429f40858882 0x8de11b885c8a7f 0x11ca3d5c00b0f55 0x18ec42348438396) (w 0xe5426b84aa908f 0x21760b2852e89af 0x1b141ec82c90645 0x22661e883f48593)))) (q (q (q (w 0xff601a83fd0c21 0x21223ac30908e9 0xfa4455c31107da 0xfac1f6848a915b) (w 0x22c618e86a2915f 0x10b2459c02b04e5 0x1554217447588ea 0x17c0d648b58802)) (q (w 0x2ca45bc4430882 0x8a413640b38732 0xe66115826c8453 0x22e6221835b08ed) (w 0x156245dc0110f79 0x1a5c003800d0022 0x215642a84068ab3 0x19c445ec4b50ce9))) (q (q (w 0x230619f8438917f 0xfa461c15904d9 0x194415c403f866a 0x231e2358508918b) (w 0x207c26b81610abd 0xdec24c48c98466 0x23360e582b69197 0x1c00680110269)) (q (w 0x89c29f48cf87d2 0x234e008812e91a3 0x1ab246ac3730b01 0x149a46bc6b1096a) (w 0x14609480510372 0x1b4415d805d01f5 0x149e06084128373 0x138244fc89f0c39))))))))) (q (q (q (q (q (q (q (q (w 0xc1440a440b8816 0x12c240ac2ff05f6 0x38428b48d9814e 0xb6415d48db81c6) (w 0xaf246ec2bd11a2 0xc4137409f813e 0x9ba46fc233103e 0x2386018815f11a2)) (q (w 0x141c284841109a5 0x238e22484728823 0x1352459c02d1165 0x1d4a26ac233044e) (w 0x7c2472c2bd00aa 0x239415b48e782ca 0x23a60e6805691cb 0x110a475c7450dad))) (q (q (w 0x123a476c8b9039e 0x59c136447588ea 0x9cc0b088d091df 0x1f8c27e48f184de) (w 0x87c13047e3877a 0xa4414a88ce91e7 0x23de16b82b891eb 0x167400680110b15)) (q (w 0x157247cc59d000e 0x1a2c008800d000e 0xa4c0ac827291f7 0x23fe03586d491fb) (w 0x240600880070261 0x1b54481c0e50b75 0x13042754905822a 0x24261e8867a920f)))) (q (q (q (w 0x165a481c0f31205 0x16ca485c0cd017e 0x30431a490d81ce 0x30430e490f8b22) (w 0x14f2488c90b0b1e 0x1a240068011000e 0x211600888448d13 0x244e18e807b06d9)) (q (w 0x1e6a48ac0cd04c5 0x245e0f181df0092 0x219248cc18303e1 0x7ec17648658342) (w 0x2204360812e9237 0x9b4137803104ae 0x145248ec25104aa 0xdec3e4406f80de))) (q (q (w 0xfbc1f584e88f93 0x24860058238923f 0xbfc17e83070e3d 0x1c7e11984ac860f) (w 0x452150c1470541 0x69c425492380d2 0x1e8616687a0924b 0x9ca493c1210b2d)) (q (w 0x2292494c16b01a2 0x47c2b9492b8926 0x100445388b4925b 0x23960d288e4925f) (w 0xc52498c0f70dd9 0x6a40f649338aaa 0x215249bc745126b 0x3cc33249398fea))))) (q (q (q (q (w 0x24f60b281ee9277 0x1b2a077c0ef0a19 0x105c275493f83e6 0x250e37982ea9283) (w 0x1232448c15d1121 0x81c2ef48219042 0x118438c49458416 0x251e45f84fa8e33)) (q (w 0xe0a4a4c1210ae5 0x14ca4a5c4b1072a 0x454156853380ce 0x253e03381ee929b) (w 0x19924a8c14f03d5 0x1cdc2cb4953878e 0xaaa4abc61d12ab 0x3242864959858e))) (q (q (w 0x21be20d886e92b7 0x18d408e84950b71 0xb144a6449583e6 0x125431a85b901ca) (w 0xb43084495823a 0x44c15382608c23 0x244430e827f12ae 0x18d424a89578b2e)) (q (w 0x19c410f8654892b 0x1d3a32ac2c50c3a 0x1bf4379474f849e 0x130428346fd84ee) (w 0x25364a6863492bb 0x1b2a4afc07b03c1 0x7e44a4496183f6 0x181433a86cb12ae)))) (q (q (q (w 0xf8a4abc4950c6a 0xcae1fa83f90656 0x144c075c0eb01dd 0x316062895a81df) (w 0xaa21f1c91111e5 0x1d4037495b832a 0x1d6054823880df 0x1ccc332804b0781)) (q (w 0x12cc1ba84e10302 0x19241ec84ab0962 0x77c10b85dd0cce 0x79430e8263003a) (w 0x12e31a84950c0a 0x19bc4b1c45d0919 0x19b417481f303f6 0x1774324806e92cb))) (q (q (w 0x65417485cd0e7e 0x199c10c821d12ca 0x8760aa825f0bba 0x25960ef81f91259) (w 0xb142dc8155054a 0x8760aa86e3043a 0xc542aa814f0095 0x192c33483d908c6)) (q (w 0x19ac15282a70586 0x181433986f3043a 0x141c2638509092a 0x87c3388943057e) (w 0x12e4ab86350c3a 0x144c29283d5111d 0x12c336896502a2 0x87c15285090896)))))) (q (q (q (q (q (w 0x1bcc10e85dd0cce 0x187424a86050ce6 0x16e416082c3057e 0x255c31a8943058a) (w 0xf6426389328097 0x98408e891082a3 0x16e4025861d043b 0x18d43798943058a)) (q (w 0xa9625b813a8097 0x2552292c1f905d1 0x187429285730242 0x149415f895c8a4b) (w 0x8742dc45258dfa 0x187410f82eb058a 0x47432a85b8843b 0x19c410e827f0b2e))) (q (q (w 0x181430e86350a4a 0x12e0258957092a 0x177a10ec3d910a9 0x177a24ac291052a) (w 0x46c2cb45258846 0x7140e784448cab 0x123c23687f08dc7 0x83c2ef446d891a)) (q (w 0x15c43d46fd8422 0x1fc60b387af04da 0x21ee27682510f8d 0x127a43ec05710f9) (w 0x33c376488f87a2 0x1efe0c787be9267 0x5424aac14f07ed 0x1a42b9415188c6)))) (q (q (q (w 0x10562ab841480d3 0x13ba2abc4cf0a0d 0x10e220ec297083a 0x94c136495787a2) (w 0x24ec3c74965849e 0x25a603d86d492cf 0x18124b5c4250629 0xbb40f9894d12ce)) (q (w 0x24b24a6c6351276 0xb142dc893b0ece 0x1d52496c94d0c6a 0x5644524755867e) (w 0x1af60fc86bc9277 0x8924a6c2810b61 0x7e43a342258ca6 0x240b2887c8ca7))) (q (q (w 0x20360d2880c92cf 0x44003800d10d9 0x982436c8d1029a 0x71c17247f78fee) (w 0x3d2172c2b9057a 0x1e7a07ac5110a42 0x72c15d451180f6 0x428f452183a6)) (q (w 0xbc417a83a88a3f 0x7740f7801e92db 0x7760f98067029e 0x89609580990449) (w 0xef24b7c825003d 0x9e4289497186f6 0x25d6434801e92e7 0x69c15d87610579))))) (q (q (q (q (w 0x129425386e88ec3 0x129e3c18684894b 0x25de0e981cd0fe5 0x158a4bcc78f003d) (w 0x129c317497b81ce 0x220400644a78b96 0x25f60c482729103 0x10124bfc37b0fd9)) (q (w 0x1ec00f441f883e 0x260e10281ec9303 0x1ec0f249858336 0x1cec265858e930f) (w 0x26260d088408997 0x20924c5c2770fb5 0x5640f7498d8182 0x1edc0f7498f8412))) (q (q (w 0x34480499182b2 0xa642764901829a 0x3407d4993899e 0x84429f49958022) (w 0xa3c4364997841e 0xb6c46649998526 0x26664cc826e919b 0x2112462c8c5056d)) (q (w 0x240422148458d26 0xb6c463499b919e 0x160c140856a918f 0x267e14082ea933b) (w 0x344d0c12f04d9 0x2dc41249a3800e 0x269e03d836a934b 0x26a62e282d10d61)))) (q (q (q (w 0x26ae2e280e70cfd 0xaf24d6c03d01b9 0xbaa4d7c901132a 0x1c8413942cb8596) (w 0x2662390c2930422 0x85c155499991a2 0x26ce07281149363 0x1b2c15681db0da9)) (q (w 0x9ca4dac0f3058e 0xbbc4dbc14f04ee 0x105c27749b983c6 0x1994066861e9377) (w 0x26fe076853a937b 0xffe17f82f907fd 0x3ea498c0f91261 0x26a24e0c003000a))) (q (q (w 0x110a4d4c2eb0dba 0x26ba4e1c5210342 0xb640cf49af8a7e 0xcbe19782b8833f) (w 0x18624e2c2510a7d 0x108c27749c781e6 0x272e170880e9393 0x26824d1c53f1345)) (q (w 0x1cf435449a18266 0x1be04c806e8e7b 0x2664cc829311e1 0x13b2402c2931009) (w 0xa6c4e444d589aa 0xa6426284ec939b 0xfe618e83f88533 0x177a4e7c0490a29))))))) (q (q (q (q (q (q (w 0x25342e449d185aa 0x17f41408558929b 0x1c00885508bfb 0xc7431e49d3801a) (w 0xb8416f884693ab 0x1c008854a85bf 0xdec24f4847801a 0x9e0c3802693af)) (q (w 0x61e22181c7116d 0x1d625480750955 0x11ea4ecc44b0b9d 0xde429d49db8612) (w 0x3c41a283c086f3 0x27760e28900868b 0x55444c49df831a 0x278e03d87b293c3))) (q (q (w 0x252a4f2c33f0fcd 0x252a4f3c53f0022 0x95c25549e98a7e 0x1b5432349eb849e) (w 0x53400889a293db 0x182c45589009347 0x33c09748ab919e 0x27be137826d0f62)) (q (w 0x27c615c870301f5 0x27a600888cf13d1 0x4400680070bc5 0x211e347884693e7) (w 0x27ca4fac31d0d3d 0x72c40049f38cf2 0x26342c348018a5a 0x248e491857293ef)))) (q (q (q (w 0x1c1a4fcc8ff0c8d 0xac3b647078a7e 0x27b64f6868493f7 0x27f632380f30d09) (w 0x147e2ea86310a3d 0x1aaa318c07b03c5 0x1dda0cac647032a 0x6ac22449ff84ee)) (q (w 0x53400388d29403 0x94411e48d3801a 0x280e0738636847b 0x33c3ba4a058b66) (w 0x1c8c3e388a48eeb 0x1a9446b8810914b 0x1afc2dd4a078d5a 0x3dc2c5478d8f1a))) (q (q (w 0x274e2df89d28b17 0x67a01fc191007d 0xb7416f419f81f2 0x22061f7888085bf) (w 0x542050c0a10d81 0xf9420a415187de 0x1056095873287cb 0x1f1a236c14908d9)) (q (w 0x50c46446c18e46 0x1f1e391887a8e67 0x11b243dc4c70f29 0x281c34f48c9841e) (w 0x235c3b14a098d5e 0x282e2d186af0cde 0x6ba506c1cb1201 0x227431a4a0f838a))))) (q (q (q (q (w 0x104c18e867a8c6b 0xdcc40b4a11874e 0x22e60e988b89427 0x34008812f10a9) (w 0x46467814d000e 0x285633683b30b41 0x4ca382c1590e09 0x59c45a4a178462)) (q (w 0x69c40a884a9433 0x600083b89437 0xee633583b30b3d 0x7a223ac4750919) (w 0x64c156443b8876 0x287e0ce81ec943b 0x17aa49dc1431275 0x12ec111445788ae))) (q (q (w 0x17ae03d89048447 0x160a442c88503d5 0x66c4804a2180d6 0x24d603e89349447) (w 0x1b3611986cd0ed9 0x26540ac886b103d 0xaf416b82db00aa 0x21ae11981a50db6)) (q (w 0xaec15c82310261 0x206a512c2dd132b 0x744e74a2780ce 0x112c21b401d8276) (w 0x223e1bd888e8277 0x7aa3aec75d0629 0x26524e7c20b02b2 0x2a43cc4485890a)))) (q (q (q (w 0x1e6605288d88153 0xde246cc3d11181 0x62c511437986fe 0x140a1bfc1ef03e2) (w 0xfb4244499588c6 0x24441314a2387d6 0x15ac40e86289453 0xbf4009877a9457)) (q (w 0x11740424a2d85fe 0xbde17b87d6945f 0x1afc08b806b0ae9 0x28c607983bc8faf) (w 0x16442b680bf0f39 0x1df2519c11d023e 0x13141a44a358502 0x1dfe19f877e946f))) (q (q (w 0x14ca51cc9030ecd 0x7ba299c2ad03e6 0x1ec08c4a3b841a 0xbba51ec0f30233) (w 0x132c1754a3f8996 0x28d651a861e9483 0x172431680e702ed 0x9fc2cc4a438b4e)) (q (w 0x1ec05f8116948b 0x292603d873e948f 0x292e116819b0a7d 0xae2214c80d0851) (w 0x17fa525c2bb1496 0x4c437345ff82d2 0x4c2526c0f901ee 0x1b6c0bd805b01ee)))))) (q (q (q (q (q (w 0xb361668568949f 0x107a528c0f70269 0x4c415b441f82ba 0x10a4529c6e101ee) (w 0x3e45284429901a 0x294e07c8a5294a3 0x212a52ac19f0019 0x295e17581f3057e)) (q (w 0x257a52cc1f30e8d 0x1ac2b64a5b83f6 0x297e4f185c494bb 0xbba530c9e30b81) (w 0x233c3834a5794ae 0x298e4d2801e8e0f 0x29960bd805b0db5 0x21b4468885b04dd))) (q (q (w 0x56442f827290db 0x20bc0064a6790da 0x63402b482f9102 0x20be4178159106e) (w 0x9ac099802b03e1 0xac47348818462 0x23a6474852891cf 0x7a534c37f003d)) (q (w 0x13144f34a6b83da 0x1b8c24649e786c2 0x1dc11246e388c2 0x29be18e868894db) (w 0x7b20b9c02d02e5 0x2432308c1eb0c22 0x284a486c1130d7e 0x6e42244a7180d6)))) (q (q (q (w 0x66c0eb41b9834e 0x954138829c83af 0x7cc3f8801e84e3 0x246c1758277053b) (w 0x228c27647f185da 0xf7a539c2911147 0x17fc0f58855033a 0x1c141ef45ff840a)) (q (w 0xa84468818b0f7e 0x1efe0b387af04ea 0x18e16c806303ad 0x34a0ebc18b1275) (w 0x1e6a53ac0030016 0x24c026802302f2 0x45c08a81e303c2 0x73c3c040238486))) (q (q (w 0x8c17641798b9e 0x244089402385de 0x8a048c0b901b2 0x2204139424383f6) (w 0x173e0d3815904da 0x239204fc231013d 0x4ba3cdc8e904ce 0x9cc13781650462)) (q (w 0x22060b38406825f 0x6e2472c28f04dd 0xcba0dcc873101a 0x5ac3d1432f94a6) (w 0x19c03d8a688f47 0x13a413884ee901b 0x1d72138c423106e 0xc2418788230836))))) (q (q (q (q (w 0x1d764b586ea89d3 0xf02411c317134d 0x2734138496b86f6 0x24b441585de84e3) (w 0x16a40908584934f 0x1c45d4a538ece 0x67430048bb801a 0x216c11d46019176)) (q (w 0x119e1ff846694d3 0x27dc2dc4a77882e 0x29e6107812293ef 0xea253dc27705dd) (w 0x243431b4a7d86f6 0x81c426478d8f1a 0x29fe0ac887c921b 0x32540c0f71295))) (q (q (w 0x23ac3a989eb02ba 0x14b430581b900b2 0x224a02cc1a707b2 0x260a0dcc8b51272) (w 0x1b0c1ac4893833a 0xb6c40746c385d6 0xb6c4668508901f 0x233615f87f0916b)) (q (w 0xe8608883a106d9 0xadc4c1c1931181 0xbfc35886ab119a 0x8cc45a855f079e) (w 0x2a0e45a8684919b 0x1e644a54a858466 0x214c54288cd150f 0xcfc4b548cd8466)))) (q (q (q (w 0x19d435586b5150b 0x233442980df116a 0x193412148cd9506 0x181c03d86770bc2) (w 0x14240e7884b0487 0x193c33f82db056a 0xaec0cd82428c0f 0x233433f82db0c0e)) (q (w 0xc0c42589788487 0x212c3c7883a8c0f 0x28340e7846f062a 0x37c0a381410292) (w 0x11be16d85090a42 0x197c41dc37b0939 0x141c259846f0c96 0x90e27982db0486))) (q (q (w 0xf0c1e08345137d 0x17a418f8319078a 0x12b21a2c33f0b5a 0x1262127c257049e) (w 0x10e2237c3e707c2 0xd1232fc129025a 0xdec2d6846f05e2 0xea21a2c33f0cbe)) (q (w 0x11be1e0811106ca 0x1b1c1fd86bb0bbd 0x197e0d3894503d6 0x123a35dc2d913a1) (w 0x94c23c48cd8836 0x26fe13b84ee88f3 0x98a4e8c9771219 0x2a1c15c4a8383ba)))))))) (q (q (q (q (q (q (q (w 0x286a543c22d13d6 0x21960e98865039e 0x5ce0f6817303d5 0x1952544c2bf1235) (w 0x1c5417785b904fe 0x69c52b46558c3a 0x13bc204881c8e2b 0x80c4a485969517)) (q (w 0xafc17582ed04fe 0x2a2c37949498c3a 0x2a2e10182ef04ee 0x249e30e827f124d) (w 0x187448887f702ed 0x249c09085970096 0x5de4a48a8b0ae6 0x141616b878b0a09))) (q (q (w 0x4ea3fbc1a70e91 0x64c3328509067e 0x192c1758a57057e 0x5dc33787f70cda) (w 0x4ee26c86f30096 0x112c44485250915 0x14960c9819b086a 0x217c245850109e1)) (q (w 0x149442581730c22 0x5dc337804b0c96 0x13c624384f08917 0xbbc267888904ee) (w 0xf4424581f3128a 0x19bc336804b0cd6 0x27444d3448b82ee 0x4ec339848b1122)))) (q (q (q (w 0x12c338864b0fee 0x159a09dc1770cde 0x4ec339864b061a 0xbba245c1770cde) (w 0x14960f984cf8de6 0x159e0bb866f091e 0x1024308c6f309c1 0x13642b387f789b2)) (q (w 0x136626c86108acf 0x159a308c7f7091d 0x122e09d848b117e 0x18460bb86110cdd) (w 0x110c42d878b09e1 0x96c19544f1928a 0x9f43d0849b0aa6 0x19b41e882ef05da))) (q (q (w 0x96e33585dd0cce 0x7cc12d81a709e1 0x5ca195c6730cde 0x5ce0bb866f1152) (w 0x126c0ee825d022d 0x96c1e8840907ea 0x5cc0d3866d091e 0x12c338861d0656)) (q (w 0x4ec33a81770cde 0x159c339848b0cd6 0x146418d854084b7 0x10d40a9845308a2) (w 0xf4420483f307ea 0x64c0d3866d091e 0x1774333804b02e6 0x5dc337861d0c92))))) (q (q (q (q (w 0x19cc25c84bb0cd6 0x10d20a9c675096a 0x19b41e882ed09ee 0x5ce3358193034e) (w 0x13dc21980510869 0xf4417782ed04fa 0x7cc0b984f10cda 0x12d425d867302a6)) (q (w 0x19d4245866b04b6 0xa8c30e86670276 0x19c40bb866f0096 0x254c27e405183b2) (w 0x212c15f86bb0b72 0x192c33a88bf0a4a 0x1e2c4a086730286 0x19bc1ee865f10b6))) (q (q (w 0x1441ef81a702ee 0x1174282413b8096 0xf7432f81a70276 0x19bc025805107be) (w 0xafc2f9405182ee 0x21842ef823b10de 0x117402583dd0a0a 0x4ee0bb866f07be)) (q (w 0x5dc337845d0a11 0x84435e857282a7 0x177c16b815282e7 0x5cc43741538096) (w 0x19bc028860502a6 0x6840c983dd02ee 0x4ee1ef804b0276 0xd220b9c9470ce9)))) (q (q (q (w 0x5cc33984fb0966 0xafc33a83dd0896 0x1bf439689ba82e7 0x267c33987f312ee) (w 0x5ce1ee82bf02e6 0x2332022c04501e9 0x1f7423085df14b2 0x19bc1ef83dd0502)) (q (w 0x12a07ac61d02ee 0x1cb43f9425b8476 0xf7c12d81a1087a 0x12c30e805102e6) (w 0x4ec07a86731376 0x96e0bb866f07ba 0x1bf43f9843d0475 0x5cc1ef83dd04b6))) (q (q (w 0x5dc33780510276 0x3d4339804b0c3a 0x11e421e8a6881eb 0x19bc20b87f309de) (w 0x12c1ef83dd02ee 0x3d40a381430426 0x194c33940f580a2 0x181430e857301ea)) (q (w 0x7cc32a40f580a2 0x19cc45f87f7091e 0x4ec33a81770cde 0x195433a417381ea) (w 0x123a07ac0f50276 0x105c07a813b83e6 0x5dc33783dd02e6 0x6840c6815281eb)))))) (q (q (q (q (q (w 0x12c3a489630dd6 0x5ce07a81770cde 0x13620f0c06903c1 0xe401b4213917e) (w 0x99413f80b70b2e 0x23c11086ed04be 0x7dc0fa85730f9e 0x19c039807900da)) (q (w 0x5bc11f81df07ea 0x177c0aa873f0642 0x108c38684170842 0x187420482130ce6) (w 0x181433881770cde 0x19540f0403980a2 0xe424781f300e7 0x12c0c981ab0342))) (q (q (w 0x5cc33a81770cde 0x181203cc0510c0a 0xfa039c05100e6 0x1d14029808d0242) (w 0x123c2b980390006 0x19d403981f303f2 0x2104028860502e6 0x1e422481770cde)) (q (w 0xb9c12f403981ea 0xd5427c84ff092e 0x76c2e68369081a 0x1a6034883480e7) (w 0xc6c039816f8caa 0x8fc1fb83f5070e 0x10842ef8155062a 0x84c33984230e1a)))) (q (q (q (w 0x192c2ee86670812 0x19bc334861d0c92 0x144302867102ee 0x1b401140738cea) (w 0x7cc32a857303b7 0xe403981df891e 0x19d432485dd0cce 0x2104028860502e6)) (q (w 0xce41ad81770cde 0x1e4221844b0892 0x1c34200403981ea 0x78c41a814f0cd6) (w 0x20ac37e857300da 0x19bc0f987470ce6 0xb5c268850680db 0x233420c85df062a))) (q (q (w 0x11a423589e10cd6 0x1b4247848d0812 0x19a430e864b0096 0x3d433881770cde) (w 0x14430280390cda 0x2784386867280db 0x5dc30e84090426 0x77c02886050ce2)) (q (w 0xe4336806d0cea 0x19bc32485dd0cce 0xe6028860502ee 0x123a028c33f086d) (w 0x11a4036c315084a 0x2514263866900e7 0x177c284864b0992 0x19bc01c85070992))))) (q (q (q (q (w 0x9c44a1407982ee 0x177c15f81770cde 0x1e6025807905ae 0xc54212813b05dd) (w 0x131c37987dd08d2 0x19bc334864b0982 0x141a07ac03902ee 0x108c483413b8e72)) (q (w 0x3d409d82770de6 0xe40bb866f0bbe 0x23dc32882b681eb 0x50c11682d702a6) (w 0x1e4025803901ea 0x12c0bb866f118e 0x19bc211894280f3 0x1df433a40f582ee))) (q (q (w 0x54e35d85b90277 0x5ce13b84ed0de5 0x12c03c80f502a6 0x5cc12f4153857e) (w 0x77e15f894282e7 0x130c2ef81cd08d9 0x19bc32581df0846 0x54c12b803902ee)) (q (w 0x4ee03c813a82a7 0x16e408d86530ae5 0x98209dc61d0276 0x1734089811700de) (w 0x199c48881ff147e 0x19d430e86490bba 0x1be379867300f2 0x15cc08d877d0b71)))) (q (q (q (w 0x77e03c86750e52 0x1bcc339813b00dd 0xfec41e81ee80df 0x177c06f8475150e) (w 0x24344258a4b034e 0x19a4325806f003e 0x5dc33780790072 0x312037c1530096)) (q (w 0x1fc2b9879d0686 0x13dc3768513086e 0x12f407a8237059e 0x64c308866d0966) (w 0x212c0d281a7114e 0x192432585dd0cce 0x1e433a80390c3a 0x5d433981530096))) (q (q (w 0x77c51440f580de 0x181430e81550502 0x106c335867301ea 0x1be03781770cde) (w 0x1314261846d0bbd 0xf3c1fa40f58c96 0xe407a86e90277 0x55433784230812)) (q (w 0x5dc037870d0c3a 0x12ac10b817281eb 0x15ca0b9c0390c3a 0x5bc32581f91192) (w 0x19d421185df0c3a 0x5dc386866f00f2 0x157c35c81730986 0xe430e815501ea))))))) (q (q (q (q (q (q (w 0x1c3433784170096 0x1ae203cc17700de 0x243449285df0abe 0x108c20b8079003e) (w 0x5dc337864b00de 0x1be0a9804b0072 0x1ae415b81a70abd 0x1ae203cc945045a)) (q (w 0x1bf403440f58276 0x1e4302815501ea 0xe430e84170e1a 0x7cc0a984090096) (w 0x133c0bb866f00de 0x19ca01cc06f03e6 0x18743a382ef137e 0xe424781f30072))) (q (q (w 0x44201cc1770cde 0x2a14313404b937a 0x1cd2034c62b0c3e 0x5fc00c81bd048e) (w 0x36c177809101b2 0x12d427c4019822e 0x1e61ec860a80df 0xf4424f837b0cdd)) (q (w 0x174224867f0d4a 0x152c10b86ad07ba 0x1a7c36882b70db6 0x59432d848502ce) (w 0x1740cd899880bb 0x19ba048c1590d1e 0x12cc357828d0ec6 0x24042d185070aae)))) (q (q (q (w 0x1a3c02e80910336 0xb6c423405d82b2 0x1760ac805d05ae 0x2344423825304dd) (w 0x9ba048c1590d1e 0x17435882b30fde 0x3d604882d90b8a 0x9bc10b87c71411)) (q (w 0x110c15f82eb04ee 0x71c07a876f07ba 0x1740b3809103a6 0x59432d84848123) (w 0x25c433740f58122 0x3e433f85c5078e 0x37c35880a50a96 0x1b6c356816501ea))) (q (q (w 0x152a052c05d0122 0x29207cc0f701f2 0x2440cd82b70336 0x1abc46b85f6814b) (w 0x1ac412a8291046e 0x19fc1e3812f0b8a 0x234442387010a96 0x564347865b014a)) (q (w 0x1714048805d0d62 0x1760b280f501f2 0x2961c5809184e6 0x196c0f880550909) (w 0x1740d280a50006 0x9dc3ed81ea814b 0xf9207ac09100ba 0x13cc24d824906a6))))) (q (q (q (q (w 0xf4417584350872 0xbbc34f81fd140e 0xf7c46887f502ea 0x64c0d3819b0d4a) (w 0xdfc03f857f01ea 0x85c356868f0bda 0x294118854b044e 0x1db4357809104ee)) (q (w 0x1fac2bf40f580ba 0x7a415f807f0576 0x9dc17781f305d6 0x3d414a88470336) (w 0x8c42a582270122 0x211a048c05d014a 0x9d2052c28f0526 0xbaa02ec05d0122))) (q (q (w 0x44c02380198032 0x1a342f68659022e 0x2441d9866e8123 0x1abc02e8277016e) (w 0x852052c0a50b46 0x69402b81f100fa 0xa4414a884681eb 0xe2c15b40a5814a)) (q (w 0x17413480a50336 0x2dc3d682bc814b 0x17cc0f540f980ba 0x17415f80f904d6) (w 0x4ee3d682ba825f 0x4be02e80b7025e 0x59c23e855f0ee5 0x54e0d281a7103e)))) (q (q (q (w 0x19bc1d9828d0121 0x1dac06880918b46 0x69435780b704da 0x4bc02e80a50cb6) (w 0x152c067809082ab 0x1abc05b815502ca 0x246097805d034a 0xfca097c3450cfd)) (q (w 0x55618e83d10eca 0x237c0a9809f0a95 0x21520a9c0a500ba 0x55434f81670ff6) (w 0xf7c04880a500ba 0x19bc35281530d5a 0x27c473854a82a7 0x27e0a9805d034e))) (q (q (w 0xf7447588110d49 0x85c356809f0d3e 0x29440f84b304da 0x294048883909da) (w 0x23440e6843a8123 0x17405b868f0122 0x294136809f034a 0x2440d2813a8123)) (q (w 0x24604f805d016e 0x9ac04f81a501f1 0xe9a02ec09100ba 0x1902048c427137a) (w 0x5204fc67f01e6 0x14a202bc05712ce 0x8c402b81f309be 0x160a052c15904da)))))) (q (q (q (q (q (w 0xbbc146849b0c2a 0x1c3c2be857b07a2 0x1b6401985cf0ac2 0x63405280150012) (w 0x8c42c0805703e6 0x9b440f8273042e 0x704152405782b2 0x126c17583430a2a)) (q (w 0x45c21c80b9086a 0x85c2c0857b07a2 0x21e413a876d0f7e 0x15bc2b28577002e) (w 0x19c2c185610af2 0x206c41640a58afa 0x69c03380a5002a 0x62c1bf8193034a))) (q (q (w 0x9dc149885f052a 0x5d40a1857900ae 0xe241c0401582b2 0x45202bc3a70752) (w 0x9e413e82c301de 0x45c17782ed0192 0xaac1608512814b 0x25ca062c10d018a)) (q (w 0x314089826101d6 0x9f40388077082a 0xbb417780a50586 0x3160908580814b) (w 0xaea064c3970215 0x60c36b40eb81f6 0x8ea07cc1a703da 0x24ca09dc5070f16)))) (q (q (q (w 0xf74439415381a2 0x69c104807d0d8e 0xa3c4f9407d81f2 0x26c413741558526) (w 0x10ac18584d482df 0x81c29f417389de 0x89c4e781eb02eb 0x178c41d86ec82ef)) (q (w 0x85c27684b30a92 0x5fe118823304d2 0x239c4ee818d09dd 0x1c8c0bf822712ce) (w 0x90a0bfca6304d2 0x257a0e0c52b118e 0xc7453e41df8eb2 0x2340e481ae83c3))) (q (q (w 0x298c0d281768393 0x9a40bf826b0e46 0x1a04408867c82ef 0x15ec377857283eb) (w 0x5fc135852883ef 0x6340b941fd803e 0x13bc513871103d2 0x6940bb826b04d2)) (q (w 0xb6c417417382fe 0x7c0b9872302fe 0x1ac20b9c1fd04d2 0x37c227417783f6) (w 0x5ce4d2817282ff 0x7a60d587430fa9 0x5c613989bb02e1 0x12320fec2951391))))) (q (q (q (w 0x14fc4cb82138a42 0x154041822703fa 0x1f6c45742159446 0x75404681228443) (w 0xc247848d007e 0x14fc52a8a79052e 0x9dc14b82150442 0x7f4001817302e2)) (q (w 0x81c109403f844e 0x69448f8a67109e 0x3c0b98231007e 0x1e6c0b386c0807f) (w 0x99c07a412391d2 0x48c53381450e46 0x5cc1138233034a 0x211c36e871c81eb))) (q (q (w 0x89c1398277052a 0x23c43e3412382e6 0x8cc09182670e46 0x7ec4d5412382e6) (w 0x7c03d89b9022a 0x3d4091819f02e6 0x69c221403f807e 0xbec18288e281eb)) (q (w 0x8ac472412385fe 0x5be05b816e82e3 0x207a0cfc9a9003d 0xdcc1b541d582c2) (w 0x614397890083fb 0x85614b84ee8427 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1040456870329155752),(10,6899906538517791113232),(12,247614606660330014823837515786),(14,16616688715104353277841031299877453839),(15,1425454),(17,3689646078708750237710),(19,126455515504777),(28,1491030),(31,9298280512273448853643),(32,133604085973038),(34,1825580289944514897476308764303366),(37,100061598138382),(40,59380809293866),(43,102158438020456770957393938),(44,8966176092744169513135),(46,1080966727188471920),(49,71333523232276441975726225),(52,8929278074049624719386),(54,72846193301954303540723881),(55,563016481593196636),(57,626470506403817828721353949353),(58,9003105606937009897652),(60,1094503917570834570),(62,8929282580403937681553),(65,11678122127),(66,129758144512204),(72,819718360006320198),(74,8670987639222433071242),(76,69823878640316193571020950),(79,131953878499355),(80,103366643605651),(82,3689646084756601176098),(84,116010826260627),(85,517970588104065111),(89,1103480874954039442),(93,626472924366164552816489201858),(98,133051175550992),(100,7859263338286274527372),(116,136905506611381),(117,6936818038314068230282),(119,2028404386283927211470834052063238),(122,1062978719843836079),(124,1058448728514699406),(126,544997684231815238),(140,3154329622),(145,1080994215784448170),(146,80273610948643),(151,8855000168563441754199),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(157,9335142475773500637354),(158,873791246241448070),(159,873797843311214726),(166,107214464712872),(168,626471715551038917278556504230),(169,824242854582894678),(170,833266547921461338),(171,16980541613),(173,792729753027223687),(177,139104933011692),(182,8523413684433464967302),(183,6789226010846232264727),(184,1094475326912929942),(185,1121499123834839191),(186,72846193157825370428661928),(187,1135039055814598703),(188,136905372786861),(189,1094478076094898330),(191,1269911),(195,8707921672960839467182),(202,9298212957725321977899),(203,10994520702001000833034),(204,2150183021712667094620374800023562),(207,1135039059170918456),(209,134702725243034),(214,837765199746654346),(215,1053937981860438154),(216,1053944578930204810),(217,1053944579064422538),(220,9150666051479267565734),(224,76473487215579712816783410),(225,309521583517147093152165019677),(228,579409137541858145247805128840),(234,8966158054153451397289),(235,8929061901823307538601),(237,3689646078708750237713),(238,3288653839),(239,131951059394602),(240,517970588104056854),(244,9298240006267967332491),(250,8929278037766815039538),(251,1035907085038174224),(254,62127104729102),(255,8389599285),(256,626472622208501129054197973186),(265,68915671633577930871070874),(266,136904768413849),(270,1094503917570801798),(273,757657087291571744494617780242),(274,282270278373146871828672757766),(276,828762948898177171),(284,837769598330101906),(285,8929070911221921120426),(286,1103514962096447634),(290,8389361717),(295,133604757184693),(312,16712081577),(332,136905506594969),(334,8523269561548873801774),(335,136351858450599),(336,136351858401432),(356,1094503917638443208),(357,3758530589),(358,117270416639030958464819234),(367,1139514620849135674),(370,9298001285247925452954),(379,32040297801453765893636102),(384,14794739153262386675778),(387,138555110088899),(390,1135044011537342665),(401,13423403142),(402,15436669062),(403,50033618018359),(407,73450914385105060206190726),(418,563013182521303127),(419,12175328519691929477130),(421,13691871370),(424,6241755206),(428,5838684185),(429,129207784546474),(432,134156727894228),(435,58829979648070),(444,19109680895795185690677187267669344262),(448,12470512453668838203410),(449,14228807826),(450,16242073746),(458,133605831123122),(460,1094475876803190950),(463,100615380738099),(464,391858802280054798),(476,1035911485299933273),(489,194620672491619),(490,194621209362531),(491,136904701190297),(493,131953073455164),(494,16242229475),(495,16242262243),(497,6715299453199515582519),(508,56631426211878),(510,128106460790951),(511,15571148995),(517,544999334170386488),(518,14942313105852063088706),(519,16174678121),(520,626472622208523650349258932396),(521,517963990832963606),(526,1121523314298642585),(527,1121523314097250473),(532,73449401725068867697614982),(534,1117020816129196200),(535,1117024664621220008),(547,73450729886136926427529384),(551,1237018),(555,11419275138694105665279225301307527153371190722594),(557,247615514018863101733507317766),(563,127558852821192),(566,9187564032778806100141),(567,409875400349663254),(568,1135039063399416012),(569,1080994218401956012),(570,623996742093032377854448730280),(571,1135039063399170220),(573,614091710584585833374241325254),(586,1121498024323154006),(592,481941791085092944),(594,9187573052623585460403),(595,1135007172125491287),(607,13724936101522781667380),(613,136351656902713),(617,1117027414004367540),(619,9298276039463032750258),(628,626472622171607640906309058729),(634,1058448728716075162),(646,14351864145614343323654),(647,563016481592983602),(648,5838921775),(649,14315123789751604543522),(650,14942159955973048975366),(651,15089733908562725388294),(652,15089887040847405711394),(653,2269453),(654,1044962122311065775),(655,10220333918252827754502),(656,130304678666394),(657,8560329705972183711912),(659,517963990832963609),(660,846779546028261515),(661,139103993028781),(662,1094503917571096746),(663,8929061901822569136274),(665,6456630674214866862095),(668,80273610948709),(669,2028448957264014187361744988487686),(670,1035908187906162790),(671,1026919683100868776),(672,15052993570294320398402),(677,1080944184179867760),(680,702641815480746012),(682,127008761258150),(684,1116991675178483832),(686,1053922586415644778),(687,15705358563),(692,14315123789751940145186),(709,56523075042764573104979992),(710,14942272563556993163270),(726,409875400350056518),(727,3959857177),(742,14905419600110645796898),(745,819735405792378934),(747,837749804301860922),(748,58829979664443),(749,3959881757),(751,98967590600790),(753,80273610948698),(754,102816485294234),(756,58830046847058),(757,10469466159),(759,1515580),(761,1450044),(765,1135006073687965820),(766,9150404814659709632569),(767,8929264559408224190609),(768,596758131740044746872449204366),(769,8633913992245169733770),(771,7416437897177335152666),(772,139104596959389),(773,129207784259722),(774,1094478076094660755),(775,16979992749),(779,76171292834334579537576138),(792,3221610534),(794,1116994972370542650),(817,1134987379708313724),(836,1035926881885814886),(861,851283145185796182),(862,3154460689),(863,6107389974),(864,623997044361407791257462669479),(865,842270992692084761),(866,1094503917638443206),(867,1040428282691272873),(868,66528238821401),(869,8389091376),(870,73450729886136376067539078),(871,100617260703894),(873,74962256293719262832951494),(874,6107389966),(875,1058448728514674830),(876,828762948495417479),(877,1094478076094898346),(878,7583760431),(879,1080949679992578107),(880,8965991420966902775942),(881,132506923385005),(882,68723436617776),(883,7158129430352400441490),(884,9187577560622870315190),(886,80273610948694),(887,56630755123222),(888,2072805),(890,1040432131183337622),(891,1121529910227468455),(892,1121496924475826326),(893,14315123807345938333762),(895,133606032556210),(897,103366643826827),(898,8670811988390934077609),(899,76473745663674068514472104),(900,103366643630131),(901,1094504467595583658),(904,1040432130981970062),(905,138548934582331),(906,1058452577610752056),(907,842269348726947979),(908,132506923163821),(909,15503745190),(911,1099011913835569335),(912,8892154895178814111889),(913,16711983288),(914,842274297670213779),(915,129206173802669),(916,3758481425),(917,132503567728809),(919,102816753819802),(920,139104530301141),(921,623996742166819330510323900585),(923,4026982425),(924,1548344),(925,136349642858551),(926,9150639005139001606187),(927,463901001343385614),(928,163425616307353245215308726278),(929,129207784136843),(930,129207784038539),(931,8120623152),(933,139096341807160),(934,139104396075189),(935,16980025523),(936,16980476085),(937,103915594293390),(938,486447589735489583),(939,131953073455153),(940,131951059410991),(941,563012083009585200),(942,626470506330030852427186978985),(943,851282596235452572),(944,76170997447705630625464474),(945,544999332425170969),(947,213009),(948,8486326530506415587462),(950,1094477526070509718),(951,1094477526070542490),(952,16712106153),(953,1094498968359362743),(954,828762948898070675),(955,563016481593032760),(956,2028466291749516060052333485178886),(957,8966135548799832473746),(958,8389066781),(959,563012083009732699),(960,136905372786864),(961,50033617985565),(962,16174096433),(963,63227757641747),(964,68726658129949),(965,134702725243050),(966,12483526678),(967,385050),(968,1099011914909311159),(969,6107144209),(970,1139544862251368652),(971,563016481593114706),(972,133605830647955),(974,180241),(975,5838921742),(977,1040455771018903687),(978,5838921754),(979,109413756493959),(980,1085494518957400233),(981,8929066404873044705419),(983,1040432681274695830),(984,101167352135815),(985,6107144206),(986,91816133935174),(987,824256049930616982),(988,136904768299175),(989,136904701657257),(990,7158124910807975280774),(992,1121529913046130869),(993,47832514355250),(994,544997684231815255),(996,4280162589091381600311),(997,8120664089),(998,62129655382033),(1000,2028456387322249135360833805762570),(1001,5838675985),(1003,9664159766),(1004,116004383023126),(1005,1450040),(1007,50031738937369),(1008,12507189738243388162054),(1009,73448811145479500027363354),(1010,30226503194151745571012630),(1011,7583907857),(1012,50033617772569),(1014,68725584314397),(1016,1040438178832326716),(1018,127008760782983),(1020,247613398103517356855681761295),(1022,623996742166823858302160109778),(1023,48384350699527),(1024,1094503917571096749),(1025,1139544311555596466),(1026,1040432130579177622),(1027,1121528813870399654),(1028,222108463186019),(1029,8929066404872709161106),(1030,8412557572458780344335),(1031,139101979762861),(1033,62125561430030),(1034,1135039063264878779),(1035,56630687957006),(1036,1135039612953878729),(1038,7584153617),(1039,1094477526137757862),(1040,72846451650961772264308912),(1041,13355319343),(1042,385046),(1043,139103993151661),(1044,8389091384),(1045,139104932552885),(1048,842273747780214938),(1049,139103992914077),(1051,136904768413865),(1052,136904701305001),(1053,522480784801194034),(1055,1080966175620202523),(1056,1085496717980573866),(1057,1080994218401956011),(1058,1089970077414260850),(1060,8412526042313250930856),(1061,7158183480145401471146),(1062,7158183480145401471149),(1064,824256600088977543),(1065,102816283992218),(1066,127008760971398),(1067,1094503917571063974),(1068,1094503917638443174),(1069,102816753819818),(1070,73146875099735434166681735),(1072,76473487157030168680571050),(1073,6862977020473640075402),(1074,72544293992038858606633133),(1075,1139539913509036205),(1076,842269349196808334),(1077,626471110534501579180253347979),(1078,68915671624570731549229206),(1080,58829979648014),(1081,1058470169796796554),(1082,1058470170803527855),(1083,1040455770549117063),(1084,96768768532615),(1085,9335147007963584700620),(1086,7158165463547868733606),(1087,1085496717980590253),(1088,1040455772025577647),(1089,130303873360038),(1090,8633913992795529773222),(1091,134705611301043),(1093,58830046847002),(1094,563012083009781840),(1095,4243233078744281964594),(1096,1121523315976298665),(1097,1058442131310518414),(1098,116562394153159),(1099,56221839824645732097507474),(1100,517972787999858726),(1101,517972787932479526),(1102,9150422813659485626426),(1103,1116992773347287094),(1104,1135035757280059467),(1105,1121497474567413926),(1106,5111783787408652625982233968566452),(1107,128104850071694),(1109,1058444880022667402),(1110,1925349),(1112,1135033558256771143),(1113,101167351849095),(1114,139100771729581),(1115,8707921672960638042284),(1116,76171182140359338062487722),(1117,68915929865478614002499726),(1118,1134973634403524694),(1120,58830449500202),(1121,828762948696924329),(1122,8633923006042299809964),(1123,139104395681965),(1125,522480785270988887),(1126,132506654736553),(1127,124806650757288),(1128,8412557571359201657000),(1129,1026919682631073959),(1130,1089950282312196177),(1132,517972787932651562),(1133,15089733908563463725062),(1134,68915671624569631903293594),(1135,1094477526137757831),(1136,68915671629080378624761991),(1138,824258249557745814),(1142,9298240006267967250602),(1143,1040432681274720431),(1144,69823878640316744065187990),(1145,517946396499173398),(1146,1121521114201645228),(1147,1139513522210095258),(1148,810742502202212376),(1149,1053941280395296874),(1150,824254950418882710),(1151,6107389969),(1152,1026919682631098536),(1153,10469466139),(1154,10469466126),(1156,1035891143395270746),(1157,10200997911),(1159,102264782405655),(1160,12215058455),(1161,56630687907887),(1162,47832514355238),(1163,136123914136696357036982884273683326713862),(1164,797233352721899662),(1165,7583793199),(1166,1103488573884522677),(1167,2040037),(1168,837769598330101899),(1169,79170608947226),(1172,1040432681274515591),(1173,6863017558368784269427),(1174,1523798),(1175,74962256293718159898493070),(1176,842259452384034902),(1178,1058442681200550027),(1179,1058470169058599051),(1180,127008760971407),(1181,8929061902373466005673),(1182,824255500577259655),(1183,11879292987),(1189,133605830836370),(1190,1116992773615460380),(1191,96768768655375),(1192,96768768688167),(1194,91816201084998),(1195,517972787932512298),(1196,68723436568602),(1197,481918149437308975),(1198,139104933011644),(1200,68727060521007),(1202,103916131229862),(1204,6107389999),(1205,517963990765748250),(1206,5839020054),(1207,1425430),(1208,517964540790104090),(1210,842268248410013742),(1212,1425434),(1213,702640712814125072),(1214,1049439880529387670),(1215,563013181447528477),(1216,1425423),(1217,94015425626203),(1218,842269349196734606),(1219,3154460710),(1220,1085496717980688557),(1221,1515697),(1222,5838856217),(1223,824254950418817166),(1224,824254950418858126),(1225,139104932503705),(1226,139104597401805),(1228,68915671624570731414888598),(1229,8707921674059747000488),(1230,1116992772810154000),(1232,7158165463545855164550),(1233,8412544060560386654376),(1234,1237039),(1237,131951865233435),(1238,7416419872881677353108),(1239,8412557569709464420508),(1240,98410317701146),(1241,3959660558),(1242,68725584125999),(1243,100615380738087),(1244,824241198402494478),(1246,12214550551),(1248,10470252679),(1249,1058470169796780186),(1250,1103507265045233832),(1251,837769592356388891),(1253,139101979648157),(1254,136905372278937),(1255,1085468127255675049),(1257,810742502202245148),(1258,1035930174715650106),(1259,517967839324987442),(1260,136905372786797),(1261,614091710584585833374241366214),(1262,1026919682966642856),(1263,1049464069583937707),(1265,6107291677),(1266,62129588363281),(1267,75264598415575463050444968),(1268,1094500065857601704),(1269,133605830926517),(1270,138550948364302),(1271,7158165463548002771082),(1272,846779546229506194),(1273,98967590600794),(1274,1080990361923018823),(1275,85772107898908),(1276,1135009369000992785),(1277,8965959893569615552647),(1278,138550948364315),(1279,833234658661392472),(1280,1058470170803527819),(1281,102258473934875),(1282,102265050841115),(1285,76171477310785259364548664),(1286,1067478468093370536),(1287,1053939631262097546),(1288,1035891142120103958),(1289,508963388580306958),(1290,1053925883809448025),(1291,7158178974346951868550),(1292,74962256293718160435437736),(1293,76171182131326297667141807),(1294,94012271190042),(1295,1058442681200779406),(1296,136349106503695),(1298,626456299680560257235109888134),(1301,1080963975791575094),(1302,133603750527158),(1303,1139543212648317132),(1304,50583642456123),(1305,102265117950007),(1306,819723859779076125),(1307,1121529914053157045),(1308,10469466129),(1309,1085463728604979342),(1310,50031738871830),(1312,136351656902716),(1313,9150404801464227528795),(1314,83568923975735),(1315,3691372569),(1316,56628540203050),(1318,58639802126322834567553158),(1319,73449401725068868234485894),(1320,1022419930287661190),(1321,138546786811928),(1322,8412557569709195894923),(1325,7583686698),(1326,102264245534735),(1327,1080949679992823855),(1328,1035913683048030255),(1330,1094478076094898315),(1331,68915671624572380950904982),(1333,96768432914478),(1334,282270278373146871828672798730),(1335,8486313016408595423303),(1336,62129319895057),(1337,136901480063142),(1338,10201784459),(1339,1121528813870399688),(1341,1515568),(1343,7158165463547868733609),(1344,8966135536154911678619),(1345,252231818991026191),(1346,517972787127312410),(1347,133605830910133),(1348,12684501039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083819,get4 s2083819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215400187f510c5 0x564442422182ce 0x5bc08942319092 0x5ce0b9827282df) (w 0x8de01a80330ed9 0x1bfa121c02d13f5 0x1dbc0e38213119e 0x71e12981850466)) (q (w 0x4c409a82fd0ee5 0x91e36d80a10427 0x9bc13a81c702f5 0x51c43041c78466) (w 0x112124c84308e6 0x22c04980cb0202 0x1163b3806b0f3a 0xa54045c17304d9))) (q (q (w 0x2994123410182be 0x91e1f68a0c82e7 0x1dd212bc30f10f5 0x219407a425b851e) (w 0x97e0a2875c81eb 0x22ea134c31109d1 0x4a40cc414d829a 0x92612484708333)) (q (w 0xde213ec20b1199 0x262407a42a585ea 0x9a6182826881eb 0xda083c1070169) (w 0x7cc4a740378106 0x1ec50f801e8567 0x22b400642c180ce 0x143c2e443059156)))) (q (q (q (w 0x19ea188c37b01ce 0x19942ba867f1426 0xc864818a028637 0x3e2195c1a10c15) (w 0x1d3c29f43438e8a 0xd0e1a188728693 0xd4e43f827d0609 0x219c03c892109ad)) (q (w 0xc1450c819d01ea 0x21207ac3d906a6 0x23b40f6435588ee 0x277c24443698e8a) (w 0xdae1ad845f091a 0xde630587430575 0x19121bfc28104c1 0x10a21c3c591051a))) (q (q (w 0x67403c438b85ba 0xd7c1ae8440872f 0x2414502811486bb 0xda61b4860a86bf) (w 0x1a121f2c1830f6d 0x2c04043f393f2 0x39c2d84081800a 0xfee450868487eb)) (q (w 0x1aba120c2410449 0x1a0a20ac6290502 0xdac51744198d7e 0x19c05b899086d7) (w 0x108e4c8801e8843 0x3ec02a89190dcd 0x19c1af4425857a 0x25740e98162884f))))) (q (q (q (q (w 0x109e213875282c7 0x56a214c33f0865 0x62c40f415b8412 0x1222215c1590e0a) (w 0x3e221cc48d031a 0x10ee08b801f00ce 0x29b2229c07b06bd 0x44c130811701e2)) (q (w 0x191a05fc0bf0fbe 0x117e38985b305a2 0x5d2238c4c90c11 0x7e42ba41758416) (w 0x1104123844888ef 0x127c10b86f488f3 0x11f624983cf07ba 0xa3c12d86d91341))) (q (q (w 0x12160668624851f 0x122626287c10dd1 0x1212245c40912a9 0x125e1d283a3063a) (w 0x13fc12281bf0a25 0x12ae17682eb02fa 0xaa402681b70331 0x6bc36d42a98556)) (q (w 0x237c52744bb94ca 0x82c53f44bd85ba 0x13160c980508987 0x7a267c29709d9) (w 0x279431344d18e2a 0x7a26ac6290ad6 0xf4407e44d794c2 0x1dc44f940fd863a)))) (q (q (q (w 0x1eec18d44d982ae 0x18da26fc43107be 0x27cc40789cb1472 0x130433c80bb09be) (w 0x15d4035899309b2 0x2ee32784310242 0x9c44f9860f08d9 0x11b626c84cd0c9e)) (q (w 0x133641383390fcd 0x284c4de841d0cf5 0x2ec0358665022e 0x11b433f84cd0cfa) (w 0x2ee4c981210aea 0x2ec4f983d70635 0x11b4090857500d6 0x11417640bb9326))) (q (q (w 0x28605089f0808b 0x104218dc9031409 0xa5415881a7091e 0x9d40f5835f031e) (w 0x26440ac806704e6 0x27da20ec3e50282 0x161a236c07b0f66 0x44c060890f0bb6)) (q (w 0x13043b844cd925a 0x44c210835e8983 0x10ee4c6843a8843 0x1a0432e80bf0b49) (w 0xd6449644d98c56 0xe7c48844df8636 0x44c26682ab016e 0x137c2c38591058a)))))) (q (q (q (q (q (w 0x2394469439f8636 0x2dc13a801f1322 0x44c30c806700f6 0x12743c187b3042e) (w 0x18dc32185b306f6 0x14cc17644cd8636 0x24ea26fc2c5120a 0x274c3e485b10526)) (q (w 0x13a626f85bb0b8e 0x13a4278c453003d 0x141c25984cd0636 0x13a6378892d073e) (w 0x16c426f8969003d 0x2dc06688e5137a 0x13de496831b0f1a 0x12cc26684e90e9e))) (q (q (w 0x1bc4496839f0a0e 0x137c2f5801e899b 0x170c1bd85d889d3 0x13f627485bb0b8e) (w 0x18dc3218a850c7d 0x1424266846509fa 0x268a266c92d0636 0x224c49a8421051e)) (q (w 0x7cc13b863f003e 0x19c03d856d0c32 0x1e9417682eb067e 0xdec1e0835f0ece) (w 0xc6c31986370c86 0x1c9c27b82e28843 0x171c1bd83c10672 0x85c27e84e90b76)))) (q (q (q (w 0x1bc41cf84210556 0xc6c49684cd057e 0x133613b816e8843 0xb0441383390741) (w 0xdd412782e30ebe 0x1f1434144e9925a 0xebc31644f78cf6 0x9bc31085d108b6)) (q (w 0x2dc06680cb018e 0xe8e1d183a9071a 0xef41d1836506bd 0x13dc33f43bd8782) (w 0x13b41e783d9077a 0x1d3c264825313d6 0xd7a1dec31b125a 0xef4171875f0582))) (q (q (w 0xef6210831b09d2 0xb8c2298427003d 0x19c2f981ec884f 0x114c0d8801f06be) (w 0x51c12783830016 0x108412b82bf084e 0x1ec53541b1877a 0x23f42b5424f80ce)) (q (w 0x24b408980b7019a 0x7c035831b0242 0x95e1cf835f00f6 0x27a412381cf049d) (w 0x13241af8257077b 0x1bc40d885090a0e 0x28b403641b18842 0x5040a1820b0462))))) (q (q (q (q (w 0x117423484c709e2 0x50417185090a0e 0x6c421086f10286 0x3343b3856a8463) (w 0x7c47782578226 0x157c129812108a6 0xd2426488030a0e 0x1bc422e846b13d2)) (q (w 0x10841cf831b125a 0x1232118c2310362 0x8c428487510ebe 0x5740dc41b18362) (w 0x8c61ec88b70373 0x1e74129c11f0ae9 0x44c171c1b101e6 0xe7e35f859886bf))) (q (q (w 0x2ac210c3d30931 0x15341e68391071a 0xd0428685150a8e 0x17641e08a310676) (w 0x164c2d280f306f6 0x30406385990b12 0x3fc279835f0196 0xd621afc92d0362)) (q (w 0xb8e49680c105c6 0x176419f83bd0741 0x20cc17085a10a12 0x3cc23886f113d2) (w 0x19c21143918b32 0x2dc1c886d512d2 0xb8c2cc858f073e 0xb8e0d8835f125a)))) (q (q (q (w 0xd7e2d087630d51 0x1d542cc87630d05 0x53c441801f06be 0x1cec284844b04c6) (w 0x58c41982e10966 0x24b4171890b02ae 0xd443bc41578362 0xcc41ce807100ee)) (q (w 0x138427181111116 0x166c2d380f30bb2 0x2fc34141118b32 0x25b41af81110ec6) (w 0x1cec13082190256 0xd3418040bf9216 0x12fc20d855b0f2a 0xc5c194838f080a))) (q (q (w 0x157c1ba83a9074a 0xf9c2598075095a 0x85c10c814f017e 0x13cc39d826104c6) (w 0x242c4b6849304b2 0x138c35040bf8982 0x1cdc2d341118dde 0xee420585a28257)) (q (w 0x1cec088812b0766 0x12cc2848231057e 0x242c134899508c6 0x1bc44f484c1125a) (w 0x167a088c1b108e2 0x10643b185a30816 0x1cc412f412b925a 0xecc3a5416388ba))))))) (q (q (q (q (q (q (w 0x168c3e2859e84bf 0x12cc03a83cf04be 0x4440b1873b0256 0x28b405f84c10832) (w 0x1bc40ab89e904b2 0xb8c48581b108e2 0x5744b7412b925a 0xf64118807502a2)) (q (w 0x130408881630256 0x28b40ab89e9017e 0x9640d886f108e2 0x1d649682e31216) (w 0x98410f821909b1 0x242c39d80bf84b2 0x2fa088c07505c6 0x1692095c90b04ee))) (q (q (w 0x2fc52287c904fe 0x1d4171892d1216 0x4ac27640bf8966 0xb8c03a8111017e) (w 0x1ac08f856c80eb 0x1d448781b1022e 0x1a203ac1b1023a 0x2fe05b80cd0d9e)) (q (w 0x7a088c9c70c3d 0x1304383412b914e 0x27d440e857a82a3 0x20742c04157863a) (w 0xfdc24241b18d5a 0xdec24e83a904ba 0x48451581570362 0x10240c4808b0072)))) (q (q (q (w 0x27343b884ef0966 0x2ec03a829b07ae 0x240416f82b68177 0xa8c37889af0692) (w 0x2094033812a82af 0x22c488812b822e 0x6c603a818f0312 0x61410cc80d022d)) (q (w 0x6c427788371222 0x20ac0a881570176 0x5205dc6f100ea 0x154405805d03fa) (w 0x101418b802f026a 0x2040ae86c7031a 0xd0c07c83dd00ce 0xaea00ac1a700fa))) (q (q (w 0x15600f80551512 0x22cc017818f0809 0xf740b08055010e 0x19c1b683390892) (w 0xf72017c075002a 0x57c305818f080a 0x21a03ec0031166 0xbc18b807d00aa)) (q (w 0x23c2017c075002a 0x1d4378818f134a 0x134c544850680ab 0x101203ec3230616) (w 0x1d6202ac16100aa 0x6340c88481011a 0xec19b40878812 0x5463ac82ec8077))))) (q (q (q (q (w 0x80409080b10735 0x140404381510076 0xe1415d82bf05ba 0x48c005874300a6) (w 0x110c30584490896 0x1bc403e805507ba 0xbc05d8015003e 0x101202ac07502ae)) (q (w 0x1f623f84091046 0x196046811f00c9 0x23542b989d70ae9 0x1b3c1f2821700ca) (w 0xa600180290066 0x64424080650eb1 0xa42028409031a 0x1114225807d06e6))) (q (q (w 0xf741e7815f0696 0x802014c0030c16 0x240148309061e 0x7c378802f00aa) (w 0x2ec03a8157002a 0xa4544813a8053 0x1d40ab8015003e 0x19643ac80228053)) (q (w 0x168c09085ed0d1a 0xa4337807b131a 0x1d40ab8015003e 0x263409085a28053) (w 0x7c0ef8a5b0cde 0x1d40ab8015005f 0x19fa00ac0290326 0x69c017402994be)))) (q (q (q (w 0x1d3c16b82b70326 0x1a9200ac075002a 0xf02017c67f00a2 0x25c41bd831d0746) (w 0x14433686a70d3a 0x13dc484867c80ab 0xbc02a86650d02 0x23dc21780df08ce)) (q (w 0x50c3a783090326 0x112c23982550f16 0xf7c28485070822 0x7c0dc867a80ab) (w 0x1a0c33e891b01fa 0x1961ef86650d02 0x39c03ec0bf0225 0x7a043c66d0b86))) (q (q (w 0x39c48d894d1186 0xbac03e82771356 0x196032867e8163 0x16e436780e7089d) (w 0xafc05840bf8072 0xb5c0ab8065017e 0x1d402a82bf05ba 0xf6a058c0bb002a)) (q (w 0x4ee01c8123883a 0x2dc066812309a9 0x48e03280b70276 0x48c089879d12f5) (w 0x824127412380ca 0x4ee2368117003e 0x2444533846d003d 0x48c090813b016e)))))) (q (q (q (q (q (w 0x55c03280b10562 0x15415f82d705ba 0x2ec00a80750de2 0x334033810e802b) (w 0x61401c806903de 0x9540ab820b0526 0x193c028865680ab 0xe43d2806880cb)) (q (w 0x64c02a806513de 0x231415b870301be 0x112c28380750572 0x1a9a02ac0150a12) (w 0x196028866d1076 0x1e7433d87a91379 0xf7c032857503ea 0x273c06f897880cb))) (q (q (w 0x64c11d82bb00d3 0xd243a7812100ca 0x1d43788055042e 0x141c25985090896) (w 0x1a40ab4055802a 0x1d43c5823b0576 0x1662032c0150a0e 0x1a633286830d92)) (q (w 0x1a9c50a85270b41 0x192058c6a90cda 0x2c4284844b098a 0x15428384b300d2) (w 0x1c842b140558176 0x11b43d980b703f2 0x7c03d882505da 0x93c3d94065939e)))) (q (q (q (w 0xbac176894d03e6 0x19615f82b100ca 0x64c4ab87a909ad 0x16dc2e3894d0986) (w 0x37c0738277057a 0x21c19f807d05d6 0x1f615f83df00ca 0x19603e8065017d)) (q (w 0x130c0908477003d 0xa04146861f0b32 0x1a0c17582ed04ee 0xb740ab80650c9e) (w 0x1d402a82bf05ae 0x266a02ac0bb002a 0x15422e874d0872 0x28ba00ac6f1002a))) (q (q (w 0xdfa02ac16305fe 0x174c10b8065819a 0x192c33087730962 0x2417e800f0026) (w 0x1ecc30f400f85fe 0xe44a6824f0f3e 0x131c1ca87910562 0xbb40f982eb00da)) (q (w 0xb5c0ab800f057e 0x1d416e80bb002a 0x7cc466406d8de2 0x154036855f05da) (w 0xb5c0ab82bf002a 0x11a421c405580ea 0x1d416b815700aa 0x1b64d5811280ab))))) (q (q (q (q (w 0x9b40ac80411236 0x8cc36780b70bde 0x4844ce40418612 0xbb420a84cb0406) (w 0x15415f80bb05d6 0x26f41fa811480fb 0x10403e4087819a 0xafc16e82d702ae)) (q (w 0x10602a8075002a 0x1ec01c80871049 0xbac48d8414810f 0x170c3c186268163) (w 0x4841ed40bf8852 0x28c3b789c101a6 0x10ac367871f087a 0x16c2087c2330f22))) (q (q (w 0x1f2091c7b30f3e 0x14040208473021e 0xb7416b815700aa 0x43e03a8015057e) (w 0x27405489ad0995 0x1f2054c2770146 0x3c175827713de 0x1d400a82bf0176)) (q (w 0x4ec0ea84ca8277 0x4f405484b10abe 0xbac13b83150dc2 0x2ec16b8157001e) (w 0x540878731057e 0x2a637880750082 0x132c53a82330d9d 0x37443580d48277)))) (q (q (q (w 0x4ec090803d07b6 0xc54054800b016a 0x55c00782eb04ee 0xafc02a80bb05ae) (w 0x10400a810f0e62 0xf6378807505ba 0x9dc01e88df00f9 0x5415f807505d6)) (q (w 0xee01d83da807b 0x2c446f8237031e 0x1f64e084f5003e 0x17bc40f81890075) (w 0x1f41928a410856 0x3e404084248077 0xec09083db034e 0xf404283d90946))) (q (q (w 0x140c398800f062a 0x5405d86f1021e 0xb5c0ab82dd057e 0xee020805500ea) (w 0xf611980a10d9d 0x14443144041810e 0x7c01c807b1026 0x142422e8193034e)) (q (w 0x5ea02ac0750076 0x10402a82331502 0x55c0d3843d003e 0x1d400a85070992) (w 0xde2020c03b0a12 0x10402ac2b70946 0x5401d850700ea 0xcfc1d083c08083)))))))) (q (q (q (q (q (q (q (w 0x1ec025807d80f6 0x194313404b8072 0x12e01c804b0d52 0x212c10482570071) (w 0xadc10b804b003e 0x55c00782bb01be 0x10401d85070992 0x19603a80bb002a)) (q (w 0x2062be80510ae9 0x82c017848306e6 0xdcc3e640a183e6 0x131c03985088153) (w 0x141c2648157001e 0x2ec00a86f10076 0x2a4040407380ea 0x28403980a9805e))) (q (q (w 0x1940c985090896 0x13240ab8041118a 0x1d400a803b0a0e 0x10d405f867c8143) (w 0xe2c0988799079e 0x16c46280a102b6 0x3c284844b056a 0xec28384c902ae)) (q (w 0xe403a80150082 0x16e03281930176 0x2860d2815b0265 0xbc09084cb0db9) (w 0x1ca017c01f0896 0x141c26481570422 0xbc03a80150076 0x55c00785090142)))) (q (q (q (w 0x2ec02085070992 0x5430680650326 0x1d401d805b0572 0x16e35e8080805f) (w 0x13240ab820b00e5 0x1d400a803b0a0e 0xbc02d801f0152 0x142422580650326)) (q (w 0x21e2017c0410076 0xf425e8a4f0316 0xbc11986cf0976 0x13240ab8041001e) (w 0x2ec00a803b0a0e 0x8cc0e0401580ea 0x1d400a88b5042e 0x9244ae800e805f))) (q (q (w 0x203c4268303005e 0x14240e7852b118e 0x3e00a807505b6 0x9244ae804b003d) (w 0x85c29588c7101e 0x142429080df116a 0x3c03a801505b6 0x3c303802e801f)) (q (w 0x14840e781cb01be 0x1d400a82db0a12 0x1a94447869e801f 0x5633786ad0cfe) (w 0x19f433280fd0cf5 0xd14337402f8d06 0x7ec356867f0d4a 0xa5c494403b82ee))))) (q (q (q (q (w 0x191407284de807b 0x19144d989810b92 0x23f44cc40418b92 0x16e19485408097) (w 0x71a032c4930619 0x76c2c04073816e 0x7e40ed40758cba 0x19b41ac85a08103)) (q (w 0x2a650781c88143 0x19dc34888cb0ccd 0x167a058c3e707c2 0x63c46840b5823a) (w 0x2ee1f5827304ea 0x169a05fc75705dd 0x19cc35986830a4e 0x15d44da856c81ab))) (q (q (w 0x27c1ac85a281cb 0x43e002885c81fb 0x4ce2d489fd06b1 0x252c05380a3038d) (w 0x112051c2330ee6 0x117c17540458406 0x4ee10182ee814f 0x4f63fa8169125d)) (q (w 0xa1c14584dd08ad 0x55e45c844282a3 0x56e46988cf100d 0x116c2a684b90841) (w 0x58e1a0833f0a2a 0x28820bbc22b1295 0x7cc127417b823e 0x222a0c5c75b10e2)))) (q (q (q (w 0x1534206858d0786 0x17c418f831d07aa 0x1fe20c7c6910cba 0x16b41b6837706fa) (w 0x62c1b78371031e 0xcfc028877f0326 0x1a4432e85f10ce2 0x62e35a86ad089a)) (q (w 0x63e1e183770bd1 0x1bba077c5af01dd 0x23b450d41918182 0xb2a0d2c1a702ae) (w 0x38c2868569050a 0x2e405e811f0b8e 0x1ec4128023022a 0x197434880810b02))) (q (q (w 0x2e630985a50be2 0x2e430981f90189 0x17c40908074817b 0x2f405c86130d22) (w 0x44c04b83c080eb 0xac36b409781da 0x1e2c27540b98062 0x26c205ec1a710b6)) (q (w 0x211432188e5058e 0x3c35a86930096 0x11ba062c07511fa 0x18aa0d8c37d018e) (w 0x1604418806b0f3e 0x123421c820d13ba 0x1a9c0c580510896 0x1d43498193034e)))))) (q (q (q (q (q (w 0x171c06f800f0ce2 0x1a04079864301ce 0x1e7c0ac862a8317 0x21140f9824f03d6) (w 0xafc16c82d505da 0x171c321818b0576 0x1d406f80e701e6 0xab20acc6710d02)) (q (w 0x93c3218193058e 0x18ac0628205130a 0x2dc2c080670b4a 0x1d9c08a83590f4a) (w 0x1ad433881590226 0x1bd203ac075001e 0x25c28b40c5849a 0xcfc438807100ee))) (q (q (w 0x12aa02dc36700b6 0x56608b80770a1a 0x1d20c5c3d10efd 0x1ac2b541b990ae) (w 0xbfc17d88748383 0x16641d986828393 0x73e1d383a906f6 0x1d20eac3ef1389)) (q (w 0x1b7c17641db8962 0x28dc0ad41f58c82 0x26144cc415b82f2 0x2b428d806082f3) (w 0xddc0df80430112 0x41408184ff048a 0xb441e387ed05da 0x44c06387e90f66)))) (q (q (q (w 0x5e431b404381ce 0x15d40b7801f131e 0x2dc4de806700f6 0x18608981150ece) (w 0x15142a0831900ad 0x1dc0ac88db0792 0x38407182d1021a 0x2dc0e389bc80af)) (q (w 0x37c1908057022e 0x178432686770926 0xd64030859880af 0x16cc26680a680c3) (w 0x158c4c7817908be 0x16c40338587003e 0xd6403e8767016e 0x1f608987a5022a))) (q (q (w 0x1ce08b80730245 0x16e02d832d0a81 0x39c021833b077d 0x19f43558043878e) (w 0x294a044c5c30cda 0x1e24073867506b2 0x199433c8060814f 0xf2c22884fe80c3)) (q (w 0x1df413b806100ae 0x29c332868505a2 0x16c3f24057801e 0x144167819680b7) (w 0x16c1e284510956 0x163428b850d0a62 0x1cc086807b00ee 0x3cc18d80ed01e2))))) (q (q (q (q (w 0x172c03e818f01be 0x16f42df85b90b76 0x22402b85ab0b6a 0xa441cc4057801e) (w 0x59c38881ef13ba 0x19c03d801f1072 0xe411987e280b7 0x39c1e38043125a)) (q (w 0x1ed440f407d85a2 0x29e4de81128113 0x186175827700c1 0xb940a1872f088d) (w 0x2b63b78233034e 0x18406f8321146a 0x15c168807d0d06 0x2534268407d801e))) (q (q (w 0xc6c03980ad00f6 0x3c183805701be 0x27a2039c5bb0b72 0x7c47e81711126) (w 0x1ec2d885870ac6 0xd643b380b700ce 0x1cc08981150f4a 0x15c456807d0b72)) (q (w 0x224c4c781d480e7 0x158c26786f9003e 0x1d9c2c3806700f6 0x44c05b80c1022a) (w 0x8cc496407d8b72 0xf1c16880430fc6 0x15c03e82d100c2 0x1d844b7406180e6)))) (q (q (q (w 0xa6417288871386 0x3c13b8a4509da 0x29c06f832105d6 0xb44021861f137a) (w 0x10e039803900ae 0x19c00f88690ec1 0x45c41280df0636 0x10c2d880cd0226)) (q (w 0x129c01c8057001e 0xc6a021c039001e 0x15c00780df015a 0x1ce436d40738086) (w 0x9dc0218057034e 0x1b3439c817280fb 0xf3c044827700fa 0x15c05680a31382))) (q (q (w 0x18433a88b10d46 0x1f6007804300e6 0x191c044c4cd05d5 0x3c030807d08be) (w 0x1e8a021c0730086 0x24e445389e90456 0x59c28e8221043a 0x28c18d878f003e)) (q (w 0x15c02183d9115a 0xc3c243808480c3 0x21642528383027a 0x21dc0b4894b0ef6) (w 0x7b2039c3d9000a 0x1d143698085090e 0x4fc185830f0352 0x3d4128822f06c2))))))) (q (q (q (q (q (q (w 0xff40ae83d9115a 0x6741b4407d843a 0x1ba420b81d5014f 0x8740ae83d900fa) (w 0xd4c1238368815b 0xc2c042836104a2 0xf6405682c90612 0xd52056c21d02ba)) (q (w 0x3c164848f0612 0x276c1aa40e187b2 0x2084071c3d9115a 0x79c4f380e107fa) (w 0x252c0058079072e 0x8740ae80ad072a 0x28b43c7801f00e6 0xf64456800f0636))) (q (q (w 0x262420d89e880e7 0x7a03cc3d9150e 0x1cc4568059010e 0x10e02b804300c2) (w 0x18610482050299 0x68402a82d90085 0x16843e9857c80ab 0x27cc1a288fa80e7)) (q (w 0x2b600783050bf6 0x386352812f0d61 0x2b207ac8ff0afd 0x40e0a581450292) (w 0x195a082c3f30b09 0x28c01c4123902a 0xdec3cb412f925a 0x4fe0798958827b)))) (q (q (q (w 0x5661e2845509f1 0x5be07883410781 0xaa20b8c0ed0361 0x5ce0be821f04f2) (w 0x1d20bcc2930985 0xf64244418f8e16 0x6761158074832f 0x1d20d8c22d00e9)) (q (w 0x12a403a41bf845e 0x7f6256807483db 0x1d2100c4af00e9 0x124c1ef420387b2) (w 0x83611980748413 0x1d2108c23500e9 0x124c1ee421d8dee 0x8ae3b680748443))) (q (q (w 0x1d2116c7fd00e9 0xe5403a422f8d8a 0x8ce1b080748463 0x1d2074c0e900e9) (w 0x124c297423588f6 0x8ee3748074846f 0x1eaa122c61700e9 0x124c36042478926)) (q (w 0x93616480748493 0x1d212ac79100e9 0x207c03a42578db6 0x97e399807484bb) (w 0x1d2134c30700e9 0x1dec03a42798e3e 0xa664a58074850b 0x1d214dc52d00e9))))) (q (q (q (q (w 0x124c50542a99002 0xad624988a48563 0x1d215ec4931275 0x293c03a42c98f32) (w 0xb5e51680748597 0x1d216dc4a500e9 0x124c0eb42dd8ede 0xb7e4f4807483af)) (q (w 0x17fa170c32f00e9 0x16403a42e38926 0x84e109807480b3 0x1d20e3c1c700e9) (w 0x124c00a42438486 0xb961cb8074802b 0xea17fc48900e9 0x5dc03a403b8926))) (q (q (w 0x2c624980b082ef 0x43a06ac49301a9 0x124c11e410f8926 0x28e0518074847b) (w 0x1d20adc15b00e9 0x15c03a405b80b6 0x1f603e807480af 0x1d2071c0e300e9)) (q (w 0x10c03a407980f2 0x15602a80748087 0x1d2097c12f00e9 0x1b7c3204075832e) (w 0x7f610b81fc832f 0x4740e08911022d 0x69429141c1823e 0x27604e81da8603)))) (q (q (q (w 0x5320fec4b303f9 0x2f41044303914e 0x21540d48208817b 0x24e2183c71b0f7a) (w 0x7ac0f781a70412 0x1960328a76861b 0x187c2d883c712e1 0x4742df43218c5e)) (q (w 0x142c34d43258fda 0xfb41f782bf058e 0xfac0f984908653 0xcbe0fd868f07da) (w 0xfbc1f4810304a9 0x5140a581490bbe 0x4f4378869a8207 0xce4222868b07a2))) (q (q (w 0xfb4156819312d6 0x18ec07983290d12 0x5140a581490bbe 0x16741ba832484ab) (w 0x1bc41ac82010bf6 0x3cc1558255042e 0x177c081863b0652 0x1a5c33c83ef07d2)) (q (w 0x52c0a28149123e 0x78c0a784008207 0xcbc1f583e900f6 0xfa4081851d003e) (w 0x1c8c2fe410387d6 0x5240a2814b04ee 0x80448a86688403 0x29ba100c1030c46)))))) (q (q (q (q (q (w 0xdec1d483170806 0x5240a283e90296 0xfa4119814f07d6 0x33433c831307de) (w 0x5140a581490bbe 0x40e10081030c46 0x516004801301a5 0x8b20a4c1030629)) (q (w 0x40c006414b8206 0x1e0818006801b 0x2122100c1030469 0x40c468422d8206) (w 0x95608188dc846b 0x2662189c10311c1 0x40c48043158206 0x2660818098864b))) (q (q (w 0x1802194c10314a9 0x40c436432f8206 0x536081814c866f 0x16216fc10305bd) (w 0x40c46940598206 0x12e081804a8677 0x5d210cc1030431 0x40c1b541758206)) (q (w 0x1e608180788683 0x182008c1030021 0x40c02d40618206 0x56e081815a80b7) (w 0x11d2081c1030605 0x1f841c043038e56 0x1bbc1d483890136 0x44c0238077063a)))) (q (q (q (w 0x814031409b822e 0xa44189808a80c7 0xa9c3e14313828e 0xa9e13f873706b2) (w 0xbd417982f10b59 0xbce10581ee85e3 0xbc632682f10c91 0x45a17ac2bf0f95)) (q (w 0x26e2159c2ef0566 0x15411c434983f6 0x25211cc25103aa 0xc3c100834b00f2) (w 0xa6411c82330616 0x5ac11781890406 0xc00281b902d2 0x8ec11c829882d3))) (q (q (w 0x8bc0c4820302d2 0x5a60dc816b000a 0xa1414c82db00f9 0x38a03ec2d70406) (w 0x6fc03a82311042 0xb94305830503ce 0x16416b807d0016 0x624101816d001e)) (q (w 0x1660b481b9045e 0x844164809d0215 0x10fc098835d030e 0x25430582fb0696) (w 0x3241c140758146 0x42c08e80b280fb 0x21040ab807d03da 0x11e419d805300be))))) (q (q (q (q (w 0x1d4005874302ee 0x624101800f0086 0x1640b38169045e 0x11940a540538372) (w 0x58413381d509de 0xd6c0a48555031e 0x56c18040598406 0xa14007814b0f76)) (q (w 0x2c14c838300b2 0x524199834b0466 0xbe4101835b0536 0xc191405980a6) (w 0x14c1ad829b0696 0x16610180590616 0xd401984e7112d 0x93402a81db000a))) (q (q (w 0xb7c11988950646 0x14c10182ff0f76 0x15444a814a80ab 0x80c042830900ab) (w 0x21202fc00f00a6 0x17e101805f061e 0x121c03c81ef0129 0x93400187f5006a)) (q (w 0x91418580530646 0x17c21f800f061e 0x14a01ac20300b2 0x15601a800f00aa) (w 0xa64051800b0359 0x60c0f381d50a46 0xccc122848f0466 0x14c10183090aaa)))) (q (q (q (w 0x17c0e5843f001e 0xd602a803500b2 0x14e03880f10229 0x19c12785e500c1) (w 0x1660ae82f280ab 0x95a02fc101000d 0x17432040758212 0x21a42f2814c80f3)) (q (w 0x187a03ec1a701f2 0x229c43e80670f3e 0x504277821d031a 0x852042c6650c9e) (w 0x2dc4de859912fa 0x2763328825131a 0x21604e8085003d 0x26f436e82b3003d))) (q (q (w 0x21413b8295030a 0x24540238240810b 0xbc43d2879f04ca 0x214138867e813b) (w 0x2ce3dc81ee810b 0x2442064c11d0085 0x874071c0b704e6 0x3e60a08911052a)) (q (w 0x1afc3ce82190ad9 0x3e409584ef030a 0x10c0648143023e 0x9fc4144085810a) (w 0x40608f857e81f3 0x17a084c23504e9 0xd4429d405f8626 0xdb41dd83c1008e))))))))) (q (q (q (q (q (q (q (q (w 0xdec1d783ab08b6 0xfe42f3410b85e2 0xb7a08ac127025a 0x49e16582d505b2) (w 0x4b64398743048d 0x52600783450d45 0x52e34e867b0cd6 0xa5441b81890115)) (q (w 0x26144c7832482af 0x19c03d801f00aa 0x5763a6834082b7 0xeec1c683c50df5) (w 0xc6418f850d02c6 0x12140b8816f0752 0x179c335837b092e 0x574351867b0d0e))) (q (q (w 0x1f420b0c2f10442 0x30405a416385e2 0xf0c1e281630752 0x5bc0b886870bce) (w 0x1a8205ac7ed0b82 0x22ac225827100de 0x270c50088310882 0xeec06f863d0672)) (q (w 0x170405a89711462 0x19ec335837b0fda 0x584110815d0d46 0x2d6114892a80df) (w 0x1e9403380df00f9 0x65c175415d8f3e 0x5f400e89b282c3 0x5840fa821b036e)))) (q (q (q (w 0x17b408982ab055a 0x65c2e286410d1a 0x1cda00ec83f05e2 0xb1c0444161857e) (w 0x5de320809f02d3 0x1a342f680810201 0x5dc02e801f05e2 0x1407b8a248203)) (q (w 0x7a005c00b0026 0x19ba0bbc2f10102 0x404358800b01fa 0x584384400b823a) (w 0x44a080c27f04c2 0x3dc0804161813e 0x47448585a302c2 0x1b4005c00b0c52))) (q (q (w 0x1b4090890a80db 0x1b43c9857e80db 0x1b600585c50cfe 0x76005808f0039) (w 0x15fc00e805d02ed 0x17b406085a30242 0x44c03686290d1a 0x10c337800b1356)) (q (w 0xbc40e1400b8016 0x1761788514803b 0x1bea036c2f10a2d 0xbc42a040f785e2) (w 0x586178850c8203 0x1d020bbc2f10b19 0xbc448b417d85e2 0x61617882248307))))) (q (q (q (q (w 0x62011c2f10045 0xbc4052401985e2 0x2061788080814b 0x3ba0a8c2f102a1) (w 0xbc400040ef85e2 0x11617880448003 0xb7204dc2f10135 0x4843ab407580ea)) (q (w 0x138c0fe8260830f 0x63e498892c831b 0x10ea0cbc6bb1259 0x5ac11b41b78182) (w 0x10cc0dd817c8373 0xa620bec33f1182 0x6ee0a7826b1136 0x6fe32080f50cfd))) (q (q (w 0x70e2cc87d30ae9 0x70c15986d5121d 0x47c033892d0106 0x10c4598277023a) (w 0x14015802d046e 0x7c0f9893c8107 0x3f436e82ef0387 0x1d5a0f3c92d01fb)) (q (w 0x4fc372821710a2 0x4ec082856d0aea 0x9dc07e8121037e 0x3f60078083125a) (w 0x53c03d818703c5 0x1b64068801f04e6 0x16a409f85988277 0x3041468418830f)))) (q (q (q (w 0x4ec0f38387030e 0x85c0078083125a 0x7a07ec0fd0f62 0x180c157813f032a) (w 0x6e413a8035042e 0x5ac04180050006 0x7c209dc00f01e6 0x16a400f82c7143a)) (q (w 0x4ec05b80d10232 0x20c496800f06b2 0x22208cc0f302d6 0xe92044c2c701e6) (w 0xa3c1bd890f113a 0x180c02c832f006a 0x20c49680090006 0x16608c816b01fa))) (q (q (w 0x26342d9811d0b21 0x46402c801f13c6 0x256c33e4059925a 0x9d401a82170233) (w 0x26342cc80d10372 0xb1c0b5892d000a 0x4fe31b800f0d0a 0x4fc00f85f303dd)) (q (w 0x1643428637058e 0x166041800f02d6 0x61e0b2893f03dd 0x55410b86e30231) (w 0xfda08cc27304ea 0x4640a781e30f0a 0x263419c859901a2 0x61c00f891300f6)))))) (q (q (q (q (q (w 0x1a1433d82c7063a 0x20c07e89690233 0x1660078059125a 0x28ec0f986cb0209) (w 0x16400f816503de 0x16607e8083001e 0xbbc167828b0a25 0x70a07ec1ff05da)) (q (w 0x14c0b080fd0ad2 0x19140b8801703fe 0x18e42ea86470c6e 0x20c496800f00b2) (w 0x1ec411e80c880b3 0x1640028297099e 0x3960fc80e4820b 0x26d44b081190cfd))) (q (q (w 0x26342c841198266 0x61c0418118830f 0x7c4968105001e 0x9d40ce814c8233) (w 0x5944318991021e 0x4ec0c3410f8006 0x43c00f8119027e 0x43e0828083125a)) (q (w 0x7c09f8a3d030d 0x43c05b8105125a 0x40c47a88a2820b 0x101c202810510c6) (w 0xcc02c80830006 0x162019c10f0062 0x75c042410394e6 0x218c43c8103000e)))) (q (q (q (w 0xc402c80830006 0x1e08780330232 0xc60b183c50775 0x127c2fa834505ed) (w 0x20ec25a817102de 0xb4c174403386f6 0x5bc0b085370ad2 0x278c41d84b702e2)) (q (w 0xcc34c85f90d6e 0x9d40da8277042e 0xf406880991252 0x1c151800f002e) (w 0x1661bd816b07e2 0x127a041c98d0b51 0x14d41e984990446 0x1624036805d0a9e))) (q (q (w 0x26341a2817102de 0x5c12c810386f6 0x20c1f880070546 0xbaa02cc00f00b2) (w 0x5844dc8277059a 0x2dc04980f104e6 0x199c03d88250f1e 0x5c02c86750bba)) (q (w 0x100200bc16b001e 0x126c27083cf0812 0x9d413b84b5042e 0xf406889290d06) (w 0x1a14332898d0b32 0x5e0b5800f002e 0x1e9c05c8209080d 0x7cc53d816b0f5e))))) (q (q (q (q (w 0x1c00b801f061a 0x1f6c43c401782d6 0x5ac12e82770456 0x2fa01ec017000e) (w 0x283c05482a10f02 0x34413b803d035e 0x10c01a8075004a 0x5c115825d0486)) (q (w 0x5e003800302d6 0x1d40a78193130d 0x2694003822b0086 0xf608f819e804b) (w 0x123c0cf811f03bd 0x2ec13b823507ca 0x1c007827304ea 0x1660c989a503b2))) (q (q (w 0x64c02c814f130d 0x9411080030c16 0xec1774059802e 0x57c13982770606) (w 0x1640d7833707ca 0x764003800f0006 0x1660128017134a 0x20e4d28a7b04e5)) (q (w 0xccc19a811b006d 0x123c290842d01f6 0x5040028003091a 0xdc01d8082806f) (w 0xa840ec8007001e 0x944d2805904e6 0x9cc13b87db002e 0x47c07d4037934a)))) (q (q (q (w 0x2e60f986308107 0x23408f81d101d5 0x23600380050006 0xa7c050810701b9) (w 0xadc06f88990616 0x74c2908409085a 0x2343ac848d091e 0x18c403d81e50326)) (q (w 0x53c013802d0172 0x1c002814b006e 0x5c01289a503b2 0xcac02c8141028e) (w 0x884003800300b2 0x2a201bc017004a 0x1660018027005a 0x16413982770079))) (q (q (w 0x283c0e5848d03be 0x26940ec800f0326 0x88401b805f0656 0xc0038017004a) (w 0x12340418520807b 0x160028003041e 0x15ca00ac6dd0029 0x1439485610182)) (q (w 0xa5c10b8825002a 0x2694139827504ee 0x88401b805f0656 0xc0038017004a) (w 0xfdc18e8922800b 0x123c290840901be 0x18c40468759091a 0x53c013802d0172))))))) (q (q (q (q (q (q (w 0xcac0a5803d000a 0x94110803700be 0x5c003800303b2 0x7ac4c588b2800b) (w 0x7c0b2819b03e2 0x1ca00ac007000a 0x9d40258217111e 0x960b281e1016e)) (q (w 0x9e33a818b0cd9 0x2dc03f898f0211 0xbc01381e1004a 0x7c0b282a300f2) (w 0x157c051814b000a 0x5402f800f002e 0x5fc15c4025800e 0x53411a896504ea))) (q (q (w 0x9e0b281ef0416 0x9d4181822702e9 0x94013802b1166 0x1c007801500be) (w 0x1400f8165002e 0x1b5c1108242802b 0x7c0b2801510e6 0xc0038017000a)) (q (w 0x18f448781e08007 0x24b409988290c6e 0x1e0d3816c800b 0x24b200ac2d70261) (w 0x175c10f8265019a 0x4c417c8407029e 0x2540d94017826a 0x5c30d8881004b)))) (q (q (q (w 0x4c417d82f9026a 0x6cc15481ac802f 0x4d400b80151102 0x5609882fb05f2) (w 0x1af42ca811b0ae1 0xbe4440801f131a 0x178a00bc64b026a 0xbe4440801f13c6)) (q (w 0x64c00b8551026a 0x62419d40178262 0x5b41ff84070336 0x6c40ed402785f2) (w 0x1bb2013c2fd004e 0xbe4003855d068a 0x9c2f1800f0cc6 0x4d40988015002e))) (q (q (w 0x5606686ec800f 0x64c2e98a49003d 0xc5200bc0070a7a 0x2dc2ca85710e42) (w 0xea40d0898d0d7a 0xdec18e86570246 0x198c2f186ed068a 0xbec0128017001e)) (q (w 0x1c29e801f026a 0x1cfa00bc1930262 0x9410985d30326 0x5c09a813105f6) (w 0x1ec00f80070a7a 0x47c2a84017803e 0x175c07982ad058a 0x64c46c8657034e))))) (q (q (q (q (w 0x1c29e80170262 0x1de41d440258bc6 0xc743778357065a 0x157437680510942) (w 0x43407986330392 0x4c429c81250326 0x1dc003853d002e 0x85c0ed402780e2)) (q (w 0x186c10985d7055e 0x64c0138113002a 0x178c09882fd026a 0x4c40358571004a) (w 0x1bb418e836c802b 0x540e4855d067e 0x14f409880170bc6 0x1b542eb4007800e))) (q (q (w 0x1e00a85e3000e 0x560e281cd0575 0x29a00bc0c50f5d 0x1dc000402590ce) (w 0x9e02981170d7e 0x37c07988310c89 0x2940ee82648057 0x7ec011402d843e)) (q (w 0xde07681128047 0xf6148891d09d9 0x16601c892d0c96 0x214a01fc03f142d) (w 0x17e47c83290b16 0x25d2039c2490115 0x45c41280df00ce 0xac020407f8226)))) (q (q (q (w 0x24b41d983590d06 0x10404485988083 0x24b400781330c6a 0x227c26583e28083) (w 0x20c2020c6350082 0xedc00e85b9031e 0x19cc2ee86650cea 0x3b40138310803b)) (q (w 0x1a0c35b85f50056 0x741d983590182 0x104058823f001e 0x200ec00304b2) (w 0x641d80270196 0x16a425a817100a6 0x16242d385970b32 0x8fc0078259003a))) (q (q (w 0xbba00ec0410546 0x2444265826303ba 0x7444f8911022e 0xecc0608418803b) (w 0x3cc0b48910804f 0x9c2cc802b8d7e 0x3c31a892d0266 0x4040ac82b0804f)) (q (w 0x6042048519091e 0xbac27081f3037a 0x22f414681ff05de 0x199433a83b7076a) (w 0x3c33985970bba 0x56c51040418162 0x3041ac811701be 0x7fc00040838766)))))) (q (q (q (q (q (w 0x16a425a817100a6 0x20c2c485a70b32 0x7400782590082 0x290a000c0270546) (w 0x202200ec68302f6 0x5dc09e81e1068a 0xecc2c485990b52 0x44c0e78021003a)) (q (w 0x401c8911022e 0x35c1754001801e 0x63c2dc82d100fe 0x55c01f85df10a6) (w 0x165c32580590cea 0xc000800f125a 0x116416784fa803b 0xa240b080f70a26))) (q (q (w 0x7c0b38005022a 0x45c412804700ee 0x23c09980b106b2 0x2dc0a280d3007a) (w 0x13b425981d504de 0x51c11f829114e6 0xc000800f0286 0x1600e83ad0762)) (q (w 0x263c03082c10609 0x1afc1a2856d0c7e 0x7c08b806b00ce 0x1e340358253104a) (w 0x3c09980c1022e 0x2b2010c005003a 0x55c060804180fe 0x7400080050042)))) (q (q (q (w 0xf401f805e800b 0x161c044859102ae 0x16642d4837b0fda 0xc00e80050b2a) (w 0xc2002c001001e 0x5c41d485d508b6 0xd64023837b0fbe 0x704129811700ee)) (q (w 0x2c408b878d00d6 0x244400781330072 0x1401c83ad0762 0x1cbc0d184ec803b) (w 0xc61ac80388043 0x291c020841f003d 0xe4007862f1162 0x107c34e403d862e))) (q (q (w 0x7841a2801f036e 0xea418b898d0082 0xdec1d4803d06f6 0x2ca01ec0210072) (w 0x7c2ba812b00c2 0x187c523879d0082 0xe408b8067007a 0x7401880df0042)) (q (w 0x600289110002 0x37c00f807d0b41 0x20941a2859100ce 0x163c19381170226) (w 0x244400085990b52 0x600780050072 0xc02182f50595 0x9a401c8673125a))))) (q (q (q (q (w 0x20a002c00f0002 0x28c0218a511062 0x1144028401d8006 0x584354819301ee) (w 0x288403b815d00aa 0x45c06f80f1003e 0x227c0898037104a 0x17d40608027003a)) (q (w 0xeb434186b70d2a 0x3c00283b30762 0x49c02140058002 0xe4496864b0006) (w 0x1afc52e8116803b 0x3040008043023e 0x40028085003a 0x178404d867a8063))) (q (q (w 0xf402d8116807b 0x21400e80c10062 0x1e32018c001000a 0xf635f86191466) (w 0x44c3eb811f1205 0x304018803d0c6e 0x140008085003a 0xb7c52888528063)) (q (w 0x3a410680a30086 0x8201ec0850006 0x1fc08982df01be 0x5600a848c8083) (w 0x21400e80c10081 0x1600080050062 0x7cc095848f0b45 0xbb405b84db02a2)))) (q (q (q (w 0x49c15f81c705d6 0x28c02182cb14a2 0x16242cd80010006 0xeac1d785a90b2a) (w 0x142cb85a7004e 0x132c1594031801e 0x1dc00f809d029e 0x227c488879f104a)) (q (w 0x401382a30062 0x1642013c0050b2e 0x3c2d485990056 0x24440204005800a) (w 0x9c0428005007a 0x11c00c40018002 0x9e10686c2800b 0x1dc077402b851a))) (q (q (w 0x45c0898181037a 0xa3427282ef05d6 0xf63ec818c8063 0x1ddc33a40418506) (w 0x1ce41654051801e 0xc14680510086 0xe4339892d0c96 0x1a1425a806880b3)) (q (w 0x16406a800f0826 0x402c80c10002 0x1860c886a080bf 0x2752034c6ef0c49) (w 0x409983a71052 0xb8203ec28d001e 0x10c001807d0e72 0x40348035051a)))))))) (q (q (q (q (q (q (w 0xd403080c1006a 0x164007805f04d2 0x10403040698002 0x1a4061805f006a) (w 0x260a020c00100b2 0x4bc02b8075079e 0x1994336828d00a2 0x14601c8673125a)) (q (w 0x1a0c35483450d6d 0x25a414e82ec80b3 0x97c0934069858e 0x1a0c13480690c8a) (w 0x1912034c62d0d6e 0x1a413b8829004e 0x3c35b862d0006 0x1b0c322402780ae))) (q (q (w 0x1cec13080f9042e 0x18435b805f004e 0x10402880c1001e 0x9e428f40278002) (w 0x92c1c98375015e 0x3641d383a50036 0xdc02384b301b6 0x44c08b84e30d7e)) (q (w 0xac31b401b81fe 0x6c2f086770062 0xf40e0401b80ae 0x144013828d0036) (w 0x10402f80570002 0xafc165890e8037 0x9e48882eb1052 0x402880c10035)))) (q (q (q (w 0x60c0cc401b8082 0xabc17382c30092 0x164407982ab0daa 0x9bc0a78217041a) (w 0x9dc145828701c6 0x2dc2d385890b36 0x165c06580c71222 0x104c01a402b8036)) (q (w 0xc62cc86ef0b3e 0x27fc13782170065 0x165c2d380010156 0x9a019c01b0b52) (w 0x10c00d85950056 0x244406580030066 0x3c2d48031016e 0x10c42cb80010b32))) (q (q (w 0xd142cc40278036 0x6c01385a10b2e 0xae00d800f0b52 0x1bbc35f83d502f9) (w 0xcfc3ff8053012e 0x164452681c68063 0x2dc48880030112 0x7cc2b4801f0062)) (q (w 0x58403680fd0a9e 0x25c02987ff03fe 0x40218599067e 0x169c2ca85890b36) (w 0x16a401585a10b2e 0x6e013801b001e 0xae42dc898f032d 0x39c033801f0ae6))))) (q (q (q (q (w 0x45c412879d01be 0x9e49680390226 0x1df4429818f0b71 0x2dc1378277092a) (w 0x6c001803f004e 0x19d4325892d0072 0x2d2013c00f0cca 0x1c440b383070116)) (q (w 0x26345088277003e 0xc02380670032 0x178433b8113022e 0x9c06084130036) (w 0x291400240198002 0x19dc30f8113022e 0x30420980190bc2 0x7200cc001004e))) (q (q (w 0x7600c801b010a 0x7da013c1c10085 0x45c035805b023e 0x304021801b0002) (w 0x982015c019003a 0x1dc153827f030a 0x3040898117008e 0x9ec0024031804e)) (q (w 0x44c08b8139026e 0x7406080010062 0x1600c802b004e 0x6620b80bd00c9) (w 0x164400f803f0de9 0x32c00180890206 0x104c05b8911019a 0x3c2d485950036)))) (q (q (q (w 0x42cb80ab0b3e 0x168a00ec0050b32 0xf543bf843313b2 0x14c3ff806d0a9e) (w 0x162400d8001012e 0xfc400785a90b2e 0x7401a85a1067e 0x1642013c0050b32)) (q (w 0x244400181270112 0x214013859f0dde 0x6c000801d0086 0x16a42cc85970b2a) (w 0x2682000c005001e 0x19c13b87170e4a 0x1600081170566 0x24a41368529142d))) (q (q (w 0xbbc1768277057e 0x192c0b3830d03e6 0x6e0008039125a 0x24a43d780cf060d) (w 0xacc03382770e22 0x760b38001022e 0x8601088690299 0x9e47982e702e5)) (q (w 0x12a015c52100c5 0xc6000892d02a6 0xe2013c0270d95 0x5e411640318062) (w 0x1562019c001051e 0x1984147803303ae 0x1c22440338002 0x1e004801305f6)))))) (q (q (q (q (w 0x2600082930579 0xa5c277848b14e5 0x103c1fb40138002 0xde1038035863a) (w 0x28ea016c02d022d 0x8201ec89b029e 0x44c08b80df00ce 0xfe05b801c8043)) (q (w 0x9f438c8011002e 0x19fc07a8078802f 0x215401f847c8083 0x11201fc00302ce) (w 0x1fc42ba82c706e6 0x1eba020c5e10082 0x7417180b702aa 0xfc1bd86850082))) (q (q (w 0x59c38d80170036 0x26e200bc00f0002 0x27b441280b701ca 0x118400a401b80f6) (w 0x209406f80b70132 0x3c00d80010f1e 0x200ac017003e 0x95200ac0150242)) (q (w 0x2c04f854b0356 0x20141a480df0052 0x1e3c412807b016e 0x5c00f80030002) (w 0x1d0c2f2400b802a 0xc40d38343001a 0x6a40194015925a 0xce4009810b0892)))) (q (q (w 0x2ac0f085ad0196 0xc743c3887f06f6 0x1b2c0f98936802f 0x5c34286370bc6) (w 0x400480ad04b6 0x540588003001e 0x1d0c27a401790fe 0x6e4398343046a)) (q (w 0x540378115002d 0x2c110887f0036 0xc543908572802b 0x24b42ee89890102) (w 0x178002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152),(1,1499271),(2,58639802157848032562954262),(3,129207784464522),(4,837770147750289523),(5,129208119910515),(6,98967590600843),(7,253),(8,127005674012840),(9,1121496924676743238),(10,1085496715094909043),(11,596758131666208214484001669167),(12,623997044324473747073695866995),(15,1425454),(16,1121499123297878038),(17,508961736628649998),(18,1080993118353219757),(19,309519770349819125342000234518),(21,6899870508620455297169),(22,4243201529355218206742),(23,9150639029324297936986),(26,1085464274132459558),(27,8892118868577462444070),(28,1491030),(29,9298240005710761304111),(30,596739994790356788279727939654),(37,6899906538517992513686),(42,6899870506970986455055),(44,9298276034508116353111),(46,1823976541990764550),(50,9298280541963484414067),(54,1841990940500246534),(55,1085496718248534118),(57,5111783786803820587637561634488435),(63,12550774806),(67,12215091247),(68,100613703295035),(72,819718360006320198),(76,8523238035800989048982),(79,131953878499355),(85,517970588104065111),(86,810742502201909335),(88,942181),(93,8597025012095827361942),(100,1253490),(112,9298240005710761820247),(136,102266795638811),(138,15435751459),(150,8670987630975827435635),(158,4612231017210795745367),(164,8486020246694259286103),(165,128658296430694),(174,1058448728514027575),(197,4612203994514123972699),(199,86322065752150),(210,9298240006267967332527),(221,559604212275131897973400461382),(224,12215099446),(240,517970588104056854),(244,9298240006267967332491),(255,8389599285),(260,15705333875),(272,15436898419),(298,6899906535768945041562),(318,132506654728361),(327,7158160958848662446218),(338,2332724718724998253256490438705158),(346,5111783786803820583133962007117939),(397,12483526683),(400,76169041953189237910585370),(403,50033618018359),(418,563013182521303127),(419,12175328519691929477130),(420,824241202764570638),(436,9298240006267967234218),(509,138554169589835),(557,247615514018863101733507317766),(563,127558852821192),(656,130304678666394),(726,409875400350056518),(742,14905419600110645796898),(908,132506923163821),(912,8892154895178814111889),(926,9150639005139001606187),(931,8120623152),(948,8486326530506415587462),(961,50033617985565),(964,68726658129949),(966,12483526678),(967,385050),(974,180241),(975,5838921742),(978,5838921754),(1014,68725584314397),(1034,1135039063264878779),(1035,56630687957006),(1036,1135039612953878729),(1042,385046),(1044,8389091384),(1053,522480784801194034),(1066,127008760971398),(1094,563012083009781840),(1096,1121523315976298665),(1101,517972787932479526),(1132,517972787932651562),(1161,56630687907887),(1174,1523798),(1192,96768768688167),(1215,563013181447528477),(1243,100615380738087),(1244,824241198402494478),(1255,1085468127255675049),(1278,138550948364315),(1291,7158178974346951868550),(1318,58639802126322834567553158),(1336,62129319895057),(1345,252231818991026191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x20ec196838f08b5 0xd3c2a183470156 0x32c40b804f00da 0x85c00b81151226) (w 0x1ec05b80930ed2 0xc037878f104a 0x2c05882210862 0x2b200ac015003e)) (q (w 0x24b40048007051e 0xda40d280250352 0x27a003c00f0002 0x7a450b40098692) (w 0x2dc3b48009102a 0x7c3c7807b104a 0x2c1108015000e 0x262003c003001e))) (q (q (w 0x1732004c0010a42 0x27f406581ff00ba 0x1234004892d0e7a 0x2dc0f98129009a) (w 0x37c04981e303ca 0x7c3c7807b104a 0x1940a781670162 0x824001800f10aa)) (q (w 0x63c12a4009800e 0x1e240c985b9139e 0x19b4332867511b2 0x2e001800f125a) (w 0x19f4033803d0ae9 0xc740f081170f3a 0xfec1bd85ac802b 0x22431f40178d0a)))) (q (q (q (w 0x26dc414401b868a 0x6c33e86371136 0x52c18e8017063a 0xda00dc00f000e) (w 0x12c0cd820712a2 0x2c00a80b70036 0x24003814b0002 0x1484390800c8017)) (q (w 0x192c2b98a17044e 0x2ea006c001125a 0x6c01a8521029e 0x7e4246848f001a) (w 0x2dc3b489b903e6 0x1e3c03d882501be 0x240a5800b003e 0x78a004c0070006))) (q (q (w 0x59c00f807b0076 0xc0078855029e 0x2e00480070412 0x199433a818b0cdd) (w 0x4c15a400d8cda 0x2dc0f0802f052e 0x38418e80010036 0x3c005814b001a)) (q (w 0x12009c009000e 0x193c33e80cf0376 0x403f81e10096 0x2932002c31d0412) (w 0x15f42e1802b040a 0xdec0c587ed0cae 0xbc14b80728037 0xc00081470036))))) (q (q (q (q (w 0x6e007800d01c2 0x6c02580b70009 0x38453880030002 0x52c006831d002e) (w 0x3c003800b0012 0x1ec01140038026 0x4540708003003e 0x2c0a580b1001a)) (q (w 0xe00780070012 0x27f4013811b0ad9 0x44c3c6879d0222 0xc058800f0002) (w 0x444190400583b2 0x3c00280cd0382 0x18b2002c0030072 0xf3c30f862f027a))) (q (q (w 0x14096815d0032 0x3c13e87190022 0x1e21880030072 0x21c03d879f0381) (w 0xe4003801f0013 0xc9c32340078006 0x2a0a005c6850c5e 0x3343cf87470502)) (q (w 0x187a006c0390c5e 0xa04008c627068a 0x16400684b509c2 0x102400780030072) (w 0x82440c806508ce 0x782003c00f000e 0x4e342862f019a 0x884001812d0009)))) (q (q (q (w 0xe2002c431000e 0x33400840098012 0x140a580150026 0xe40078009003e) (w 0x2a002c0070006 0x16c2003c62f02ba 0x560e0861f12fe 0x1e940ae811d0635)) (q (w 0x3c0008007002a 0xc01c8009003e 0x1644488020800f 0x18bc005800d019a) (w 0xe4004801f001e 0x2e00382090006 0x361a283270c7d 0x342f0802d0c6d))) (q (q (w 0x1c00880cd0162 0x170a006c0030072 0x43c18345023a 0x223419882a4802b) (w 0xd8c19e80910752 0x1540c9843706ca 0x178433e8575089a 0x1dc06f800d002a)) (q (w 0x1e7c3d2879d00e2 0x7c0588011019a 0x3c00380e10012 0x160018039000a) (w 0x1aac009800b0291 0x3c00380050d0a 0x2001c0030072 0x30192)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h31 h32 h39 h55 h59 h61 h64 h79 h80 h95 h96 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u110 := (R u112 (R u111 (R u80 Z2465 80) 111) 112)
  have u108 := (R u112 (R u111 (R u80 Z2468 80) 111) 112)
  have u104 := (R u112 (R u111 (R u80 Z2470 80) 111) 112)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2083819 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1200 32),(R (R Z2642 u119 119) u123 123),Z4020⟩,⟨(R (R Z348 u79 79) u103 103),(R u32 Z1401 32),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4130 u109 109)⟩,⟨Z679,(R u34 (R Z1729 u2 2) 34),Z3221,Z679⟩,⟨(R u18 Z983 18),Z2089,Z3915,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z101 1),Z1251,Z2690,Z4042⟩,⟨(R u65 Z446 65),(R Z1446 u96 96),Z2946,Z4156⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R Z1793 u103 103) u107 107),Z3445,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1058,Z2185,Z3935,Z1058⟩⟩,⟨⟨Z194,(R u18 Z1290 18),(R (R Z2747 u119 119) u125 125),Z4061⟩,⟨(R u15 Z519 15),(R u32 Z1501 32),Z2992,(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z3641,(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3955,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2783,Z4100⟩,⟨(R u15 Z619 15),Z1546,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u15 Z619 15)⟩,⟨Z952,(R u39 Z1959 39),Z3895,Z952⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 (R u18 Z2551 18) 34),(R Z3997 u109 109),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1214,Z2647,Z4026⟩,⟨Z356,(R u32 Z1411 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4142⟩,⟨(R u80 Z700 80),(R u98 Z1735 98),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u80 Z700 80)⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3920,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1264,Z2694,Z4046⟩,⟨(R u65 Z452 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2959 u123 123) u125 125),Z4160⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z3496,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1065,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3939,Z1065⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),(R (R Z2752 u119 119) u125 125),(R Z4081 u107 107)⟩,⟨(R u15 Z529 15),Z1510,Z2998,(R u15 Z529 15)⟩,⟨(R u82 Z912 82),Z1888,Z3756,(R u82 Z912 82)⟩,⟨(R u82 Z1108 82),Z2348,Z3959,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1370,Z2793,(R Z4117 u107 107)⟩,⟨Z628,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z3118 u108 108) u123 123) u128 128),Z628⟩,⟨Z962,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3900,Z962⟩,⟨(R Z1176 u95 95),(R u98 (R u82 Z2577 82) 98),Z4006,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2656,Z4030⟩,⟨(R u1 Z411 1),Z1424,(R (R Z2911 u104 104) u128 128),Z4147⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 Z1740 98),Z3321,(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),Z3924,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1273,Z2700,Z4051⟩,⟨(R Z506 u66 66),Z1478,(R (R Z2964 u123 123) u125 125),Z4164⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z3524,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1074,Z2232,Z3944,Z1074⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2761,Z4089⟩,⟨Z546,(R u32 Z1516 32),Z3010,Z546⟩,⟨Z922,(R u34 Z1910 34),Z3795,Z922⟩,⟨(R u82 Z1119 82),Z2499,Z3983,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1391 u123 123),Z2800,(R Z4121 u107 107)⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1663 1) 34),(R (R Z3123 u108 108) u128 128),(R u15 Z633 15)⟩,⟨Z966,(R u39 Z2017 39),Z3905,Z966⟩,⟨(R (R Z1181 u95 95) u119 119),Z2594,Z4011,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1236,Z2679,Z4034⟩,⟨(R u1 Z423 1),Z1436,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4151⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u39 Z1751 39),Z3328,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1046,(R u98 Z2163 98),(R Z3930 u109 109),Z1046⟩⟩,⟨⟨Z172,Z1282,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4057⟩,⟨(R u15 Z513 15),(R (R Z1496 u95 95) u125 125),Z2971,(R u15 Z513 15)⟩,⟨(R u18 Z898 18),Z1852,Z3613,(R u18 Z898 18)⟩,⟨(R u18 Z1081 18),Z2283,(R Z3950 u107 107),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2773,Z4095⟩,⟨(R (R Z588 u16 16) u140 140),Z1534,Z3071,(R (R Z588 u16 16) u140 140)⟩,⟨Z948,(R u34 Z1924 34),Z3823,Z948⟩,⟨Z1129,Z2525,Z3990,Z1129⟩⟩,⟨⟨(R u39 Z319 39),(R u32 Z1395 32),Z2871,(R Z4126 u109 109)⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z652⟩,⟨(R u18 Z972 18),Z2067,Z3911,(R u18 Z972 18)⟩,⟨(R u32 Z1190 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4015,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1202 32),(R Z2644 u123 123),Z4021⟩,⟨(R (R Z350 u79 79) u103 103),Z1404,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4131 u109 109)⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1730 98),(R (R (R Z3224 u110 110) u125 125) u128 128),(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z997 82),(R (R Z2112 u107 107) u109 109),Z3916,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1256,Z2691,Z4043⟩,⟨(R u65 Z447 65),Z1447,Z2947,Z4157⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R (R Z1794 u103 103) u107 107),Z3488,(R (R u80 (R Z824 u79 79) 80) u96 96)⟩,⟨Z1059,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3936,Z1059⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1299 18),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨Z522,(R u32 Z1502 32),Z2994,Z522⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),Z3670,(R u82 Z907 82)⟩,⟨(R u18 Z1095 18),Z2335,Z3956,(R u18 Z1095 18)⟩⟩,⟨⟨Z287,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2787,Z4102⟩,⟨(R u15 Z620 15),(R Z1547 u96 96),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u15 Z620 15)⟩,⟨Z953,(R u39 Z1962 39),Z3896,Z953⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 (R u18 Z2557 18) 34),(R Z3998 u109 109),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,Z2652,Z4027⟩,⟨(R (R Z377 u16 16) u136 136),(R u32 Z1412 32),(R (R Z2907 u119 119) u128 128),Z4144⟩,⟨(R Z722 u110 110),(R u98 Z1736 98),(R (R Z3228 u110 110) u125 125),(R Z722 u110 110)⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3921,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1265,Z2696,Z4047⟩,⟨Z455,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2960 u123 123) u125 125),Z4161⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z3505,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1069,Z2226,Z3941,Z1069⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1308 18),Z2753,(R Z4082 u107 107)⟩,⟨(R u15 Z530 15),(R u32 Z1512 32),Z3001,(R u15 Z530 15)⟩,⟨(R u82 Z914 82),(R (R Z1900 u103 103) u109 109),Z3765,(R u82 Z914 82)⟩,⟨(R u82 Z1109 82),Z2349,Z3960,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1381,Z2794,(R Z4118 u107 107)⟩,⟨(R u15 Z630 15),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z3119 u123 123) u128 128),(R u15 Z630 15)⟩,⟨Z963,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3901,Z963⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),Z4008,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1229 u96 96),Z2664,Z4031⟩,⟨(R u1 Z417 1),Z1428,Z2912,Z4148⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1742 98),Z3323,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1023,(R u34 Z2137 34),Z3926,Z1023⟩⟩,⟨⟨(R u65 Z129 65),Z1274,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4052⟩,⟨(R Z509 u66 66),Z1479,Z2965,Z4165⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z3559,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1075,Z2233,Z3945,Z1075⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2762,Z4090⟩,⟨(R (R Z560 u79 79) u107 107),Z1525,Z3015,(R (R Z560 u79 79) u107 107)⟩,⟨Z926,(R u34 Z1911 34),Z3800,Z926⟩,⟨(R u82 Z1120 82),Z2511,Z3984,(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1392 u95 95) u123 123),Z2802,(R Z4122 u107 107)⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1666 1) 34),Z3177,(R u15 Z634 15)⟩,⟨Z967,(R u39 Z2021 39),(R Z3907 u107 107),Z967⟩,⟨Z1182,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4012,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1242,Z2680,Z4037⟩,⟨(R u1 Z424 1),Z1440,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4152⟩,⟨(R u80 Z814 80),(R u39 Z1752 39),Z3375,(R u80 Z814 80)⟩,⟨Z1051,(R (R Z2166 u108 108) u110 110),Z3932,Z1051⟩⟩,⟨⟨Z186,Z1285,Z2732,Z4058⟩,⟨Z516,(R (R Z1497 u95 95) u125 125),Z2972,Z516⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1854 39),Z3632,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1083 18),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3951 u109 109),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1343,Z2779,Z4096⟩,⟨(R (R Z590 u16 16) u140 140),Z1535,Z3087,(R (R Z590 u16 16) u140 140)⟩,⟨Z949,(R u98 Z1937 98),Z3847,Z949⟩,⟨Z1132,Z2537,Z3992,Z1132⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1397,Z2872,(R Z4127 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1692 65) 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z974 18),Z2076,Z3912,(R u18 Z974 18)⟩,⟨(R u32 Z1191 32),Z2624,Z4016,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R (R Z2645 u119 119) u123 123),(R Z4023 u107 107)⟩,⟨(R (R Z351 u79 79) u103 103),(R u32 Z1406 32),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4132 u109 109)⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1731 98),(R (R Z3225 u125 125) u128 128),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z998 82),(R (R Z2116 u107 107) u109 109),Z3917,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1260,Z2692,Z4044⟩,⟨(R u65 Z449 65),Z1452,Z2948,Z4158⟩,⟨Z830,(R (R Z1798 u103 103) u107 107),Z3491,Z830⟩,⟨Z1063,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3937,Z1063⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1303 18),(R (R Z2750 u119 119) u125 125),Z4063⟩,⟨(R u15 Z524 15),(R u32 Z1503 32),Z2995,(R u15 Z524 15)⟩,⟨(R u82 Z909 82),Z1872,Z3706,(R u82 Z909 82)⟩,⟨(R u82 Z1103 82),Z2337,Z3957,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2788,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u15 Z621 15),(R Z1552 u96 96),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z621 15)⟩,⟨Z960,(R u39 Z1971 39),Z3898,Z960⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 (R u18 Z2560 18) 34),Z4003,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1218,Z2653,Z4028⟩,⟨(R Z402 u104 104),(R u32 Z1413 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4145⟩,⟨(R u15 Z735 15),(R u98 Z1737 98),Z3317,(R u15 Z735 15)⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3922,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1268,Z2697,Z4048⟩,⟨(R Z483 u2 2),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2961 u123 123) u125 125),Z4162⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z3517,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1070,Z2227,Z3942,Z1070⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2755,(R Z4083 u109 109)⟩,⟨(R u15 Z531 15),(R u32 Z1513 32),Z3003,(R u15 Z531 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z3773,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1113 82),(R Z2355 u48 48),Z3981,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1389 u95 95) u123 123),Z2795,(R Z4119 u107 107)⟩,⟨(R u15 Z631 15),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u15 Z631 15)⟩,⟨Z964,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3902,Z964⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z4009,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1234 u96 96),Z2673,Z4032⟩,⟨(R u1 Z420 1),Z1429,Z2920,Z4149⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R Z1745 u66 66) 98),Z3325,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1038,(R u98 Z2151 98),Z3927,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1277,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4054 u107 107)⟩,⟨(R Z510 u66 66),Z1490,Z2966,Z4166⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3560,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1076,Z2239,Z3947,Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2767,Z4092⟩,⟨(R (R Z564 u79 79) u107 107),Z1532,Z3016,(R (R Z564 u79 79) u107 107)⟩,⟨Z935,(R u34 Z1916 34),Z3813,Z935⟩,⟨(R u82 Z1121 82),Z2512,Z3985,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),Z2804,(R Z4123 u107 107)⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),Z3194,Z643⟩,⟨Z970,Z2064,(R Z3908 u109 109),Z970⟩,⟨(R u32 Z1184 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4013,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,Z2681,(R Z4039 u107 107)⟩,⟨(R u65 Z441 65),(R Z1441 u96 96),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4153⟩,⟨(R u112 (R u80 Z816 80) 112),(R u39 Z1763 39),Z3415,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1053,Z2172,Z3933,Z1053⟩⟩,⟨⟨Z187,Z1286,Z2733,Z4059⟩,⟨(R u15 Z517 15),(R (R Z1499 u95 95) u125 125),Z2978,(R u15 Z517 15)⟩,⟨(R u82 Z901 82),(R u39 Z1855 39),Z3637,(R u82 Z901 82)⟩,⟨(R u18 Z1087 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3953,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1355,Z2781,Z4097⟩,⟨(R Z615 u108 108),Z1536,Z3091,(R Z615 u108 108)⟩,⟨Z950,(R u98 Z1938 98),Z3854,Z950⟩,⟨Z1135,Z2538,(R Z3995 u107 107),Z1135⟩⟩,⟨⟨Z329,(R u32 Z1399 32),Z2875,(R Z4128 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 (R u65 Z1694 65) 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z981 18),Z2077,Z3913,(R u18 Z981 18)⟩,⟨(R u32 Z1196 32),Z2630,Z4017,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R (R Z2646 u119 119) u123 123),(R Z4024 u109 109)⟩,⟨(R (R Z352 u79 79) u103 103),(R u32 Z1407 32),Z2898,Z4141⟩,⟨(R u80 Z698 80),(R u98 Z1732 98),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u80 Z698 80)⟩,⟨(R u82 Z999 82),Z2117,Z3918,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1262,Z2693,Z4045⟩,⟨(R u65 Z450 65),Z1453,Z2958,Z4159⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z3495,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1064,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3938,Z1064⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),(R Z2751 u125 125),Z4064⟩,⟨(R u15 Z525 15),(R u32 Z1504 32),Z2997,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),Z1877,Z3742,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),Z2339,Z3958,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,Z1369,Z2789,(R Z4116 u107 107)⟩,⟨(R u15 Z622 15),(R u32 Z1617 32),Z3112,(R u15 Z622 15)⟩,⟨Z961,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3899,Z961⟩,⟨Z1156,(R u34 (R u18 Z2561 18) 34),Z4005,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1224,Z2654,Z4029⟩,⟨Z406,Z1423,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4146⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),(R u98 Z1739 98),Z3318,(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3923,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1271,Z2699,Z4049⟩,⟨(R Z484 u2 2),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2963 u125 125),Z4163⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z3521,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1072,Z2231,Z3943,Z1072⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),Z2757,(R Z4084 u109 109)⟩,⟨Z541,(R u32 Z1515 32),Z3004,Z541⟩,⟨Z917,(R u34 Z1906 34),Z3774,Z917⟩,⟨(R u82 Z1115 82),Z2488,Z3982,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1390 u95 95) u123 123),Z2799,(R Z4120 u107 107)⟩,⟨(R u15 Z632 15),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u15 Z632 15)⟩,⟨Z965,(R u39 Z2014 39),Z3904,Z965⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z4010,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1235,Z2678,Z4033⟩,⟨(R u1 Z421 1),Z1430,Z2921,Z4150⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1746,Z3327,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1044,(R u98 Z2152 98),(R Z3929 u107 107),Z1044⟩⟩,⟨⟨Z139,Z1280,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4055 u109 109)⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),Z2969,Z4167⟩,⟨(R u18 Z887 18),(R (R Z1850 u104 104) u108 108),Z3598,(R u18 Z887 18)⟩,⟨(R u18 Z1077 18),Z2243,Z3948,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2768,Z4094⟩,⟨Z575,Z1533,Z3017,Z575⟩,⟨Z938,(R u34 Z1917 34),Z3817,Z938⟩,⟨Z1126,Z2513,Z3986,Z1126⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1394,Z2805,(R Z4125 u109 109)⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z3195,Z650⟩,⟨(R u18 Z971 18),Z2065,Z3910,(R u18 Z971 18)⟩,⟨(R u32 Z1187 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4014,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,Z2682,(R Z4040 u109 109)⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4154⟩,⟨(R u112 (R u80 Z818 80) 112),(R u39 Z1764 39),Z3417,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1057,Z2174,Z3934,Z1057⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2736,Z4060⟩,⟨(R u15 Z518 15),Z1500,Z2990,(R u15 Z518 15)⟩,⟨(R u82 Z903 82),(R u39 Z1866 39),Z3639,(R u82 Z903 82)⟩,⟨(R u18 Z1089 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3954,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2782,Z4098⟩,⟨Z618,Z1545,(R (R (R Z3092 u59 59) u64 64) u188 188),Z618⟩,⟨Z951,(R u98 Z1950 98),Z3866,Z951⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2539,(R Z3996 u107 107),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z332,(R u32 Z1400 32),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4129 u109 109)⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z671⟩,⟨(R u18 Z982 18),Z2080,Z3914,(R u18 Z982 18)⟩,⟨(R u32 Z1197 32),(R (R Z2641 u119 119) u123 123),Z4018,(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
