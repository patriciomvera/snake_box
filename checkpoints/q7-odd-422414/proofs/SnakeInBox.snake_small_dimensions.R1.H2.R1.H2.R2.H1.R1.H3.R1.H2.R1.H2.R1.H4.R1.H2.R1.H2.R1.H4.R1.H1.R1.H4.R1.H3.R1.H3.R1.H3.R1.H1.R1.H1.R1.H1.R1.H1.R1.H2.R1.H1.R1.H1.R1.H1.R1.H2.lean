import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2496832 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1053944578930204810) (lf 132506252353741) (lf 8658067553)) (node (lf 43433863536647) (lf 3959840787) (lf 139103322218701) (lf 3359031)) (node (lf 1253401) (lf 138001260109979) (lf 132506789404841) (lf 3539313)) (node (lf 160532187676712) (lf 1646791) (lf 132507057856721) (lf 117659958689846))) (node (node (lf 10134610055) (lf 26941189349415) (lf 7852433491) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 4094074901) (lf 778319) (lf 3227973)) (node (lf 102814874558603) (lf 68723570860061) (lf 1630361895557480490) (lf 3187075)) (node (lf 100617059377319) (lf 7315497035) (lf 8389599349) (lf 136351925076026))) (node (node (lf 5033385995) (lf 96218677297294) (lf 14967038103) (lf 3490073)) (node (lf 99516071190675) (lf 12282380454) (lf 123709890896033) (lf 3408215)) (node (lf 2214813719) (lf 1581232) (lf 1941613) (lf 100065759117336)) (node (lf 7046766631) (lf 1695823) (lf 1693423836756607080) (lf 136353267253326))) (node (node (lf 9887797121271134789642) (lf 132504104607919) (lf 15101141145) (lf 3162407)) (node (lf 5838659603) (lf 35737953443865) (lf 127008828350631) (lf 3457383)) (node (lf 794657) (lf 12027736546106405347334) (lf 139104396091597) (lf 117658213859356)) (node (lf 58827831861259) (lf 53331750412361) (lf 14020102025498287898684) (lf 128657893703776)))) (node (node (node (lf 9799024774) (lf 3020251149) (lf 1080987069898670280) (lf 8658034753)) (node (lf 95667109314694) (lf 102816485367955) (lf 139103053652125) (lf 3211577)) (node (lf 10268893333) (lf 137451504287898) (lf 136905372803241) (lf 3178869)) (node (lf 12081004712) (lf 1908937) (lf 132506990739664) (lf 128655075131446))) (node (node (lf 13355901063) (lf 1360113478899417126) (lf 14832804051) (lf 3514795)) (node (lf 14161191059) (lf 16443154581) (lf 123160269340878) (lf 3211591)) (node (lf 102264984453258) (lf 68723839311917) (lf 138004616011979) (lf 3416479)) (node (lf 127005875314855) (lf 7315628109) (lf 68727597867061) (lf 123158187999296))) (node (node (lf 11476770955) (lf 4362477615) (lf 16711868629) (lf 3359007)) (node (lf 117108525703317) (lf 35737953558581) (lf 7181492323) (lf 3244381)) (node (lf 1288081172622163982) (lf 178126521466952) (lf 68726792478765) (lf 117657945423896)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 16712114409) (lf 126458199326806))) (node (node (lf 112161729912970) (lf 1080961229026328744) (lf 1008923978503880856) (lf 3244331)) (node (lf 5838921751) (lf 94300641436780481776877608) (lf 127008761233574) (lf 3359083)) (node (lf 53330676293661) (lf 127008023109831) (lf 1080994218401956012) (lf 128653330300956)) (node (lf 102816082665643) (lf 62128917192781) (lf 139104664527069) (lf 128658296356966)))) (node (node (node (lf 4764803079) (lf 11879686315) (lf 5704933395) (lf 116061638501487749844697152)) (node (lf 10035389090458612383752) (lf 102266662445202) (lf 1135030266232406172) (lf 3277117)) (node (lf 1269787) (lf 35738222026805) (lf 1080992019110232232) (lf 3342709)) (node (lf 56628540153895) (lf 129206509478091) (lf 1085497268139327664) (lf 105565599039546))) (node (node (lf 9740205152083657170950) (lf 97318524510375) (lf 14832803989) (lf 3293449)) (node (lf 12013756563) (lf 31339772796951) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 138004481728683) (lf 3383707)) (node (lf 127005875298439) (lf 13758980237) (lf 136905641074869) (lf 136352327729216))) (node (node (lf 13624270987) (lf 62126769446957) (lf 15101255833) (lf 3490079)) (node (lf 954862087250813074) (lf 35737953558553) (lf 1892455) (lf 3473761)) (node (lf 2214830105) (lf 14228750536) (lf 13429788191944845393964) (lf 128653061865496)) (node (lf 1044931881915957384) (lf 122609439694991) (lf 16846250171) (lf 138552827412566))) (node (node (lf 5301723143) (lf 1466419) (lf 53332555767837) (lf 3440943)) (node (lf 118207768879251) (lf 33539064487963) (lf 62129454243881) (lf 3244397)) (node (lf 106113677893785) (lf 963883583378350214) (lf 62129722695729) (lf 105564793733166)) (node (lf 129205167038635) (lf 6510223433) (lf 139105000063196) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 15906250925) (lf 14363033811) (lf 3227907)) (node (lf 3422740499) (lf 4094074931) (lf 6510338127) (lf 3506497)) (node (lf 3959644179) (lf 33539064504349) (lf 59930565173291) (lf 3424633)) (node (lf 56628540137479) (lf 128656552321162) (lf 203417436569650) (lf 123157785346106))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 1540282755446259734) (lf 3424531)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 15101321425) (lf 3539279)) (node (lf 990879889489084564) (lf 11806492703664571351088) (lf 1126029664987136170) (lf 3506559)) (node (lf 1384489) (lf 15906611405) (lf 136355885252788) (lf 123159127523406))) (node (node (lf 7453250302387237781643) (lf 106114751783085) (lf 16711950549) (lf 3227941)) (node (lf 3691192343) (lf 66524279136281) (lf 1612345298024710182) (lf 3162467)) (node (lf 270361) (lf 56630687948871) (lf 132507057873069) (lf 100066027552796)) (node (lf 58827831877675) (lf 999913480378695822) (lf 68726792364093) (lf 1966192))) (node (node (lf 5301723147) (lf 3557187603) (lf 68725718491165) (lf 3162419)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 13282196222757367775272) (lf 3441009)) (node (lf 105563922071704) (lf 7047028807) (lf 13577380161132188991568) (lf 136351119769646)) (node (lf 129205167022219) (lf 132505178595533) (lf 2056415) (lf 138554572243056))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 132506252353737) (lf 8658067521)) (node (lf 5301985295) (lf 11289668611578937106450) (lf 123709890863261) (lf 3424567)) (node (lf 10330428900450345598996) (lf 138001260044443) (lf 136904835915977) (lf 3359091)) (node (lf 1417385) (lf 15638012103) (lf 132507057856689) (lf 1490998))) (node (node (lf 11208351879) (lf 26941189349391) (lf 5704933397) (lf 3416479)) (node (lf 10134659219) (lf 7852236853) (lf 15101321431) (lf 3293509)) (node (lf 85772310036618) (lf 35738221977629) (lf 138004616012003) (lf 3219847)) (node (lf 96218610196615) (lf 5167996941) (lf 8121131093) (lf 138550948364346))) (node (node (lf 5033517067) (lf 1450033) (lf 14430036119) (lf 3244315)) (node (lf 117108257235091) (lf 12282380438) (lf 15101206689) (lf 3424599)) (node (lf 2214813711) (lf 1581216) (lf 68727060930667) (lf 102264782405656)) (node (lf 3825606697) (lf 43435743043599) (lf 13872528070710125199416) (lf 138552290541646))) (node (node (lf 112710479093899) (lf 132504104607917) (lf 16711950489) (lf 3211559)) (node (lf 47832446984211) (lf 66524816023593) (lf 127558852821190) (lf 3178857)) (node (lf 6510092321) (lf 118211393167559) (lf 139104396091565) (lf 1277980)) (node (lf 10994520702001000833034) (lf 62128917192783) (lf 139105067245805) (lf 131956428636256)))) (node (node (node (lf 1105927) (lf 4094042157) (lf 1080987069898653896) (lf 8657969249)) (node (lf 113259295359110) (lf 102816619585683) (lf 1135030266232471756) (lf 3277113)) (node (lf 10805780631) (lf 137451504222362) (lf 136904835670185) (lf 3228021)) (node (lf 1368103) (lf 1646729) (lf 132506990739632) (lf 131953610063926))) (node (node (lf 13356032135) (lf 1360113478899417102) (lf 1810645) (lf 3547567)) (node (lf 10403111059) (lf 134152566751380) (lf 1843297) (lf 3342663)) (node (lf 1286173) (lf 68723839311901) (lf 138004616011947) (lf 3441021)) (node (lf 100617059360903) (lf 14027432139) (lf 13724936103172250435636) (lf 126456722931776))) (node (node (lf 13624254603) (lf 62126769446959) (lf 14430150809) (lf 3408159)) (node (lf 117110136316053) (lf 31339772813337) (lf 194620672491619) (lf 3318163)) (node (lf 1288081172622131214) (lf 1679561) (lf 68727060930637) (lf 1245208)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 16712106216) (lf 128657222615126))) (node (node (lf 1171471) (lf 1080969475564880044) (lf 1117010369560772760) (lf 3309867)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 1908841) (lf 3391851)) (node (lf 4362346521) (lf 118211393151111) (lf 1135037413930401964) (lf 131951865233436)) (node (lf 96218878664843) (lf 6510223437) (lf 1139548161054703836) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 5839151123) (lf 3162371)) (node (lf 1204243) (lf 102266796662930) (lf 1135028616360984732) (lf 3350935)) (node (lf 1946378259) (lf 35738222026797) (lf 1117020816129196200) (lf 3252619)) (node (lf 30239724199943) (lf 113813212455051) (lf 7852417075) (lf 113262180548666))) (node (node (lf 109961364447366) (lf 97318524510351) (lf 1761367) (lf 3244301)) (node (lf 14161240211) (lf 31339772698647) (lf 12987084341976450596896) (lf 3440975)) (node (lf 121506840682651) (lf 1581121) (lf 129207851638955) (lf 3408255)) (node (lf 819750800968704134) (lf 14832771277) (lf 139104664330421) (lf 138551351017536))) (node (node (lf 11476885643) (lf 4362477609) (lf 16711868617) (lf 3522847)) (node (lf 1237015) (lf 66524816023607) (lf 1612345848116297798) (lf 3490145)) (node (lf 270365) (lf 1630279) (lf 13429788193594314162220) (lf 131951596797976)) (node (lf 1400875) (lf 999913480378728646) (lf 138555311341754) (lf 1835104))) (node (node (lf 385039) (lf 32439284441139) (lf 68725987057741) (lf 3457327)) (node (lf 100615582834823) (lf 33539064422427) (lf 66527500755017) (lf 3342701)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 62129722499121) (lf 1425454)) (node (lf 102816082649227) (lf 7583965257) (lf 139104597410012) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 15906218125) (lf 117661972979858) (lf 3260675)) (node (lf 5570224147) (lf 3557187605) (lf 794719) (lf 3522881)) (node (lf 3959644171) (lf 68723570860085) (lf 1630362445917470794) (lf 3449251)) (node (lf 10846928735012546469894) (lf 1679437) (lf 203417436438578) (lf 126456320278586))) (node (node (lf 2885804043) (lf 96768768688294) (lf 12617996332616565440534) (lf 3178773)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 15101321377) (lf 3162451)) (node (lf 990879889489084556) (lf 11806492703664571351072) (lf 1062978719843958954) (lf 3539327)) (node (lf 3288670247) (lf 14832738445) (lf 138554908508340) (lf 126457662455886))) (node (node (lf 1946263563) (lf 132503030849709) (lf 15101239449) (lf 3260709)) (node (lf 5838675991) (lf 35737953542169) (lf 128108608643271) (lf 3342691)) (node (lf 4362346521) (lf 47834057990151) (lf 139104127639757) (lf 102265050841116)) (node (lf 32438747488267) (lf 999912930287337614) (lf 14020102025498824900700) (lf 2031736))) (node (node (lf 43433863536651) (lf 32439284424723) (lf 12839492372788570325020) (lf 3277107)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 13282196226605859799080) (lf 3457393)) (node (lf 123156108116120) (lf 4899528713) (lf 13577380161132188991536) (lf 102266795671606)) (node (lf 837765199746654346) (lf 123709085573321) (lf 2048222) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 1008921229322191048) (lf 8658034801)) (node (lf 113811198697611) (lf 102816619602099) (lf 139103322218653) (lf 3506487)) (node (lf 10330428900450345598984) (lf 102816283967642) (lf 136904835915945) (lf 3391859)) (node (lf 1482921) (lf 1712329) (lf 132507057660081) (lf 123157516910646))) (node (node (lf 13355835527) (lf 26941189316623) (lf 7852499029) (lf 3449251)) (node (lf 10403094675) (lf 12148170901) (lf 15101321423) (lf 3342661)) (node (lf 102265051635858) (lf 68723839311925) (lf 130307900334283) (lf 3375485)) (node (lf 127005338443943) (lf 6241787981) (lf 8121131061) (lf 113262583201856))) (node (node (lf 9597722763) (lf 35737416622125) (lf 999917328870719638) (lf 3326235)) (node (lf 99516339626131) (lf 12282282134) (lf 1013431976714698912) (lf 3490135)) (node (lf 1812127759) (lf 12953452704) (lf 62129722712141) (lf 105563317338136)) (node (lf 3288670217) (lf 12322848423588720623686) (lf 1693423836756607032) (lf 1753174))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 16711753881) (lf 3309863)) (node (lf 3691175943) (lf 66524816023577) (lf 127558852821158) (lf 3211625)) (node (lf 2214830105) (lf 127007486189767) (lf 132507057627309) (lf 123155772080156)) (node (lf 10994736874783114616842) (lf 6510223439) (lf 139105067245789) (lf 136354475212896)))) (node (node (node (lf 1006706695) (lf 7315267629) (lf 1728595) (lf 8657969217)) (node (lf 5436219407) (lf 102266796671155) (lf 1008927826794610844) (lf 3391803)) (node (lf 10268893321) (lf 1126002723126591642) (lf 1117024664621465800) (lf 3277173)) (node (lf 30239724216359) (lf 1663051) (lf 132506990543024) (lf 136351656640566))) (node (node (lf 2751668233) (lf 1360113478899384334) (lf 2007253) (lf 3383707)) (node (lf 12013723795) (lf 1499191) (lf 12986944728738600452128) (lf 3162443)) (node (lf 51131384569883) (lf 68723570810909) (lf 130307900137643) (lf 3539325)) (node (lf 127005875364007) (lf 14832738507) (lf 139104933028053) (lf 128655746220096))) (node (node (lf 10403045515) (lf 7583703087) (lf 15101255881) (lf 3440927)) (node (lf 117110136348821) (lf 66524279136309) (lf 1884387) (lf 3375457)) (node (lf 1288081172219478030) (lf 1745097) (lf 68727060930605) (lf 123155503644696)) (node (lf 15637749927) (lf 114912858267791) (lf 16980599019) (lf 131955757547606))) (node (node (lf 122891) (lf 1080969475564880040) (lf 1810525) (lf 3359023)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 66528037642343) (lf 3457387)) (node (lf 6509830169) (lf 127007486173319) (lf 1135039063399170220) (lf 136349911810076)) (node (lf 129204361732267) (lf 7583965261) (lf 139105000128748) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 1522263958689046546) (lf 3187075)) (node (lf 1812111379) (lf 1482805) (lf 1826911) (lf 3375425)) (node (lf 1946378251) (lf 35738222026781) (lf 1117024664621220008) (lf 3375481)) (node (lf 56628540203047) (lf 129206509461643) (lf 6644457523) (lf 117660227125306))) (node (node (lf 1138699) (lf 97318524477583) (lf 1540282755446358086) (lf 3457297)) (node (lf 14161436819) (lf 1396146674501828646) (lf 15101321437) (lf 3457359)) (node (lf 121506840682645) (lf 35738222010417) (lf 138004481532075) (lf 3441023)) (node (lf 1035923583082487942) (lf 15906513101) (lf 138555110105300) (lf 117661569302606))) (node (node (lf 13624369291) (lf 62126769446953) (lf 14430052505) (lf 3178789)) (node (lf 1677910035) (lf 31339772715033) (lf 1612345848116297766) (lf 3514795)) (node (lf 4362346525) (lf 47834058006599) (lf 139104396091627) (lf 136349643374616)) (node (lf 32438747504683) (lf 936862535504150670) (lf 2072701) (lf 1884262))) (node (node (lf 647183) (lf 3691421747) (lf 53332555702301) (lf 3506479)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 66527500754985) (lf 3285391)) (node (lf 123708011454621) (lf 1035945575462789254) (lf 70926084153393) (lf 123156980039726)) (node (lf 129205167055019) (lf 7584096337) (lf 1056863) (lf 138554169589866)))) (node (node (node (lf 4765048839) (lf 1062946280693907596) (lf 14228807826) (lf 3293443)) (node (lf 5570256915) (lf 4094107701) (lf 6376054863) (lf 3547567)) (node (lf 10404224881745549475850) (lf 33539064438813) (lf 1630362445917470762) (lf 3473785)) (node (lf 10847144907794660253702) (lf 5436448843) (lf 203416228479026) (lf 128655343566906))) (node (node (lf 5033287691) (lf 96768768688270) (lf 14430134471) (lf 3211543)) (node (lf 10182981059645553156114) (lf 100617327796375) (lf 15101305041) (lf 3342675)) (node (lf 990878240020267148) (lf 11806492703664571285536) (lf 1126029664986939562) (lf 3277185)) (node (lf 3825541159) (lf 15906480269) (lf 2039929) (lf 128656685744206))) (node (node (lf 3020136461) (lf 106114751783081) (lf 16711852185) (lf 3309861)) (node (lf 47832447000599) (lf 66524816023605) (lf 128108608643239) (lf 3359079)) (node (lf 6509830169) (lf 56630151012359) (lf 139104127639725) (lf 105563585773596)) (node (lf 58827831894059) (lf 1712209) (lf 14020102025498824900668) (lf 2064508))) (node (node (lf 3154239495) (lf 3959873587) (lf 139103322218709) (lf 3309875)) (node (lf 819738705199775878) (lf 102816351084699) (lf 136905372803303) (lf 3482023)) (node (lf 123158188531868) (lf 7047094345) (lf 13577380161132188794928) (lf 105565330604086)) (node (lf 1053944579064430763) (lf 132505178595529) (lf 8658067577) (lf 1053944579064430763))))) (node (node (node (node (lf 1204363) (lf 4094009387) (lf 1080987069898670284) (lf 8658034785)) (node (lf 113811198697607) (lf 100617462112403) (lf 139103053717661) (lf 3522871)) (node (lf 88520954929301) (lf 137451504287914) (lf 136905372803273) (lf 3424627)) (node (lf 1482925) (lf 15638077641) (lf 132506789224625) (lf 126456051843126))) (node (node (lf 11208417415) (lf 11142049619144025096206) (lf 1745107) (lf 3482023)) (node (lf 12013707411) (lf 16443154611) (lf 14967038159) (lf 3162439)) (node (lf 102265051635850) (lf 35738221912093) (lf 130307900334251) (lf 3391869)) (node (lf 100616656707719) (lf 7315529805) (lf 68727597867093) (lf 1572928))) (node (node (lf 10403029131) (lf 35737416622121) (lf 15101255893) (lf 3391773)) (node (lf 99516339658901) (lf 100617260679318) (lf 1859683) (lf 3539287)) (node (lf 1288081172622163990) (lf 12953452704) (lf 62129722712109) (lf 113259898847256)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 1693423836756508728) (lf 123159664394326))) (node (node (lf 94568470126730) (lf 864788446912544936) (lf 1117015867253227720) (lf 3162411)) (node (lf 5838659591) (lf 66524279021593) (lf 127558852591782) (lf 3342697)) (node (lf 4362346525) (lf 113812943986823) (lf 1135039063399415980) (lf 126454307012636)) (node (lf 10994736881380184383498) (lf 7583965263) (lf 139105067180253) (lf 138553498501216)))) (node (node (node (lf 2617319431) (lf 7315365933) (lf 5839167571) (lf 8657838145)) (node (lf 10035389090458612383756) (lf 100067639189650) (lf 1135030266232471708) (lf 3522875)) (node (lf 10805780629) (lf 1126002723126591642) (lf 1117024664621465768) (lf 3309941)) (node (lf 56628003282983) (lf 1486246156249423882) (lf 132506722107568) (lf 138550679928886))) (node (node (lf 4899151881) (lf 1360112928808026126) (lf 16443482325) (lf 3211529)) (node (lf 14161207443) (lf 31339772796967) (lf 12987084341976450695200) (lf 3342667)) (node (lf 85835946946058649289785356) (lf 95509714830349899919687724) (lf 138004481728715) (lf 3359103)) (node (lf 127005338427527) (lf 15906480331) (lf 139104933028021) (lf 131954281152576))) (node (node (lf 11476787339) (lf 4362477613) (lf 16711950551) (lf 3473695)) (node (lf 954848893111279762) (lf 35737953558569) (lf 1917155) (lf 3440993)) (node (lf 1318945) (lf 1745101) (lf 13429734148749316948012) (lf 126454038577176)) (node (lf 15637815465) (lf 122609573945487) (lf 16980598971) (lf 136353804124246))) (node (node (lf 122887) (lf 1080969475564863656) (lf 68725987057749) (lf 3408175)) (node (lf 100615582834835) (lf 33539064487979) (lf 62129454243913) (lf 3178861)) (node (lf 53330676293657) (lf 127008023044231) (lf 1974385) (lf 138548935098396)) (node (lf 102815948431499) (lf 62128917192777) (lf 139105000128732) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 11879686285) (lf 118211795902611) (lf 3195139)) (node (lf 1812127763) (lf 3825639475) (lf 6510338135) (lf 3440961)) (node (lf 3959660571) (lf 68723839311931) (lf 1925227) (lf 3408249)) (node (lf 56628003266567) (lf 113263389532298) (lf 203417436569682) (lf 1523770))) (node (node (lf 5033271307) (lf 96218744414351) (lf 1540282755446358038) (lf 3490065)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 123710025212065) (lf 3490127)) (node (lf 720662262378037388) (lf 35738222010401) (lf 1126029664987136202) (lf 3473791)) (node (lf 1035927981128999046) (lf 14027432077) (lf 138555110105268) (lf 1687630))) (node (node (lf 13624500363) (lf 7583834161) (lf 16711868569) (lf 3195173)) (node (lf 1677910023) (lf 66524279136297) (lf 1612345848116068390) (lf 3539297)) (node (lf 6509830173) (lf 56630687899719) (lf 132507057873101) (lf 138548666662936)) (node (lf 58827026571307) (lf 999913480378728590) (lf 68727329235005) (lf 1917034))) (node (node (lf 3154239499) (lf 3959857203) (lf 68725987057693) (lf 3522863)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 13282160193960348811304) (lf 3375473)) (node (lf 123708011454617) (lf 5436416071) (lf 62129454063665) (lf 131953073193006)) (node (lf 129204361715851) (lf 123709085573325) (lf 25636634718) (lf 136355548954736)))) (node (node (node (lf 10134560903) (lf 1433647) (lf 6241820755) (lf 3326211)) (node (lf 5570453523) (lf 7852204085) (lf 778327) (lf 3178821)) (node (lf 102814874558611) (lf 68723570860077) (lf 1630362445917274154) (lf 3539321)) (node (lf 10847144912192706764806) (lf 6241755211) (lf 2007157) (lf 131953878499386))) (node (node (lf 2885902347) (lf 96768768655502) (lf 14430134423) (lf 3424537)) (node (lf 86321931657363) (lf 100617260679318) (lf 15101304993) (lf 3359063)) (node (lf 990879889489035404) (lf 11806492703664302850080) (lf 1126029114627145898) (lf 85772107743256)) (node (lf 2751782921) (lf 8707854109071898132620) (lf 66528306077753) (lf 131955220676686))) (node (node (lf 5167620109) (lf 132503030849705) (lf 16711950537) (lf 3326245)) (node (lf 3691175955) (lf 66524279119897) (lf 128108608413863) (lf 3424615)) (node (lf 532513) (lf 12027664488512367419398) (lf 130307900154029) (lf 113260167282716)) (node (lf 58827026554891) (lf 53331750412365) (lf 14020102025498824769596) (lf 126458870415456))) (node (node (lf 5301723143) (lf 3691405331) (lf 123709890928797) (lf 3326259)) (node (lf 963853893275631750) (lf 138001260109995) (lf 132506789404873) (lf 3506545)) (node (lf 123158188531864) (lf 14027399367) (lf 13577380161131920359472) (lf 113261912113206)) (node (lf 1053937981860438154) (lf 132506252353743) (lf 8658067569) (lf 1053937981860438154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dc23bac24d0ee9 0xd423b8c24d04ae 0xdfc1eb47fd870a 0x1cc11547ff87b6) (w 0x1b7639886dc9003 0x1a54324c7310c91 0x201638d86709007 0x202611488078dbe)) (q (w 0x202e3ef84ed0fc9 0x222406c7310d29 0x18ac34d480f809e 0xcfc31486988d37) (w 0x1c6c38c48118ca2 0x1be240ac6971027 0xcfa40bc7190e36 0x11541a8481984ae))) (q (q (w 0x19b6398866c88ab 0x1b3e38c871b0d9d 0x58c38cc49b0965 0x207627685c09037) (w 0x17da40fc6490d99 0x1c52316c62d0e5e 0x1cc439748218e62 0x20962fb86cd1047)) (q (w 0x1b7438a48278966 0x20a6276881d09a6 0x1b82415c3f50fd5 0x20b626c86e18c4e) (w 0x17dc411c8230e29 0x20864108680905f 0x1ff2418c1cd0a29 0x20d61ec88338756)))) (q (q (q (w 0x20de39787310ded 0x1bc241cc62b0ca5 0x20ee2a886590e26 0x90231bc6d50c6d) (w 0x654114483d83ea 0x21060e9830a907f 0x210e0a4822b0222 0x3cc422c1ab0589)) (q (w 0x212633686f6908f 0xcfa425c1110615 0x1ce42fb484d8496 0x17dc315873a909f) (w 0x1bf432746538ca6 0xc543b548518ce6 0x21561a983d890a7 0xcec42bc3150ec5))) (q (q (w 0x216e06982c290b3 0x5b61fa816d0965 0x1f4a41ac83507b5 0x774115485d8936) (w 0x218636684b290bf 0x218e3e283690fa9 0xad233cc7210cf1 0x137c289486585a6)) (q (w 0xe4c1e948678706 0x21440a448698bf2 0x21b62aa858890d7 0x1392419c4271065) (w 0x155429b486f835a 0xcf4401814a90e3 0x21d62e7830890e7 0x1a6443bc6d50da5))))) (q (q (q (q (w 0x1ad637e86b490f3 0x1a0a35bc6d50d6d 0x1ca434646258c4a 0x1f9a43ec64b10f7) (w 0x183c3d3487f8c06 0x48400448818fa6 0x1a92441c797023e 0x221632f83490c42)) (q (w 0x17da443c36907a5 0xfdc26247358e6a 0x118422d83510902 0x11f41a84889894a) (w 0x112c22a488b8902 0x115643c833c8897 0x49243cc6270ce5 0xd42092c127000e))) (q (q (w 0x1cc4340412787ee 0x223640a85c48d03 0x1b0a447c6810d29 0x224632686c38e36) (w 0x1cc435f48938872 0x2256312864c8d7f 0x225e2bf862b0e01 0x17dc33986fd0e6d)) (q (w 0x19da44dc22d1133 0x6b4163489d8c56 0x228635f86cc913f 0x1942451c7290e4d) (w 0x73c2e548a58c52 0x1ea416987e4914f 0x1c8c32b48a98f0a 0x622455c1810d12)))) (q (q (q (w 0x18a433a48ad84b2 0xd22314c651045a 0x188432f46518d3e 0x1c142cd46218302) (w 0x13412046238c46 0x22be2e785fa8cbf 0x22b2458c4a30bf5 0x84418348ad84ba)) (q (w 0x14c18348b38682 0x173c18548b58612 0x22e633686cc916f 0x2245dc4b1045a) (w 0x7d429e48bd83e6 0x9841a048bf8ba2 0x20ee41d81809183 0x17ea461c27d05ed))) (q (q (w 0x1cc435848c5894a 0x231e201888a8d63 0xf24464c6b50c9d 0x18042fe87e49197) (w 0x181430587e4919b 0x1e14303878c919f 0x1a0e402868291a3 0xd0a402c2630689)) (q (w 0x193c0a548d382ee 0x222339c6730c4e 0x23561ec83d300a2 0x13141e983ad06a1) (w 0x2366449814a91af 0x1f1246dc3f711ad 0x6b427348dd893e 0x23860d6824091bf)))))) (q (q (q (q (q (w 0xf641eb837500ae 0xc543b748e3810a 0x203439748e5862e 0xcac397c5f7067a) (w 0x1e6c18a8766901b 0x1da419587f491cf 0x23ae27684d691d3 0xbaa408c8110295)) (q (w 0x197c18548ab9156 0x1f8232fc5f903e6 0x181c3f648ed8992 0x7cc11e48ef8fbe) (w 0x19cc11648f1810a 0x7b42af853a91e7 0xe1c289455f8722 0xa4247ac58d0b16))) (q (q (w 0x45c3b348f7854e 0x1ce247dc79b11f3 0x194c0a547398daa 0x1f8c30387f691fb) (w 0xa1418348cf919e 0x3bc14582c291ff 0xe141c4858e9203 0xe141d5840a9207)) (q (w 0x1bea482c3d907b6 0xd3c20546278c4e 0x1cc437446fb869a 0xcfa483c7150dd3) (w 0x1c6c38349098492 0xf6c1d583988e0f 0x1cc4381490b87b2 0x162c1da856a8e07)))) (q (q (q (w 0x16842ef47318b1e 0x243e0ca87d4921b 0x9c418349118f06 0x1c542e3491383a6) (w 0x245e341822e922b 0x195448cc7210c25 0x77c48dc1810002 0x1ca4382491d83ae)) (q (w 0x247e38187148e0b 0x1eb2490c1dd045d 0x2491c7f305a6 0xdd2309c6150c26) (w 0x8441a0461586fe 0x249e01483d8924b 0x18561ed861507ad 0x19ba494c2110401))) (q (q (w 0x1a36346892b8e52 0x1d52496c27d056d 0xd02497c2d105a6 0x7743bc493184ca) (w 0xff41a847798f42 0x18ae315868e9267 0x14fa347c19509b1 0x14fa49ac05300aa)) (q (w 0xcfa49bc04f00a2 0x13b42e3493985a6 0x24f62aa85389277 0x15fa49fc42f0919) (w 0x250e276894187ea 0x15542f549458fb2 0x252621685b8928f 0x1bb24a5c2a70bdd))))) (q (q (q (q (w 0x72c11e46ed8dfa 0x253e39486ea929b 0x15a24a8c3fd07b1 0x15042f845858b0a) (w 0x255631582f492a7 0x1baa424c8490455 0x10bc2f846eb9256 0x1aee39086ba9257)) (q (w 0x1f0a356c7210d59 0x17d440c49578b42 0x1dde12487769033 0x1dda4acc21f0496) (w 0x17d449d47778ee2 0x17862a185e09277 0xd424adc2d90f61 0x25762228363088e))) (q (q (w 0x11141b9c38106e5 0x2574213835092bf 0x150c2be495d889a 0x1b7e38d86de92c3) (w 0xf6a346c68d05f5 0xc843ae496386d2 0x9c015844492cb 0x25a6215835092cf)) (q (w 0x144a4b5c18704dd 0x25b62c4858d039e 0xe624b7c42d06a1 0x11341a8497180aa) (w 0xdac2224973888e 0x1a0e341822892eb 0x17124bbc45f06a1 0x9c4163491f923e)))) (q (q (q (w 0x25ee2d085c492f3 0x9ae136818304d5 0x9b63d584c90f59 0x49a4bec1f70481) (w 0x21242be412787f6 0x25fe43c822a9093 0x14da4c0c3ff07a5 0x225c33b49838ba2)) (q (w 0x225e37b857c8cef 0xd2400089190d3d 0x9cc13d891a8d3f 0x261620183509233) (w 0x11144c3c4270839 0x11aa4c5c0251313 0x6024c6c34b069e 0xe142624885910a))) (q (q (w 0x264621685ea931f 0x1eca341c6830575 0xdc24c9c6010c1e 0x115425749958702) (w 0x123c1a7849088ab 0x12461fa84b2891f 0x12ba37fc6d50dfd 0x36c0a34997903e)) (q (w 0x13842664999893e 0x267614382c29337 0x208e2fb88230b89 0x2094257499f8b42) (w 0x268e43e82f89343 0x269615b88950295 0x269e301832b0675 0x2236304888d0675))))))) (q (q (q (q (q (q (w 0x17024d4c3b90ad5 0x146a4d5c4eb0b3e 0x12944c049ad8a86 0x26be27e858e9303) (w 0x228621c88a10965 0xd424d8c1710685 0x163a230c46108b6 0x26d612189b389d6)) (q (w 0x26de172833f0b8e 0x26124bbc45912ed 0x8644d449858802 0x6224dcc58f0b12) (w 0x6bc0d2800903d6 0x162c2b283509377 0xa9c18349bd9206 0x270608b8146937f))) (q (q (w 0x270e25383690889 0x23524a6c94d0481 0xf5a4e2c3d90046 0x14da4e3c055009a) (w 0x1b4a4e4c3910ab6 0xfbc2bc46d38dfe 0x22440a546ff89de 0x224c0a34891886e)) (q (w 0x1404272489381d2 0xf8425949cb8352 0x273e0e581b4939b 0x10e42fb87390d89) (w 0x274639985f68e73 0xb124e9c4771341 0x1ca439949d5834e 0x176c393c5f70e4e)))) (q (q (q (w 0x1a9635283488e67 0x22224ebc7250bb9 0x5bc450488982ee 0x1b5436249d981ba) (w 0x1ce607487388d8b 0xbec4edc62b0e75 0x1a7434349dd8bee 0x17dc15b873b0d0f)) (q (w 0x5be0b789a08d3b 0x277e1eb802507a5 0xdd24f0c02907b5 0xf524f1c3d313be) (w 0x20724f2c4a706ea 0x9c0da482f905e 0x51a4f3c2c10586 0x20dc2fb49e981d2))) (q (q (w 0x27ae27684d2906f 0xd224f6c0af0585 0xac1b846a18d42 0x13a24f7c4e309ca) (w 0x20c427449f186da 0x8c1ec483189c6 0x27d61c889e293e7 0x14424fbc351024e)) (q (w 0x1a8c1a449f9839a 0x1a8e36785c08693 0x134c26c81c109f5 0x1b3e25d83428383) (w 0xada4edc9db0bed 0x15c1cb49fb81d2 0xbda4fec5390a6e 0x10ac26249db93b6))))) (q (q (q (q (w 0x280627585c093ff 0x522501c4fd0b11 0xb4419f4a0580ea 0xb0c01382c0940f) (w 0x1d446581489413 0x221e25388869197 0x20723bbc3330eed 0x183c40d481d8c0a)) (q (w 0x25d625389749037 0x5b24eac0f313a9 0x1814414416d8c16 0x124630584909053) (w 0x1152450c4971141 0x128446544558c1e 0x235e25288d69197 0x203246dc34b11b5))) (q (q (w 0x1824430480d8c06 0x187630e800090c3 0x230fc61f0001 0x186400046178c2e) (w 0x630d80008c33 0x602050c6390141 0x195c0c0461b8caa 0x195632c81808c73)) (q (w 0x60232bc65b0301 0x1cec2fb41818cba 0x17de39b85f68cb3 0x191a308c73d0c21) (w 0x1c6c31f46478e52 0x28638d80a08c7f 0x190231ac6fd0c69 0x1c8436c46418daa)))) (q (q (q (w 0x197639086a68cb7 0x199a330c7210cc1 0x1c8c30b46678e42 0x18e639186388c2f) (w 0x1862353c7130e15 0x1c4c32a46198e26 0x1a8638986a08cab 0x195a000c6f50001)) (q (w 0x1b2c31846578dea 0x1876365861c8c63 0x19121a4c6cb0691 0x1a4c33f46458d26) (w 0x187e349861e8cff 0x1612349c1cd10cd 0x127c4f44585876a 0x1b5600188e28d97))) (q (q (w 0x257236cc49f0e71 0x144c2c746f5894a 0x1bf62b582190306 0xc5419d470b92da) (w 0x1c6e1dc858c8e27 0x1c8627984f51109 0x1a52391c05303fd 0x20dc2be47298c5a)) (q (w 0x1ce62b0896c8e6f 0xf4c39dc0510731 0x8642b5473d87b2 0x1882433c5890b1e) (w 0x1ca419f48e38652 0x2be057841a92bb 0x1cda20dc6950679 0x3ec00447378a86)))))) (q (q (q (q (q (w 0x72c16049e981f2 0x213c45281469417 0x1c41ae83c8941b 0x1ca6394833a80e3) (w 0x144001837507b1 0x34c5064a0f8732 0x284e12183409423 0x216a50ac0230011)) (q (w 0x5644484a1784e2 0x187c373489181b6 0x286e2aa89fc9433 0x13de31c86e509ed) (w 0x132440e89071359 0x1ac42a49078b42 0x194c50248558872 0x15342a58884943b))) (q (q (w 0x153608881388a97 0x27ba50fc5ad0bdd 0xc5c3974a2189fa 0x27b605a89ec9447) (w 0x4fc09d80a501a1 0x28961d68536814b 0xd42355c61f0d55 0x17c4243c4870912)) (q (w 0x289e31086f28913 0x176a4c8c42b1321 0x1bc42a745db8a86 0x28a62e885fa8a9f) (w 0x28ae1c1837f0b11 0x28b62c683870b15 0xf161d2839f0789 0x11ee35086c908f5)))) (q (q (q (w 0x1b261d4839f0a35 0x176a517c6210dcd 0xe0c2724a318b42 0xe244364a3389d2) (w 0x1a5419f4a35870a 0x28e6090830a946f 0x3c40044a3b83f2 0x261426240f181ea)) (q (w 0xc24108872281eb 0x28fe0f8830a947b 0x2906251844701e9 0x21b44fe84ff0999) (w 0x172a4fec5cd0aaa 0x19a40f24a438b3e 0x209425846698caa 0x138c01581b2948b))) (q (q (w 0x6c41624a4789ca 0x104c070843a9493 0x292e2ab85368877 0xd42526c50706a1) (w 0x138a527c4530892 0xe044f74a518a06 0x11741a84a5389c6 0xecc3fe4a5588ca)) (q (w 0x155c2c447fd8856 0x29662ae85f094af 0xcea52dc55b06a1 0xc5c19e4a5d862e) (w 0x29862d785ca94bf 0x17ba332c61d0cc9 0x2c41474a638b5e 0x78a532c3070616))))) (q (q (q (q (w 0x165a533c61b0cce 0xb1a534c7350e0e 0x4445064a6b8516 0x29be2e68a5894db) (w 0x622538c5cd0bf5 0x26144364a738b5e 0x295e4c28a5694eb 0x17b253bc0d9028d)) (q (w 0x155c1a84a798ac6 0x29f61b484e294f7 0x29fe1e9838113c5 0x134a540c39106a1) (w 0x13f40da4a838992 0x287c1a84a858a12 0x2a2601c891a950f 0x15f2545c0ad0611))) (q (q (w 0x17344a34a8d8da6 0x2a3e02783d6928f 0x2da525c3911495 0xd3424640c38186) (w 0x94412a86209523 0x13d40c884d49527 0x2a5e15785c2952b 0x52a54cc1110291)) (q (w 0xd4c2694a9b81d2 0x2a7e01181b2953b 0xd0427582430af5 0xeb44b44aa18b96) (w 0x2a961c183d29547 0x221c553c3af0b11 0xf4a554c3f909fa 0xfe44994aab8722)))) (q (q (q (w 0x27d61a589f49267 0x155451a899106a1 0x221c39d83d89323 0xd3c233473b86d2) (w 0xd8c39e44678696 0x1bf61d786fc955b 0x25b2553caa710cd 0x19ec14146fd8dfa)) (q (w 0x27c60d889f0955f 0x2ac60d8836d09cd 0x270a559c9871385 0x20c2059c0b30156) (w 0x12ca55ac4e30712 0x15842f846a38d46 0xd961b28a50956f 0x6ca528c3dd104d))) (q (q (w 0xed41a84ab98396 0x2af61a785689577 0x12cc2e38577067d 0x18b443b88130d2a) (w 0x15fa55fc84f0e6a 0xfd42488ac18da6 0x2b16276857e9587 0x1cf2563c5a11119)) (q (w 0x9c41604ac98702 0xe0451a873c9597 0x19fc3524acd8696 0x29840c4467f8506) (w 0x131422f888a959f 0x2b4e2ad85ea95a3 0xbe256ac0d91349 0xee42c44ad78c56)))))))) (q (q (q (q (q (q (q (w 0xfdc4bb4ad986a2 0x1c3e30e870e95b7 0x15842f585c90b11 0x2b7610c85ec8bd7) (w 0x172c56fc42d0b75 0xfd4546849095c3 0xec61d8806895c7 0x2b9630d866703cd)) (q (w 0x1152573c1f30615 0x1e32574c32b08ee 0x7d41874aeb85ca 0x2bbe0e9823c95db) (w 0x25d41b584271069 0x2bc62d0878c86d7 0x2bce08c811b0c3d 0x2bd616e83250675))) (q (q (w 0x2bde12282470c35 0x11fe241847f06a1 0x2be618882db0675 0x2bee12282470301) (w 0x106e31683150835 0x2ae223ec47d0be1 0x280255cc023046a 0x7d41854a018b42)) (q (w 0x8f257fc5d115fb 0x2141ed4b0184b6 0x25340db82409607 0x2c1e0158240960b) (w 0x902584c2e50b89 0x17c2494c23f1252 0x36c46c4b0b8b9e 0x116452b897691b3)))) (q (q (q (w 0x2c360d284e494af 0x2c3e2c6852b0bf5 0xe5a057c427015d 0x2c4629f8539075e) (w 0x213a589c11f0271 0x3145894b158c1e 0x2c5e0e681b69627 0xc1a58cc1a50475)) (q (w 0x1d3258dc30b0162 0xb444548b1d88ae 0x2c7e26784e89153 0x8b2590c4950bf5) (w 0xa3a591c89d0316 0x96c47a4b25854e 0x22741154b278306 0x19de33b822c9653))) (q (q (w 0xf62595c0ad0011 0x15242ee48339066 0x2cbe103891a965b 0x6ca598c1ad0589) (w 0x2cce27184e9039a 0x1f8259ac27d0569 0x22a43c24b3783ba 0x109e21389749153)) (q (w 0x147a59bcb370f31 0xda4274451f8dd6 0x2cce1b48b328dd7 0x6d40c282910585) (w 0x63c48d4b39858a 0x1254538418f832e 0x2cf626485969677 0x102a29dc4cd0a75))))) (q (q (q (q (w 0x22741144b3f8766 0x281e1258a069683 0xda44b188331385 0x2d0e13183409067) (w 0xdce222802506e5 0x2d1659c80230589 0x2d1e011802509d1 0x2ab61a583851559)) (q (w 0x2b2a5a4c24914bd 0x18ac11482f50316 0x6543ef4acb913a 0x25461b389509697) (w 0xff4433838307b1 0x2d3627e84e490cf 0xbd25a7c3dd1365 0x2212139c2730636))) (q (q (w 0x9fc48e431b8652 0x29ee4818a7a96a3 0x1f5a5a9c3ad0731 0xe0c1ba4b558992) (w 0x87610e818896af 0x246a5acc38106e9 0x166202dc05b00ba 0x141c2c44b5b8992)) (q (w 0x14e41d7853e96bb 0x2d86274851096bf 0x15fa5b1c3590791 0x20c47e4b6587ce) (w 0x2d2e5a5878496cf 0x1ea25b4c0e9086d 0x45c3af4b6b82c2 0x45c3b54b6d8f26)))) (q (q (q (w 0x156429c4b6f8f3e 0x2dae0af8b6a96e3 0xf1a5b9c0e91349 0x255432c4b7587c6) (w 0x19aa5bbc31712ab 0x13450a4b798c3a 0xc1250ac23d0476 0x2c6c50a4b7b851e)) (q (w 0x2dfe0f48b7d8616 0x2e062f6842f0b71 0x96c50a4b838be2 0xdc65198370970b) (w 0x15742e68b8114b1 0x24ae49585b894b3 0x2e0612081ed1251 0x14e25c3c563164d))) (q (q (w 0x17340f6855d8aba 0x16de49585b69713 0x24ae1f283f50f7d 0x13925c5c9850b1d) (w 0x6ac1634b8d899e 0x2e462e88b10971f 0x2e4e3b184770fb9 0x7fa5cac3e50f81)) (q (w 0x2b45bd4b978ba2 0x13243c34b99860a 0x17ec18182409737 0x2e7e1dc8568973b) (w 0x9740c482890609 0x1a25d0c23304b2 0x7d45c843bb8776 0x2e8e0fa853e9723)))))) (q (q (q (q (q (w 0x2e961a5834d0925 0x263a5d3cb930fa5 0x2e7c2f74ba5974a 0x1cc25d4c5ed173f) (w 0x8fa5d5c23b03ea 0x2ebe5a38bad835e 0x8fa5c6c5d11719 0x2cac5d8c021004e)) (q (w 0x2ed616282c11767 0x121c1d9888b0919 0x7b45b84bb7885e 0x172c1c489f896e3) (w 0x6025ddcadf1773 0xd2c20446318c62 0xd3c2024407880e 0x85410c823a880b))) (q (q (w 0x2ef61f184b08813 0x2efe11f804f0401 0x17c25e0c4ed0af5 0x2edc2f84bc38aaa) (w 0x13f42c54bb78bda 0x2174307816e978b 0x15542f6416f8956 0x2f260ee851c978f)) (q (w 0x1fea5e5c50509c9 0x233646687e70c0e 0x21fe4c9887f0f51 0x17da4c9c4870be5) (w 0x1452416c4c9105a 0x161c11e4bcd870e 0xb025e7c3870a22 0x9641a04bd1854e)))) (q (q (q (w 0x2f56027823a97a7 0xb1416080ad0521 0x2f565ea823e97af 0x11c5ecc3bd00d1) (w 0x2f6e09c813f0be2 0x29ea5eec34b08c1 0x29ee39885cb085a 0x2f7e0e781cd047d)) (q (w 0x2f3e5ab8bcf07b1 0x1ffa433c34b10cd 0x1cc25f0c34b0732 0x54453b4be38a12) (w 0x10e41ac87d494ef 0xc2c0f98b2a97cb 0x254c2be4be78612 0x994131818892a7))) (q (q (w 0x2fae276878697d3 0x13145f6c447024d 0x2fc6041877e97df 0xd425f9c0db0e81) (w 0x10cc46e4bf58b66 0x161610c858497ef 0xec2057c43f015d 0x174451f43b18096)) (q (w 0x298e2e78a62887f 0x28ea4b1c4a712c5 0x180c52f4a3b8ba2 0x25862ff896094bf) (w 0x24325aec3fd16b9 0x17fc2f0490d8bfa 0x2da624f8b688bc3 0x2e3a5fcc5cd1785))))) (q (q (q (q (w 0x12845024b8f81f6 0x10ee24f843a940b 0x2bd2566c3851599 0x127c54d4af58bfa) (w 0x22a619988a89537 0x262258ac49b1629 0x182c5de49898bf2 0x29660c38a58977b)) (q (w 0x276246dc34f11b5 0x129c39d49d9892e 0x26462e689908e77 0x20ca556c4a71559) (w 0x5a45744833894e 0x2f8e0c18be295d3 0x267a417c605105d 0x12944fb499f8bfa))) (q (q (w 0x224624f889093ef 0x2362571c60b15c5 0x181c35148d9893e 0x26de30489b68d47) (w 0x2dd237fc60b0dfd 0x12645de4b758932 0x236e25288da977b 0x28c24ecc60f13b1)) (q (w 0x180c5a44a318c0a 0x281e3068a069693 0x288a4fec34b13f9 0x129c1b54a238c06) (w 0x2dde3018b7686d7 0x15a25e7c94d179d 0x2f7c0c44bfb842a 0x2ffe26484d497fb)))) (q (q (q (w 0x300601584df162d 0x802601c3e50f85 0x14b402b8c05842a 0x8ec5ea8c04980f) (w 0x30261a5856a980b 0x6d2605c4eb0e61 0x23d2606c291000a 0x144a607c1ad0342)) (q (w 0x6b45dc4c099812 0x2a0a609c2c51823 0x14c42674a838dc2 0x13945198514982b) (w 0x13ac1a988de9467 0x1fbc27687fa982f 0x306e0d48bd69833 0x14e429b805703f5))) (q (q (w 0x3076331819a8a6f 0x2f5a27cca2f09f1 0x174c2fd4c1f8396 0x308e0d580089843) (w 0x249a612c3e70f71 0x2cac1604c27810e 0x172c15382c29853 0x30b60a783429857)) (q (w 0x15b629c8b5f0ad9 0x2d7e3f484ed0fe5 0x18521b8c37109d1 0x2b8a617c003072a) (w 0x16843e84ae38a86 0x30ce00281229863 0xc2261ac13302f5 0x2ac5cbc305172e))))))) (q (q (q (q (q (q (w 0x1c8c1844c37800e 0x2c2a61cc18711fe 0x3dc1614c3b8aaa 0x2e0e2e78b82987b) (w 0x29e261fc5630be1 0xc1a53cc5630b6e 0xa407f4c41842a 0x152e1f9854a9887)) (q (w 0x1fe2622c2850311 0x8c41a04c478b42 0x81c53348ff91fe 0x312e32b86909893) (w 0xd02626c0cf0555 0x1540914c4f84ba 0x2a92628cb1b0616 0x2df2552c511070e))) (q (q (w 0xf62629c5d103ea 0x44c30f4c558056 0x10b42da4115822a 0x3166142830498af) (w 0xb0a62dc0290589 0x9c0d38c5d988a 0x1b4e369896098bf 0x133a630ca930d49)) (q (w 0x173c2f648bf917e 0x319622180fe98c7 0x25a22dbc5b718c5 0x318a4b4c4450702) (w 0x16e25cfc5cf173e 0x2e7c2e785b7157a 0x8c01082c4957b 0x319e1b383d4973f)))) (q (q (q (w 0x113c634c46301fd 0x16ee14285ba98d7 0x3162636c1ab0481 0x2ac1614c598242) (w 0x31c6145830518df 0x16de55e82190b6d 0x31ce2b682190a71 0x311263ac6391839)) (q (w 0x6ac5cf82c117be 0x3026604873098ef 0xb0263cc0f90585 0x6a46224c7b835a) (w 0x243263ec2c3058a 0x2b82393c5fd0e4e 0x97458c490d8a12 0xd1a640c1f518ff))) (q (q (w 0x1b3440d4c8382ee 0x684162481b8c92 0x321e25387b6990b 0x1eee3dd81950efd) (w 0x1352644c2870581 0x13240ee81951012 0x1f5c3cb87d50f06 0xaac08780ce9013)) (q (w 0x20264048772819f 0x140c48a851911 0xb14079817a9917 0x323e08b8762991b) (w 0x1e5c3148c918292 0x90c646818b00e6 0x322c004885d029e 0x13ac2e682431012))))) (q (q (q (q (w 0x172c283848709fa 0x12fc3b9893104c6 0xd041a185f30bda 0x5ea314c8c118c6) (w 0x322e59c88098216 0x6246458293019d 0x121c3148003000e 0x172c28384fd097e)) (q (w 0xd0c63185f30856 0x2304498834104c6 0x77428f885e819f 0x18a60748bf28a3f) (w 0xd0406785830b95 0x24f62e6893c819f 0x33a5f9c5cf060d 0xd04131893114e6))) (q (q (w 0x29ce44e885e819f 0x291a645c4c90fa9 0x36415b4c8d89fa 0x3a406c87489927) (w 0x1dec0ee87888e93 0x325e3038a44992b 0x4fc09c804700d1 0x326e30388269933)) (q (w 0xc01182010479 0x327e25083c8993b 0x1e563a180db0f29 0x1d243a080db0f01) (w 0x1e0645c822a8e93 0x166459a85bf09a9 0x19c438286250dbe 0x13240ca82290cde)))) (q (q (q (w 0x1f6c3ea81dd04fa 0x19c63eb87970f06 0x364039819511e5 0x1dca45cc7430f36) (w 0x173c0678a470ce2 0x99412185cd099e 0x279a650c34104c2 0x1edc17d8a7d04e2)) (q (w 0x1d8c46e84a1022e 0xd0c0a781751922 0x19bc33a887b114a 0x1e5c0ee807310be) (w 0x133c2e787730fae 0x98413282430b9a 0x328665087d30682 0x1fb25a0cb410cb1))) (q (q (w 0x1962651c78d032a 0x1f6c303807314e6 0x12ac42e87d70f2e 0x329604e859c94e7) (w 0x3284539ca730ee5 0x173c1a0824304c2 0x17da650c0cf0b9a 0x20c1e54ca78bfe)) (q (w 0x3a415c4ca986b2 0x8a401d8b2e9957 0x45c53b4cad845a 0x15760f8855c94ef) (w 0xcea657c24b0679 0xaea658c2d102b6 0xa7c0c04cb384f6 0x20c4794cb5837a)))))) (q (q (q (q (q (w 0x32e60ad874c996f 0x87265dc0770c39 0x1eba10ec04f008a 0x11823b8c9590ee2) (w 0xb4c4ae4cbd8906 0x17fc1f3873692bb 0x68e0d1823e997f 0x1772660c46f0691)) (q (w 0xc944714cc38b42 0x33162d0882e91c7 0x331e239846f0d49 0xb12660c4731981) (w 0x332e0d88cc981e6 0x67a661c5431985 0x67e114822b002a 0x28ca666c0190339))) (q (q (w 0x622667c4e517be 0x19840cf4cd18342 0x7dc11e419f8c36 0x32245eb4cd3926e) (w 0xbbc2b8851c99ab 0x3366376851c99af 0x2260bcc170791 0x6ac11f4cdb810a)) (q (w 0x337e08d861299bb 0x2f2a670c4fd0b95 0x19542a74bcb834a 0x195606988fc8a9f) (w 0x338e5e282150e61 0x62256bcad70cb1 0x339e12f8ce584b6 0x126e24d81630e51)))) (q (q (q (w 0x1ca62ab83910a79 0xaea674c3e51489 0x1ac5774ceb8316 0x33b60c5823895df) (w 0x1182677c0e50c25 0xfa46304cf187ee 0x2c5e0118b1698c3 0x186a679c4210b55)) (q (w 0x141c5c54cf58cc2 0x2e2e22c80f48a0f 0xf5a67bc27d13b5 0x291259fc7ff167e) (w 0x13ac2e54cf987ea 0x33f61258a2299f7 0x135426c837909f5 0x240c1dc835099ff))) (q (q (w 0x9ec4ee4d018b1a 0x51415d427b8232 0x246a682c22f1a07 0xc7c6828193031a) (w 0x9ec4ee82f50236 0x18ac343889d04e6 0x39448d42738cb2 0x46466f427b81be)) (q (w 0x341e2a1857a99bf 0x33ba684ccdf0c35 0x63448c4cef81be 0x342e0ea81db0326) (w 0x25da4aac1dd12a9 0x24ca686c4c50906 0x33cc2ce4d0f8b5a 0x1c442658cf38b32))))) (q (q (q (q (w 0x196e30d86210cb6 0x32ea688c2430459 0x7541144cbb80fa 0x13c26d83d49a27) (w 0x15542c644db83f6 0x34062158d009a2b 0x126a68bc3ff0b1d 0x86429e4d198c1e)) (q (w 0x15945264d1b8422 0xbd2526c58d0b1e 0x2f545d94d1d83ba 0x2ece0d68b310582) (w 0x347e5dc82a71775 0x26da50bca1705ed 0x2f545da4a5194a2 0x33466688bd6976b))) (q (q (w 0x1442690c0ef0011 0x34965308d238712 0x154a513ca270aa5 0x92c3974d278742) (w 0xe8437985529a53 0x34ae5e485210c42 0x13244e8894f0a41 0x23f400c8cde9a5b)) (q (w 0x2294041822f0292 0x34be2fb8879109e 0x33fa698c1a117ad 0x34d63108d338dce) (w 0x2f5a69bc02f0121 0x34c1624d39830e 0x29ee53d858a9a77 0x279a319c6190c65)))) (q (q (q (w 0x1dba69ec4fd04c2 0xb4c3ac4d3f8b42 0x350e43287829a83 0x2a6c259808d067d) (w 0x1a0445288770d2a 0x1e0c1698cab0d0a 0x8fc0c587db0f4e 0xc226a2c87f029e)) (q (w 0x1e0c1698b7304e2 0x2dce03585f90f4e 0x47c25480870011 0x10cc3ed8b730242) (w 0x2f665ec813c96e7 0x351240dc81b1535 0x2dce0be814f16e6 0x351634a86491535))) (q (q (w 0x35143d382491271 0x351e039887f0f06 0x1f6a420c8410455 0xb3c18d4d479a8e) (w 0x204443983eb0592 0x1dca18dc0e91036 0xfae0a78b731a8e 0x2da4322809d0239)) (q (w 0xfc4352806d0d96 0x12bc259842508e6 0x1afc40988770b8a 0x1a5c34c8d450c92) (w 0x1e9c169833f0d2a 0x90c09582ed0f06 0x53c1f587db0fba 0x31121f5c17d10fe))))))))) (q (q (q (q (q (q (q (q (w 0xb0c642830b03d2 0x5240a5811101a6 0x102463b46458bf2 0x242c6858f0356) (w 0x124425987d907ba 0x23c432286490d9a 0x62c11346459202 0x34c18582c503a6)) (q (w 0x20e40a4814b0222 0x163a113c5f9113a 0x12cc3ec83dd1402 0x89c36b871f0922) (w 0x191632287730492 0x1dcc4788c23047d 0x12a4322806b00e6 0x1f6c3d389010866))) (q (q (w 0x1a660d58bb48c8b 0x24408c1f31471 0x196240dc5f90d32 0x1cc1248227844e) (w 0x19143d9881b0ee6 0x2042322c90110fe 0x211c48080090bf2 0x1dcc12182269023)) (q (w 0x21ce108830a9037 0x20443b980731035 0x5f41f5887f0c8a 0x2254655417d829e) (w 0x191645286ca87d7 0x17e418582130279 0x206e2fc83089023 0x47630c86430239)))) (q (q (q (w 0x8ba30ccc45060d 0xc2a321c14b10a2 0x20440c44851842a 0x5f60be87d29403) (w 0x12cc3c1808d1535 0x18b434a86cd067a 0x28e64528b14811b 0x8fc3b9408d811a)) (q (w 0x1ac0c5822516d3 0x53c0464b738486 0x14440438bac811b 0x2eb6121858d0eee) (w 0x23f2046c87f0119 0x31de0748c23829e 0x1cc3b98bdf15c1 0x21fc0c48c7700d6))) (q (q (w 0x11bc18d4c7782fa 0x10e425784b306ee 0x193432486c30d9a 0x166a18dc0e91536) (w 0xe42eb811d0826 0x1c1436686cb095e 0x1b1c36086bf1072 0x1ac1ea83530872)) (q (w 0x2c2548bad0636 0x11941de83b70012 0x172c1d8804900d2 0x31c1538289027a) (w 0xbb42198c77030a 0x4ac0be887f029e 0x3a42fc830b04e2 0x4f405f828e8637))))) (q (q (q (q (w 0x206c18d81870426 0x2362fc808d0616 0x1e0a05fcb290cb1 0x28543b9408d811a) (w 0xec612182490637 0x29b2232c253067d 0x1e0c074859b829e 0x1e0a046c87f011a)) (q (w 0x312c19845d781d2 0x23604687dc8663 0xec43b98073044d 0xbf44808009108e) (w 0xb0a113c87f029e 0x44409082271422 0x2532113c87f029e 0x204462243b1810a))) (q (q (w 0x42c08782c5039a 0x2754500410f8b96 0xc2c024813c8d7f 0x32435f80090bf2) (w 0x2404142810f0b76 0x5f42fc82270612 0x142453d408d811a 0x5f6164861a821f)) (q (w 0x21fc113cba71341 0x1e403f811c8b77 0x2340a785ba8d7f 0x16ee4cb8a9a811b) (w 0xd561aa83e11141 0x1e9a360c07511f9 0x21c120408d811a 0x23604687d29023)))) (q (q (q (w 0x89e0b8814f044d 0x89c450c6010fb9 0x16ee03985ba844f 0x43a480c3f50fb1) (w 0x21cc1a0410f84ca 0x265e08582c290e7 0x232439c5f910e5 0x22d2046c7d3044e)) (q (w 0x11b44d042278bf2 0x21fe046887f029e 0x123a45ac2d30fb5 0x1f4c046887f02e2) (w 0x123e2ff87e2811b 0x12ce25983e50f6d 0x172c215838908d1 0x24bc575874090ff))) (q (q (w 0x24bc4ad87448e83 0x256e041814a925f 0x2a044c149d581b6 0x280636587829307) (w 0x226a508ca5b1305 0x72c523489b832a 0x296e2fc8c40942b 0x17e4183822703fd)) (q (w 0x28fe2fc8a3e94db 0x12c2428c5f910a1 0xc2c23681d30f02 0x30fa3c0c5f90be2) (w 0x26fc1474a818bf2 0x2eb622b84a895d7 0x2ef2620c5f914c9 0x522560c3e31582)))))) (q (q (q (q (q (w 0x11c43524c4b9072 0x62c45d447188ea 0x22ee59182c488eb 0x2832591c32b0e4d) (w 0x34c45d4c77822e 0x9246a2c8fd0cb2 0x1cc6a24d4780e6 0x52417980be9a93)) (q (w 0x62c16240bf9472 0x3536179822a9a97 0x52c6a7c5d70f89 0x1dcc0b180731472) (w 0x58c3078d449473 0x1dcc51c80730492 0x21062fc88409473 0x35462fc81ef0615))) (q (q (w 0x30ca6a9cc4513cd 0x311443a4c338006 0xc2c10981369aab 0xa9c0c442138bf2) (w 0xc00281289aaf 0x1de63bc87f29ab3 0x2fe0b1860f017d 0x21026adcc871471)) (q (w 0x229444e81490222 0x58c3078b150cb2 0x356c12487730106 0x18f407648418ee6) (w 0x18f644c822e81db 0x226651c84570fb5 0x2bdc0a482f31a5d 0x183c58a80bf114a)))) (q (q (q (w 0x321c188808302c6 0xf241ce838e817f 0x46c0ee801b0796 0x5243568d2f19be) (w 0xb7445286b715ee 0x126c5b38b150e5e 0x2fc04181630c1e 0x22643b98797190e)) (q (w 0x2fe3e98a391082 0x2572179c2110311 0xaea1e4c6090496 0x1834694449b922e) (w 0x21062fc8b108d5b 0x226630782d30b8d 0x245e3de85430f7d 0x1f0251ccd410ed9))) (q (q (w 0x106a588c77f05a6 0x294a0b4c60f02d2 0x2fc3d3441b89fa 0xc1c13882ba817f) (w 0x34a622b841a962b 0x1a7a50cca1909f5 0x55c3ae4d2f881e 0x356e2b08a029a83)) (q (w 0x8ac0e98a99116d 0xd0c121814f00e6 0x24ac4134d5d8682 0x2fc0678343029e) (w 0x35860ca8bfe9abf 0x19c26b1c2111881 0x1e5a338c3470486 0x53c0b880731922))))) (q (q (q (q (w 0x357432c88390ce2 0x357c32c889d1072 0x19c63e98773017e 0x33c6aec60b0fb1) (w 0x359630387da9abf 0x19c405f8d5f9abe 0x26c43b346718fa6 0x1fbc13e89550642)) (q (w 0x359e3cd87870fd2 0x9f41178d0313b9 0x227439a862503ba 0x6543eb87970cb2) (w 0x29b2681cd670f06 0x172c56f8187054e 0x35a65ff87d69acf 0x1e0c39a86df032a))) (q (q (w 0x359c2758d6b8faa 0x2d441174d678ee6 0x177c0418599065a 0x1d8c5c984f50b42) (w 0x1c941ae87db0fba 0x227439a87070c5a 0x65441684c90cb2 0x1d7c0ab89d2865b)) (q (w 0xcb64d8832d0f86 0x166413888b314d9 0xcb43c6878f0b42 0x35ac6b385f90992) (w 0x340c3eb87350e0e 0x1f543b980bf0ce2 0x22843e9432d8fa6 0xcb6338832d06bb)))) (q (q (q (w 0xd04121807310bd 0x227405f87d70f2e 0x9ca338c7730cb2 0x284c1154b5184fa) (w 0x20e454c88b703a6 0x53c0398659113a 0x19c43b980bf0686 0x359e1a180be9a07)) (q (w 0x359c0a78b9319d1 0xd0a5c9c0bf1362 0x2e4c64387b5011a 0x1f4c3388d03017e) (w 0x1fc406787f28ce3 0x357c3384b938fea 0x34a43fc4d03817e 0x340c300860b119a))) (q (q (w 0x1f4c338832d099e 0x20c0ab8c90865b 0x19c63cb87b70ec6 0x2ea2681c6591072) (w 0x18043fc4d29830e 0x7743f84d5f8c16 0x20c1154d6b8f3e 0x35be1a080be9adb)) (q (w 0x21aa6b8cd450ee5 0x1e843b6885f022e 0x35bc1218d710c0e 0x53c4d880cf0fae) (w 0x1dcc196834300e6 0x61c1344d73817e 0x307c1344d75830a 0x11d45eb4d779aea))))))) (q (q (q (q (q (q (w 0x35dc10c85f108da 0x35d412187730bf2 0x1cc6b9892b0682 0xcb405f8343029e) (w 0x21ac42f44758ee6 0x11d4305879f16de 0x35cc3eb83410486 0x26c41a1814f00e6)) (q (w 0x12a223ac0bf0ee6 0x53c6b84d7381ee 0x1a326bbc77300e6 0x77442f811704e2) (w 0x2e4c3d1876f132e 0x1cc6bb86070c02 0x35bc12189b10686 0x2fc19687730ade))) (q (q (w 0x9343cf468d88ea 0x35e65b2879e932f 0x1cc1a082431ae1 0x2fc1968d5f02c2) (w 0x11d63b984750d1a 0x19d443988a51531 0x62c0e5822d188a 0x1cc6b982c3058a)) (q (w 0xd041a18243029e 0x11d405f832d0ee6 0x11d612687be865b 0x3242196c32d0fa5) (w 0x229433846538ca6 0x55e0ab89c08ce3 0x8ac338c6710ce9 0x12341d6853d03a6)))) (q (q (q (w 0x17c42f681890b66 0xd04121826504c6 0x1dcc03985f90aaa 0x5c468187728b67) (w 0x2a6605f8d670d1b 0xdec01882950c61 0x624104800f037e 0x23c048822b045a)) (q (w 0xd04121826504c6 0x232c327863510f2 0x300c3b781170292 0x2a6430087a30f86) (w 0x53c19681010b66 0x1dcc6b3807302e2 0x254c3ec45b3817e 0x189c36684b108da))) (q (q (w 0x18c62fc864f0c92 0x18e2346c68d017d 0x342c31782f70632 0x3c0df837b0062) (w 0x244116822b0412 0x21ec31a8879011e 0x232c0a4864b0c9e 0x1efc3c5876b16de)) (q (w 0x90c346860b0f3e 0x5c40a781011ade 0x16cc495877300e6 0x3e3e980bf1ace) (w 0x12bc25686071729 0x53c0e98b290dae 0x62423687d3137e 0x15542f885ed0686))))) (q (q (q (q (w 0x98c03982430bf2 0x3c5d6834104ca 0xc605f832d0ee6 0x2e9c3e98ce9190d) (w 0xd0c0a788cd0952 0x2fc4d88bad0062 0x7c46288d1a8063 0x74c2a08848837f)) (q (w 0x4443ec88b70f02 0x210a104c6310292 0x12c436b889d1072 0x17e44958209174e) (w 0x115c3e988cf00e6 0xd0c0a789b10952 0x3c01883410486 0x1d92007c0bf0ee6))) (q (q (w 0x2824690403182a6 0x9345b742098586 0x1cc338822c86f7 0x3dc162818b0fa6) (w 0x90c4d887730952 0x12b605f800f0682 0x30f414281bf0311 0x26c41a085f90952)) (q (w 0x2fc007832d095a 0x61460f8340837f 0xb140e58340865b 0x3c0df84a901ee) (w 0x53c67c400f817e 0x12b61fc858c837f 0x33c1a0824314e5 0x23f22d9c7d3017e)))) (q (q (q (w 0x58425380731a9e 0x16cc3e9862f9142 0x33e22d9c00f0ee6 0x9a410c85f108da) (w 0x1f642fc8343029e 0x16cc6ae80bf0682 0x217c3eb46318fa6 0x6fc1a146718f2e)) (q (w 0x357c4d88ba70fb2 0x7742ff8b50837f 0x1e143cc87e30fce 0x16cc31881bf0fc2) (w 0x1ca20dfc0bf0ee6 0x1234266839109b6 0x21b413185371362 0x17b421789331a2a))) (q (q (w 0x12362fc85550be2 0x1dca26dc9b1017d 0x2fc0df848d0c5e 0x16ea246c7d3001e) (w 0x24fa2d9c78302c2 0x346c2f885ed0722 0x17e41a082690432 0x3c0df848d09b6)) (q (w 0x353c0ab41bf817e 0x213c45287970ec6 0x136c24684a71abe 0x55e3e9800f037e) (w 0x17bc23681611341 0x98c5f48a6d054e 0x16ca0dfc5f90682 0x1dcc0df8c3b08da)))))) (q (q (q (q (q (w 0x33c6b280bf02ae 0x3c25387c5017e 0x35d46b141bf8fa6 0x2fc0ab834104d2) (w 0x2343e241bf837e 0x3c25381570686 0x209a007c0bf037e 0x1f640b0808d87ea)) (q (w 0x3c1a082651aba 0x3522007c7d3017e 0x5843b981578486 0x6fe05f800f0682) (w 0x123605f80cf1aca 0xd0c0a781570681 0x12343b98d5d02af 0x3e3e980bf001e))) (q (q (w 0x2fe0c281cf15c1 0x22840df448d8682 0x17ba007c7d3001e 0x5743a241bf90fe) (w 0x36c3a5415d82c6 0x16ce0ab87a689b7 0x1daa2ddc0730295 0x1f62317c7f908ee)) (q (w 0xb12318c8250922 0x31f468f468d9a3e 0x1e0648b87c28e53 0x4dc09d843101a1) (w 0x23f436188548863 0x209641383dd0e6a 0x14da421c18714f1 0x24dc61745378aaa)))) (q (q (q (w 0x21565a181889093 0x293a465c2690681 0x161c1a049179552 0x254e27e8ae0927f) (w 0x1d9a536c99f0ff1 0x1fd2539cd3f103a 0x2ad253cc7a303ba 0x6c40044a9986d2)) (q (w 0x2d1462a8b389553 0x61460d4ab5858a 0x2d165a18d529653 0x1eda5a8c2851871) (w 0x2eb60a58b958106 0x300e1428d2315c1 0x6144864c1b93ce 0x24563168914985f))) (q (q (w 0x245256ecadd1751 0xda441a4c3989da 0x31564a582909877 0x3112674c1331615) (w 0xd0416182c50396 0x340e280873099f3 0x1baa685c18304ca 0x167c2f94d21938a)) (q (w 0xa422189949a7f 0x352610c8268932b 0xd026a9c0ef1339 0x20dc5b24d639aea) (w 0x2eec5eb4837849a 0x35be01581b49acf 0x30364f38c0d17ad 0x35c63f88c4716b5))))) (q (q (q (q (w 0x1fac3f78cc30fd1 0x35ce1fa89609987 0x1f5a6bdc9c10ec5 0x123460d4d7d83ba) (w 0x34460398d10891b 0x35fe0d481cf09c9 0x18ba435c86b0455 0x18be4d0882707ea)) (q (w 0x2b826c0c82b12c1 0xeb44b84d839ac6 0x3e24a800e92e3 0x18a23b8c21f0ee1) (w 0x4846a84629855a 0x2d8e24e8b629aa3 0x30da6c2c0cf1085 0x12746544c37815a))) (q (q (w 0x32de2508cb69953 0x2732426c60d1099 0x142469e44998932 0x2f063028bc0939b) (w 0x30ba29bc5cd0a6d 0x129c61d4c2f819e 0x141e1a685069877 0x224a24ec49d13a9)) (q (w 0x1744185449f893e 0x27563058ac29127 0x12ba561c4a116cd 0x173c2db4497892e) (w 0x28762508a1c8b6f 0x1262087c0cf021d 0x182c56044998c0e 0x2576304895c9583)))) (q (q (q (w 0x101239bc5ff0e6d 0x35c43f54405869a 0x2f043ec4b678fee 0x35c610a81889a7b) (w 0x16a42d382e70a95 0x17042e3857b0afe 0x1f842a381808a97 0xb9c2d18a710692)) (q (w 0x17041f683f305be 0x204c2bd857f122a 0xb7e2fb86270e6a 0x27022d3ca290f2d) (w 0x9346b545a981b6 0x36264ff846a9b0f 0x362e48a899f1831 0x27026c6c1590e95))) (q (q (w 0x116c07a4d8f82a2 0x2b265648d889b23 0x2b226c4c3e716c5 0x9743b9498d931a) (w 0x364e0ab83411593 0x205e5e088171039 0x1b4a6cac28b0011 0x1fdc3f9849707ea)) (q (w 0x125e3f287cf0ff6 0x1f8c3f087251461 0x125c317862d0fce 0x125e121814f174e) (w 0x18be2a185a1102d 0x1f9c3f187e10fbe 0x1d2c0b687d88da7 0x90c369862d0d9a)))))))) (q (q (q (q (q (q (q (w 0x1fdc57187f282db 0x5c40b687e50ff6 0x5b60a78243092e 0xd0224bcd8b14d9) (w 0x6b4519416d82da 0x364c267816d0da7 0x18620b6c1570ee6 0x18c230cc5d103ea)) (q (w 0x33143ef4a6d829e 0x29b4571c7e70fc6 0x1f9404687f694db 0x308a536c14f14da) (w 0x23840358b3101a6 0x6b42fd8a330a62 0x55c3b9816d14da 0x31c407f416d9b26))) (q (q (w 0xb0416181ab0462 0x60008aae94db 0x29b612c8c4514d9 0xd02557c5a10fb9) (w 0x5dc3b98d9314da 0x1e6a536c15702da 0x1e743d1879f0c5e 0x308e08b89988c5f)) (q (w 0x20bc2a18c310eae 0xc846614c319782 0x16843fa4cc38fde 0x29cc661882f1862) (w 0x1d4c5b7899894e7 0x1c944528a730f9a 0x18b442786f70e2a 0x31da317ca130c5e)))) (q (q (q (w 0x1e84539c76d01b6 0x29b431787cf0eaa 0x5b40bb8175029e 0x186412c8c528c5f) (w 0x2abc41746198ee6 0x1d52536c7d90faa 0x1e5c53687cf14e6 0x53c0ab862f0c32)) (q (w 0x5b40bb81751b26 0x18be36987728c33 0x2b407f4a6d899e 0x238459882c1173e) (w 0x17ec0d686d30a62 0x5dc30c8a6d0ee6 0x5b66c9815702da 0x18663a985a90ed5))) (q (q (w 0x1dca536cbb30ee5 0x55c0b68a739182 0x2abe60488f482db 0xc20b6c16d0685) (w 0x9841a3403182c2 0x20ac4134c098ee6 0x1d3c2d487669057 0x1e7a3e4c7c90f36)) (q (w 0x1db230cc7cd0c32 0x1f3c3aa87a10b52 0x1f361f983488b53 0x1f3e0a7882b0fbd) (w 0xd041a182431aed 0x30c612687ea9057 0x8c4182859b0685 0xa1416182c101a6))))) (q (q (q (q (w 0x166e4158341115a 0x31de5eb81cb1819 0x1d3c47d8a171b1d 0x23ee3b3879b02ee) (w 0x6041f6c3ed0f99 0x1f3e0ba87ce8f9b 0x285e29d823307ad 0x12c2661c59b0f2d)) (q (w 0x53c5d387d307ea 0x31da662c62d0d9a 0x152c3a54c779aea 0xd041218ca70c4e) (w 0x152e316871509da 0x152c3b3832111f5 0x20e43158cc502ee 0x152e661859b0cb2))) (q (q (w 0x1f622cdcb6f1409 0x152e3ee83430a96 0x34c22cdc14f0b35 0x90c4a048fb830a) (w 0x2b8c4a0c4ed0682 0x5d465387cf0c4e 0x1f3e3ec854b0686 0x1bdc0ba89410fcd)) (q (w 0xd0c3f787f90c5a 0x152e3ed854b0f9e 0x20ac3698d7f1765 0x1f3e2a58a29099e) (w 0x1964625837b1a89 0x1f3c3b9814f00e6 0x1ac32a8b3086f7 0x1b4c267853111c2)))) (q (q (q (w 0x2ca40a7837b0bf6 0xbda1bdc54b0f9e 0x1f3e1908655822e 0x2eca1bdc37b0685) (w 0x1ac460b494184ba 0x24ac3db86cd1582 0x11b43ec87d30966 0x2140268045027a)) (q (w 0xb045eb89e9054a 0xd0c0a781751662 0x238411d806b0486 0xdec26785311452) (w 0x6b44a086d30bf6 0x5b6415854b02da 0x34821bdc0d31585 0x20aa2a5c36907fe))) (q (q (w 0x5b60b686b19182 0x25063ea8d3d0fb5 0x31dc560c8af02d9 0x202c5ff4ae38682) (w 0x305e3f187df0fc2 0x279a63bc88b0be1 0x2efc11d4a0b9416 0x1f362a387cc977f)) (q (w 0x1f321f9c3f31109 0x2f042bf85a3037a 0x189c405882f1872 0x1f8c3f287df0bee) (w 0x90c31887e1182e 0x1b7c0c482950682 0x2b8c5e988fb0e6a 0x35ea3e6c14f1582)))))) (q (q (q (q (q (w 0x329e3cb80db114a 0x1f2c2d1854707e5 0x229430c82e7194e 0x15fc3a583a7053e) (w 0x1f2427682431782 0x5dc45281750c32 0x204c40e8c39029e 0x189c30c83410e6a)) (q (w 0x5dc0ba87c90bee 0x16a442788a5029e 0x53c3e6817502ee 0xb9e560884f114a) (w 0xb9a1f9c6ab06bd 0xb9e1a1816d14e2 0x305a2d4cbd30311 0x202c16f46198316))) (q (q (w 0xd04121808d0e9a 0xb7e0b6814f0fb6 0x3dc162808d0c31 0x53c39a86df05be) (w 0x18c43f1408d85ce 0x53c0b68a71011a 0x12fc2f9408d8686 0x90c5e0854105bf)) (q (w 0x20bc313859f0682 0x2343ea816d0bee 0x13640c589288c33 0x20d41eb83530726) (w 0x1ac261844712e6 0x229436f81490c63 0x287442787350f82 0x1e843b684c9022e)))) (q (q (q (w 0x2b0430c87ed0fe6 0x5b457182e714e2 0xd0c0468175029e 0x52431887be8c33) (w 0x53c0ba8b6f0b36 0x29c41a187f10992 0x213c39a88a50dbe 0xb9c04686190fd6)) (q (w 0x1ac4560816d15c6 0x133c47d86d2811b 0x234538882b115e 0x31e2046c6b102da) (w 0x584248416d8516 0x3fc0558be685cf 0xb0411883068b37 0xa144564619988a))) (q (q (w 0x18c60d682c11766 0x250c3f78d810fd1 0x1ac60d08bd48d57 0x33044718afb0e5d) (w 0x35523e4c9a1198e 0xc223e5c8b703de 0xb943a547cd9b2a 0x20ae0038b389017)) (q (w 0x2f024a1c1630f4d 0x2a4c310872f041e 0xb8c16e84250d4a 0x18b437b8c39105e) (w 0x26841f483ef0faa 0x352c47546a59936 0x23435287a69583 0x7d4145830e8d4b))))) (q (q (q (q (w 0x58e0b18d40861f 0x1a96352808d1285 0x2b9a571c5cd0a7d 0x1a943ec4be78b9e) (w 0x15c54746a58fb6 0x2346a387a6951f 0x1d8c5d38b22982f 0x9c41824b238fba)) (q (w 0x168439a87070b32 0x132451487d6994f 0x7cc5f387dd194e 0x2f9e3ea8c170ee6) (w 0xc3e2e8830f0011 0x170417184f30f91 0x204c2d0899f15ea 0x1f2631686950e6a))) (q (q (w 0x1f2460bc8750fb9 0x243ea828b0ee6 0x329e04687a717ce 0x17042cc84f30cfd) (w 0x305c2d08af508de 0xbb415689a10d92 0x204c264828b0126 0x18b434a87350e0e)) (q (w 0x1f5c3ea89d1129e 0x2f9c0048ca7061e 0x257a187c08d0f4e 0xb8c232467f930e) (w 0x2f9e0bf813888cb 0x21b239cc73906a1 0x11b41ee89471356 0x1cd44d08c9b1026)))) (q (q (q (w 0x1ac612f86b0928f 0x26ae2e688430a6d 0xf4c1a583af12d9 0xfe439c4c178e7a) (w 0xa9c2f94ca7869e 0xd643db4cc38522 0x13ac5ab84d307a6 0xe342a087d50b12)) (q (w 0x7742648d2d0a3a 0x1f5c36f894f07ba 0x251c39a89d1104e 0x1e5c3ea87c90fba) (w 0x17741068720998b 0xc5c5118af50b82 0x1c5434a846f0b42 0x26841d2862d0e4a))) (q (q (w 0xd2465a4d21904e 0x1c8448a84d507e2 0x1504207851d03b2 0x9c4661859d0b32) (w 0x253c39a87070dbe 0x1c86264879713a2 0x34c5f288250f6d 0x1eda412c84f0d8a)) (q (w 0x20b41a98359182e 0x1c8441282bf0316 0x251c0c487d7052a 0xf7469087dd170e) (w 0x2684413846d074a 0x1e5c3ea808d0f4e 0x33143b980090d62 0x1a9404687a70f8a))))))) (q (q (q (q (q (q (w 0x97c0d0823a8e43 0x20944ce8188904b 0x8043a580ef133b 0x1f745c38947136e) (w 0x348434a871507ba 0x1f543d3862d104e 0x1c84003808d0f2e 0x1a943e28cc50ee6)) (q (w 0x251e187808d0f4e 0x2ce407b89b70e95 0x1c5434a882707ba 0x1a9404687a70c5a) (w 0x257c566896c9673 0x209c1ee80f913da 0x14742a08b390d4a 0x26ac3eb81dd0992))) (q (q (w 0x27444a787c90fba 0x2343d386a50ee6 0x1f2626687970faa 0x19fc5568ca70895) (w 0x1d2a4afca7101ee 0x34843ee895f14a2 0x1a9431686950e2a 0x257e3ea808d0f4e)) (q (w 0x2e1c53882011339 0x2343d38d210fba 0x3e400387970faa 0x1a944a387c912be) (w 0x1f32187c30f0f2e 0x24cc1e947c995ce 0x1e9c4418b228f9b 0xc3c04682ed0956)))) (q (q (q (w 0x251c0038720928f 0x4944af8882933b 0xc3c0038947133a 0x2c60588c6e928f) (w 0x22bc4a3830f0012 0x1e5a390c721128f 0x2c4390894712be 0x5fc64c40b1861e)) (q (w 0x2344a180b0861f 0x1c862098d2e8163 0x1eda4a1c0b10fb5 0x21c49444a18942) (w 0x10744ba49478356 0x1284213c427000a 0x262a4afc8dd01f6 0x49c1e9498b800a))) (q (q (w 0x217424a84470886 0x1cac40985c0933b 0x1f524f6c4ed0bea 0xb0a483c7d9120e) (w 0x27b45184a51816a 0x294420e49ed8b42 0x2be42e8447015e 0x111407cc0f90011)) (q (w 0x23744af849510d2 0xebc2f948698942 0x22447d85a89463 0x29461618009050e) (w 0xf5c52880851055 0x24ec17287a71462 0x27ac2cf86dd0e2a 0x21a41a984431052))))) (q (q (q (q (w 0x257c24a8973024e 0x11443a584470942 0x1f5c26480af10ba 0x23743ea85cf0b9a) (w 0x2cf455587d6815f 0x237424a840d087a 0x110c560440d8942 0x1c0c206886906a6)) (q (w 0x16842e087150dba 0x25cc09380af0fba 0x237442e85f5088e 0x2be3ea84ed0942) (w 0x2c82206ccc30585 0x2b02057c7d9015e 0x267438a83530dba 0x25cc55185c111b6))) (q (q (w 0x13b442e85f5097e 0x2bc44587dd0b42 0x128422687d90faa 0x1f6a057c85d11ba) (w 0x217446e80af089e 0x111c2268738815f 0x217439cc3ff089e 0x21a646e80af1057)) (q (w 0xd8c4b683b90e15 0x24c462248db982e 0x21a459082c30ba6 0xebc4ce85570aca) (w 0x113c1ff844d12da 0x2374057885d12e6 0x168448f8b5a92bf 0xb943ee85f504e2)))) (q (q (q (w 0x257c161874b0f4e 0x155c1d787d7133a 0x11344b987db12da 0x21741ff844f08a2) (w 0x21a43ea88dd015e 0x6b42a540af8942 0x2aac26788310dd6 0xda4227844d12e6)) (q (w 0x2374057885d092a 0x2fb425040af8942 0x2be46e885d015e 0x16322a5c1770f4d) (w 0x30ec39d83af1572 0x1e0a434c8870dd6 0x654624491f815e 0x13642ee851b0086))) (q (q (w 0x2a5428e827d04ea 0x13245ad83530a82 0x21a43ea8c1712da 0x1b7437487031146) (w 0xb642e287150e2e 0x1144223844d0e96 0x2bc42e85f5092a 0x168448f84a111ba)) (q (w 0x1c5e26787d70fb6 0x20a41c6835307a5 0x16842508495120e 0x2a643ea84c90fb2) (w 0x1f6c25088dd0e2e 0x2d6a38bc4cf0fae 0x1c0c40984d5152e 0x15e437b86f90dba)))))) (q (q (q (q (q (w 0x150c3ea84ed0992 0xf741ff87d91532 0x17d43eb84cf0e2e 0x247c25088dd10ba) (w 0x25ca2bcc7db0b42 0x155c4b946f98722 0x113437c888712da 0x217437c88868e07)) (q (w 0x205c121823a8e2f 0x19c1df85410a56 0x217440c87a702ea 0x53c40e871f0d36) (w 0x62c42e84c5118a 0x1b741e9835311d6 0x2142af881d0e2a 0x6543b9849507ae))) (q (q (w 0xd4c36e897311d6 0x1d2c1e9871505b2 0x125422886f9103a 0x128448f88dd10ba) (w 0x1f6438b87d5099a 0x128446e885d0e06 0x1f742bc87db0b42 0x23744b9885c80cf)) (q (w 0xb4c2a5874a8abf 0x152e48f885d05b2 0x217403383f70abd 0x237442e844f0942) (w 0x133c4348a9880cf 0x62414a863887ef 0xd7c12c825d0d52 0x15fc19f83770f4e)))) (q (q (q (w 0x151c0e9823b0486 0xf4c1c6851b0a42 0x6540cc83530ee6 0x13544f58a950316) (w 0x1a6c36e86e90c4e 0x13b438f87150e3a 0x132441587d91276 0x53c2a583f70faa)) (q (w 0x17d424a84c5088e 0xf0446e8bf7015e 0x2174033891f0942 0x217422787db0fae) (w 0x128446e8bed11ba 0x19e0338b3b10ba 0x236c44383ad0e75 0x19c42e849507fe))) (q (q (w 0x1f52057c4a111ba 0x2bc3ec8a9913da 0x1f6c23687d7099e 0x1284226888b0fba) (w 0x2be42e806711ba 0xeb41dc888712d9 0x1a1c49685a686bf 0xffc1af897287ef)) (q (w 0x128442e806711ba 0xb643438c9286bf 0x114440e874b0e3e 0x9f448f88dd10ba) (w 0xd3c1dc89830f2e 0x222c3ee85a1123e 0x1f54250885d00ce 0xfdc38f451b8fb2))))) (q (q (q (q (w 0x12544ff854b0b86 0x34c48f885d0bea 0x146c1a8842912d2 0x1c5c3ea84cd09da) (w 0x222c3ee85a1092a 0xd7c3ec87db00ce 0x2374250844d015e 0x19c42e84bd10ba)) (q (w 0x19e42e88dd089e 0x602057c0030731 0xc244d5435f952a 0x72c5f143f78b9a) (w 0x323427e84e50853 0x12860f98b04892b 0x18b225ec39907b5 0x24bc3be451b80ce))) (q (q (w 0x18142fe87f88a97 0x17f42ff87f68abf 0x169e03386c08af3 0x5643a645f58f6e) (w 0x32e43d4462d82c2 0x1b060aa87628d53 0x1b763ae81510e89 0x122a374c15b0e7d)) (q (w 0x2682245c34b069a 0x65431e46f980ce 0xecc38d463d80ce 0x3432381c3ad1a36) (w 0x157c3fd471782ea 0x1ba60aa86e88e37 0x1c763ed86090f4d 0x58c3d481550ec9)))) (q (q (q (w 0xbe41218aee82c7 0x1d762aa8a2c8e77 0x1efa40bc34b1521 0x1f6240cc7c10c0a) (w 0x1f82414c7db0c0a 0x1dcc0ee87790c0e 0x181c3e9482b85da 0x222a434c7db10bb)) (q (w 0x214c3d7444d889a 0x228e3a0833e90a7 0x1c6a36ec6e90db9 0x180c3d345798af2) (w 0x60c68146e98fba 0xdbc0d784e88e37 0x236e6a8818886df 0x23763f581950f15))) (q (q (w 0x123e6af848f0fcd 0x25b2483cadd0681 0x1f0248fc555176e 0x2e3c07c492f92ae) (w 0x19c0a340f9858e 0x52e033814a828f 0x12ba21ac0670869 0x19c0a444af80ce)) (q (w 0x536033814c8293 0x10e2258c0670961 0x19c21b443980ce 0x21860338860886f) (w 0xf2a1e3c067078d 0x19c33943cb80ce 0x23f603388fc8ce7 0x2032479c06711e5)))))))))) (q (q (q (q (q (q (w 0x19c4d2480d80ce 0x115603384549277 0x267a248c0670921 0x19c4e0495780ce) (w 0x1a76033869c92bf 0x1962411c0671045 0x19c39a465980ce 0x25a603389d08e6b)) (q (w 0x17da427c067109d 0x19c4ee45f780ce 0x260e0338a0c92db 0xf12038c06700e1) (w 0x19c51143c580ce 0x209e0338826933b 0x2ba24cfc06716ed 0x19c41649a180ce))) (q (q (w 0x26960338a68905b 0x2912351c0670d45 0x19c41749c180ce 0x1cce0338732905f) (w 0x22e24e8c0671921 0x19c39348b980ce 0x275603389d48e4f 0x29da4edc06713b5)) (q (w 0x19c4ae49dd80ce 0x27b60338cbe92bb 0x325a506c0671935 0x19c4aa4a2380ce) (w 0x1cde033873692ab 0x1cba516c06719f9 0x19c139472f80ce 0x28c60338d2c84e7)))) (q (q (q (w 0x226a522c0671681 0x19c56b489b80ce 0x5a6033816894a3 0xf22534c0671895) (w 0x19c56a43c980ce 0x16ce03385b294ef 0x33da356c0670d59 0x19c4354a9180ce)) (q (w 0x55e033815690d7 0x30e224bc067092d 0x19c41b4a9580ce 0x190e0338642906f) (w 0x2f92329c0670ca5 0x19c6bd4a9780ce 0x16ee03385ba955b 0x2452259c0670965))) (q (q (w 0x19c5d6491580ce 0x274e03389d29583 0x2c2046c0670119 0x19c35240b180ce) (w 0x2afe0338abe8d4b 0xb9a4adc06712b5 0x19c4a142e780ce 0x33842b18ade80cf)) (q (w 0x321462e4943978a 0x24010824095ab 0x31b256bc28b057a 0xebc5074add8042) (w 0x278e1ff858d13c6 0x23ca2f5c5eb12ed 0x8f43b94a0f832a 0x2ba6362843895cf))))) (q (q (q (q (w 0x1dea590c3590f79 0xac62d48b99172 0x1eee3dd88f29647 0x52a59cc023036d) (w 0xa9c6064b3b9072 0x8ec58b823c967b 0x1f545b187c4962f 0x135413089b29683)) (q (w 0x174a4d9c7d513ce 0x26cc27e85fb14ae 0x130c25d84370b2a 0x1e0c49882c10316) (w 0x1b7c3e788c304e2 0x192c326887b0d86 0x1d2c611832101b6 0x323c06787630fba))) (q (q (w 0x1e5c0a7817502ee 0x165422787c48b2b 0x3fc4608c368b2b 0x311416182c118be) (w 0x1f124d9cb43185e 0x193436189e7952e 0x1eee03987bb0296 0x13f46468a57099d)) (q (w 0x1d2446a87ba96ef 0x130c25d8b590ee6 0x2ddc1a08243029e 0x165422789b3185e) (w 0x30cc5cb47bb82ee 0x2d0c0ba87bb0006 0x244447947bb8b2a 0x6241538ce100e6)))) (q (q (q (w 0x53c1a082430f76 0x113c0bb89b30e92 0x30bc2ca8b430ee6 0x19ce339822a8f77) (w 0x1f623ddc8c10f75 0x2e5e3ee8b778bfe 0x262a5d6c0750295 0x62c479498b8042)) (q (w 0x2fb641c8bac97cb 0x12c25fbc5cf14c9 0x10a45c6481f903e 0x356a214c4fd0ba2) (w 0x90c5364c398802 0x90c1268a6c9877 0xcf46578c3a9893 0x312e0698bac9877))) (q (q (w 0x2b5c02888bf06e1 0x84410c88e115ba 0x2cc45d982c117ae 0x312c16248bf835a) (w 0x19dc380818b1072 0x31e233bc08316ca 0xea42be4701850e 0xfa436686f70962)) (q (w 0x2b5e61e817a87d3 0x522464c8c9193d 0x1cc3394c3d822e 0x2f465e88ce09897) (w 0xf542748533099d 0xc00380fe98b7 0x107c04e869e98bb 0x31b60de82288d3f)))))) (q (q (q (q (q (w 0xfc00c81bd165d 0x524116822b012e 0xa7441c889d0296 0x280c10c89ae965f) (w 0x15662ac8bc498df 0x67a27cc1c909f1 0x2cbc19e419f98da 0x51a597c69b067e)) (q (w 0x25606a8103012a 0x60416483110671 0x64c0ea81db0c3a 0x2274116822b031a) (w 0x4440a641db8d36 0x31b641c86588673 0x225a642c69b0cb1 0x32462a088978a36))) (q (q (w 0x25b229ec55b0a79 0xcac6574c9383ba 0x17341c8853c992f 0x326612688008a7b) (w 0x316e119823118b5 0x336a64dc1ab1079 0x5643a24cb99022 0x32fe56e80fe8e8b)) (q (w 0x2bb2662c5a10f65 0x6b42744aed8ba2 0x33f61ff8c6e99ef 0x31de2aa875d18ed) (w 0x17e425a84b90bd5 0x1e9c30687d88bd7 0x346e26487f29a07 0x295a690c25f0ee5)))) (q (q (q (w 0x1ac46c4d2d89fa 0x26064c083d706a6 0x1dca1cbc3ad072d 0x23245d643ad845a) (w 0x280c4fa48c980ea 0x27d65ae893306a2 0x62c697c23b0ee5 0x34f612087729a63)) (q (w 0x35062c485c90be5 0x2bc53f4d458ac2 0x2be39e8a4f16b2 0x1c7253fcc8f0f2d) (w 0x22042008d4792ee 0x152e3a0854a9aab 0x22023a0c481156d 0x12046a24ab79a8e))) (q (q (w 0x2204374871d156e 0x56c24e46e99aaa 0x1ba63748d02893b 0x27f238ec0db1191) (w 0x1c72440c88b0982 0x146c51b4ab786b2 0x19c643c8670946f 0x2ab2681c0730291)) (q (w 0x23f24d1cc8f1346 0x31b42dd4d478dd2 0x357e08889829aab 0x1f4a642cc850675) (w 0x2ab43cb4d779382 0x36062aa8bb69af7 0x2a1401580030979 0x2a1612d8b7e897b))))) (q (q (q (w 0x1c0e2b187030be1 0x2dfe2cc87070e69 0x362e2bf851b0ded 0x138a5dac1a11769) (w 0x134a1bfc9ef06fe 0x73c287435786ae 0x2c4658887a489a7 0x1f0a6c7c4a50f6d)) (q (w 0x22b411f4d938bfe 0x36660ad89989b2f 0x25da6cdc6e9109d 0x2b4e2fc84b515a6) (w 0x29a26cec24b146d 0x1e9c041865902aa 0xd0c3b187730dd2 0xc1c25b848503d2))) (q (q (w 0x4443ee8a5b0be2 0x206e6c785f91036 0x1ba43d381551439 0x17e42f884b70686) (w 0x92c0aa8b2e943b 0xd0437487a70cb2 0x2df452dc7730106 0x44417e8a1d0432)) (w 0x1d8c3ec8d8f0bf2 0x143b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(7,123160269013145),(24,15033663521),(45,1918641543595014856710),(51,74961887318280646809354337),(56,1504258905759932423),(70,1117014766332076160),(74,10552798648846000529427),(80,127242468005662085500534803),(82,66498742309027761852973196),(87,75264266383187136241852620),(88,614087780911355058662230925409),(89,1040449725315375251),(95,138555176657065),(97,64383048328715367900954771),(103,139104932995265),(118,118477903405421912725274630),(120,118207768879242),(122,8892344075504718610592),(124,7932924208295196278922),(135,1121528811319820457),(138,224852074258438),(142,2139948428184489377798),(146,12483526811),(147,123709286916303),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,157231907782670),(171,106115154051119),(174,105563317608481),(177,123158188490785),(180,436884901942657053),(182,118210050842771),(183,53332488495129),(190,14314966166514163875880),(192,222104838832168),(199,31131758528153741401669642),(207,6125540257300004097690147737665578),(209,792729753027199111),(223,76473782584192612743954584),(224,891425031574052344718489616454),(237,8782600290678451883182326737420302),(260,100617260572810),(265,67404514305009850864844948),(270,8707673947492133757067),(275,122608097312907),(309,131954281685166),(310,1053968769527603264),(313,38690238179429178918953002),(317,2029376059480614297610),(367,1139544861982859425),(371,23623245921),(377,98967926169768),(391,554663636047065535529906012308),(397,792727003308638254),(406,106115355828393),(408,37478951172067865624117276),(412,157240564826126),(420,222656742391880),(426,38689205287875036433350678),(427,13208337187768711700553),(430,16913268865),(431,1000363755068018761908720402476),(434,1121523315976560841),(437,968387729405624455),(439,1040455773166362759),(440,8523413693231168536710),(441,69521425950599287017750671),(445,680113917779107872),(447,8560329705974331482318),(459,121509860958346),(470,1360182748199043086),(472,932341341543014539),(477,121507578749066),(482,1504253408134668358),(483,1504246261309063182),(484,4464621008333423632416),(485,1504245711217672206),(500,124524082295749764014538784),(501,1292580925569687590),(502,222658688614481),(505,25994783138088232987738118),(507,626472622171607639804985327770),(514,123159598211278),(515,131956429430990),(516,130303873360038),(518,76473265944722271093571730),(525,9187564043226314358990),(531,118211392749703),(532,76171588022775454071480489),(536,54407565547911714012545164),(538,188022327492678),(539,188022327492630),(540,188022327394326),(541,188022327394323),(543,129205167038618),(549,14430077081),(550,139103322218711),(554,3579082717203525926944),(560,15101165721),(562,11806492734451232350240),(563,136354475983053),(568,1837521980522823709),(570,1080977165501472815),(573,4575211411229903487004),(574,1139548160517742805),(575,123709890822301),(579,139103053611165),(580,1139548160517537949),(581,138553499295945),(582,623997044287575758625586995374),(583,138554573062273),(584,193521630584864),(586,623997044324487282064853745838),(587,76171477301772560941129784),(588,12987052816778052313120),(589,16624574905800796888285198),(590,10551929466764516515865),(591,391851654179455002),(592,69520134529876093897367686),(598,1085497266461581488),(599,1585337444088905760),(600,12987084341976316379168),(601,1585380327122804768),(606,41377110008946353102540412852773380238),(617,1117024664621465777),(621,10201260055),(635,33853797224871843798024232),(636,36271648864101102483046444),(643,1121528813467541680),(653,3383424),(655,32644945066125572801159182),(667,76473450479738993033724076),(669,1062978720112394410),(670,1139539912234213546),(677,1116998272919207993),(678,990879889489035291),(679,33853944816841031007174696),(684,9187564045425672847533),(686,9335178530411660140717),(687,138554572284025),(694,76171551088751611135492266),(700,138555110064257),(706,130307833077937),(714,9187564039925564653729),(717,75565759774647218894725254),(723,70374046040086),(724,106114953109672),(729,100613904400431),(731,76473708756678421217968305),(733,157233317150742),(747,12214525975),(749,114852675792886373922201692),(752,14020088508102268911676),(757,1139547611097473247),(762,113258287857686),(763,3473536),(776,120897341779946266543521856),(777,213856219643910),(778,69521425946094037854437510),(779,216055242899462),(780,75564763632453941124759720),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(785,229255959691314),(786,3449143),(787,3481969),(788,83568722632727),(789,3547451),(790,15033630753),(791,74962256293718160435380270),(792,1040437629345521839),(793,147885521977350),(794,3481873),(795,3514641),(796,216057524879400),(798,4722830383870988599310),(799,3449113),(800,3514649),(801,1734183115005916004366),(802,1932092072589000730),(803,3416349),(804,3383583),(808,213310893555784),(809,702631914573660174),(810,1414163272303001629),(811,220455571390504),(812,3539072),(813,7504798598752546588746912274677800),(814,3187015),(815,1004405532986228875),(816,3186983),(818,162179173138438),(819,3186987),(820,32038452888361113923944458),(822,3383599),(824,15680786407223726563342),(825,1771099123350495215630),(827,3711997904274304432144731053875232),(828,3186995),(831,69521425950597084236365958),(832,3383607),(833,16624574910307145563291670),(835,3547447),(838,76171514195260712051695766),(839,13208332681418425950255),(841,136355079839911),(844,100617126535303),(845,3547457),(846,576491542320398358),(847,28110587807869520008265734),(848,218258695880776),(849,4464634540575601328160),(850,74962256289212361784426593),(851,3252597),(852,1008911879848591393),(853,61149599567608199878030748425254608944),(854,508942496047685664),(856,1085468127255666827),(858,3481935),(859,3514703),(861,3187027),(863,2914846787819471519759),(864,10469515297),(865,3449175),(866,3514711),(868,1630361895557636173),(869,1288077325875019802),(871,15101321409),(873,74962256293718160435437736),(874,549710062648836114465542234251),(876,70374583222327),(878,105563586494497),(879,3449191),(880,3481959),(884,1572993),(885,1040455773166624934),(886,3481963),(890,1013428127551553686),(892,70375254491168),(893,131956429463761),(894,623996742093032377856596467912),(895,13577312604388663763017),(896,118209782390931),(897,9335178533710799151277),(898,3416435),(899,3449203),(901,623996742093032377856596476104),(903,205060126621702),(905,96718788228419618752167965),(907,9187491980683265974429),(908,1585337444088807456),(909,9298244509318174343337),(910,3210093800231058800665),(912,3210107309380807507974),(913,1053937981860438171),(915,68727597662268),(916,5111783786802234149630074586194070),(919,576496490458251296),(920,9298244509318241452204),(921,576529479565672540),(922,3440768),(923,563012083009585200),(924,9335137995266167857359),(925,94907133470422605081296911),(926,8634076139976448901318),(928,1139548160853287117),(930,105563317338145),(932,117659959230487),(942,1139543212648112304),(952,131954280636463),(954,1008901981626695729),(955,131953072807985),(956,9150639005139001606187),(960,9298240005716868702286),(970,963872585039691799),(989,1121528813467476129),(996,9224214310602153345158),(997,9334894775043940892811),(998,8892330559207405863110),(999,1414199006430904349),(1022,1810641),(1023,999912930287362190),(1024,166029477404714),(1025,2629919),(1026,132504104575136),(1027,2941231),(1028,123156108116119),(1029,83571004416057),(1030,562985690770702365),(1031,95668988403846),(1032,932341341542989959),(1033,3449209),(1034,3088705),(1035,123160135016604),(1036,1117024662808698958),(1037,8302039238702485839996),(1038,1693419988130340967),(1039,10589007612394074669088),(1040,3088695),(1041,70376865300536),(1042,1085468127255675049),(1043,70375254392864),(1044,16644964481),(1045,74962034901235487602073643),(1046,576519583088295974),(1047,66528239034471),(1048,9150666051479267770566),(1049,1040449725315334286),(1050,999915679401951374),(1051,576522881690361903),(1052,3547423),(1053,37480722275684918531293224),(1054,1058448728514674830),(1055,11142297321521979711530),(1056,8670987650768647307402),(1057,1139548161323180205),(1058,100617059221639),(1059,100617059246215),(1060,619041052521112706395909251211),(1061,137451504222235),(1062,11806425149669892284448),(1063,3506304),(1064,1067475719784079514),(1065,8855301932278463569979),(1066,132504104632488),(1067,85766269542459),(1068,96719821529817821747806240),(1069,12282380311),(1070,15033442425),(1071,11142315338119512449038),(1072,15200662105623265550368),(1073,113812808974422),(1074,11437526296992653131814),(1075,76171219020329538498928782),(1076,16644833409),(1077,1771099123350495248398),(1078,1139543212648366288),(1079,1044962122311065775),(1080,9335178533710799323338),(1081,1004408832326475930),(1082,139100771729562),(1083,3514721),(1084,3481903),(1085,3416379),(1086,2580767),(1087,9187577550176570228888),(1088,76473450479738445626982561),(1089,86322065752122),(1090,3099395317540793450536),(1091,1040449725382910154),(1092,1139534414675976345),(1093,139103322218696),(1094,4464634519132641361952),(1095,2629943),(1096,47834258939918),(1097,129205167014042),(1098,2547999),(1099,576522881958805552),(1100,13872496536165609381943),(1101,4722830383871055749134),(1102,3547439),(1103,1040432131183337622),(1104,16912490593),(1105,792356585258758943291015036960),(1106,3514655),(1107,136905573671081),(1108,8265109719003764891705),(1109,36269877760486248263516184),(1110,106114953126063),(1111,16980361403),(1112,16779059415),(1113,1126006022265520301),(1114,136343804387383),(1115,139100771664026),(1116,569508639837186428572916899872),(1117,15975704609030874193934),(1118,842269349062525062),(1119,69823362217050523160666285),(1120,16174817455),(1121,1414163272303042586),(1122,16779059407),(1123,1139543211977187537),(1124,360331405596819478),(1125,1080970025119350952),(1126,138555109933185),(1127,136355549806721),(1128,1117015865105063990),(1129,15101075609),(1130,8191291231262276436102),(1131,68009899709672679297040544),(1132,391851652635893774),(1133,8228090128972100378763),(1134,8855473083357954695207),(1135,1044962120432017583),(1136,1040432130981970062),(1137,1842040971433844776),(1138,1134992872366907451),(1139,8486340029205837258813),(1140,9298212941231439749181),(1141,13208413754460270542886),(1142,1053965465020031072),(1143,1117019166458519654),(1144,932347939015483531),(1145,1771099121151471960078),(1146,9150670557827942449320),(1147,134702658117778),(1148,1035913683047768091),(1149,102266863739049),(1150,70370891841550),(1151,75564985011400523086422183),(1152,16106922065),(1153,16174882992),(1154,8855446083756799606926),(1155,9335178535360402374849),(1156,11806492703664302841888),(1157,8634076139426088599690),(1158,1135044011469734057),(1159,126447528566823),(1160,126456051392551),(1161,137451503247403),(1162,70376865202232),(1163,1121528813870309583),(1164,17833685210871661313736710),(1165,1918659564040838266886),(1166,32340684347767820887670790),(1167,76473782579687364587471048),(1168,11142315338119445266446),(1169,9150639008432972570679),(1170,12953428139),(1171,8191291231259122057351),(1172,8633913992245169733770),(1173,131955220553809),(1174,1396148323836420118),(1175,1135043459364593742),(1176,16174817449),(1177,132505379938511),(1178,1126029114626760843),(1179,1126029114626662539),(1180,96718788480624496352821280),(1181,2066283061724913516558),(1182,1139543212648317098),(1183,132506789224641),(1184,13577920662914649129008),(1185,9187564043223227039917),(1186,111230030418228544327655472),(1187,70729798237272470224715911),(1188,16645005492),(1189,1139548159443640499),(1190,96218677321870),(1191,3416427),(1192,8892330556458223648903),(1193,1135044011470151860),(1194,4722848401019082522671),(1195,8389599288),(1196,131945757810735),(1197,1288072927291637782),(1198,544971292731113504),(1199,1288061931168702486),(1200,13577366650333239574576),(1201,1040449725315760270),(1202,7084252354570109820987),(1203,999917328870465671),(1204,3408000),(1205,1080969475833340072),(1206,576493191252230170),(1207,16443343048),(1208,128657693171867),(1209,15101255884),(1210,968389382498336903),(1211,16711950540),(1212,100616455241779),(1213,1693423837025083448),(1214,1058442130840731787),(1215,1914056233065988110),(1216,4888617854600788759797753914327065),(1217,70370891874326),(1218,132506252378321),(1219,1728658),(1220,1130521717258764434),(1221,122060220260487),(1222,5030617005654268494683872586629272),(1223,1013431976714641568),(1224,139104396075212),(1225,1139544861982654621),(1226,13826056343),(1227,1080966169043017775),(1228,1288077324331466777),(1229,15235342503),(1230,562985691509030944),(1231,562985691509047338),(1232,563003284097728541),(1233,5755654399413434187798),(1234,70376529608786),(1235,11806479192865420607517),(1236,1135037413930541228),(1237,76473708761182573218447534),(1238,13356005721448725102666),(1239,1121528813870252208),(1240,12953297049),(1241,75264524565530629809561752),(1242,132505110650929),(1243,931027632500442595833430671385),(1244,9298244509318241820880),(1245,8523206506205483950226),(1246,1085495067773632685),(1247,1126034609567867050),(1248,576514084792041504),(1249,1040449725517127830),(1250,8191291231262276436135),(1251,999913480378343563),(1252,9335178530411660304589),(1253,1085494518957400233),(1254,75264524651099022461124785),(1255,1035925232752582790),(1256,1288115259294613518),(1257,576529478289981469),(1258,508963939007463456),(1259,15200693646216236204092),(1260,29319661219450040407744537),(1261,576493741612089370),(1262,1288061932712206361),(1263,999913480378728583),(1264,8191286724910715617415),(1265,4888640139939974792731066107494576),(1266,569519823360496332880223518854),(1267,1540357530759847958),(1268,118209782145162),(1269,13208413754460270772294),(1270,563012083009577008),(1271,8560329705974331457736),(1272,1040455772629557383),(1273,8191291231262276378759),(1274,616566986052672829071034056911),(1275,71032878418060948539039944),(1276,1080992019110232231),(1277,1396163716999209010),(1278,9335137998013806002377),(1279,1013431976244936864),(1280,1288129554824822810),(1281,1121528814205984976),(1282,157235464634394),(1283,96718234826095207838384153),(1284,12282380423),(1285,1035928531555983534),(1286,66526963695648),(1287,31131869213123432084062222),(1288,76473229078270016700874939),(1289,1581105),(1290,70126220951324129169359015),(1291,4787230567801684267853193982386351),(1292,297139463225581012236298698758),(1293,76473782548158868056817868),(1294,5132043908953035043241919912312987),(1295,1139548161390117077),(1296,75264524642109967228846280),(1297,544988887400448032),(1298,9224435015574619922637),(1299,37480832969660159670714408),(1300,15772401851),(1301,132506990485703),(1302,4612194960923368480800),(1303,198465338834984),(1304,576519583088328746),(1305,9150666051479267508390),(1306,139104396075209),(1307,576496490189815840),(1308,9150404801458388541468),(1309,129205166907531),(1310,75566497644411818222141611),(1311,1058468520529338522),(1312,1085491220020125856),(1313,16712007797),(1314,576487143736950822),(1315,8560329705972183711912),(1316,127005875159175),(1317,9224457533572756660429),(1318,9187564032779745624237),(1319,16711868620),(1320,576493741612023834),(1321,1044962122311319758),(1322,16711778457),(1323,1121528814138884321),(1324,139104865837229),(1325,792729199512772637),(1326,96718788498638895130804256),(1327,11806479192865622065184),(1328,139104932921525),(1329,1139547609687875765),(1330,1126002723395109034),(1331,17531343052985563827470346),(1332,238046415110158),(1333,842273746773524627),(1334,127005875372078),(1335,139103993299117),(1336,16980467934),(1337,16174817326),(1338,9335137998015416770772),(1339,2066283061724913541134),(1340,9298212957725321977899),(1341,9298280541963551113388),(1342,1044962122311327951),(1343,12483526683),(1344,1139543211842961581),(1345,1914088672484712518),(1346,1126032410544562349),(1347,9335178538107839021256),(1348,15717659148627495421599750),(1349,1126002721515823251),(1350,13023977838920902246448),(1351,999913480378474635),(1352,576493741612130330),(1353,1842034374364004401),(1354,576527280341049400),(1355,1540357522237022230),(1356,9150666051479267893455),(1357,1288077325875019790),(1358,1612398074985767010),(1359,819750800968704143),(1360,111230362982079011971014764),(1361,14832722120),(1362,72544146395566073112510632),(1363,9298244509318241714379),(1364,1040432130444902538),(1365,8670969628123868012742),(1366,1288115259294613526),(1367,623996742093032377854448730280),(1368,1044962121035997319),(1369,1040449725315334290),(1370,4665503917089107316127303529054354),(1371,3800421136337515839513),(1372,100067437764751),(1373,130306356682952),(1374,76473708756678421217968300),(1375,38690090848694059871436832),(1376,1288142746280001558),(1377,576504186167099414),(1378,111225898316026437949849648),(1379,4612230989720454627360),(1380,106114751733806),(1381,130872971751863002314694698),(1382,1139543211775746249),(1383,1139547610493059240),(1384,9335174021314206367904),(1385,9335174031760439386335),(1386,842273747377684630),(1387,8265109719559024418972),(1388,8892375600151817486536),(1389,136904298864847),(1390,824254950485975175),(1391,16913440948),(1392,138555177107636),(1393,1139539913509257386),(1394,32038674276311596202786826),(1395,96768432914478),(1396,235851083202582),(1397,75566903472783638989717650),(1398,1058448728716075162),(1399,96768767647759),(1400,1116992771535577142),(1401,224854087524358),(1402,11806479223652350337056),(1403,1747432393037717551),(1404,96718788228419618550841369),(1405,1819489987075645487),(1406,1126029112009679002),(1407,129205167055002),(1408,1085463729074946190),(1409,8191286724913870004363),(1410,8486322025257252274310),(1411,896312544523829383),(1412,13872528070710124879897),(1413,139104060407995),(1414,1044962122311000233),(1415,8892389111500186714283),(1416,9150512907648506642489),(1417,8117409665079062012051),(1418,93700975234437208313479190),(1419,8597218666330316988586),(1420,1040428282691272873),(1421,137451504222355),(1422,1121519466946756632),(1423,128658364219558),(1424,8634004026300337676359),(1425,13356163207),(1426,134702389682322),(1427,9150670557827942441133),(1428,127006076756137),(1429,98416425255046),(1430,114852675792886373519163437),(1431,130870942632526845019684878),(1432,127005875363990),(1433,69823804979453883109982342),(1434,1396148323836420134),(1435,8634085135073625366571),(1436,1035927981128999055),(1437,238046415077390),(1438,74055192791440091363262632),(1439,72543814318143399565803662),(1440,12323460986805389221902),(1441,16174817453),(1442,72846267003352858871840936),(1443,127008760782983),(1444,11806479192865622056992),(1445,8486511180284925698087),(1446,1121528813870399654),(1447,132502963167313),(1448,9224425981984200106158),(1449,128657693171850),(1450,15704318051),(1451,1049465171377447046),(1452,126458200121478),(1453,1666395640982986802),(1454,1121528814205788361),(1455,9150639029324163661929),(1456,72544146377539579370864806),(1457,12322888959833724805134),(1458,13577380161131920351280),(1459,916151800548483178192161341490),(1460,96768164479022),(1461,15033958433),(1462,927843788289327131),(1463,1080966175620202523),(1464,9224457533572756398253),(1465,3288653839),(1466,12322934001327489499150),(1467,16107184253),(1468,164378196393990),(1469,6899902037667010003090),(1470,1126002722992414890),(1471,70376529608754),(1472,6862977020473640075402),(1473,1139547061005803700),(1474,8892118868581959295122),(1475,9335169526511208620205),(1476,1139539913509036205),(1477,9187564039927511089312),(1478,1130531065322496166),(1479,968374537145409671),(1480,8670987641421523443850),(1481,8633945489401927565418),(1482,13824811023),(1483,16913399937),(1484,6899902037667010003095),(1485,1035927977034801206),(1486,8191196638075767971982),(1487,12282093703),(1488,58337570675922776699854991),(1489,9224430507025579335855),(1490,9298172445125053251740),(1491,138553498763357),(1492,9335178535360402374828),(1493,623994626140594960057253593254),(1494,157235464634390),(1495,1040455770549117063),(1496,96768768532615),(1497,127005875372207),(1498,100617126535337),(1499,1139548160517611720),(1500,1121530463741853863),(1501,9298280541413661114535),(1502,12987016787981905813536),(1503,8633913992795529773222),(1504,13577348635934797389872),(1505,1139548160853369052),(1506,1121528814205984944),(1507,1139548161054744811),(1508,13355929156955920621615),(1509,1121523315976298665),(1510,1117024664621293736),(1511,4726370957172189611122971573862534),(1512,9187564043223428407462),(1513,12953444525),(1514,96768768655499),(1515,102266863780006),(1516,71636972154264668710535306),(1517,76473782453548636836176020),(1518,15101141145),(1519,128104850071694),(1520,8634076139426289926282),(1521,9298280541963685331113),(1522,6161428719241774940174),(1523,67707963330589116440182932),(1524,132504104632497),(1525,8486321995566612815926),(1526,238049569275926),(1527,8302034753247283634336),(1528,927841582420713487),(1529,139100771729578),(1530,1139545409590984885),(1531,1139513522277220522),(1532,139104396075228),(1533,1080994218401956011),(1534,1049437680969285774),(1535,1612347497450889254),(1536,128106460790951),(1537,623997044287575755326783643816),(1538,8744810635517526139046),(1539,130305752514731),(1540,132504104468526),(1541,9298244509314483322985),(1542,8486340044054479618216),(1543,74962293209700666021634215),(1544,9187577558970112794791),(1545,9187577558970112794774),(1546,16846184619),(1547,614091105900292574227858055366),(1548,9298276032309361516649),(1549,623997044287575755326783602856),(1550,14462490573459618586630),(1551,837770148085899433),(1552,138554170392762),(1553,10551929455767185498137),(1554,1008919573812740177),(1555,8191291231260732743815),(1556,824250001408475270),(1557,1121523862846480534),(1558,1581089),(1559,136905372475561),(1560,1080990361251618863),(1561,10470252679),(1562,1008927823371657368),(1563,842268799373861011),(1564,9335174030110903509197),(1565,792351447360810974627047637024),(1566,1288061931168702478),(1567,1139548160853246125),(1568,1004405533456105642),(1569,963879731866034322),(1570,842273747646120104),(1571,1135039055613829232),(1572,127005874855985),(1573,216198623455870998),(1574,73752297231229032066121874),(1575,12953444521),(1576,1126011519823593628),(1577,129205167063215),(1578,9335178522162638512274),(1579,16913465589),(1580,6899906541816393212043),(1581,69823140860633484409299115),(1582,117657945956491),(1583,842273747176317063),(1584,279803768429039432424491483185),(1585,139104597409979),(1586,896299898865074310),(1587,7674777890850203615367),(1588,9187491976281393873030),(1589,1121520012408012934),(1590,2351232),(1591,1121528813870252205),(1592,102816619511955),(1593,76171551088751611135533226),(1594,16322417233370934451429382),(1595,9335178533710799315120),(1596,118209782366355),(1597,127005875388591),(1598,1040434330542112918),(1599,1040437628540108969),(1600,8671010152272834715817),(1601,123708011577497),(1602,576496490458316832),(1603,14967038030),(1604,100617462005907),(1605,15435915363),(1606,75264524642109965081100456),(1607,10469466139),(1608,1067423488014942256),(1609,4722848400468722704410),(1610,8633913996085943459883),(1611,792320315381066004991593152541),(1612,166033839480874),(1613,8670811988390866698375),(1614,70729023428980979902242951),(1615,1504246261309030414),(1616,1139548710609158337),(1617,9150620988537844391975),(1618,1666385741552508947),(1619,76473708761179823164465352),(1620,12322888959833657655343),(1621,1396163716999208998),(1622,6125438744705404038538038238920710),(1623,96718788444595699669393440),(1624,11806492703664571342873),(1625,11437247068317056942099),(1626,1819518574713471015),(1627,2914801762269296590870),(1628,7637740269920173834383),(1629,222654258888719),(1630,123709890470041),(1631,64684283645937042022654098),(1632,1824026575072108616),(1633,9335115471767855325330),(1634,1135012667334762560),(1635,1837537373954220104),(1636,100616455266439),(1637,127005875183751),(1638,10847144907794660253719),(1639,74962256293718159898493070),(1640,837770148085883052),(1641,9224430507023834407051),(1642,102266863665299),(1643,7342512083313423121744144143638577),(1644,1914089222441812010),(1645,932341339932188806),(1646,824255500577259655),(1647,213858971246598),(1648,136905574195431),(1649,623997044324487282614945054891),(1650,1085466478122492072),(1651,132503232192687),(1652,9335115453624235565211),(1653,1396207697397170198),(1654,792729753094307879),(1655,213858702778378),(1656,123709085573273),(1657,112443752373287389384572978),(1658,162181455118376),(1659,1040455772025577647),(1660,869297544702034070),(1661,16712106089),(1662,9187564043226247192749),(1663,891425031574052344718489354278),(1664,132505983910064),(1665,157233317150746),(1666,767614100285683728870908674075),(1667,111225898334040836727963696),(1668,2176950012070290743302),(1669,9298244509318174482601),(1670,9187491980683265704093),(1671,9335174032310597722319),(1672,166038134448166),(1673,11142099159290017587238),(1674,1139543212648169648),(1675,1085495068646301872),(1676,53330676514872),(1677,1117021358502240355),(1678,11585037196439035723823),(1679,9298280541413661106343),(1680,132503030800430),(1681,131957033582760),(1682,9335174029561080225960),(1683,13429788193594314154028),(1684,9335178535360402374837),(1685,492749472607348385689250130003689879191592),(1686,1121528814138876129),(1687,96768433111086),(1688,96768432128039),(1689,1010267275345448851108805279782),(1690,7261399777570449922909246547361830),(1691,82209907541635740633079822),(1692,102266863722662),(1693,12282282007),(1694,93469629595694),(1695,139104060407925),(1696,9335174030111239012560),(1697,11437801047356919398438),(1698,9335174030110165172429),(1699,105555263930382),(1700,1080994214576505000),(1701,12282150951),(1702,91276150149420264703877134),(1703,14362787863),(1704,1004405532851937419),(1705,100617461899411),(1706,70371898556438),(1707,134702188298408),(1708,12483518599),(1709,9335174030110903369933),(1710,16107184225),(1711,85220741349398),(1712,13208350699117684908079),(1713,131954348826798),(1714,16644055137),(1715,76171514195260712253055156),(1716,1612417316439253030),(1717,8855491099955487432747),(1718,1360130521396797482),(1719,1035937327380496551),(1720,130304208887976),(1721,13577366650333239713840),(1722,131953543487662),(1723,1008876691449839648),(1724,911196411325982073428401143856),(1725,1288131758478589974),(1726,128646820257835),(1727,1040455771018895529),(1728,9335178533710799184072),(1729,9298280541413795438766),(1730,1139548160853024941),(1731,8855491099951259574315),(1732,12322934004626561294350),(1733,576522881690370096),(1734,1245217),(1735,15101321294),(1736,8892344075504718184601),(1737,1135020364452995150),(1738,842273747645841542),(1739,869293695874416782),(1740,1288077326546059289),(1741,3506368),(1742,4722875425365424463904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2496832,get4 s2496832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2496832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c0f4821114b5 0x363c2fc8763143a 0x57c5974a1d8fb2 0x1e9c32c824b14b7) (w 0x5d41a24d9f8dd2 0x2df43b980831b3e 0x12142f882191ae2 0x363c2fc87d9143a)) (q (w 0x60c0c385d51036 0x188e3118968868b 0x17e462786190681 0x5d41a1461997a6) (w 0x287646984a89037 0x1cba6cfc4cd1721 0x1ad42fb4da18dd2 0x2f7423f8d909b47))) (q (q (w 0x7a412c8b7c97bb 0x3646007846896fb 0x275a6d2c6ed0bed 0x275e2a185ff0a36) (w 0x8ea6d3c177001d 0xa3a59cc23d1672 0x18346ce40b5816a 0x61c2d78ba89b3b)) (q (w 0x35ce12b8d729b53 0x318a65cccb90481 0x13da6d5c5cf137e 0x5cc5ee44f7838e) (w 0x36b61578cfe97bb 0xf62411c2d91045 0x1c8c1834daf9572 0x30cc1fb47238612)))) (q (q (q (w 0x8ba1fbc8d5099a 0x1e9a6c3c22d1b0e 0x246a42cc6e910b2 0xbe401d801303b2) (w 0x213c45289830292 0x26da17cc96910f6 0x1e3a4dbc6950e2a 0x31b40a44db1819e)) (q (w 0x180423b89c09b67 0x59c18a8da088ef 0x2ba442741678666 0x246a6d0c35915d3) (w 0x714006820b0542 0x41419f80950206 0x1684399400d8296 0xf641c08aa2812b))) (q (q (w 0xd0c37441c587ae 0x1cce0aa87128543 0xcea48dc243146d 0x1ba44b4400d801a) (w 0x1b0636087a69b6b 0x10e2290cda50a41 0xb4c3c84da59a9e 0x1b0442c4db78f42)) (q (w 0x227432c48598f2e 0x36ee0c58db9845a 0xaea6dec3a90a9d 0x96c3b94dbf81d2) (w 0x25b613e896c9b83 0x1f3a114c24b0451 0x9f44ee87cf90fa 0x24b44478a5c90fb))))) (q (q (q (q (w 0x172c0c28d22911f 0x155c4fa49dd9ace 0xc4c684814893eb 0x20e407282c9059e) (w 0x196447e8a370e5e 0x186a6e1c3330dd2 0x51467782f70622 0x5f666f817c9b8b)) (q (w 0x24646e289830d3a 0xccc37486590c56 0xe540fb853e9233 0x36f61068dbc872b) (w 0x371603c807f1231 0xcfc6e18313059e 0x1ba428d8695067a 0x2ac5454dc78666))) (q (q (w 0x263e0b9898e9517 0x372624281730989 0x20f2260c4c10685 0x372e0fa823d0396) (w 0x31062f789bf1881 0x23ca546ca8d0961 0x1ff46804dcd80e6 0x373e24788fc9a03)) (q (w 0x1dca6e8c1cf0681 0x37562478dd382ae 0x10fc2218b1f1835 0x42c02680ff116e) (w 0x2d0c10883430112 0xa2c0c4834117a6 0x375e01082bd050a 0x203c044804d116d)))) (q (q (q (w 0x53c6358dce901f 0x1ac069880f0686 0xa2c0108dd7185e 0x2f52407cdd7189e) (w 0xaf41428ae1039e 0x375e06988fc9b9f 0x203c5b586e900d6 0x2094672823a901f)) (q (w 0x113c45f4ce5850a 0x339414281891806 0x203c6e782bd03e6 0x13245bf480f810a) (w 0x11046348d90917f 0x1cde1f1873696ff 0x31a62fd82ff0481 0x32425a2cc2f1689))) (q (q (w 0x222c6c78b0b07ce 0x205c5854c2f88d2 0x1a45fd817f0862 0x10b4617834b08be) (w 0x97c2e58ae10fb2 0x1ba417e81e9039e 0x365c56e824305e6 0xa14145883d0d32)) (q (w 0x3ec0798b9f057a 0x7fc42542fd9b2a 0x1ba41358a351306 0x1a666ae87d284d7) (w 0x1dcc6aa8c2f819e 0x18b41358c918c5a 0xe240c181d10bf2 0x3524674817a84d7)))))) (q (q (q (q (q (w 0x33c43983410686 0x25c463384a890e7 0x33a4109881699d3 0x44437489828427) (w 0x5fc1098b0b10a2 0x6242ae862d10e6 0x139c57084cd04d6 0x2e7c15e80d30712)) (q (w 0x17e4014801f01f6 0xd34068838505fa 0xa141458d9501e6 0xd1200fc34b12ee) (w 0x15340a642139502 0x2b0c041814f0dba 0x1ba44278773114a 0x1b3c543834f01a2))) (q (q (w 0xa14145888b1b1e 0x3462fc80f301a6 0x9ae44e87711001 0x1334420865903a6) (w 0x2b8425285050a12 0xd163b986e9050a 0x1cc636884b0299 0xd140c481f10dd2)) (q (w 0x3442fc80d30ee6 0xa146ca82fd003e 0x30c44f643458d9e 0x15363f487ef0fd6) (w 0x17fc3ab8ab70fa1 0x15343ec83e7106e 0xd0c6c7814f0ee6 0x1ba4561454d9366)))) (q (q (q (w 0x1b0c4f387b68abb 0x13a42a686e90e6a 0x2b842758345099e 0x34c14284a501a2) (w 0xa407d80f3057a 0x34600f82fd1b2a 0x11a20aec15d0d51 0xf741ea8399069e)) (q (w 0xa45cf87d3104e 0x12a4079862d003e 0xd166ca80fb01a2 0x123a2a6c8ed0fbd) (w 0x34c37489b31922 0xbf46ca80fb01e6 0x10da1a2c34501a2 0x1dc361811d013a))) (q (q (w 0x274c39a88fd1306 0x10ac50f409d8c02 0x7c2fc87dd1422 0x3ec2548345099a) (w 0x1f4a1a2c0d11b2a 0xd1404ec7c5013a 0x18b400580d305da 0x365407d80f301a2)) (q (w 0x48a1a2c2fd0ee6 0x1aa65378a3f090e 0x34c176809d0fb9 0x1dcc31680fb0016) (w 0x133c0c486a901e6 0xd1427484e70a0a 0xa2c17e801f01a2 0x365401482bd050a))))) (q (q (q (q (w 0x2761258960803f 0x28a42ae890b0f6d 0x7c079862d01a3 0x34c6ca8b9f0052) (w 0xbf4634877285fb 0x7c6ca8b9f057a 0xd16456834085fb 0x55a2aec48f02ad)) (q (w 0x1aa63b987d31aba 0xd1407980fb1366 0xbf61428d9505fa 0x624601843f163d) (w 0x5d409188af017e 0xa2c4d983410686 0x3ec07982bd050a 0xbf400f8d950052))) (q (q (w 0x34341db8068817f 0x60c0a786dd0862 0xc043b98c0301a2 0xa2c2fd8c6909d2) (w 0x2e7c15e80d3050a 0xbf400f802901e6 0x48e2678d95017e 0x48a1a2c72f0f4d)) (q (w 0x7c514801f115e 0x10c66c587d88247 0x3434200c40112ed 0x3440a786dd087f) (w 0xaf40698c690ee6 0x2fc01480f3173e 0xbf400f81231b2a 0x2fe23186dc803f)))) (q (q (q (w 0x1ba44c180d182c6 0x1f2c0888121019e 0x17ac56841238306 0x33c0a78b6b130a) (w 0x17ae0398d4685fb 0xca17ec0cf05fa 0xce0e8838b021a 0xcc12f82fd0ee5)) (q (w 0x62428485cb085a 0xaf406982850246 0x3392019c01f0006 0x295407f410d83e6) (w 0x2dfc2fd4123949e 0x2d6c3eb41d1869e 0xe2e5ad876885fb 0x142638282fd0fa9))) (q (q (w 0x34c6358b6b1aa9 0x2d143b986e90006 0xa14145803312a6 0xce15e801f021a) (w 0x2412086cda10fa9 0x22ba3e5c3d90986 0x1dcc00f82bd0cbe 0x8e40e78c028fa3)) (q (w 0xa14570880f11c2 0x7c0f98033057a 0x2fea11cc7730fa2 0x2c2c09d830b077a) (w 0x2fc51d84850242 0xd0c019801f0b9e 0x18c09147d1829e 0xc090847f0276))))))) (q (q (q (q (q (q (w 0x53c28580bf817e 0x300c28180be8a17 0xa2c3e88ae10a16 0xd0c019801f050a) (w 0x53c1a18b6b029e 0x48c1a581d0817f 0x8e410f85cf0006 0x55a0e8c28b003e)) (q (w 0x34c6aa450b8c16 0xcc24780bf0472 0x325c3d2403383a2 0x2fe3df875f0f86) (w 0x7463fc824b0f65 0x7c001828b18d5 0x30943f1401f8066 0x369c45740339256))) (q (q (w 0x1f641258d068473 0x129424787dd0fae 0x203e49a88928fa3 0x1bdc3e885f903f2) (w 0xb145dd84dd0a36 0x123c3b985b309d6 0x2b8400f8285094a 0x238460141f9850a)) (q (w 0x7e40f980850762 0x1ac4580818883f3 0xec614281f3010a 0xa1416289530369) (w 0x13764868003003e 0x7e614281f90762 0x35da1d8c28509b9 0xf743748163174e)))) (q (q (q (w 0x96c428858d0802 0x2b5446d8b43170a 0xa2c48683b103e6 0x2eea1d8c01f050a) (w 0x1006142865f035a 0x1ca426ec01f0589 0x22ea32fc01f0b67 0x1e9c3b9808312b2)) (q (w 0x146c32c8695017e 0x7c06887730dd2 0x1f745bb8658817f 0x4443b9807314d2) (w 0x2fc1a1830b029e 0x35440f781f90bf2 0x2fe1d884010cbe 0xa140c4890d0b65))) (q (q (w 0x2aa416240d1803e 0x7c5a18c1b017e 0x2fe5e981830516 0x2fc4668bd31ba5) (w 0x8644398b82817f 0x3c0c182850682 0x1dca05fc0bf17a6 0x34c00f88cf1aaa)) (q (w 0x24c4007862d19f2 0x2fc1428189189e 0x89c61b8008817f 0x22cc1618a090c32) (w 0x1be205fc0bf0bf2 0x11b43038343029e 0x7e62fc85f103df 0x17e416081ef1295))))) (q (q (q (q (w 0x8664958a8c83df 0x1ac495881f0295 0x2f621d8c97d010a 0x2ac05182ab0bd2) (w 0xa1c6a982c302f6 0x24ac44b40ab8012 0xd2c1da83af13ca 0x6b40d582430c0e)) (q (w 0x23041a081ef046a 0x7e42a08c4f0312 0x12c09e8ad68803 0x2b8c49a83950952) (w 0x17e42f782a9099a 0x4d4083817a8097 0xb0c02585e90556 0x11b41ca82188097))) (q (q (w 0x15a4025894b099a 0x53c30385f90802 0x8c405581ad0486 0xd040f781ab1182) (w 0x150462781890686 0x24ac4e0410783f2 0x252c266846d072a 0x12e0a785f90096)) (q (w 0x19640698bed0f7d 0xd2c1d782c313ca 0x34a42c28569054e 0x8d405581070096) (w 0x7bc0d581ad0462 0xd0c1a0814f1182 0x313c30385f90312 0x12e3ed8bd303f2)))) (q (q (q (w 0x2ae3d18c3d0edd 0x1d2c083c0db0295 0x7be25387c5026b 0x189c38386ab16cd) (w 0x8c42b685f70e6a 0x12c3ed88cf0486 0xa9c6098341099a 0xb0c59882711182)) (q (w 0x1f4c5e985f9058a 0x17dc31389448097 0x1f4c3ed88cf0faa 0x209a0fcc2610486) (w 0x1f4c3ec83f5091e 0x6fa10cc14f04c2 0x17e42d784410216 0xd0402581f90432))) (q (q (w 0x7e6085804a837f 0x24ac35189d5188d 0x1f6c28a8bcd18ce 0x1e4a10cc4eb0fa6) (w 0x18ac31382fb1af2 0x44438c86d70da2 0x1a462d813d1256 0x140c234834f0df6)) (q (w 0x17b4247821910fe 0x13a427585270a66 0xa449481d311be 0x3fc62e8cbf173e) (w 0x1f4c5e980bf0bf2 0x9841218c89030a 0x31ec15282a704e2 0x53c02581f902f6)))))) (q (q (q (q (q (w 0x11040df81ad1766 0x3342025c3430096 0x12e0258bd3017e 0x6243b9810f0ab9) (w 0x33c354410f8096 0x3732087c10f0096 0x43a0dfc7750c5a 0x1f4c28587d91686)) (q (w 0x276a087c04b0ee6 0x7e606982c304e2 0x1f4c10ccd6502ad 0x43e0258773021e) (w 0x33c3e982190ee5 0x1f4c45081568433 0x12c3b9821902af 0x20ac30387988803))) (q (q (w 0x12c6b144418ef2 0x327a087c401021e 0xdf427c440187ce 0x240c4c2846889f3) (w 0x142e67089af085a 0x149e0858c650f95 0x17ea299c027046a 0x309a2aec8c50096)) (q (w 0x2d622b6cc6b15b6 0x25c458545b38886 0xa461383db0b0a 0x7cc15380090612) (w 0x20f4120823f1a52 0x8fc45685cf1516 0x252c0998c508bd3 0x18662e78bf3116e)))) (q (q (q (w 0x1ffc1eb8585176d 0x2c2c1d78bfa8cbf 0xa9c184865f12e2 0x7d45d4823f115a) (w 0x275232fc5cf16fa 0x133c3c68a3317d6 0x365c121825d1b52 0x3112354c785047e)) (q (w 0xb141618bd30342 0x68415385a88d57 0x23416282c31826 0x6240d08bbe8b53) (w 0x1b465ac88348d63 0xd0c3688c790a65 0x304411a8d670b62 0x23401382bd035a))) (q (q (w 0x1f2c01485268a67 0x149c0108cda8a4f 0x14cc16080ad0686 0x13a43758c428a67) (w 0x298408583890a22 0xb045eb80ad0686 0x15742e684cf011a 0x30442d788ac8abb)) (q (w 0x97404685330aba 0x14ce2d487b70682 0xeae1ed83ab07b1 0x15763f1877511e5) (w 0x2f5a2d4c7cf12bd 0x361a368c3411aea 0x1e546e646fb80e6 0x1d8403981068e53))))) (q (q (q (q (w 0x265c39441078e7e 0x14ce2998dd28f9f 0x1f460a784751b99 0x14ca40fcd930f7d) (w 0x8cc65f482b9052 0x322428885270dd6 0x304c60883890216 0xd0c2d78a610682)) (q (w 0x149e53884cf1ac6 0x17cc55187fd07a5 0x358c5eb84df0b92 0x20de53884cf06ca) (w 0x229408381171a05 0x206c3e786fb0cea 0x29f43e9814f11a6 0x62c1a08d49106e))) (q (q (w 0x29c45eb8c0d099e 0x1bee1a18d630ee6 0x21ac0ee8a710f79 0x11d440d8b6d00e6) (w 0x53c37d87930f72 0x20ac19687730686 0x11d629987d90c16 0xe244ca84cf16c1)) (q (w 0x16bc5308c131822 0x2f5a37dcbd30312 0x622293c1ad0a4e 0x1bec29387b99a4a) (w 0xcb423a8a7117a6 0xd2c1cc44759056 0x25da293c9f9154a 0x136426487f50722)))) (q (q (q (w 0xd4c4af864d0dbe 0x34c11a83d907ae 0x16c41618341024e 0x1fbc0c58bb91a3e) (w 0x2772093c81b0ede 0x59409382c1054e 0x1e8c6b3881b0ede 0x49e24788d30eae)) (q (w 0x2cc416080ad0ad9 0x2b62478127035a 0x21e4116818b0da1 0x5d403980ab0c9e) (w 0x1dcc1a1824d029e 0x11d4247881f015a 0x14cc41587d90bfe 0xd0c2ca835c815b))) (q (q (w 0x17f43ed4127815a 0x49e09381658fba 0x34c1a1814f1aa9 0x2ad2093c127058a) (w 0xa9c6158ce10b0e 0x2352143c2bd050e 0x42c07fc0ff0886 0x14a4553410b9266)) (q (w 0x1c044847587ae 0x16c44998a030216 0x282c4e6802719c2 0xd042fd82870586) (w 0x1622085c8550686 0x124c46b83b909be 0x8c4e7881b174a 0xffc4ff84c5038a)))))))) (q (q (q (q (q (q (q (w 0x41e61e8106838b 0xa1e1168675114a 0x1ca4143806b08e9 0x1a4c6b78a7d0b12) (w 0x5dc0ba89c51336 0x1dcc12181c5029e 0x23341ff818b0bf6 0x1cf20e2c10b011a)) (q (w 0x1a4c1e983af0a52 0xffc0e28d170b1a 0x49c085808d119a 0x42e05687730bf6) (w 0x49e0da8d6f13e5 0x41e0a581070f29 0x42a0dac8cd0119 0x864085c0ad1262))) (q (q (w 0x2b3444541c5815a 0x3fa10cc3ff098a 0x11ac161870101f6 0x17cc2168949054e) (w 0x33c2fd8ca10b06 0xffc444888b0682 0x1f144c0874a81ff 0x1f5a028c05107fe)) (q (w 0xe343cb80730a3e 0x1dcc004805107ae 0x2245f0405187fe 0x15041218051000e) (w 0x28ac1b383630b1e 0x3fc1a5873d0706 0xffc4448219029e 0x2b40858a71038a)))) (q (q (q (w 0x7e44c140518f6e 0x2b446080508113 0x1446c7810e80a3 0x2b605f88ae80a3) (w 0x42e6ea80ff80a2 0xd041188d5f0609 0x1aac06880d30582 0xd0c0a7810b17a6)) (q (w 0x2fc07f81b5091e 0x31c463540bf80a2 0xb040d583410462 0xafa00fc6ab003e) (w 0x2fcc47f82330bd2 0xd0412e8c450312 0x2342bc85cf16fa 0x14400f808d1032))) (q (q (w 0x232068c0bf1b1e 0x3fe05f8d8f1052 0x1ed2085cd6315bd 0x27143e8874701b6) (w 0x2ee42e584df0986 0x234c3b9818b0216 0x113c06888af0686 0x14405f8d8f01fe)) (q (w 0x34626e82c0817f 0x2fe02880ff017e 0xb0c0c580d31b99 0xd0414282430582) (w 0x1dcc4988b430312 0x230405f8051029e 0x1eaa028c343017e 0x2fe37487ad117e))))) (q (q (q (q (w 0xd4207fc18717ed 0x69c068410b9206 0x7161258d6a836b 0x1ba2093c1a7024d) (w 0x173c2f7410f821e 0xa1e3dd86e883f3 0x2e8a1b1c5cd178d 0x54461143b98ba2)) (q (w 0xf4e3018a5c82a3 0x2c2216c60d195d 0x17f44bd40b18c0e 0xfa630583e888eb) (w 0x1192214c5cf0851 0x129410c44658c12 0x124e2e68a1a8433 0x223a261c159156d))) (q (q (w 0x173c48344dd8c06 0x14ce3068c3a8a3f 0x2afa2b6c4331b49 0x183c37c45958c1e) (w 0x125e2af84968bd3 0xcf22afc6a90f15 0x1a54301c3330dd2 0x1392304c14b0c92)) (q (w 0x16ca306c5050352 0x16f405845b38052 0x183e2e687028163 0x250a349c6051529) (w 0x17f404a46a9830e 0x1bee2e6891e812b 0x31da381c5cd1b01 0x173c62047298b9a)))) (q (q (q (w 0x125e2de84968f6b 0x2a6a3ddc4a513c5 0x68a3dec11d0072 0x2aec1eb41a3810e) (w 0xc7c59647cf8ffe 0x2340258dd2863f 0x169a3e8c7db10ba 0x1ffe3e2874b01b6)) (q (w 0x128c0bb814f00a2 0x20660b287d1011a 0xf04414888117f1 0x207e40c87d100a2) (w 0x1f42415c0d317c9 0x19c432748379162 0x2d44338c773020e 0x6241a088c10486))) (q (q (w 0x53c6c28931106e 0x20643e8817502ee 0x20ac1604837903e 0x12fc661482b8586) (w 0x53c33887011056 0x207c3e8817502ee 0x160c12187730b9e 0x206441b8ca10682)) (q (w 0x23044988b430312 0x53c3ff46719052 0x19c404684a302ee 0x14403a80510fa2) (w 0x19c65808772811b 0x1d8a046c08d0685 0x36243ea47d182a6 0x6223ffc7c50fb2)))))) (q (q (q (q (q (w 0x62c068481994b2 0x1dcc121822d181a 0x61c0468bd30682 0xf9c261481f8306) (w 0x1443f388d30eae 0x1ffa261c5ff0c16 0x14440f86750d6e 0x14240fc4d10866)) (q (w 0x166c134482b87ce 0x173c67c8c5f0396 0x166e04680d10682 0x20de26887b90119) (w 0x8b2425c185183d 0x68426b87730aea 0x20dc0c28bd70316 0x1acc44e86df0b36))) (q (q (w 0x234c4158b630d72 0x15d602883590866 0x6843b987750459 0x22744578bd70316) (w 0xf046128b630d72 0x1ee40c2810f00a2 0x15d4046860b09a2 0x130e40f84c30aeb)) (q (w 0x2e434482e90205 0x16e02e805b0c72 0x1dca02ec5ff0fb9 0x62411682e98342) (w 0x193c43c8bd70316 0x53c219814b0b36 0x1f7c4578b288d13 0x2f5c12682e88d67)))) (q (q (q (w 0x2ca43a780db0d12 0x1aca2cdc4330b36 0x182c2cd88d3021e 0x2b4c538459b8312) (w 0x265427484cf0fa6 0x34946b18c131822 0xf042cd81850b5e 0x166e305808d00a2)) (q (w 0x176261805d0686 0x1a2645b8c33139d 0x8b433a88a50291 0x34445b818b0222) (w 0x1f4a359c14f011a 0x234c08346b98c16 0x8b433a88a50d72 0x8443598bd70316))) (q (q (w 0x2f4c1a087730486 0x53c0c384330256 0x40a02ec05d0542 0x45c18c82f7052e) (w 0xeb205dc0bb01b6 0x1e8c06886310316 0x23c016805b0176 0x18fc31a88790122)) (q (w 0x1934327835b10f6 0x31240a5871d0c96 0x234c3ab80db07ce 0x53c02e87e70fde) (w 0xccc15684c30542 0x182c04685bd00a2 0x115c0bd402d8bfe 0xb430587c7011a))))) (q (q (q (q (w 0x113c046405b8256 0x16c01687c500bb 0x3054274402d8686 0x238425f894b132a) (w 0x34946088c7b1662 0x1cc0c487730b5e 0x23402883c1065a 0x1d4028405b80d6)) (q (w 0xeb2016c7d9005a 0x1daa048c24304b2 0x206c05dc76f0bfe 0x16bc6088d62820f) (w 0x113c3b0432d811a 0x6240d487670aea 0xcb40288075011a 0x17fc01681750ede))) (q (q (w 0x1743b041a98686 0x1dcc1218cb701b6 0x1cfc0d48bd30682 0xb402888d302ea) (w 0x6a61a1814f0316 0xe8c01b863300c1 0x18dc35b808f078e 0x19d401bc0d701aa)) (q (w 0x2f4c04887730aba 0x90c0e581890406 0x30943a6834100ea 0x123c3b2832d02e2) (w 0x1441e0860b0352 0xd0c0a7818b005a 0x19d401b8cb680c3 0x80c5e980910ee6)))) (q (q (q (w 0xd0412181cb0312 0x123c1f28075065a 0x5c40ba87530fc6 0xd0c0a780610ed6) (w 0xde01680510316 0x18604680d11a71 0x6146928995163d 0x23416280510782)) (q (w 0x123c5388bd7011f 0x23401b80d1021e 0x1d841ac859a8123 0xf9c0a7805d1192) (w 0x1843b5834300b6 0x34401680511036 0x23401b82c501a6 0x24401681070122))) (q (q (w 0xb42d38050805b 0xb0a01bc343029e 0x23401b80d30d1a 0x2dbc1908088806f) (w 0xb43b5879f0ff2 0x16e1a18175029e 0x360a02ecdd71661 0xb43b9867709d6)) (q (w 0x16c62483e7029e 0x1441a18037011a 0x53c016807500ba 0xde02880370686) (w 0x2b7427485311251 0x1760f8884080b7 0x23406881ad1b05 0x1bdc5b287d88113))))))) (q (q (q (q (q (q (w 0x62c016822d0cda 0x1dcc039808909d6 0x23401b80d1035a 0x2261a0824300a2) (w 0xdc046801f0919 0x2f4c606401f8112 0x2344258d250312 0xbcc5e98688806f)) (q (w 0x2ee40e585af0312 0x206c1a0803701a2 0x22ba044c08d003e 0x6b46a485f1096e) (w 0x3441a185cf0396 0x246044801f011a 0x90c01680731b71 0x9a2083c18b0ee6))) (q (q (w 0x244425810700c2 0x23c25d8a7080c3 0x2f4c0d683430312 0x7c048884b00c2) (w 0x62200fc3410112 0x6b40258a71011e 0xdc425801f17a6 0xde0168dd30682)) (q (w 0xde01b801f0159 0x18604680d10da1 0x16a044c02d1ba5 0x17ec5958b9f0052) (w 0x6b463d8b3101a2 0x348c2e5405b811a 0xdc6b388fb054e 0x22400f804b00b6)))) (q (q (q (w 0x23e04680d10582 0xd0c0a780d30be9 0xdc0168d1f0586 0x7c025805b011e) (w 0x1441e08089011a 0x34c6918c2a80b7 0x2346b3818511fa 0x14403a8037005a)) (q (w 0xdc6b18bba8113 0xde046808901a2 0x6840c48c591011 0xdc0f986ab17a6) (w 0x34400f834300b6 0xde616808d0112 0xefc23683b10fa5 0x14bc4be8123008a))) (q (q (w 0x265427484cf0a46 0x17ec1a18407029e 0xb1406980610096 0xb404680510782) (w 0x16c0038003003e 0x6b46e9401f806e 0x7e0168037003e 0x7c04680cf02ad)) (q (w 0x142016c01f14e6 0x234143814f06f6 0xb41a182610ee6 0x36ec1624037803e) (w 0x9843b98073006e 0xd0c04682870486 0x7e1a0801f005a 0x372a016c80b0fb5))))) (q (q (q (q (w 0x252c0c44037926e 0xde01b8b908097 0x14649b8c730479 0x16e0a781390db9) (w 0x1863a580d90f05 0x4a40928047027d 0x1d0c17287a0808f 0x6cc0e5871a8113)) (q (w 0x2c340e78b18811b 0x24616c87da811f 0x2102056c9d10f2d 0x190a028c5f900a2) (w 0x134094410781b2 0x14003808a809b 0x5841f289c0821f 0x53c09d81628247))) (q (q (w 0x4a66db877a824b 0x1e2c3d782d30fed 0x55e16983d28277 0x23943ad832b0f45) (w 0x114026813c82e3 0x11e0238138808b 0xc2026c3590869 0x2a3a018c62d1362)) (q (w 0x211c00441a187fe 0x1ff456c41a99aa6 0x81433441b38856 0xbdc17a803f03e3) (w 0xbce12f8bb484d3 0x9140ea83131595 0xcb62d089d68643 0xd6e2c485e71371)))) (q (q (q (w 0x1e9c3db8dc70f2d 0x24e43f9437b8f06 0x1ec21d1c7ad0f12 0x1ba43d787ab158a) (w 0xec626d87c4875b 0xc54329873b0679 0x1964315869b02aa 0xcf637487630f4e)) (q (w 0x1dcc04186c10159 0x213c4528a7f067a 0xcf66c787970dd2 0x1f543ed835913d5) (w 0x2294502877e877f 0xf9e4c1884f01d2 0xcf2203c1dd14a1 0x7c6cd433d8d9e))) (q (q (w 0x2eb221ac8a50f06 0x1e0c00f87a702b6 0x1d2c21a84a50f6e 0x10d625187c509b6) (w 0x1236374827d0d39 0x12de3a582d10f4d 0x128c3e28629091a 0x1e5c19e881b086a)) (q (w 0x1c10d8068886b 0xd3c0648047027e 0x12d45ed40698b72 0xcf421a81730bf2) (w 0x4fe6d18b408193 0x12d42f880690bdd 0xcf421a81730bf2 0x86e0af87a680d3)))))) (q (q (q (q (q (w 0x10d40c380c70191 0x118c03440c9867a 0x1dca034c4350192 0x1d2408640c997be) (w 0x14140e680d10f8a 0xec408687c4867b 0x128c36786e908c6 0x25dc2ad84ce821b)) (q (w 0x117c252810d13de 0x1b3c3748463067a 0x12d42f884a300d2 0x298c0c48d8f0bf2) (w 0x1f62086c069096a 0x139c35b83530802 0x2c6437481cf109e 0x13340358c81034a))) (q (q (w 0x17e40fa80371b96 0x34c10d85ba867b 0x366c452806918fa 0x133440788408763) (w 0xcf43b985f90762 0x1a40c484a51b1e 0xec603484b50f6a 0x1ebc374877114b5)) (q (w 0xec400f87b48803 0x35b21d8c069096a 0x22743ec87a70496 0xcf437486590ee6) (w 0x12940348d8f0312 0x19621d8c3b103a6 0x1d240398b3b1052 0xd0c3b9814f02ee)))) (q (q (q (w 0x62419e83b1003e 0x128c0868069094a 0x9ac3b9433d9b1e 0x7d446586e90cb2) (w 0x6144a5830703a6 0x1a42fc84b5067a 0xefc64587d684d7 0x27bc183c7d90f8a)) (q (w 0x15a40c2834b0a2a 0x133c2fc85f1157a 0x129437487350dbe 0x9ac6c784a300d2) (w 0x260a19ec4b5021a 0x4440a783b19052 0x234c43a87490686 0xcf400f8abd1296))) (q (q (w 0x1a42fc84b504d6 0x12a135c4a3021a 0xcf62fc84b51262 0x1a419e88c10e45) (w 0x1b2a19ec5f904d6 0x8243e287830436 0x1a418482270222 0x1ba442788a50bf2)) (q (w 0x353a104c4a3067a 0xbf42d387d51396 0x1c1437484cf0436 0x9c402587b71b6a) (w 0x17bc2cf84a50412 0x9ac19e85f9096a 0x2c243a542098946 0x89e37487a70fb6))))) (q (q (q (q (w 0x1ba428d87150412 0x17e42f7859f067a 0x9ac5e1810d096a 0x1a410985f9096a) (w 0x4364578069896a 0x17ea104c06914e1 0x197431d421380d2 0xa6c01780bd06c2)) (q (w 0x18fc08181050846 0x52c448864d013e 0x4431f8104805f 0x29dc0a5802f0c9a) (w 0x186a008c2d901b2 0xb241678af71a26 0x2f60718cb2805f 0x38e0e481bd09a9))) (q (q (w 0x40e5e283b5135d 0x4160a780f516d5 0x1e6a135c34f13e9 0x1e2214dc79d0992) (w 0x77441f433d9736 0xefe35b83ca86c3 0x124a1e5c66b03cd 0x108e2e68555144a)) (q (w 0x2d345e281cb1919 0x12360af87ae886b 0x124e0af8bdd0e89 0x8fa261c70310d9) (w 0x7c3d344db981e 0xb0443f8c548a2b 0x7c0ae452381a2 0x14c62758a9c8a5f)))) (q (q (q (w 0x2cba2aec0871935 0x1d9a2b4c24900e6 0x133a195c7ef0656 0x149a2bac9f11452) (w 0xc0da80d11452 0x15042bd8400836b 0x1bdc11581d30a72 0x146c03585d1113a)) (q (w 0x1ddc1ec873d0cb2 0xd2c1b383870ee6 0x143c28684d30346 0x133400f86e9036a) (w 0xeac25e41a389d6 0x28a45cf81ab0056 0x1ba42b441b581a2 0x1ba432c815f003e))) (q (q (w 0x2f7c1b3c773003e 0x68c0da8be10a26 0x68e00185150aea 0x14540d1808706cd) (w 0x7c5b541a39452 0xe1e56d8d0c836b 0x1f6a200c50912d1 0x1ba420087dd0b42)) (q (w 0xafc13885b7003e 0x242c1378029030a 0x157411f80d103d2 0x7c04381ab1022) (w 0x15a215fc5750006 0x14543b986e90436 0x7c37482bf0cb2 0x12f641387d2857f))))))))) (q (q (q (q (q (q (q (q (w 0x6d432c85690a29 0x7c37482bf07fe 0x14262b4865889a7 0x340a286c01f0dd2) (w 0x213c452830b0222 0x1b02287c01f0dd2 0x143c0da84938926 0xebc1cc85d10a5a)) (q (w 0x1dcc26989df0b12 0xafc0d18003003e 0xa463482c68347 0x21c0d5855d1216) (w 0x14520d1c0030346 0x339c3ec42bf86ce 0x1ba442788770922 0x28243e98285003e))) (q (q (w 0xafc04381ab047e 0x68e0d184a5036a 0xc0d18b810311 0x1f4a15fc0870356) (w 0xd9e5d3817108aa 0xafe0d188fb057d 0xa9c00f887f17cd 0x6ac6ac82c1054a)) (q (w 0x14541b381a3057e 0x68c297823f0486 0x148a1b3c0870356 0xb0415383670b9a) (w 0x21c4948005057e 0x332400181ab0346 0x26743ee42bf8356 0x3c1d58a5486cf)))) (q (q (q (w 0x33240158023057e 0x2bdc66f8d988047 0x68c3cb445595f2 0x5a60b4847a89a7) (w 0x10dc20f824b145a 0xfa441386f907de 0x2ee2287c24b0a36 0x34c16281a7167a)) (q (w 0x282437486c50a1e 0x1f1400f8d9b0fb2 0x68c28a87d30ee6 0x1d4a0d3c4d3057e) (w 0x1a6c356872f08aa 0x13f455844558cb2 0x148e36284368a1f 0x109e00189e9084d))) (q (q (w 0x362a218c7770861 0x10c2293c7d90496 0x1ba41ee8adb057e 0x145455884eb003e) (w 0x25e2218c50f084e 0x16f40a38cf301a6 0x1f742e684888a5b 0x1bc4353852d191e)) (q (w 0xc4c2a083a70aa2 0x1c142698a5f0af6 0xa74452869b0dee 0x196428d8969146e) (w 0x140c12586ad1b36 0x27c42678517098e 0x57415f87730a4e 0x109c28a81b10046))))) (q (q (q (q (w 0x1ba42878ab109d6 0x122628787d9003e 0x12242528aab12ed 0xdb44f884cf0862) (w 0x24a429a89e086db 0x6ac40888c5108a 0x10c62528003010e 0x1dcc00f80d30bd5)) (q (w 0x11644fb44898862 0x115412185070f76 0x2294005831714be 0x1ba432c869b1b36) (w 0x2a8c1d7840c88ab 0x277c002845f12ee 0x7c22a87dd15b6 0x14543e2836d094a))) (q (q (w 0x1224218877308c6 0x10343ca85ea881b 0x10c43b98463003e 0x53c1c386dc881b) (w 0x118c252801f081a 0x249a1c3c1a3089e 0x49c162440d8042 0xe1c15f836d081a)) (q (w 0x229411181ee824f 0x1f741b3884f133e 0xa4443f894b0f2e 0x145400f86e911ee) (w 0xafc3b981a3000a 0x17e41c380230a5e 0x49e0938a0904e2 0x49c07d898712e9)))) (q (q (q (w 0xfe45274127800a 0x16042e54291824e 0x1f9c2438d0f0be6 0x9240b3899d0eca) (w 0x14bc41383fd0f32 0x145415f80230ee6 0x49c1ee82910346 0x49e1c3801f0dd2)) (q (w 0x69a0b3c69b1691 0xdb40938387084e 0x14bc22b8022824f 0x1eba011c387024e) (w 0x251a093c7a90922 0x18045c941a78006 0x1282148c6e90c0e 0x8ea15fc003010a))) (q (q (w 0xd9e0d581e904b6 0x25aa1b6c01f0d81 0x6bc6674387830a 0x33c4262440d968e) (w 0x1bac2c38dae884f 0xdaa218c36914fa 0x1bac5998a9f004e 0xda41d5835086d7)) (q (w 0xda411b890a8757 0x1bc66f44558dd6 0x1a8a037c14b028e 0x342222cc5710ae6) (w 0x31cc629448795f2 0x312a244c5d103ea 0x3644ad44a1849a 0x91c1708a36898f)))))) (q (q (q (q (q (w 0x299430c834285c3 0x134e00f81f50772 0xada1d3c3a71075 0x1a1c06c898305e2) (w 0x8c439845078cb2 0x9c010883c8a1f 0xf8e1f184768043 0x149e0fa85d1137d)) (q (w 0x2efa296c75d0e05 0x14fa297c183039a 0x14e62fc823d07a2 0x14fe1ed80571215) (w 0x238c4eb829f1909 0x13f4671455d9526 0x60466086f88ad3 0x2bd4232824f07e2))) (q (q (w 0x2c21f8c51b0d2a 0x34522b9c1ab035a 0xf34271452d8a5a 0x139a1e6c9af09fa) (w 0x1a722bac1cf0396 0x1ba44c18c8505e2 0x12144c7459b8666 0x134e2e684d28b6f)) (q (w 0x16720acc1591759 0x184c35082790822 0x154c51386ef0de2 0x5c10681c70ae2) (w 0x8bc5228379007a 0x1b8432c889d17fe 0xe844b487050bee 0x51a13cc4c90a42)))) (q (q (q (w 0x57c4ce43a18f7a 0x774139441184ae 0x1d54067875284e7 0x18043ab86070c16) (w 0x16e603a877e8aa7 0xf5446288170815 0x7d465c823509c2 0x1a4254440b899a)) (q (w 0x134c292840b1452 0x2bfc0fa81331636 0x318c0fc8ba90ab6 0x7e613083430b9e) (w 0x7c3e288cf07cd 0x4442d78343029e 0x9842e782a70612 0xf9e12e818903f2))) (q (q (w 0xf9c0bb87490761 0x9841a1814f003e 0xa9c18481110b5e 0x173c12e818903f2) (w 0x213c322855e8763 0xec432f8069119e 0xc2411982310222 0xa9c29389bf0b5e)) (q (w 0x6241a1814f03f2 0x1f142e7826104ba 0x3fa0fcc341003e 0x7e600f81f903d2) (w 0x1dcc3058b4b037d 0x1e2c46e849a837f 0x6fe3b981bf00e6 0x1f621d8c5530e99))))) (q (q (q (q (w 0x249407f43e78942 0x6fc37c40ff803e 0x15d443a87d304e2 0x11a40bd83810266) (w 0x1d2423680cf097e 0xd040e9842f03f2 0xd0c0a780ff0312 0x16bc00f85cf14ca)) (q (w 0x6244538340837f 0xd0207fc0ff037e 0x7e407f81851a92 0x3fe06781bf18c6) (w 0xd0c0a781d307cd 0x1dcc2e78a6314ca 0x7e43a480cf003e 0x24ea07fc0ff003e))) (q (q (w 0x1d3a0dfc6731226 0x6fc651819505b2 0x7c509807311e6 0x74c3128b14837f) (w 0x6540a586430c9a 0x173c0df87828703 0x1dcc3a48343029e 0x6fe00f80ff03f2)) (q (w 0x46039801111b1 0x1c62205c01f0f05 0x443ed442f8c0e 0x1f4c3a58d651586) (w 0x1f140bd87730256 0x102c0df84d103f2 0x1f1431480ff029e 0xd0c2e782130816)))) (q (q (q (w 0x7e411c83428023 0x182c59b40118022 0x1dcc22080cf1ad6 0x4ae3b98c4b01ff) (w 0x29020dfc60b0521 0x36a453241f9889a 0x29e2109c01f0b9e 0x1ba407f87990c02)) (q (w 0x3fe3eb81dd043e 0x8e613f82751239 0xae415b818d0326 0x1e3c2ff878a8523) (w 0x1ba2220c6e9003e 0x189414842138426 0x1d2a226c14b0c9a 0x934507446981b2))) (q (q (w 0x126e03987f90fde 0x84e0e98213172d 0x7c3c586050f19 0x2c6c57544a18dd2) (w 0x15e428f85cf17e6 0x74c374801f0426 0xfb469b83488427 0x4bc098805f083e)) (q (w 0x2e408980a1065e 0x60432b891d0d22 0x1ba41998a770596 0x19342ff81d703ba) (w 0x191c4798193031a 0x52c32786350c96 0xa4202fc07301b2 0x1934312805f055e))))))) (q (q (q (q (q (q (w 0x364039814b11e6 0x5d43a1875b132e 0x325407f8d6b02ee 0x774374801f0426) (w 0x17e150814f0fae 0x1de403982d90899 0x3fc0bb82870e86 0x1f5c0ee821f0dd2)) (q (w 0x28602f82a1029e 0x193431282910fad 0xa840a780730296 0x12ac61a804a8173) (w 0x22dc1a0861104ca 0x5942ea85cf17e6 0x15bc15081d30666 0x2845a182d90202))) (q (q (w 0xb2c32b86e900be 0x2e416a87d703ae 0x1f7c30087ee8173 0x33845c689be8203) (w 0x62c0ca810109fa 0x90c13288f30312 0x2e406782870682 0xa840a781d31686)) (q (w 0x1cc37480a100be 0x1b9414b86388173 0x38c67f82bb0227 0x12543ef854d1696) (w 0x87c00f8291099e 0x18942b787d703ae 0xa8414385bd0dbe 0x4be374805f019e)))) (q (q (q (w 0xaec0e4811319fd 0x1fbc0ca8d610992 0x7c2678291092a 0x15bc3eb81d7043e) (w 0x1ba402f80cf0b7a 0x1b7c312812f0c02 0x1d5c2fe87548227 0x4be37488cd02ee)) (q (w 0x23ba098c1770e95 0x133c2c18131148e 0xd0413281891b56 0x4bc2e783811686) (w 0x52c32680b90226 0x74c10f801f00e6 0x28402f82a1029e 0x133c24a40a18dd2))) (q (q (w 0x22c400840b9803e 0x1e342fe878f0b9e 0x44e374801f050e 0x1e1446886011b61) (w 0x1ba400f877b0226 0x72622b87568227 0x180458e4213919a 0x5ea109c8cd0426)) (q (w 0x36ac09985610896 0xd0413281890096 0x173c45b8bf31686 0x36409882130dd2) (w 0x44c05080e90f8a 0x1f5c0ee82a100be 0x1d0a099c6e903a6 0x36409980ff02ee))))) (q (q (q (q (w 0x17c08986e90142 0x17e3eb81dd0542 0x1f82050c3b10dd1 0x201c6b040ff837e) (w 0x18043c74113907e 0x4ce374801f0f0a 0x4040998cfb0225 0x23340c482a719c2)) (q (w 0x1ba413182650486 0x1e5c53f82fa8227 0x17ec337887b0b9e 0x28400789b102f7) (w 0x33c468821f01b2 0x9c440086e9003e 0x17c07f81130486 0x160c631812a8143))) (q (q (w 0xd0c0a784cf148e 0x6241538243003e 0x23bc374826504c6 0x23440508683032a) (w 0x7c07f8113019e 0x90c138805f043e 0x11843a440a18dd2 0x3fe374801f03f2)) (q (w 0x1a4121817b0455 0x9c403986e902ea 0x1ba4050805f0686 0x1e3c2fe878c8227) (w 0x4bc62580d90257 0x1ba400f814f050e 0x284089817b8686 0x286121805f0dd2)))) (q (q (q (w 0xa840a784691895 0x123c220811391a6 0x284121805f0dd2 0x7c6ba828c837f) (w 0xa36050821f0dd2 0x90c37481130941 0x1ba41468011089e 0x1a640df80a100be)) (q (w 0x102c37440a18142 0x6fe1a086e88227 0x7c09540a18142 0x84c3e2412b8dd2) (w 0xc44798a9b01b2 0x229403981330dd2 0x6fc121883f0cea 0x4ce099805f032a))) (q (q (w 0x40205cc0b90dd1 0x87c46680b90266 0x65403981068173 0x53c143812f0256) (w 0x4041a386e88203 0x1f52080c05f0172 0x1ba400f84cf092a 0x4060b2821f0202)) (q (w 0x5ea083c3ff07ad 0x2e402f81010486 0x1d2462540b98dd2 0x1624121856112e6) (w 0x22241ff8d17029e 0x1ba402f801f0432 0xdaa080c7b70172 0x7c39c8501099e)))))) (q (q (q (q (q (w 0x20e42dd412b8dd2 0x1cf41a984390d8e 0x1f143a4846b069e 0xffc0a783890256) (w 0x4043db82191112 0x33c10f801f00d2 0x305a080c6e90172 0x4ae289838307fa)) (q (w 0x4be37480cf10d1 0x4ce2e78d850e45 0x404097c12f0171 0x1d2c6c684c68203) (w 0x19d445284610f06 0x1ba400f80730456 0x1584097810100be 0x4060df82430172))) (q (q (w 0x5ee37484c10be1 0x1ba40bd893f1941 0x5ee09781010172 0x84e33a88a50159) (w 0x532146c0730456 0x2b453f814f01fe 0x1cc1158675114a 0x2e4242848100be)) (q (w 0x4cc2c68243025e 0x5ec374821f0142 0xa3207fc1010172 0x3fc262814f02ea) (w 0x4cc0bd858d0486 0x28402f821f0202 0x2e409780690dd2 0x3fe51e8bf28173)))) (q (q (q (w 0x52a080c0b90d31 0x234c39f80d9185a 0x4be374801f0eb2 0x139207fc5cf01fd) (w 0xb7c1a14133942a 0x4cc2828d490b92 0x4ba0a6c6e9003e 0x53c0ba88b9187a)) (q (w 0x8ac33a88a50686 0x17c00f814d00e6 0x3fc05c84cf0486 0x404469821f0142) (w 0x20a437483410dd2 0x11a41f340a18172 0x17c374814f02ee 0x2e4050848f0882))) (q (q (w 0x17fc3d1405f8542 0xb5415c40a18f3e 0x29c402f40b9831a 0xb2c18e865a81ff) (w 0x9f443e892d1186 0x145c51480a114fe 0x36405d84d10b7a 0x21ec38286250172)) (q (w 0x3640a5864b0c9a 0x53c02f80ff00e6 0xa8414386e902ea 0x2ddc24d40a18e96) (w 0x156c4bb40b981b2 0x12fc02f85cd0be2 0xa1c050874b0172 0xbda050c2a1029e))))) (q (q (q (q (w 0x44a05cc31904ee 0x1a45cb40a18142 0x28615082870142 0x2ee050806902c9) (w 0x27f427f8a2b07ed 0x222c6ab898514ea 0x2fe41b1847d090a 0x2ec050821f0aaa)) (q (w 0x3fe02f85cd030e 0x592080c0a11051 0x3fe07f81138142 0x17c05d8a710af1) (w 0x206405dc0a101fe 0x1ba207fc05f0142 0x15e405d81891686 0x14b2050c0a101fe))) (q (q (w 0x284089810104ca 0x1ba4469805f0dd2 0x17c067835c80bf 0x17c34c40a18dd2) (w 0x17e02f88690142 0x20a2050c06b0291 0x17c3b981bf04c2 0x9640df40bb8dd2)) (q (w 0x1ba402f877301ff 0x33c6d48c4f0312 0x1ba402f87730176 0x189467584e88203) (w 0x2ab424f864d06a6 0x5d43e2851114fe 0xd0c2e5844f08be 0x133c0678c4f0b5e)))) (q (q (q (w 0x173c3cb827d00c2 0x234c6c6801f0f06 0x1ba402f87730176 0x3fc0c441018202) (w 0x17c3b98c4f0202 0x2ec06786990dd2 0x2ea07fc2090dd2 0x2ee07f86e9185e)) (q (w 0x2e5c374805f14e5 0x2ee636805f8176 0x31409b83bb1625 0x1b0207fc187023e) (w 0x3fe0a780ff068e 0x1ecc3d6832d0f5d 0x44e62b82aa8203 0x4be02f80831b65))) (q (q (w 0x213a09bc1ed00a1 0x17c47e414d80be 0x5ee106854e82cb 0x1f640dfc4110f2d) (w 0x26c43b142098fba 0x57c0a987a71b1a 0x9665af87f082a7 0x70c13e82c904d1)) (q (w 0x9a602f833e84cb 0x12ba143c05f0e31 0x17c2e2428d80be 0xa8602f85c68523) (w 0x170a165c05f0b81 0x17c2be42d580be 0xbee02f857a85bf 0x12c218cc05f0bb9)))))))) (q (q (q (q (q (q (w 0x17c2ef431d80be 0xcee02f833a865f 0x1be219fc05f0afd 0x17c34e434780be) (w 0xd8e02f86d886bb 0x19621c0c05f0a35 0x17c39a438380be 0xeee02f89688763)) (q (w 0x260a1f3c05f0bed 0x17c57c43ed80be 0xff602f882687ef 0x2692208c05f1059) (w 0x17c5b2444180be 0x113602f89c08897 0x2552235c05f1961 0x17c397447d80be))) (q (q (w 0x126e02f8a30891f 0x242224fc05f1489 0x17c44d44a180be 0x12c602f8a50895f) (w 0x169a1aac05f06a9 0x17c54844bf80be 0x12ce02f84b28983 0x1a92262c05f1229)) (q (w 0x17c03344c780be 0x134e02f863c80cf 0x17d2270c05f1145 0x17c59744ff80be) (w 0x147e02f8a368a37 0x1cca0edc05f03b5 0x17c4b6452580be 0xbe602f82f88a4f)))) (q (q (q (w 0x322a9c05f0e25 0x17c6d0400d80be 0x148602f85208ab7 0x2ba22afc05f1541) (w 0x17c311457580be 0xc7e02f831e8af3 0x321209fc05f027d 0x17c649457b80be)) (q (w 0x15fe02f85da8afb 0xd122d3c05f1045 0x17c1d1434580be 0x170602f891a8747) (w 0x1422170c05f05c1 0x17c203450980be 0x48e02f8122880f 0x121a200c05f0801))) (q (q (w 0x17c25e448780be 0x141e02f8506897b 0xfc22aec05f0ab9 0x17c13c43f180be) (w 0x9ce02f827284f3 0x1e7a02fc05f1aa9 0x77411445c390a6 0x17163cb87d90fae)) (q (w 0xb522e3c6250761 0x168416a45db9816 0x171e2e382ba8bbb 0x2fd22efc3dd0639) (w 0x17ae2f885ef0ac2 0x17be1f384c919b1 0xf9c3768c8b0a39 0x1f5c0e985410beb))))) (q (q (q (q (w 0x110c16245f78a56 0x7f426781ad19ee 0xe0a2fec52b042a 0x31409e45ff913a) (w 0x2d3411885688c03 0x143e28784e48ad3 0x7f2302c52b0ba5 0x1e9c29582151182)) (q (w 0x30142c184e48c0f 0x1a1c1698b348c17 0x18461c187db0f06 0x6b40c586070f2e) (w 0x8540fe84cf0c16 0xdfa303c5f70a56 0x181c27e89af149e 0x133c2b0860b0462))) (q (q (w 0x14ac10a81fd0bee 0x178c2e5437f8c0a 0x115c07e46078c0a 0x17e43038c01088a) (w 0x2fec1a7841d0006 0x17dc0d6800706fe 0x1076295821503fa 0x1e0c303c27d1b7d)) (q (w 0x1f143cb83830d0e 0x17dc0c581ad083a 0x1076295821503fa 0xd0c019814f0979) (w 0x10741b8837f089e 0x14ac2fb84cf0006 0x1864092837a8c33 0xdc412185fd089e)))) (q (q (q (w 0x17dc267841d180a 0x7f402480530006 0x181429585e7042a 0xd0430887a686f7) (w 0x62c0d682310f2e 0x133c1bf837b199e 0x8540fe804f0bee 0x4941a3437b8a56)) (q (w 0x3132092cba70fa6 0x4962da812508a2 0x31c2a584c50fb5 0xd042e78125027a) (w 0x13ac28085831ae2 0x125404684e506e2 0x1c00185f7099e 0x7cc17f804900a6))) (q (q (w 0x159c2b5834f1352 0x854295837b0b9e 0x2274039822e8093 0xb043b9818b0706) (w 0xdec17f81f30092 0x3d43e9404983a6 0x4142fc84b302f2 0x14e18186010bf2)) (q (w 0x21dc02980c10225 0xbfc2b4834f029a 0x35c42c18baf0012 0x133c0ff850f0a02) (w 0x15ac1de85670bee 0x12410085cf1352 0x160c1a082150a56 0x17dc26781ff0a1e)))))) (q (q (q (q (q (w 0x12410085cf0ace 0xf9a024c2150a56 0xd4c3eb88631506 0x1f341a583750866) (w 0x1cc427589df069e 0x7fc1d783d70466 0x17e42b583f9151e 0x14e10a852b0092)) (q (w 0x236069889f1a9d 0x52c32686c30871 0x35c407f8863011a 0x14c26884550e36) (w 0x8cc00482ff099e 0x8040ff835300d6 0x2a3c3e683d713be 0x15ac1a783f9075e))) (q (q (w 0x12410a852b0bf2 0x1d2c06582aa80a7 0x1f4c3d3878313b2 0x6b44dd87c50526) (w 0x68400385e312c6 0xf6c1a983dd0f9e 0x16046508c07009e 0x17e4547858517aa)) (q (w 0x173c0fe82010092 0x236295821500a6 0x31e3ce84110f35 0x10cc3eb841110c5) (w 0x2f540c5808d0c2a 0x2a3c1ed858506a6 0x7f46038003009e 0x17e402985cf0402)))) (q (q (q (w 0x13e02482150a56 0xed42e78a8f0401 0x1240278bfb0ace 0x1262fc852b042a) (w 0x2efa027c17708d1 0x1f52029c5cd0b9e 0x97419f8a3309da 0x2f4c1fa80530486)) (q (w 0xf9c31387d9099e 0x1392046c5cd0fb6 0x133c4888a331ba2 0x1f4a065c18b0b9a) (w 0x32c3b9808d11a6 0xb4c0c5874b0f4e 0x9f41ae82bb05b2 0x1f6c1c186870f06))) (q (q (w 0xa82046c5cf0f2e 0xbf42d1888505c6 0x2f5c160829504e2 0x173400f87a70b9e) (w 0x2ffc19f83770316 0x13b42a3854513d6 0x1b4c3ea89410992 0x1f5c267824311f6)) (q (w 0xf9c37086270fb2 0xec440983bb0e0a 0x3d62e685cf0fb6 0x2ffc0c58bd51851) (w 0x2ec45d987d509da 0x1b843ec87d701ea 0x2342e687db07ce 0x32940c740f581a6))))) (q (q (w 0x15f43ea80390992 0xc440c282711466 0xc845658bd70582 0x62c1dd8705099e) (w 0x1e9c125822b0b8a 0x1f64069808d003e 0x1f5c07a877303ba 0x173c3cb8383113a)) (w 0x13b45ff40f58b9a 0x1ff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,6491079259498211475153160178417674),(7,123160269013145),(8,139102583791803),(15,1581239),(16,1058448728514551943),(17,136903090692231),(22,136349642924089),(23,960732746783178471124440047654),(24,15033966625),(25,131956429406289),(27,75566534713555744942579881),(34,66497782974746539718729867),(35,8117405149934361149586),(36,16846266539),(37,9335178522162168692904),(38,1540287703248683087),(39,1013416029835419671),(40,623994324019996187068288327850),(41,9335183001572271816870),(45,8117432168233254944801),(46,71032730835096759883374730),(47,3154378774),(48,12215058455),(51,9150621010532305518689),(52,16980386015),(55,1752057489169580054),(56,1504258905759932423),(68,9150422813657874776121),(70,9335183041159052574742),(71,1040455770481967273),(72,136343267500057),(74,68727597793372),(78,111225787599529898595065903),(80,157239759601690),(82,66498742309027761852973196),(85,86447494099214436525146126),(86,1288131758478589966),(87,75264266383187136241852620),(88,8486502173637977514081),(89,1040449725315375251),(90,116010692018355),(92,1414162722144362522),(93,287),(94,11437373171306787553299),(95,8634112159971266789426),(97,64383048328715367900954771),(99,8634112156669644849190),(100,128104447197230),(101,626473529124249267665262469159),(103,139104932995265),(104,136901748514982),(113,1612345298024603689),(118,118477903405421912725274630),(120,118207768879242),(122,1139548711078985879),(124,7932924208295196278922),(127,13208413754460539248678),(128,76171182126824892632924220),(129,1121528813870227632),(131,8892344075503846113422),(133,132505379897520),(134,16980385979),(135,13825630351),(138,224852074258438),(142,2139948428184489377798),(145,6510313551),(147,12987588814960280993824),(148,9150449853955188408377),(149,614091105900306089425726202024),(151,43433863675930),(152,123708011454488),(153,8560329705972183736494),(154,1288113062150406158),(155,623994324019996187068288327853),(157,9150666030035837517881),(159,1035945567408742414),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,428),(168,1288077326143430681),(169,33),(171,96718677800160054364004384),(172,157235464577046),(174,123158188458017),(177,123158188490785),(178,2147663886),(179,15975443353523980722208),(180,2515258979331053197700459567472688),(182,118210050842771),(183,53332488495129),(184,1135009371148263485),(189,33853944816841031007215656),(190,160950038866115298091547713542),(192,222104838832168),(199,31131758528153741401669642),(207,6125540257300004097690147737665578),(208,8892344075503845859467),(209,113812004331655),(211,8634008573885799587975),(212,824258249356419210),(217,132506722214088),(218,15033884705),(223,102262970916929),(224,891425031574052344718489616454),(226,72544183090809514660061227),(228,1135044009724444696),(232,9298239982621621100591),(237,1072075721242671580855396352014),(247,10552542026688421429262),(248,32038452901873012317683722),(252,1139543211977138336),(260,138554572750913),(265,1364692952143888398),(268,1139543211977072800),(269,1572897),(270,8707673947492133757067),(275,1693489812219297908),(276,11142342363015744405542),(284,32340795046248860879224838),(300,9150666053128802877545),(306,6368939078482211457508002540953646),(308,1441187618644951072),(309,75264524660122166715080909),(310,1053968769527603264),(313,4612167936026800963631),(316,307042076919425948391274004518),(317,2029376059480614297610),(323,193520556703776),(326,193520556802080),(328,206716307144760),(333,1053968769124950074),(336,206716307046456),(351,8486434621845811880075),(357,206716307144808),(362,1693419988130267192),(367,1657386792527724592),(368,292759817054060569),(371,23623245921),(372,100616656707630),(377,132503433502889),(380,264937304471315608136763785234),(381,1657386792527921200),(382,1666460512773005362),(387,108208011521562439939965007),(391,554663636047065535529906012308),(396,1711436585663037500),(397,792727003308638254),(398,1585320401323032608),(399,14020088509751536082989),(405,9298194926832661831741),(406,563016481458970684),(407,1711436585662906428),(408,37478951172067865624117276),(412,157240564826126),(413,1441187618913452064),(414,1053968768856514614),(415,1657386792259289136),(418,105557143191584),(419,6510313504),(420,222656742391880),(426,3579060206902842753046),(427,13208337187768711700553),(429,9261351021170822717648),(430,30790016974870),(431,1000363755068018761908720402476),(432,91277847448039477437923375),(433,5839044663),(434,1121523315976560841),(435,8892172917275381571719),(437,69823804979453883109982376),(438,12282200097),(439,1040455773166362759),(440,8523413693231168536710),(441,69521425950599287017750671),(448,413),(449,432),(451,131954281717937),(453,111834272093205015187308572),(458,9224430507025914781835),(459,121509860958346),(464,5800984565742667067807560114520070),(465,792356587177400500631468638240),(467,37480722275687667310362664),(469,69823657405504043890573454),(470,911198831170329078187952701488),(472,420),(476,1058470170803527855),(477,416),(479,1932087675817869326),(482,1504253408134668358),(483,1504246261309063182),(484,4464621008333423632416),(485,14905446625006609326090),(486,75264524642109966758838415),(489,11806479192865622130720),(497,4612194978516896579613),(499,424),(500,15200626076826045120544),(501,1292580925569687590),(502,2147696662),(504,37783396411916697859399712),(505,25994783138088232987738118),(507,11806208973589042167833),(510,6510215200),(512,128658296438834),(514,123159598211278),(515,481918149437284378),(516,130303873360038),(517,1581110),(518,9150666051479267565703),(520,58830784872486),(525,9187564043226314358990),(529,9335137998015014084814),(531,8302034753246746378393),(532,9261387053816064991401),(534,11806425149670160719904),(535,1585333595798110240),(536,596756922740564275981603750065),(538,75264524664630714949877934),(539,188022327492630),(540,188022327394326),(541,188022327394323),(543,9187564039927510597789),(544,7785431122),(549,1657386792259280944),(550,53332488618016),(556,36574286196934320937377824),(560,15101165721),(562,1441218405574451232),(563,136354475983053),(564,10200997911),(565,1441187618913443865),(568,1837521980522823709),(570,206716575621176),(571,563003285104230429),(573,4575211411229903487004),(574,481918149437308975),(575,123709890822301),(579,6490532023206920968054703158140934),(580,9298240006267967332527),(581,138553499295945),(582,131954281152545),(583,35738154827808),(584,193521630584864),(585,1085491220154155041),(586,623997044324487282064853745838),(587,1135039062928728120),(588,12987052816778052313120),(589,58830784905258),(590,10551929466764516515865),(591,26391433527334),(592,1441187618644942880),(598,1085497266461581488),(599,463901001410535438),(600,32989308600346),(601,193527871709216),(603,105563317280823),(606,15033040928),(607,5301862422),(608,32989308706842),(609,1139543212648366280),(610,8121024568),(611,9150666050929243381857),(617,463901001343385614),(621,74962293209700666021634190),(622,37781330205429911982964758),(624,96723215973969593341706272),(635,33853797224871843798065196),(636,36271648864106050285371436),(639,13824688150),(643,2250768520160596983833),(644,4362461216),(645,9187564043225508741272),(646,100609676402720),(650,1499200),(653,15975173128199684227086),(655,35737886392352),(656,58830449360938),(657,235851083300886),(658,1441187618846343197),(659,32439284351002),(662,139104396075184),(663,8634125667475641458857),(664,1612416773058781282),(665,96722588789153246367678496),(667,76473450479738993033724076),(668,71032730835097308901007530),(669,1062978720112394410),(670,1139539912234213546),(671,8634076139426088837262),(678,1053968771675086944),(679,33853944816841031007174696),(681,11806208973589243494429),(684,9187564045425672847533),(685,56630687948822),(686,1012672735236750103585097056288),(687,13577925168710816768108),(692,623997044324487282064853688491),(694,188028702875718),(697,8191178623677325320289),(698,5839044630),(700,7785300018),(701,35738154893344),(702,481917599077490714),(703,14020088509751939129436),(714,4464621025926280839200),(717,2398342472750273396758),(723,66528238559257),(724,4611951758295341178902),(729,15436669079),(731,9335065933272472330393),(732,113261911916559),(733,157233317150742),(736,97311141593120),(737,8855301948774091194429),(738,91282754872004455023632422),(739,30239925518358),(747,12214525975),(749,7626810005599242411798720026673208),(750,1693422187489067064),(751,1585381974309830688),(752,14020088508102268911676),(756,53332488495136),(757,9335178533709792477365),(759,59380809392170),(762,126451085828138),(767,303),(769,1441187618913386528),(771,1396163717200535590),(772,2398346971950310670350),(773,596758736424482141547269578918),(774,1121523315976364201),(775,1139543212648145069),(777,213856219643910),(778,69521425946094037854437510),(779,216055242899462),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(786,3449143),(787,3481969),(789,3547451),(791,74962256293718160435380270),(796,216057524879400),(800,3514649),(804,3383583),(808,213310893555784),(810,1414163272303001629),(811,220455571390504),(813,7504798598752546588746912274677800),(816,3186983),(818,162179173138438),(819,3186987),(824,1085462629361762350),(828,3186995),(831,69521425950597084236365958),(832,3383607),(835,3547447),(839,13208332681418425950255),(841,66528037625912),(845,3547457),(847,28110587807869520008265734),(852,1121528813869990061),(854,508942496047685664),(856,70729023460508926341406892),(858,3481935),(859,3514703),(861,3187027),(863,2914846787819471519759),(864,12886179873),(865,3449175),(866,3514711),(868,1630361895557636173),(869,1288077325875019802),(874,549710062648836114465542234251),(878,105563586494497),(879,3449191),(880,3481959),(885,1040455773166624934),(886,3481963),(890,1013428127551553686),(893,9335169526511544615112),(894,623996742093032377856596467912),(895,13577312604388663763017),(896,118209782390931),(898,3416435),(899,3449203),(901,623996742093032377856596476104),(903,205060126621702),(907,9187491980683265974429),(912,3210107309380807507974),(915,68727597662268),(916,1139543212648308912),(920,9298244509318241452204),(923,4612194984015663063088),(928,1139548160853287117),(932,117659959230487),(952,131954280636463),(955,131953072807985),(960,9298240005716868702286),(989,596757829582516449792287637680),(996,9224214310602153345158),(997,8855437068310603374734),(1000,1277985),(1022,1810641),(1023,12323506031606748536846),(1025,2629919),(1026,132504104575136),(1029,83571004416057),(1030,562985690770702365),(1032,932341341542989959),(1033,3449209),(1034,3088705),(1035,123160135016604),(1037,15101075613),(1038,1693419988130340967),(1040,3088695),(1042,1085468127255675049),(1047,66528239034471),(1048,9150666051479267770566),(1049,1040449725315334286),(1050,999915679401951374),(1052,3547423),(1055,11142297321521979711530),(1057,1139548161323180205),(1058,100617059221639),(1059,100617059246215),(1060,619041052521112706395909251211),(1062,11806425149669892284448),(1067,85766269542459),(1068,1441257446358351928),(1069,12282380311),(1071,11142315338119512449038),(1072,15200662105623265550368),(1073,113812808974422),(1074,11437526296992653131814),(1075,76171219020329538498928782),(1078,1139543212648366288),(1079,1044962122311065775),(1080,9335178533710799323338),(1082,139100771729562),(1083,3514721),(1084,3481903),(1085,3416379),(1089,86322065752122),(1090,3099395317540793450536),(1091,1040449725382910154),(1092,1139534414675976345),(1093,139103322218696),(1094,4464634519132641361952),(1097,129205167014042),(1098,2547999),(1100,13872496536165609381943),(1102,3547439),(1106,3514655),(1108,8265109719003764891705),(1109,36269877760486248263516184),(1111,16980361403),(1112,16779059415),(1114,136343804387383),(1115,139100771664026),(1117,15975704609030874193934),(1118,842269349062525062),(1120,16174817455),(1122,16779059407),(1123,1139543211977187537),(1129,15101075609),(1130,8191291231262276436102),(1134,8855473083357954695207),(1136,1040432130981970062),(1137,1842040971433844776),(1139,8486340029205837258813),(1140,9298212941231439749181),(1141,13208413754460270542886),(1144,932347939015483531),(1146,9150670557827942449320),(1148,1035913683047768091),(1149,102266863739049),(1152,16106922065),(1157,8634076139426088599690),(1159,126447528566823),(1160,126456051392551),(1163,1121528813870309583),(1164,1318502717786347765770225310580742),(1166,32340684347767820887670790),(1168,11142315338119445266446),(1169,9150639008432972570679),(1172,8633913992245169733770),(1173,131955220553809),(1174,1396148323836420118),(1175,1135043459364593742),(1178,1126029114626760843),(1182,1139543212648317098),(1188,16645005492),(1190,96218677321870),(1191,3416427),(1192,8892330556458223648903),(1195,8389599288),(1196,131945757810735),(1197,1288072927291637782),(1198,544971292731113504),(1199,1288061931168702486),(1202,7084252354570109820987),(1203,999917328870465671),(1207,16443343048),(1209,15101255884),(1211,16711950540),(1215,1914056233065988110),(1218,132506252378321),(1219,1728658),(1220,1130521717258764434),(1221,122060220260487),(1222,5030617005654268494683872586629272),(1224,139104396075212),(1225,1139544861982654621),(1228,1288077324331466777),(1230,562985691509030944),(1231,562985691509047338),(1232,563003284097728541),(1233,5755654399413434187798),(1235,11806479192865420607517),(1237,76473708761182573218447534),(1238,13356005721448725102666),(1239,1121528813870252208),(1240,12953297049),(1242,132505110650929),(1243,124528251687765580307496985),(1246,1085495067773632685),(1249,1040449725517127830),(1251,999913480378343563),(1252,9335178530411660304589),(1253,1085494518957400233),(1269,13208413754460270772294),(1277,1396163716999209010),(1280,1288129554824822810),(1281,1121528814205984976),(1283,96718234826095207838384153),(1284,12282380423),(1286,66526963695648),(1289,1581105),(1291,4787230567801684267853193982386351),(1292,297139463225581012236298698758),(1294,1004420378473799833),(1296,75264524642109967228846280),(1297,544988887400448032),(1300,15772401851),(1301,132506990485703),(1302,4612194960923368480800),(1303,198465338834984),(1305,9150666051479267508390),(1306,139104396075209),(1308,9150404801458388541468),(1313,16712007797),(1315,8560329705972183711912),(1316,127005875159175),(1317,9224457533572756660429),(1318,9187564032779745624237),(1319,16711868620),(1321,1044962122311319758),(1322,16711778457),(1323,1121528814138884321),(1327,11806479192865622065184),(1328,139104932921525),(1329,1139547609687875765),(1330,1126002723395109034),(1331,17531343052985563827470346),(1333,842273746773524627),(1334,127005875372078),(1335,139103993299117),(1336,16980467934),(1337,16174817326),(1340,9298212957725321977899),(1341,9298280541963551113388),(1342,1044962122311327951),(1343,12483526683),(1346,1126032410544562349),(1348,15717659148627495421599750),(1351,999913480378474635),(1355,1540357522237022230),(1356,9150666051479267893455),(1357,1288077325875019790),(1361,14832722120),(1363,9298244509318241714379),(1367,623996742093032377854448730280),(1369,1040449725315334290),(1372,100067437764751),(1373,130306356682952),(1374,76473708756678421217968300),(1376,1288142746280001558),(1379,4612230989720454627360),(1380,106114751733806),(1382,1139543211775746249),(1383,1139547610493059240),(1384,9335174021314206367904),(1386,842273747377684630),(1389,136904298864847),(1391,16913440948),(1394,32038674276311596202786826),(1395,96768432914478),(1398,1058448728716075162),(1399,96768767647759),(1400,1116992771535577142),(1401,224854087524358),(1402,11806479223652350337056),(1403,1747432393037717551),(1405,1819489987075645487),(1406,1126029112009679002),(1407,129205167055002),(1408,1085463729074946190),(1409,8191286724913870004363),(1410,8486322025257252274310),(1411,896312544523829383),(1415,8892389111500186714283),(1416,9150512907648506642489),(1419,8597218666330316988586),(1423,128658364219558),(1424,8634004026300337676359),(1425,13356163207),(1426,134702389682322),(1427,9150670557827942441133),(1432,127005875363990),(1434,1396148323836420134),(1436,8486322025807343861928),(1439,72543814318143399565803662),(1441,16174817453),(1443,127008760782983),(1444,11806479192865622056992),(1446,1121528813870399654),(1447,132502963167313),(1449,128657693171850),(1450,15704318051),(1451,1049465171377447046),(1452,126458200121478),(1454,1121528814205788361),(1457,12322888959833724805134),(1459,916151800548483178192161341490),(1460,96768164479022),(1461,15033958433),(1464,9224457533572756398253),(1465,3288653839),(1466,12322934001327489499150),(1468,164378196393990),(1469,6899902037667010003090),(1472,6862977020473640075402),(1475,9335169526511208620205),(1476,1139539913509036205),(1477,9187564039927511089312),(1478,1130531065322496166),(1479,968374537145409671),(1480,8670987641421523443850),(1482,13824811023),(1484,6899902037667010003095),(1486,8191196638075767971982),(1487,12282093703),(1488,58337570675922776699854991),(1491,138553498763357),(1493,623994626140594960057253593254),(1494,157235464634390),(1495,1040455770549117063),(1496,96768768532615),(1497,127005875372207),(1502,12987016787981905813536),(1503,8633913992795529773222),(1504,13577348635934797389872),(1505,1139548160853369052),(1506,1121528814205984944),(1508,13355929156955920621615),(1509,1121523315976298665),(1511,4726370957172189611122971573862534),(1512,9187564043223428407462),(1513,12953444525),(1514,96768768655499),(1515,102266863780006),(1518,1085491220153868441),(1520,8634076139426289926282),(1521,9298280541963685331113),(1524,132504104632497),(1527,8302034753247283634336),(1528,927841582420713487),(1532,139104396075228),(1534,1049437680969285774),(1535,1612347497450889254),(1540,132504104468526),(1543,74962293209700666021634215),(1545,9187577558970112794774),(1547,614091105900292574227858055366),(1548,9298276032309361516649),(1550,14462490573459618586630),(1552,138554170392762),(1557,1121523862846480534),(1558,1581089),(1564,9335174030110903509197),(1566,1288061931168702478),(1567,1139548160853246125),(1570,842273747646120104),(1571,1135039055613829232),(1583,842273747176317063),(1584,279803768429039432424491483185),(1585,139104597409979),(1591,1121528813870252205),(1593,76171551088751611135533226),(1594,16322417233370934451429382),(1597,127005875388591),(1599,1040437628540108969),(1601,123708011577497),(1603,14967038030),(1606,75264524642109965081100456),(1607,10469466139),(1612,166033839480874),(1614,70729023428980979902242951),(1619,76473708761179823164465352),(1620,12322888959833657655343),(1621,1396163716999208998),(1622,6125438744705404038538038238920710),(1626,1819518574713471015),(1628,932341341542989970),(1629,222654258888719),(1630,123709890470041),(1632,1824026575072108616),(1634,1135012667334762560),(1635,1837537373954220104),(1637,127005875183751),(1638,10847144907794660253719),(1639,74962256293718159898493070),(1640,837770148085883052),(1641,9224430507023834407051),(1642,102266863665299),(1643,7342512083313423121744144143638577),(1646,824255500577259655),(1647,213858971246598),(1648,136905574195431),(1650,72844680538322124993282214),(1651,132503232192687),(1653,1396207697397170198),(1654,792729753094307879),(1655,213858702778378),(1657,112443752373287389384572978),(1658,162181455118376),(1662,9187564043226247192749),(1663,891425031574052344718489354278),(1664,16175046832),(1665,157233317150746),(1666,767614100285683728870908674075),(1668,2176950012070290743302),(1669,9298244509318174482601),(1671,9335174032310597722319),(1672,166038134448166),(1675,1085495068646301872),(1676,53330676514872),(1677,1117021358502240355),(1678,11585037196439035723823),(1679,9298280541413661106343),(1680,132503030800430),(1682,9335174029561080225960),(1683,13429788193594314154028),(1685,492749472607348385689250130003689879191592),(1686,1121528814138876129),(1687,96768433111086),(1688,96768432128039),(1689,1010267275345448851108805279782),(1690,7261399777570449922909246547361830),(1693,12282282007),(1694,93469629595694),(1695,139104060407925),(1696,9335174030111239012560),(1697,11437801047356919398438),(1698,9335174030110165172429),(1701,12282150951),(1702,91276150149420264703877134),(1703,14362787863),(1705,100617461899411),(1708,12483518599),(1709,9335174030110903369933),(1712,13208350699117684908079),(1716,1612417316439253030),(1721,13577366650333239713857),(1722,131953543487662),(1725,1288131758478589974),(1726,128646820257835),(1727,1040455771018895529),(1730,1139548160853024941),(1734,1245217),(1735,15101321294),(1738,842273747645841542),(1741,3506368),(1742,508942495779250208),(1743,8671005655820032925834),(1748,9335178538109181444277),(1750,59822521210098784730594229708680224808),(1754,3408064),(1758,33853944816850376856051752),(1759,1396163716932059174),(1760,132503030833198),(1761,2398342472200047820814),(1762,195614173428622344027323498511),(1763,2914878330061172637728),(1764,9335065933272942092441),(1765,1058448728514699406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2496832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b43d385c50ee5 0x15f2082c18b003e 0x2832089c1dd1a0a 0xd0c3e9814f07ea) (w 0xb643d3874b11a6 0x1e0c13e8b3510ca 0x62c07f87d5020a 0x1a1c44e87d90fae)) (q (w 0x1f6c1f386e10706 0x4962e787970b9a 0x73c08980530ee5 0x1f5451984e50306) (w 0x1f643eb84cf01fe 0x1b841c18687113a 0x9f42e687db07ce 0x3d409282c50f06))) (q (q (w 0x76a029c5cf0f2e 0x25c189824b1512 0x32c2be8d1d0f4e 0x14bc16a87730b4a) (w 0x13940dc84eb039e 0xacc34987d51466 0x23413e80530032 0x3d409282c50f06)) (q (w 0xe0c1d8862b1026 0x1f643eb84cf0fb6 0x14e2e787970b9a 0x92c42681430455) (w 0x217a046c89d0d36 0x2343d381451426 0xe0c44e81dd0afa 0x149c08d8616811b)))) (q (q (q (w 0x240e986630126 0x2f5411d8baf033a 0x173426782430376 0x1e5c3b9818b09a2) (w 0x218c01940cb8b9e 0x50454d80611b92 0xab42fc8145191e 0xcfc1ee83831072)) (q (w 0x173c3cb83e70c4e 0x1c3c2d540338fb2 0x167421082a30136 0x130428c81e10b32) (w 0x32c17d80330a4e 0x139427484eb011a 0x2cd415b818b0032 0x1f643eb84cf0baa))) (q (q (w 0x1a1c13e80530b7a 0x1c141f386270706 0x173c3cb85cd0776 0x26c387401989a2) (w 0xbea019c59d19e6 0x1052046c2df09f2 0x32e38480eb0d76 0x33cc01984210136)) (q (w 0x23428c85990b3a 0x13040f081d9053a 0xf9c313827d0a4e 0x32a07ac3bb0e0a) (w 0x167467980330842 0xce04685190b32 0xb240c48bd30f4d 0x76401940cb852a))))) (q (q (q (q (w 0xf9c313827d03c2 0x3d404b83bb0e0a 0x222c24887d28067 0x16bc2e585f30a06) (w 0x2f4c1a18189029e 0x44e2e684cf1796 0x4963d383371b85 0x44c2a085e30abd)) (q (w 0x51401982f5024a 0x16f43eb85d501ea 0x21dc1c1862b04fa 0x1e5c1f38627029a) (w 0x2f2c06584d10b9e 0x33ba019c5cd099e 0xcd430d82f503c2 0x70c1a087a704a2))) (q (q (w 0x2f2c06580330486 0x9f42e687d7099e 0x173c3cb83830c56 0x24840a2857c8067) (w 0x1f5c15980330ee6 0xe0c44e827d0b9a 0x3422019c5cf0f2e 0x189c5b982fb0a8e)) (q (w 0xd043d340f587ce 0x3d442f82430496 0x64c2be8d1d053a 0xaec0de862b113a) (w 0xbd207ac3830d0e 0x8ec3d381d3066a 0x173c3cb82430682 0xcdc00a8dc2824b)))) (q (q (q (w 0x146417a81130f4e 0x1984388819d19e6 0x15042a3861b0c42 0x1dcc065812505f6) (w 0x1394275850501ea 0xcc15d818b037a 0x133c2ea84d10032 0x14c2de87d90fae)) (q (w 0xe0c315868704fa 0xf9c313814d10ee 0x1e5c2e683bb0e0a 0x73c29740198b9e) (w 0xe246b085110ee6 0x14c3eb85cb09d6 0xbf42cf83e70dc2 0x1c1413e80190faa))) (q (q (w 0x173c3cb85cd0776 0x173452182fc8033 0x1d2c0b587a68067 0x9a466b857a8197) (w 0x11a07ac3e70dda 0x3bc08481630bca 0x32c16184630b96 0x42600f85cf029e)) (q (w 0xe6c3e2840f0691 0x11ea089c977089e 0xff41d2841f08e2 0xbac08987d302de) (w 0x195c0c086210d16 0x1dcc47d81890406 0x167c0c584410b8a 0x42407a85cb17ae)))))) (q (q (q (q (q (w 0x2984019827104ee 0x175427584f109de 0x1e9c02985bd0fb2 0x132400c8783003e) (w 0x22741c086950fae 0x17341dd87050706 0x3492019c5cf0f2e 0x62c5eb80f5830a)) (q (w 0xf9c370803317fe 0x173c2e687d709a2 0xce00c878300a6 0x173c2e685ff0209) (w 0xcc3ea80190f06 0x110c2ba87c4820b 0x13a4162835301a6 0x1e0c01987d5020a))) (q (q (w 0x662e684cf0032 0x1dea019c6c50299 0x4163ce879b1ac2 0x1df2084c3ef18c1) (w 0x1c3467941139ac2 0x1eac08987ac824b 0x50613e857c8227 0x2fba0a1c48108cd)) (q (w 0x120c4b9416382ea 0x2b6c38b416382c6 0x173c61f416b894a 0x64e4028b6a82f3) (w 0xe14421835b0be5 0x25242b189930712 0xd6c42141cf830e 0x10ac0a183510712)))) (q (q (q (w 0x61c4a485f30ffa 0x210a0a1ca710ac6 0x7e20a1c1430bf2 0x53c0c98143029e) (w 0x2e2c4638ad08287 0x33c5b54193829e 0x1a40c940cf8286 0x3502067c143019e)) (q (w 0x12142f985ad130a 0x9f43cb41438ac6 0x96c64641938802 0x64c0edc183178a) (w 0x17cc537859f099e 0x5e62b182ad02f2 0x11b40c9c3470fa5 0x33c0a1817903c3))) (q (q (w 0x210c2e681ce8287 0x1cc25741438286 0x73e42b857a82f3 0x73a0fcc5cf0f2d) (w 0x50c06787a7116a 0x13020e7c1f91686 0x17343eb41f9862a 0xbd442b87a683fb)) (q (w 0x74c13e83830c56 0x2d0c0a181831672 0x173426781cf03b6 0x3582100c563055a) (w 0x5041d888f90dbe 0x162c27582010ee6 0x133c0e781db0286 0x7f415685630b9a))))) (q (q (q (q (w 0x8ae0ca849e8403 0x1dcc0a081dd11f2 0x50c100824304b6 0x173426781cf03b6) (w 0x73e0fe82ad0ac6 0x1c343738dad19e5 0xb2416786570c42 0x173c0e7879683fb)) (q (w 0x8061238d34839f 0x7a459c423b832a 0x8ec3b9425d8306 0x15bc28f85c104ba) (w 0xec436f8203055a 0x167c2cc827503fa 0x17542b7879718c6 0x1b7c06785630406))) (q (q (w 0x264211dc3b10e0e 0x2d5411d42778c1e 0x2d0c3d382770b7a 0x8ee0e788430faa) (w 0x23e43b381f90f55 0x24f45aa81fc83f3 0x154c17a82d303a6 0x80c2ea856f062a)) (q (w 0x1a6c13e84cd019e 0x1c1c36f83830c56 0x2d0c11d81f90762 0x33e5a187a70286) (w 0x17b42cf82770715 0x1c1c0fc80cf0ac6 0x50c11d827d0762 0x205a067c1cf1686)))) (q (q (q (w 0x133c26185f10806 0x158c0ed84fd1406 0x50c15680cf1086 0x333415a40cf839e) (w 0x15842564143856e 0xc60188b6a839f 0x6cc52b886d0915 0xf741fe41db8ffa)) (q (w 0x103c212844083f3 0x9de1be83568477 0x1f743ed82d912ad 0xdc40fb84ce8527) (w 0xb4c19d42a38012 0x40608087b085bf 0xbae0b889650f65 0x2112190c5430bdd))) (q (q (w 0x9340bc40fb81f6 0x1ac069833882f3 0x1e7c6ce8790849b 0xbac0b88790866f) (w 0x1fe453c8c9882e3 0xce602f877285d7 0x159447a8557155d 0x167c2af434b91ea)) (q (w 0x1494401895e86af 0x3421adc15501d2 0xacc28f437b98be 0xf4c1328a5e86ff) (w 0x90c296438b862e 0x147a1cdc2d304d2 0x1b841f343af82be 0xef61038ae4876b))))))) (q (q (q (q (q (q (w 0x221a20ec3150ca9 0x92c45d44258ffa 0xda422388348857 0x17442674433894a) (w 0xebe12b83ae8887 0xa8414885a509ed 0x30e20b80c2888f 0x15ea20bc69f086d)) (q (w 0xe0434a842d0276 0x1efc5888d9c88ab 0xe0c041851a88cf 0x119c240c24b08e3) (w 0x1ec30944838666 0xfc677407b8102 0x2bdc03d822f025e 0xad44ae80990532))) (q (q (w 0x23743fb813b0572 0x189423384830f16 0x11541f388790762 0x25644ae407b8666) (w 0xb2a040c7f70f16 0x108c5fc413b89e6 0x1b2c0888afc8847 0xadc44a814688ab)) (q (w 0x120e22b8a98828f 0x1872245c2231879 0x27ec15d8cb50332 0x13243f8419981d2) (w 0x5cc65e8426895b 0x109e2e8845482e7 0x68222ac0691b91 0x1a42db41a1894a)))) (q (q (q (w 0x13ce2e6887089df 0x10c20b1c4a302c5 0x32745df4431894e 0x1160038044894f) (w 0x22740a48d4d0c05 0x366c1c188a50d36 0x12c608b84b089ef 0x1660f5821700b1)) (q (w 0x1eb43ce81570fe5 0x1fd20f5c7f50f12 0x3bc15144f985f2 0x6b45e840ef9662) (w 0xed61da8bfe8a03 0xd740a685930a45 0x140e16c80dd0b4e 0xb4c1488593056d))) (q (q (w 0x1dcc1218cdc8523 0x1f640658d9d0a3e 0x1ddc11642b7803e 0x1dcc162818b0106) (w 0x14166c7884701e6 0x2e7c282802d056d 0x7c3d383e710f2 0x1274665874a805b)) (q (w 0x128c3e28d9b114a 0x7c3d384a50f6e 0x29240698608856f 0x8fc10d824300ea) (w 0x1edc18b82b70ee6 0x6c43ee87970f4e 0x2e7c2528069003e 0x90c10d899c8a0b))))) (q (q (q (q (w 0x7c3d381ab047e 0x8b44da84d68a1f 0x1d2c07982c50316 0x143c3b98083093a) (w 0xf9c45288790dc2 0x1edc3ea8359029a 0x143e00f87dd0f4e 0x1f1403484a50972)) (q (w 0x14140168b9f0946 0xca4171861a805b 0x1a5457a848f0a3e 0xb43cb45058702) (w 0x143c3ec402d88c6 0x1d0a287c7dd145a 0x143a288c793093a 0x14445cf84b90dba))) (q (q (w 0x1a400f8d9b114a 0x129425187c5005a 0x1d2c0ad850e8a33 0x1dcc6cd88a50a22) (w 0x1a425284b9003e 0xb45cf84a30f8a 0x1dca0adc8451492 0x5c44d1450f856e)) (q (w 0xa94023805b0f2e 0x74c50484bb096a 0x143c1208b8117fa 0x14001801f09ce) (w 0xb45cf8d5900d2 0x56c013802901a6 0x16c0b883448053 0x282425a82a5008e)))) (q (q (q (w 0x1a4002801f0976 0x90c668802d1ab2 0x2e7c0018b811762 0xa9409c402d804e) (w 0x356425d8a09096a 0xb43b9851917ae 0x1e9c0ad80270052 0x8458f4029803e)) (q (w 0x1dcc0d88b311646 0x2b02010c029056e 0x7c1c188390196 0xb1425280d301e6) (w 0x11e0148c5f005b 0x344202dc0730459 0x16a09cc383113a 0x144a02dc383113a))) (q (q (w 0x16c3b8858f0712 0x7c016818b0272 0x11c0c180210972 0x135c59087c4808f) (w 0x1dc42c784eb076a 0xb40c5813900b6 0x11c1bd805d0faa 0x7c26683e70dc2)) (q (w 0x128c25284b90006 0x1ffa016c0210052 0x7a46c7824100d6 0xb43b981ab06ce) (w 0x128c014814d0d6e 0xc1c6c740478042 0x8425183e70dc2 0x16e014804706f6)))))) (q (q (q (q (q (w 0x3634069811107d9 0x31140d482c70612 0xc11f825f0312 0x16c5cf81ab0bf2) (w 0xb43b98029008e 0x8401687731b3e 0x8600184a50052 0xa61ac843b0d7d)) (q (w 0xb617a803f05ed 0x17ba023c06b0481 0xefc0a6405b84f2 0x40c527405d86b2) (w 0x13f43548a7a8273 0x60e2fc8cd282b7 0x9f416c80d9028d 0x4de5c48136828f))) (q (q (w 0xf7c1e3839f0899 0x1f5a0d8c14d0d6e 0xff211fc5410bea 0x97e643824187ca) (w 0x1f4a076c61701d9 0xe0a12fc4a304be 0x128c3e942b78a36 0x262c0b0c25f02c2)) (q (w 0xbde16c869284bf 0x11121a2cc8f0981 0x92c15b438982c2 0xe7e0d181a6856f) (w 0x331c21c8377050d 0xff45a784c4877f 0x5400b8410878f 0xfc02085208877)))) (q (q (q (w 0x1f744d087d2888b 0x1dca251c7630f4e 0x5843e241e983d2 0xd9e1b38772896b) (w 0x11ea254c1610951 0x5bc2d08151074a 0x1f6c3cb840f06ee 0x1e9c25e87d3044e)) (q (w 0x1b1445284370872 0x1f141c08715029a 0x1f1400f80db02c2 0x140c3c1415182c2) (w 0x1f140a8816f8fb6 0x7c0b7415182c2 0x5843e2815102ba 0xddc2bb844682a3))) (q (q (w 0x5343628439097a 0x36c26283810e2a 0xb94134833b0416 0x1a5426885150fb6) (w 0x32207c4b50702 0xb944cc800d8072 0x2a5c3db87db03de 0x12d420780db0f4e)) (q (w 0x1b144528641003e 0x7be1c08695029a 0x5840f7816f0f89 0x44149878283df) (w 0x5440f7815d003e 0xc4c0cf415182c2 0x7be206877282bb 0x89a149caff0ee5))))) (q (q (q (q (w 0x7c3ee87150b42 0x1f720b7c16f0702 0x5ba113c71f08ea 0x54425a87db00d2) (w 0x1b0c148843682a3 0x19340b7c8130c4a 0x5460a8874a8523 0x105a206c4450291)) (q (w 0xddc00b8039074a 0xfb40b283470d8a 0x12f43e9814d0aea 0xa8c0688cd486ef) (w 0x2a5c3b988e1035a 0x1b1403587b7093a 0x5942528021114a 0x5843d38377029a))) (q (q (w 0x54625a80db02a2 0x190445286950019 0xe041f68165096e 0x5443d38783029a) (w 0x622006c4b501b6 0x5461dc83d11b96 0x1f12006c0cb0019 0x5843a480cb86ee)) (q (w 0x562151c00d003e 0x12941c187b71072 0x7c0b082a30e92 0xd0c0064159801a) (w 0x363a58159029e 0x1e40a4804100b9 0xf141f0804d0e42 0x39c41c86c30d6a)))) (q (q (q (w 0xec41f3834707fa 0x1361ac855b0706 0x1ac4708ccb01dd 0x6b400681610296) (w 0x3be0698b3080bb 0x175c0068b31001d 0x56625a837701a6 0x672148c291084d)) (q (w 0x353c1bb419d8cca 0x9921dcc7c50547 0xf164968265866a 0xa420accb6b02b1) (w 0x1f6a148c7a701d2 0x1f720b7c7a702de 0x1e9c34b81570736 0x1f14074816f0fb6))) (q (q (w 0x2e24639853882af 0xa844108b348737 0xbcc0c442a189d6 0x32179c00d0352) (w 0xf146e343d194aa 0x6a466843e181d2 0x12a41ca82f2881f 0x3c0ac84cd16e2)) (q (w 0x1e0a179c5f9001a 0xbcc0b0879702ae 0x13342548a4b07a2 0x1e0a1e8c5f902b2) (w 0xf4452a87db0522 0x12a452584b505e6 0x13342fc800d001e 0x7b41cd429182b2)))))))) (q (q (q (q (q (q (q (w 0x54466841ed8bf2 0x17e41ca800d0352 0x12d40b082a282a3 0xa440f681510353) (w 0x3c0ac84cd0952 0x16fc28f4151801a 0x1f5c2008bff0486 0x62c55787db0f4e)) (q (w 0xb0c162804b04e2 0x34c1d886df0bf2 0xd1c23687c506ee 0x3400788fb0faa) (w 0x12e0a8816102b2 0x30ac0c584eb1ad1 0x12c1bb80d3058a 0x1f141d886df0312))) (q (q (w 0x3c47d87d502c2 0x12e0ac8151001a 0x1f5a0f6c1590fa9 0xf3c2c784eb076a) (w 0x102410a818b1602 0x34007825b164e 0x26f210ac15102b2 0x1f5c5ff84eb08ba)) (q (w 0x1b7c10a8bd70316 0x96c0c381510762 0x3400784a90096 0xdda025c7d303da) (w 0x12d40f6cad501a6 0x17e4542800d001e 0x6a4025800d001e 0x6a612d825c8097)))) (q (q (q (w 0x304c3ed80ff0fad 0xb14153818b0fb2 0x6241bb80d30586 0x3c47d83b10dbe) (w 0x12c3e287d5001a 0x8560ac816102a2 0x1a4c4178cb501fd 0x8ec13b83490fb2)) (q (w 0xec436f87d70992 0x8ee1a383fd074a 0xb0c2cf82710801 0x8ee11d87db1826) (w 0x854101837701a6 0x3400787c50faa 0x5840ac81510096 0x340f6800e842b))) (q (q (w 0x34c11d87d483db 0x12d40f6820306ee 0x12c006800f042a 0xee43e9815102b2) (w 0x172007cb6b02c2 0x2cc4069814d114a 0x1f72025c00f094a 0x92445d405d837e)) (q (w 0x1cc3d3895b01a6 0x1dcc0a688a50706 0x14243d241518096 0x12c3b984a502a2) (w 0x10ac3d3404b801e 0x256c04180d30fb2 0x2674121818282a3 0x354c3ee87970012))))) (q (q (q (q (w 0x1a400688fb0312 0x862fc8b710042 0xdc622893515d9 0xde25285f91722) (w 0x2dc401b80210f4d 0x3c02584cd0bf2 0xe74357838e8043 0x39c5b180410c3e)) (q (w 0x20c04b84b51952 0x145c3ea812f12b6 0x12c0a686b7114a 0x12943db80210ee6) (w 0x7dc2074021801e 0x340288489026e 0xe0a01bc4a500d2 0x1dcc0a688a502a2))) (q (q (w 0x13340108d8f006e 0x1042010c00f0096 0x1f541ac87d71a96 0x34c2ad40218042) (w 0x12c3ea87c50042 0x860078d8f02c2 0x843e285d7097d 0x1a541c5402182c2)) (q (w 0xde1dd887b0702 0x3c25280210f6d 0x862eb8bac801f 0x3a025ca2d006d) (w 0x353c1f6400f8436 0x584007801f00a3 0x3400789b114fe 0x20e018819280d3)))) (q (q (q (w 0x4404189b1174d 0x3c018806902c2 0x129450e4011801a 0x5840078011001a) (w 0x1f6c169835a801b 0x50a007c7830ec6 0xfac54d401199ea 0x8bc0e2822c80d3)) (q (w 0x39e07783ec8107 0x1f4c3ed83e51419 0x34fc16a40ef96d6 0x182c3a584eb05ca) (w 0x133c5ee848510de 0x39c0d68a7114fe 0x4be00683810e2a 0xd7442c8bdd00c1))) (q (q (w 0x1e5c3c1827d05a6 0x341c1869b0f4e 0x2f7440583d2826f 0x39c0978a7f0fba) (w 0x341c1869b0f2e 0x4be284877281cf 0x3424940e781ce 0x1e9c07381368287)) (q (w 0x39e07787db0286 0x34c0fb80470c11 0x2cc466a80090486 0x11e0d688471766) (w 0x11c3a582e51119 0x29c43ee85a1062e 0x11e00687db0f2e 0x29c2077c14316d5)))))) (q (q (q (q (q (w 0x2a8c2124137801a 0x50e2e68bc3146a 0x1e8409489570f45 0x24a42c38a8e8253) (w 0x340d688e109b6 0x56666a800882a3 0x21bc3058151010a 0x6b4538839f099e)) (q (w 0x1edc3d3812f001a 0x11c610412f81ce 0x20541654047801a 0x162412184eb14be) (w 0xb2a0a8c5a10b1a 0x1a6c4098a5f136a 0x150418c872d0e56 0x5462d0831702a2))) (q (q (w 0x1b5a0b0c7970fb6 0x5841ee842f02ce 0x1e5c3b987db0fa6 0x5841ff815082c3) (w 0x1f7402387970fb6 0x1e9c07387b7025e 0x1edc0a18156808f 0x11c3c1879701ce)) (q (w 0x29f40c582a0825f 0xdf422341438dd6 0xb4c3e98899085e 0x26dc3a541518fb6) (w 0xc4c0a883ff17ba 0x1a5438a82df04d2 0x27ec342868110ee 0x133c0a187c5001e)))) (q (q (q (w 0x1edc2b784d1025e 0x1e9c3ed82d301ce 0x1e5c023878304fa 0xc5c563400f801a) (w 0xb4c3cb800f0fba 0x1e9c3ed80470f06 0xb4c1d7400f81de 0x39e1fa8860808f)) (q (w 0x6b45d9838717ad 0x17ea097c5090ee6 0x1f740298143801a 0xe0c34d8533062e) (w 0x54600787d90f2e 0x1e0c16983af0fb1 0x86c00781510fb6 0x7740cf400f8f4e))) (q (q (w 0xf7c239831c82a3 0x5865bc81e482af 0x59412882551b89 0x1e467741679b8e) (w 0x11ec3288c3d12be 0x67e0ec82f48307 0x1dca0dfc0e50295 0x716035807309b6)) (q (w 0x257c14b809905f1 0x28e40e18117083a 0x22940b8857b091e 0x7961c1862b029a) (w 0x7b600681731b19 0x1f4c3b980fb0161 0x3ee0068ac10fb6 0xb12033c00d00cd))))) (q (q (q (q (w 0x19c002898712ce 0x3ec06987d3001a 0x1eda07dc14d114a 0x3c3e287d5009a) (w 0x1e0c00780fb0fa6 0x3ee18a84b0809b 0x85600784cd0845 0x1d409181b10305)) (q (w 0x1f5417e84990b46 0x22941c086cd0fb6 0x9f41d88707029a 0x3c3cb87b70fa6) (w 0x1362ea804d042a 0x329c1cc81f907ad 0xe006800312a2 0xc035824909ed))) (q (q (w 0x1f6c05881a70ee6 0x1e5c09b804d001e 0xe3e98783001a 0xb4c4ae8243078d) (w 0xe3e980030fb6 0x5a2026cced0ee5 0xfbc16e85a30212 0x1f643ea8595103a)) (q (w 0x1b341fe828d074a 0x3c3ed83810e2a 0x1e5c00185d50fa6 0x4262e689c88007) (w 0x1fa2091c00d098d 0x5ec18c415182a2 0xc641718dbc82d3 0xf4c4ce8af5065e)))) (q (q (q (w 0x1f943f385a1062e 0x11cc0bd41838f32 0x2bd42f4831905c6 0x168418b899d07a6) (w 0xe0439286950fba 0x60c28b87db0f2e 0xc1c086950e4a 0x20ba0c1c56f0a2e)) (q (w 0x1e8c3cd81b18b42 0x48a10ac7a10f3e 0x12c3c14123801e 0x8543ee81230fb2) (w 0xc28b8183001e 0x1f8c0d887e68247 0x60c09187e50fbe 0x1132091c003001e))) (q (q (w 0x19e4660850507e2 0xab409441838cfa 0x166404f81830506 0x1c543838af50276) (w 0x11041c083b10d36 0x1e6c14d83830b42 0x1f72094c7a10f46 0x152428e41838006)) (q (w 0xb8c0b441b183b2 0x15ec392847305ba 0xc5c1c0899d0bd2 0x15cc5938bbe82d3) (w 0x34242034215801a 0x8340b482150ee6 0xb7417183190a82 0x26742bd87250486))))))) (q (q (q (q (q (q (w 0x15bc058800b0702 0x2212005c00d062e 0xc7c3c380b18276 0x11bc16982dd05c6) (w 0x5a438a872508e6 0xc5c1c085e90af6 0x1f6c2d0800b0b42 0x48c094856f0306)) (q (w 0x1fe2005c00f0006 0x39e1c087fb01ce 0x15742a186ff198d 0x1fb43f987f70bc2) (w 0x5a61c087250dee 0x1faa0c1c4590fe1 0x8340c1832d0162 0x17a418c847308de))) (q (q (w 0x70c0b485a115ea 0x39c18b899d07a6 0xe0434a87150e4a 0xc00781290016) (w 0x107c442400b8246 0xc7c0e186c90163 0x15ec3938af50276 0x1a5438a8725129e)) (q (w 0x36d418b899d0882 0x1f7c3f385a10702 0x15343f087990fca 0x3c00181230016) (w 0x147469385208007 0x1bcc3888cf305de 0x1c1c18883130c42 0x83428e400b8762)))) (q (q (q (w 0x6ec1da40e783b2 0x147c00581c70247 0x1872094c4c90af6 0x5242908013007a) (w 0xa0417882ef07da 0x18840c0871119e6 0x53445283110626 0x1d3a01ec3b10e0e)) (q (w 0x5a6006876717ba 0x100c51583d9072d 0x1ca437d85f10466 0x340fb85cd0aaa) (w 0x13344d5893d09e6 0x5220c1c003001e 0x354243861d00da 0x60430d806f01ae))) (q (q (w 0xb9428f825300df 0xc441898bdd0eae 0xe0434a87a302e2 0x35e006814d114a) (w 0x3ec111803b03e1 0x1d5c5ee876f0156 0x123c16e82e505c6 0x53445280d70af6)) (q (w 0x24b2055c00d0f46 0x60c05541f188d2 0x2ae00187db0a2e 0x1d2c0c1cbdd0ec5) (w 0xc5400182e5001a 0x1bc27a812283ef 0x48e3b487670e7e 0x345c11e80450115))))) (q (q (q (q (w 0x3342f585130092 0x614242810b069a 0x129c5df8c0f0ac2 0x48c3c180458d62) (w 0x22941c0869503e2 0x90c1d88625029a 0x340c18b870a3e 0x13240ee8d2a819b)) (q (w 0x1dca091c7690ece 0x147c06681838492 0xc54188831303ee 0x3c05587db0006) (w 0xa0417c40cd8f2e 0x3ec5778c3c83ef 0x90c0a688a50ec6 0x48c24580fa842b))) (q (q (w 0x15bc10a8773048a 0xb74247814d114a 0x112091c57b05c6 0x1e0c121800f170e) (w 0xb7c09181830006 0x253c3cb80cd091e 0x3c1c08db50d2a 0x13e2022c0ab0fb6)) (q (w 0x1dbc08b841d0502 0xb94171875717ba 0x18ac06b857b05ba 0x2ac02287a30706) (w 0x11600687db0006 0x2f0419f820f074d 0x13b416e82e3066a 0x33612b876a8157)))) (q (q (q (w 0xec009828102c1 0x30f420e8223040a 0x53445280fb12be 0x66a06bc3830c56) (w 0x27ac00e86630a12 0x1da426480ff0c72 0xec436f85c311ce 0xcfa07dc2e305a6)) (q (w 0xf743ea87d909da 0xcd43a580fb08aa 0xc541c086f705ca 0x307207dc3130622) (w 0x1a4c3ec4123803a 0x27aa07dc0fb0faa 0x39c12586390246 0x1d4c3a784c901fe))) (q (q (w 0x7dc06b41238ea2 0x18ac0668117083a 0x15ec17182dd0706 0x14c2f840cd891e) (w 0x13bc22a845b1576 0xb8c09180cd090a 0x123c16f82dd05ca 0x1e5c09b80fb0af6)) (q (w 0x1a5402287db0006 0x253c1d886df0702 0xeba029c00f1b6a 0x1fbc1c086f70156) (w 0x123a055c5170ff2 0x3c3ed80ab04ae 0x2ae02280530ff2 0x18e433182eb0335)))))) (q (q (q (q (q (w 0xe0c44e82d305c6 0x1e8c1898311003a 0x13244f580ff092e 0xec436f87ef0fea) (w 0x94463a40cd8ff2 0xb7c35682dd05c6 0x74066857b091e 0x1fd426480ff13d6)) (q (w 0x14c3f787f90156 0xe041d886950dbe 0x7602287db001e 0x11600e808912ad) (w 0xc64171847902f5 0x1d6c2bd848f0e4e 0x17540228bdd02e2 0x2bd42d087250ade))) (q (q (w 0x1a5400185170fb6 0x116006801d0702 0x1c9c18c81c31b79 0x11418b899d07a6) (w 0x1c943ed85a115ea 0x15bc00e83810d2a 0x345ee40458a2e 0x70c16d806e80a7)) (q (w 0x45c05c88aa80df 0x2f740f2876d055a 0x253c073806f0eaa 0x70c45286950c56) (w 0x13241c18db50af6 0xc5c4ce814d0702 0x3c3f687a10fe6 0x11400e85d50006)))) (q (q (q (w 0x152432b406f801a 0xa0c0b8867b0632 0x22416982e317ba 0x27c4ab800d0baa) (w 0x1c943838af50b32 0xe041d884410d2a 0x2262d0879d0536 0x2ae2c884eb0595)) (q (w 0x46c5b1807101d9 0x52404b81690ebe 0x7940e28165187a 0x53435b88a5001e) (w 0x1f12038c3ff07ba 0x2f7403840b988a2 0x8343a5854f0156 0xb9418c85410752))) (q (q (w 0x90c0e182d305ba 0x15ec39387150e4a 0x15bc2ea8381133a 0x1bc04483170b42) (w 0x740078003008a 0x20bc3cf4003801a 0xb2a022c5a10f36 0x153a037c7eb0ae2)) (q (w 0x70c38a806f103a 0x1c9c1d4857b05ba 0xe043928319041a 0x26743ed85a1062e) (w 0x110409d80b080df 0x1bc2a187eb0992 0xb7418c83a9041a 0x1c9c38a87250386))))) (q (q (q (q (w 0x16841c0899d0af6 0xc3ed8045062e 0xe3d3801d001e 0x41a00ec1a70ee5) (w 0xffc433800d0dfa 0x18841df4045801a 0xe10d800280df 0x1c643683850985)) (q (w 0xff43ee899d0f31 0x10141a881030486 0xc3a044c3dd070a 0x76c52a8adf0552) (w 0x155c247817119c2 0x31bc4d78a030486 0xc27e80710112 0x294109822c80e3))) (q (q (w 0x115c3b9817f00e6 0x72c530818904b6 0x356c1d983b70486 0x13f4527834f0206) (w 0x30840018b4d0316 0xc03884cf0836 0x642fd4071801a 0x2260388019801a)) (q (w 0x1e5a052c25504d1 0x1f743ec8533062e 0x5f2055c3810d2a 0x15ec12a825101ca) (w 0x1e0c2608dc702ce 0x1edc3cb87dd062e 0x1c404480ab0fb2 0x22616780a480e3)))) (q (q (q (w 0x1eda03fc07f037d 0x2ae3e980a58482 0x2c652f824302b5 0x24f429b82110a59) (w 0x35e4cf87ee819b 0x46c03e83131231 0x2240a082b70d5a 0x7c2073c3810d2a)) (q (w 0x1894228874b0122 0x13fa076c7970762 0x3b407dc7c501d2 0x672076c01f0f06) (w 0x113c07d4103837a 0x182076c40b01da 0x3b405540fb88ae 0x46408182ba81db))) (q (q (w 0x182081c27d125a 0x2294056801f1362 0x34c419806b029a 0x2b607680e90f8a) (w 0x10cc1ec81f90fa5 0x1d0a083c00d06d2 0x10e400b85030206 0x18940a686c502e6)) (q (w 0x1f6c53f80390762 0x1f1406585bb001a 0xfb4452806b020e 0x3b4268814d02ca) (w 0x3ec3e24017815a 0x5ac1bb403981d2 0x35ec03581070f8a 0x3b400f803902ca))))))))) (q (q (q (q (q (q (q (q (w 0x5e00b814d114a 0xe600684490755 0x263200bc0170815 0x341ff8bdd02ea) (w 0x24b43438226815b 0x1d8c0b9874b05b2 0x3a413e87dd0b52 0x206c53f40cb801a)) (q (w 0x32c444874b028e 0x32a07dc7db0fa6 0x114423440cb8432 0x5e6168016820f) (w 0x29fa091c00d02e5 0x654303414782d6 0x5044888d0482b7 0x2c1c582414184fa))) (q (q (w 0x10520b3c00d07b6 0x5ee2ce85990842 0xe0436682e70fb1 0x81c0b0417d8fa6) (w 0x130429380df0076 0x5f2009c1490026 0x7c0a041619182 0x22741d8862503ba)) (q (w 0x102c3b980170706 0xd1a0a0c7d702c2 0xa7c2bc8415083e 0x2cd40ea81c30302) (w 0x132c0ca84d3095e 0x187436d86bd02f6 0x9f4072814515e6 0x1c1c31281190236)))) (q (q (q (w 0x244415d417d8762 0x3a40be417f8ee6 0x145c1d8862502fe 0x340a0bec27d0ee6) (w 0x1dcc0bfc14d114a 0x5c0a0816102fa 0x1f4c00f8783003e 0xfca0a0c79702a6)) (q (w 0x58607480e501be 0x59415d807d0471 0xf2a0bec3b10c4a 0x12bc01f82050c3a) (w 0x37c072814509a6 0x5240208b74807f 0x2e4234404180f2 0x50405cc0e900f3))) (q (q (w 0x60e00f877b0303 0x5cc3d082f70e85 0x5040c18d7b02d6 0x534452877b0f36) (w 0x5ae0068017003e 0x5ac3c981831759 0x5ae3cf814d114a 0x5ce00f81810f05)) (q (w 0x6060a0816314fd 0x3ea0cdc17307da 0xfb207dc1410956 0x66c3e280fb028e) (w 0x1e0c0b9816b0282 0x2eb43af40fb803e 0x534452834302ea 0x3b208bc3ed022e))))) (q (q (q (q (w 0x2c3c58b40ed81f6 0xffc00f82611a2e 0x60c19c80fb801a 0x5ae00b80ed0282) (w 0x504230801f00c1 0x5d406587c482e7 0x1e0c0a381810fb6 0x32e0a0801f14fe)) (q (w 0x5ac065817307d9 0x6840fd40cb81da 0x3ec2c6853b04c6 0x5c06585570722) (w 0x5e076814107fe 0x5c0a0810709fd 0x1f1407481168197 0x1e5c00b81410196))) (q (q (w 0x5e616801f0f06 0x2b2065c15301d9 0x340ba843f02c6 0x2b46c684fe815b) (w 0x5c3c18bdd08d2 0x340658141003e 0x29fc05c83ec802f 0x7c3c18141002e)) (q (w 0x9e4347401782a6 0x114c01c40ad9792 0x32e00683d88073 0x2352076c00d07ad) (w 0x3436a40fb801a 0x5060068966822f 0x22ba0a3c00d138d 0x345664163801a)))) (q (q (q (w 0x5ce006837282d7 0x2e720bac00d1451 0x344334181801a 0x66e0068be08307) (w 0x18520cec00d179d 0x3459f41a1801a 0x6f60068848834f 0x305a0dfc00d142d)) (q (w 0x3458141c3801a 0x72e006867e838b 0x242a057c00d015d 0x343e541d5801a) (w 0x796006826a83b7 0x14fa095c00d0255 0x3421f41f1801a 0x7d60fa8772801b))) (q (q (w 0x1dca0d5c1ab0ee5 0x6bc3b94087810e 0x7de1308772835f 0x99a0fcc21f03fd) (w 0x7cc3b941fb843e 0x6b60d6877283e7 0x1dca0ffc2370ee5 0x2143b9420d846a)) (q (w 0x8461198772810b 0x1dca0d2c1a50ee5 0x87c07d42138462 0x856478877281f7) (w 0x1dca08bc1170ee5 0x87c5234219929a 0x89e58287728437 0x1dca0c0c1810ee5)))))) (q (q (q (q (q (w 0x2e3c3b942319756 0x8d65d087728467 0x1dca11bcbd30ee5 0x6743b942399762) (w 0x8ee2538772833b 0x35d211ec8110ee5 0x6fc3b94241843e 0x7160e28772837f)) (q (w 0x1dca128c8250ee5 0x87c06642558f92 0x95e10f8494819b 0x1dca12dcbcb0ee5) (w 0x3e43b9425d86de 0x98658b877281f3 0x1dca131caed0ee5 0x31ec3b942679672))) (q (q (w 0x9de672877284d7 0x1dca13cccb90ee5 0x23c3b9428399ce 0xa4610f8434811f) (w 0x1dca14bc21f06d5 0xafc3b942a1975e 0xafe24487728547 0x1dca099c21f0265)) (q (w 0x333c3b9421f917a 0x6a60d487728597 0x1dca16cc5690ee5 0x14043b942db977e) (w 0x16602c877285bb 0x1dca173cc7f0ee5 0x59c3b942eb91f6 0xbc62e9814282cf)))) (q (q (q (w 0x1e9a179c0170005 0x3ac65642f7802e 0xbe60ca82bb017a 0xec1de42fd85de) (w 0xee3cd84af107e 0x9f418982f90cb5 0x2246ce829d0076 0xe0434a824b0d5a)) (q (w 0x1c1c1c18687113a 0x3ac30942f98762 0x54684430f817a 0xc7654d86070d96) (w 0x1ab404482c90075 0x1e443cf83370496 0x22741c08695002e 0x337c009403b8706))) (q (q (w 0x82c18880e50c36 0x20e468c851f0b36 0x28b43ee40138706 0x4dc17b831f8fb2) (w 0x1f1201dc5170076 0xbe43ab832d88ae 0x1a542de8a2d140e 0x5c5b5432f8702)) (q (w 0x145c01b87dc8673 0x1e5c17b8137067f 0xd3e0af82f68693 0x1e4201dc03b0692) (w 0x1eaa0afc01702be 0xd3c01d415b82b6 0xd2608489908077 0xcfe01d84cd067e))))) (q (q (q (q (w 0xb24016827b0575 0xc5c0ca8245048e 0x1f743ea899d07a6 0x1a543cb827d067e) (w 0xe0c31586870702 0xec266834905ee 0xa7416782fc867f 0x2274247851f107e)) (q (w 0x163217ec3830d0e 0x155c1fc8391037e 0xcfe0a9833e837f 0xd4600b8b6b0156) (w 0xd6e3e180370f49 0x37616880dd09b9 0x1d5c168850708d5 0xaea1aec3810d2a))) (q (q (w 0xd72187c02f061e 0x1a1c1f0435d88ae 0xd743e283830c56 0x1e5c211803706b6) (w 0xcfc1798517002e 0xde17b803b099a 0x5c227815b0f89 0xbcc1c1868706a2)) (q (w 0xb4110830e82b7 0xc5c4ce899f07a6 0x56c22787c50fba 0x1a1c315879704fa) (w 0xe041c18695113a 0xbcc2668037019a 0x57c01bc3510076 0x3340b88344819b)))) (q (q (q (w 0xec19f84cd0846 0xdc0a7800d002e 0x3601d82f306a2 0x3a01bc017001e) (w 0x6ec008400f802e 0x147c59a83130622 0x9f41c186870af6 0xee12582fa8023)) (q (w 0x1e9c3ec804b0fb9 0x4dc28b80170f2e 0x1d2a066c3390097 0x29543ee87a701ba) (w 0x245c0f287970f8a 0xdc0668137002e 0x1c43d940dd801a 0x37409b800d002e))) (q (q (w 0xe0434a80b080e3 0x5c03887a70f2e 0x33409b8037001a 0x7b436040718672) (w 0xdc696800c8163 0x1232025c0710096 0x12c17b801700ba 0xdc0388d2d026e)) (q (w 0x6c4679400d801a 0xb2438489190992 0x27ec66f811b0206 0x20e40748a9b0d96) (w 0xeec4a783830d0e 0xde1d8870704fa 0x15ec025c457096d 0x17542de84c9007a))))))) (q (q (q (q (q (q (w 0x1f541c086950112 0x1f6400687d7002e 0xdc3eb405d85ee 0x1f1454d8607002a) (w 0xbdc3ec808900ba 0x1a1c41c83810d2a 0xbcc2de800d0706 0x12b43f540378f2e)) (q (w 0x1c618e87c480bb 0x22600b82090f4d 0x49201bc153006e 0x10ec48e865704fe) (w 0xb240418229040e 0x65427684f1085a 0x1e743c8879f066e 0x5c3cd829b020a))) (q (q (w 0x22741c08695055a 0xec438386df0706 0x2f22066c037001a 0x9b408983610ae2) (w 0xab43d587af0f5a 0x1d4417c832c81bb 0xdc06680dd0fe2 0xec436f83bb129e)) (q (w 0x5c0068383113a 0xf2450387f30b7a 0x3741c086950fe2 0xeec4a78037019a) (w 0xe0c44e83b10dbe 0x2cd2082c017001a 0x11f40ca8361066a 0x2444114412584fa)))) (q (q (q (w 0x4140ee81250fd6 0xab400b80cd01ba 0x1b7c1c18687113a 0x341dd894f0762) (w 0x1e42066c5d5006e 0xe0c44e801701ba 0xeec4a783b10dbe 0x33206ec037001a)) (q (w 0xf543c940cd82a6 0xe341e183dd00d6 0x26b404e808306a6 0x1e7c3d181950d1e) (w 0x1bdc3cd829b0f3a 0x1b7c1c1889d0702 0x341dd894f0762 0x20e06680dd006e))) (q (q (w 0x5c3f8832f03d5 0x341c08695055a 0x20c06680dd006e 0x77409280d6813b) (w 0x54c04e40d784fa 0x374066808301ae 0xe0c44e8687006e 0x46c00a8102806f)) (q (w 0x181c0748a9b0d96 0x1d4a041c7c5002b 0x27624188a90922 0x113c1c086cd024d) (w 0x5c00180150f8a 0x1a1c41c803709a2 0x20a001c7970706 0x133c15680ab013a))))) (q (q (q (q (w 0x1a1c41c83810d9a 0x44168800d0706 0xdc3cb800309a2 0xb44231874a8107) (w 0xc00780830022 0x54c01b84d10f2e 0x28b407387f48007 0x1fe413987f0801f)) (q (w 0x643cb827d001e 0xe17b800d0006 0x3e2a183290119 0xde3f8824b0745) (w 0xb6a001c1530005 0xcc2041c18b0486 0xad40dc808d84ea 0xb6c11d818b036e))) (q (q (w 0x15ec28f82430416 0x33c2ea800d055a 0x1a1c00180170f22 0x28bc27d409d8706) (w 0x31c5ff81b906f2 0xb6c11d818b036e 0x147c19383230486 0x16f4067856f0af6)) (q (w 0x1e6c00b87910f3a 0xbcc00683b10dbe 0x232063c2ad0006 0x147c15a820b048e) (w 0x2361c186870af6 0x3360eb8245107d 0x147c04683230401 0x15bc14d81fd0af6)))) (q (q (q (w 0x6542de85d50006 0x3341d887070dbe 0x1e6c1798383113a 0x343ce80170f22) (w 0x2954527850a811b 0x13f414881330ac2 0x4c3f040d7899e 0x2cd400881910252)) (q (w 0xeec4a783830d0e 0xc4c22b80708023 0x20e41328751091e 0xb241c1862b0d0e) (w 0x1e5c00882cf05a2 0x15bc2ea82f30b7a 0x7f2009c00d0006 0x132401e8071833e))) (q (q (w 0x9f436f83830c56 0xf616783b10e0e 0x20e43a780150659 0x4416883830d0e) (w 0x175417985bd0f2e 0xbdc00680030ade 0x340088013007a 0xc2de85d50ade)) (q (w 0x4617b879705e6 0x3459a80830a3d 0xc1c18687019e 0x132400580708027) (w 0x253c36f83830c56 0xec4383827d0776 0x16bc670400b859e 0x33c267825b0312)))))) (q (q (q (q (q (w 0xbcc001800d0022 0x7740ca80ac8023 0x1b7c3d687ab04da 0xf61d883bb129e) (w 0xe0c343890f1669 0xb2038c7970022 0x2f417e8613066a 0xbc22b87c501d6)) (q (w 0x65409282bb0ea2 0xe0c3158687113a 0x1f54016c2d104fa 0x3400b803d00e2) (w 0x4417987970baa 0x34156801101ae 0x272008c2f30006 0x1d6a017c08d018e))) (q (q (w 0x93c029848f064e 0xbc16881fd0e86 0x5c3c8829b0f36 0x1754001856f001a) (w 0x1c1c36f80110b7a 0xbda017c2f30762 0xf2009c02f0026 0x3400b80130942)) (q (w 0xbc1c086950baa 0x17bc10782f48027 0x38c386865703b2 0x1eac136829f19e6) (w 0xe0c31587ad017e 0xf61d887070dbe 0x2c18983c5091d 0x20e40748015063a)))) (q (q (q (w 0xb241c1862b0d0e 0x15bc22787c5059e 0x4c01e80110006 0xbcc2de802f04fa) (w 0x2e00b800d0baa 0x1fa40b4831508f9 0xf4168800b005a 0x5c017827d0026)) (q (w 0x16f42ea8003001a 0x25da005c01105e6 0xc008800b1872 0x2fa001c15305e6) (w 0x1032005c7b1198a 0x461c1883900da 0xe840cc824f1019 0x3a454d84130876))) (q (q (w 0x16642ce84570f8a 0x1c1c1c186871072 0x1632008c0110762 0x17bc2a085d90bbe) (w 0x90c5f1826703a6 0x1b3434a833b0a3e 0xc9410040138702 0xe0434a833b0a3e)) (q (w 0x34d200ac3b10dbe 0x3704526402d859e 0x3400182f0805f 0x2a9c55c80ec8007) (w 0x106a006c4fd135e 0x1e0a01ec4cf089e 0x4dc044406d8006 0x1c400c82f080e3))))) (q (q (q (q (w 0x1c66b987d68033 0x20e0ea819b06e9 0x6745ae896f0b95 0x293c0d085350a52) (w 0x2260a181bf0046 0xa34129824f00dd 0x1a54366860907ee 0x193432480db0d86)) (q (w 0xc5c52a81350e96 0x293c3e287a70fba 0x1ac0df8137002e 0x6403682f30112) (w 0x6fc4bb87d30f2e 0x2b3a037c01905e6 0x20c02b8671033a 0x15e00c801d0342))) (q (q (w 0x6241c987010011 0x11241fc802f01da 0x7400c8057149e 0x1f1405d8134805f) (w 0xbc0358a4f14aa 0x1b403782f305d6 0x73c106815880af 0x74017808500ae)) (q (w 0x6403682eb00de 0x1bc0a185d305e6 0x133c6e08558803b 0xb741758b4d0312) (w 0x740d6801905e6 0x2c45b5401980da 0x57200cc019002e 0x1ab46ce889d0622)))) (q (q (q (w 0x32a00ec24b0706 0xea017c83107f6 0x186c37784f10aa2 0xc4c03e80770c26) (w 0xadc04983e90622 0x1f64004824b0d5a 0x1f4c1c086f70faa 0x17340848a4f037a)) (q (w 0xbcc03680230baa 0x1e5c00c84cd0a2e 0xc7c00c403b85ee 0x1e5c17b803b00af) (w 0x2954170874a8077 0x74c177853d0cb6 0xc441898705003a 0xc00b86ad1b6a))) (q (q (w 0x175426885170b7a 0x1e5c3ec801905e6 0xbdc02b803b05ee 0x4244bb403b8f2e) (w 0xee26682f30076 0x1b400b850d0f21 0xec17b80570032 0x1b400b812e8077)) (q (w 0xee1a7803b05ee 0x1dc0c78d7d093d 0x1f1422b875080af 0x15f41f680e101aa) (w 0x6417982810232 0xc4c02b815080df 0x1ab46ce84f7053a 0x6400180170496)))))))) (q (q (q (q (q (q (w 0x1bc3ec8383113a 0x15e17b87970076 0x72007c29d001d 0x134400c80031afa) (w 0x15c17b87970fb2 0x7b419c80038076 0xe001806d06da 0x133400183490fb9)) (q (w 0x64124899c803b 0x1e5c00e82f70077 0xf746a280ae803b 0xc1a383fd08da) (w 0x7600e87d305e6 0x1a543cb8b490fb9 0x7400c82f70702 0x15e0f28990803b))) (q (q (w 0x158c6378d0f0be5 0x15c267860d0312 0x13f4530816b0366 0xec3ee4057922e) (w 0x1b402b87970f4e 0xbcc001801d002e 0xee55380ec803b 0xffc2278b5901f5)) (q (w 0x1b40118003003a 0x7ea02bc01905e6 0x34b44d784cf1afe 0x1b400b805719fa) (w 0x741ff82f30032 0x2ac001c34f0006 0x3cc0d582c4802f 0xbcc23180168033)))) (q (q (q (w 0xe00187b6803b 0x20e400180750269 0xe00e87c50706 0xc179844f002d) (w 0x2a5c3db4003869e 0x761768002802f 0x1fea02bc1630005 0x1772036c7ed0642)) (q (w 0x1fcc3fa82591246 0x1be1c087150f12 0xa036c06d0fed 0xa240014075850a) (w 0x2362e880028113 0xa049c1f50005 0x484001409d8602 0x2be1818002815b))) (q (q (w 0xa058c11f0005 0xc3400140bb8616 0x31e1848002817b 0xa06ac5cf0005) (w 0x740f340d7860a 0x37600e81e281b7 0xa070c1e90005 0xbfc00140e383e6)) (q (w 0x3ae145800281cf 0xa076c01d1105 0x298c00140f3842a 0x40e0ba800281f7) (w 0xa082c8930005 0x21d40014109916e 0x46e0c080028233 0xa08fc2310005))))) (q (q (q (q (w 0x2dec00141219732 0x49e5358002824b 0xa094cb8d0005 0x3114001412f846a) (w 0x4d600e8a668267 0x4720a8cabd0005 0x5b4001411d803a 0x56e12a800282b3)) (q (w 0xa0aeca650005 0x98c001415f8526 0x5a6214800282c7 0xa068c0d10005) (w 0x434001416b84ee 0x5b61518002821b 0xa000c01d0001 0x68c0014171857e))) (q (q (w 0x6061b3800282eb 0xa0c8c21f0005 0x365400141998352 0x6761bd80028337) (w 0xa2001c4430005 0x7401f4029803a 0x4600e8010807f 0x167200ec2190311)) (q (w 0x37c04c809b067a 0xaec035804c8133 0x1a1c41c80e91536 0x26e17480d0809b) (w 0x165a0cfcd1f01a1 0x68e19e878f15e2 0x1fb20d4c1f7155d 0xac0ea41b19a36)))) (q (q (q (w 0x2da44c381408367 0x1e1a0a0c00504be 0x1e3a07fc0ff10ca 0x50a0ddc7870642) (w 0xc1c3db40af815e 0xfd423b811c837b 0x5240b2809701ca 0x10c1c6816700d6)) (q (w 0x132419089ad03a6 0x1f643ea87d70fba 0x1bb41c188390f06 0x15c266817107ce) (w 0x194433380dc8087 0x1cdc23786ff040a 0x2ef402083210a86 0x1f643ea87d702ae))) (q (q (w 0x1b341c188390f6e 0x53435b83810dee 0x10c26681710fba 0xc63e9803100ae) (w 0x238c09d8cc71445 0xb7c2d0846507e2 0x1f543ee87a712ba 0x1c541c1869b0fb6)) (q (w 0x1cc2021ca730702 0xc204bc19904c2 0x10e3c180570086 0x3761a9806b03a9) (w 0xabc158841102ca 0x132400984b70022 0x1e9c3ea87d70fba 0x15c021816d14e6)))))) (q (q (q (q (w 0x1f4c3c180310206 0x53c6048b6a8023 0x46018801102af 0x1b9a021c0430fa5) (w 0xd5401481c1022a 0x2a6c03f83590992 0x1edc3ea87d71a9e 0xf9c37086c50f06)) (q (w 0xe0c41c87c51402 0x12c0094029829a 0x1f5c3ee87a70052 0x16f42b787830faa) (w 0x10c3e9805714e6 0x55c08180110062 0x5d403340118062 0x4ca009c0110fa6))) (q (q (w 0x60411981411a42 0x7c5b580a48053 0x4e3e980130022 0x1bdc3ee80710f4d) (w 0x1f6402b801f0702 0x7fc06840318206 0x12e08187d68087 0x132401d85310195)) (q (w 0x19e1ee82868077 0x2140b2819b10b5 0x8c033803b00d6 0x1b841c086cd00ae) (w 0x1f54018810307ce 0x4400981b50096 0x6740c840138fa6 0x4c052402381c2)))) (q (q (q (w 0x4400f8b6b0fa6 0x3543a089728023 0x13c04882b88027 0x2294030814a8063) (w 0xc843eb403b829a 0x12e3ec87d50fba 0x57c02b804f83a6 0x1f143a4843880c3)) (q (w 0x1c64ae878280cf 0x16345ab80491161 0x21c0ff8211023e 0x1841ff80450386) (w 0x15c070801102be 0x1cc404580c880ff 0x2da2048c1f70352 0x2963988aaf039a))) (q (q (w 0x22415580c30b69 0x13840c480f10182 0x38c07082431a42 0x292061c3810d2a) (w 0x8458840c9821e 0x90c06182690f8a 0x18404887a70192 0x15c07180e10322)) (w 0x53445283810d2a 0x10c15f00fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1992482575180009390086),(1,2056419),(5,76171477274750967471407154),(6,5111783787106199814665387959042215),(7,61147023404446352143336132103339712560),(8,15436873774),(9,139104395993303),(10,170161124152290926347941646155927305633824),(11,1540357530223042582),(12,100615582703662),(14,810742502336348206),(15,1581239),(16,614087779435561500565456666656),(17,1121496924006006830),(20,1085485719978303534),(22,487304290122605574295806784790333489512486),(23,614090803558139193378997846158),(24,767597786059655993858046869529),(25,343),(27,53174150463260288632216846802960637984),(28,1121523315238363278),(29,100065758937102),(30,9187564044875917435086),(31,3911173644627768205335),(32,100955857984391787460165643),(33,1121496924005982254),(34,623996742093032377857737351310),(35,66528037314615),(36,16846266539),(37,1135039063198056490),(38,1072109273029487190215083016224),(39,1135039063198056619),(40,117659958247450),(41,132506251927705),(43,253),(44,61057284817148273964965934),(45,37480648475195075696345126),(46,1080992568865325155),(47,3154378774),(51,1540348732519940166),(52,3209985700643714891790),(54,76171477301772560404144170),(55,623996742056138889708103450730),(56,819721656997380128),(58,12282405043),(60,123700829937687),(61,614090803521155609590000640032),(64,74962256072979098611605536),(65,70730646913613842355404934),(66,113809051181102),(67,113809051148334),(68,12148170899),(70,2056427),(71,1040455770146414638),(73,15771983918),(74,68727597793372),(75,623994626214575594434670706734),(76,13651644583313924087827),(77,136901479964718),(78,16845791387),(80,157239759601690),(82,5111781311226121239383643998240814),(85,15034073120),(86,10537361547),(87,1400987),(88,10537361555),(89,1040449725315375251),(90,116010692018355),(92,15099944983),(93,16778608794),(94,137450900242586),(95,8634112159971266789426),(97,2810231495170198628538307527209077987801940000),(99,16778674330),(102,91277847448042775972798509),(103,139104395567159),(104,16711606438),(106,2072827),(107,11946770586),(109,1342130966025822218),(110,1053956121519775759),(112,11611234350),(113,11476754478),(115,16845791403),(117,12282388627),(118,10537361542),(119,16174809121),(121,113811265773614),(122,1139547611030405301),(124,7932924208294592069678),(125,139104932823221),(127,59489240927859545990965213100329287718),(128,76171477301774764258885692),(129,235),(130,15771975834),(131,123709486981143),(132,16979935386),(133,132505379897520),(134,2072801),(135,13825630351),(137,886435798775146797731880108079),(139,64685206127272410330783790),(140,16980000922),(141,91269868142638),(142,126115634181390342),(144,819754099637698711),(145,123708950945945),(146,819754099637698706),(147,100616455241875),(148,138004280434854),(149,74962293200720958181728424),(151,7121240434258193014830),(152,123708011454488),(153,100617327837352),(154,1918668573440794230794),(155,2072811),(156,1121528813870309552),(157,1693419988130259017),(159,1035945567408742414),(161,250),(163,114363102093451),(164,157232310468622),(165,157232310435854),(166,428),(168,9335169525961721282732),(169,33),(172,14429905043),(173,1126000522492428334),(174,137451168759978),(175,15771844654),(176,2878016373708214689802),(177,129204562903086),(178,2147663886),(180,1130540411842781353),(181,8892154900677513232430),(182,1035941725963640878),(183,15533275508329985531926),(185,8486470663288824971407),(186,13893034119),(188,62129319632943),(189,13652112885100960956434),(190,264935792871278699685022531606),(191,3154378778),(193,9298244509316563935374),(199,31131758528153741401669642),(200,94018043166766),(201,15033139232),(205,100617327558790),(207,9298280541413661139123),(208,8486466158039661658246),(209,916151800548456154392152391734),(210,127004935774254),(211,8855446083207043825806),(213,100616522227758),(214,127005875298350),(215,127004801294382),(216,1117021365884354659),(217,8634008563437687357575),(221,76170812957712806169722922),(222,108208011521562439939965134),(225,74962293200719307437891782),(226,932356186828791854),(228,1135044009724444696),(229,8486470661086043586694),(232,9298239982621621100591),(234,1053956125546889354),(237,1080977723311267982),(240,15034196000),(246,123708950945825),(247,9150666051479267237934),(248,1053956125547126926),(251,132504104607790),(252,1053936882281431087),(254,503677388511116231227065908077701942927404),(255,94019452526638),(262,97317987409966),(264,97318255845422),(265,97318256042030),(269,8560329705972183662639),(270,8707673947492133757067),(275,8486322022506594091054),(276,11142342363015744405542),(277,463901001410535466),(283,12953428014),(284,96767157788718),(286,932338592495231022),(287,130307833249834),(288,131953543487535),(294,157240565883023),(296,1085468126920122414),(299,623997044324487282064853745711),(301,1121523315976249390),(302,1040455773166034990),(303,14429577351),(308,1441187618644951072),(309,127005875388462),(310,1053968769527603264),(316,932338592495321134),(317,2029376059480614297610),(321,132503232192558),(326,193520556802080),(331,69823804979453883109933103),(336,1040455770548789294),(357,74962256293718159294316590),(362,1693419988130267192),(364,623997044324487282064853655598),(371,1040437628204556334),(372,100616656707630),(381,1657386792527921200),(396,1711436585663037500),(397,792727003308638254),(400,563012083009773610),(405,9298194926832661831741),(414,1053968768856514614),(420,1139543212648317135),(421,76171477306276165736333480),(427,13577925140668169986156),(431,1000363755068018761908720402476),(433,5839044663),(434,1121523315976560841),(438,12282200097),(440,8523413693231168536710),(447,2398324453952643661847),(448,413),(449,432),(451,131954281717937),(452,118211594469526),(470,911198831170329078187952701488),(472,420),(474,58830852251686),(484,4464621008333423632416),(486,75264524642109966758838415),(497,4612194978516896579613),(499,424),(502,2147696662),(510,6510215200),(520,58830784872486),(529,1139543212648317134),(536,72846304045475188767637681),(546,58830448975883),(549,1657386792259280944),(550,53332488618016),(563,5030631855191235327246594361122848),(568,355820107911782432),(575,123709890822301),(576,508950192964624416),(577,8855477611153751400601),(583,35738154827808),(589,58830784905258),(593,1135030264285855792),(599,463901001410535438),(601,193527871709216),(603,105563317280823),(617,463901001343385614),(624,96723215973969593341706272),(639,13824688150),(644,4362461216),(650,1499200),(655,35737886392352),(662,139104396075184),(694,188028702875718),(703,14020088509751939129436),(729,15436669079),(732,113261911916559),(739,30239925518358),(749,7626810005599242411798720026673208),(781,213308745809960),(782,222652312666118),(783,224851335921670),(786,3449143),(791,74962256293718160435380270),(819,3186987),(824,1085462629361762350),(835,3547447),(839,13208332681418425950255),(845,3547457),(847,28110587807869520008265734),(854,508942496047685664),(859,3514703),(864,12886179873),(866,3514711),(869,1288077325875019802),(880,3481959),(885,1040455773166624934),(890,1013428127551553686),(899,3449203),(901,623996742093032377856596476104),(915,68727597662268),(920,9298244509318241452204),(932,117659959230487),(960,9298240005716868702286),(989,596757829582516449792287637680),(1000,1277985),(1029,83571004416057),(1030,562985690770702365),(1055,11142297321521979711530),(1062,11806425149669892284448),(1069,12282380311),(1074,11437526296992653131814),(1083,3514721),(1084,3481903),(1102,3547439),(1106,3514655),(1122,16779059407),(1129,15101075609),(1140,9298212941231439749181),(1141,13208413754460270542886),(1152,16106922065),(1166,32340684347767820887670790),(1173,131955220553809),(1175,1135043459364593742),(1195,8389599288),(1198,544971292731113504),(1211,16711950540),(1215,1914056233065988110),(1218,132506252378321),(1219,1728658),(1220,1130521717258764434),(1235,11806479192865420607517),(1240,12953297049),(1249,1040449725517127830),(1253,1085494518957400233),(1280,1288129554824822810),(1289,1581105),(1292,297139463225581012236298698758),(1296,75264524642109967228846280),(1305,9150666051479267508390),(1308,9150404801458388541468),(1319,16711868620),(1321,1044962122311319758),(1334,127005875372078),(1337,16174817326),(1342,1044962122311327951),(1356,9150666051479267893455),(1357,1288077325875019790),(1367,623996742093032377854448730280),(1369,1040449725315334290),(1380,106114751733806),(1395,96768432914478),(1400,1116992771535577142),(1405,1819489987075645487),(1426,134702389682322),(1443,127008760782983),(1449,128657693171850),(1451,1049465171377447046),(1459,916151800548483178192161341490),(1460,96768164479022),(1465,3288653839),(1482,13824811023),(1491,138553498763357),(1524,132504104632497),(1528,927841582420713487),(1540,132504104468526),(1548,9298276032309361516649),(1558,1581089),(1571,1135039055613829232),(1591,1121528813870252205),(1601,123708011577497),(1612,166033839480874),(1621,1396163716999208998),(1629,222654258888719),(1635,1837537373954220104),(1648,136905574195431),(1653,1396207697397170198),(1655,213858702778378),(1663,891425031574052344718489354278),(1664,16175046832),(1669,9298244509318174482601),(1679,9298280541413661106343),(1687,96768433111086),(1688,96768432128039),(1689,1010267275345448851108805279782),(1693,12282282007),(1694,93469629595694),(1697,11437801047356919398438),(1703,14362787863),(1712,13208350699117684908079),(1721,13577366650333239713857),(1727,1040455771018895529),(1730,1139548160853024941),(1748,9335178538109181444277),(1759,1396163716932059174),(1760,132503030833198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2496832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xea030c15f009d 0x7dc0bb80a500d6 0x20343ee407f9812 0x138413480531472) (w 0x14e3d383810d2a 0x52c06389891a9d 0x6140358025051e 0x90c55780a50472)) (q (w 0x14030807f00a6 0x15c0a688a50042 0x86008815f01c2 0x44012cc830075) (w 0x2201dc22700d6 0x5b4113803b025e 0x21c0d9823c8077 0x34f201dc16d0076))) (q (q (w 0x14e5738ac9036e 0x5cc030c8d30e91 0x34c012812f130e 0x2294029806b0296) (w 0x1d2400b4025829a 0xac46989890f8a 0x160028d3d004e 0x1ac12f80610295)) (q (w 0xec01280bb000a 0x53436288a50042 0x422002c01102be 0x90c03840178042) (w 0x2d9c07f818b1a5e 0x1e9c03780d704e2 0x1b843838005002e 0xe0c1f383b10d0e)))) (q (q (q (w 0x1601087db02be 0x5e08481f7012d 0x90c3c1895d0f4d 0x1400b8057012e) (w 0x160af80210fb6 0x1e2a00bcd4f02c9 0x42010c7890376 0x1e41f64025821a)) (q (w 0x4440088a010f06 0x54c0a688a5000a 0x9e0358016800b 0x14015c44f0021) (w 0x5c06e83628077 0xec3c1816d0f8a 0x51427f403b8206 0x14227801700a2))) (q (q (w 0x3ba002c03b0022 0x54c002403b94e6 0x1d8c25b89a6800b 0x3540ad40538fba) (w 0x5d40ac819080c3 0x34c0934071800a 0x20c03581ff0296 0x2294071819100e2)) (q (w 0x140ba8103029a 0x90c405826880e3 0x9c40cd800b01e6 0x48c03887db01ae) (w 0x5d400f801100c2 0x40c00283830d36 0x1c6462801080c3 0x354027c103009d))))) (q (q (q (q (w 0xe4c37a407980e2 0x21415e801d00b2 0x3ac0cd827901e6 0x5d400880d700ea) (w 0x4d424d4059800a 0xa74474832b05c6 0x123c1348203071a 0x214121801d0342)) (q (w 0x66c005803501e6 0x16406b827100ea 0x1c406a80790fb6 0x7c1c1869b00c2) (w 0x2e081800502ea 0x38c021844f0105 0x7600281750022 0xd6005810301ae))) (q (q (w 0xd40758d1f04f1 0x40c0058057003a 0x7b41b6400b800a 0x2e00280110016) (w 0x3e400981ff0089 0x5d4071819b0022 0x8442c74013800a 0x38c009808316ae)) (q (w 0xffc0e1800502ea 0x16cc16340138022 0x2f406a8045041a 0x4ac2c78dc10266) (w 0x140e1801304a2 0x342009c01107fe 0x20c22f87bb041a 0x76002801102ea)))) (q (q (q (w 0x740428183022d 0xffc00980570056 0x40c00280110016 0x46403a81508017) (w 0x13c0708103000a 0x760d580088027 0x1d2c00c80f70395 0xaf40e5401985ca)) (q (w 0x147c1218d2f0356 0x54c06b80eb0032 0x6f400f87a70fb6 0x2c00983e70dc2) (w 0x12a009c0050206 0x74c070818901ea 0x66002809b0206 0x64086819f01ad))) (q (q (w 0x4e00280110026 0x3841748213155d 0xf7411f858c8033 0xa403587b7027e) (w 0x1d4141819b014a 0x38c02b80190582 0x1400981d301c2 0x42a00cc1030016)) (q (w 0x4fc1ee870b069a 0x2b9c0e5806b0f6e 0xa0c0d582bd0696 0x35c03a80eb02d6) (w 0x2c00c8251021a 0x1400880130206 0xaac2d889848017 0xb0c10980a30b1a)))))) (q (q (q (q (q (w 0x62402480e701a2 0x26c00880e10046 0x35c00cc0050286 0x25da011c0130016) (w 0x2b9c004821d0aca 0x5ac14181330356 0x64011807501d6 0x44009800b0136)) (q (w 0x4e057800b800a 0x123c12180a115cd 0x660a688a50202 0x8e163824d0235) (w 0xd4c1d688eb0655 0x2b40a381c507ba 0xc6c121800900aa 0x140ba87d9003e))) (q (q (w 0xfb2014c18b0fb6 0x2c015c11110b6 0x740114035800a 0x5543b180b1015a) (w 0x2c00f87a7006a 0x76002814d114a 0x9e401481530031 0x4c0058111003e)) (q (w 0x1b841c086f7004a 0x74075810307ce 0x34ec1f64019800a 0x72c0de40238356) (w 0x4441f680d30046 0x2c07583e70dc2 0x14081801d0032 0xa0c18d401982a6)))) (q (q (q (w 0x6400e807501d6 0x4e00580050026 0x4400e810d033d 0xaa008c0050026) (w 0x440778143013a 0x16002801f0016 0x2e16582130681 0x534362856d0f89)) (q (w 0x7c40ff84e88023 0x133c54c801106a6 0x1f4a009c00502c6 0x4c05540198966) (w 0x594035800a8027 0x133c00987830172 0x2e616800502c6 0x1e0c3ed80470f4d))) (q (q (w 0x2e06b800b0fb2 0x4e00580e70285 0x19a00ec90107f9 0x234c01783530066) (w 0x24042801d0fa6 0x4142678a9903de 0x62200ec013000a 0xb9c00e8089046e)) (q (w 0x760058013000a 0x6409880310f05 0x1a1c0a688770686 0x28cc0c5801d0706) (w 0x141738105099e 0x171a00ecc2d0026 0x133c54c87c501d2 0x23c519818b0f06))))) (q (q (q (q (w 0x4c0058271000a 0x1f6a00fc103099e 0xe0c34387a71a86 0x133c0028a330316) (w 0x36fc3c1402384e2 0x74011800a804b 0x43c69e401d8206 0x740c281a5051e)) (q (w 0x4c0058005003e 0x7c2009ca730017 0x24c1b486eb03fe 0x30c38a85da803b) (w 0x9740c880e10702 0x168404984cf000a 0x1e9c16987dd00ae 0x1f6c009800b00ae))) (q (q (w 0x2dcc00b401f8f06 0xe0c4ae86871956 0x1f6c3d3878305a6 0x5e009801f0f8a) (w 0x5a00fcc0901dd 0x35c00bc00b0076 0x90c69882b48047 0xb4c1c1895d0d0e)) (q (w 0x9c43d387830fb6 0x4e00b80230026 0x1e9c3c182d300d1 0x2c01d8012802f) (w 0x1932009c0af0017 0x1e0c36580e902de 0x2a6402840238f8a 0x133c0058111000a)))) (q (q (q (w 0x41c00c40298206 0x1f140a688770b72 0x4441f68a010292 0xa40a688a50016) (w 0x1f1400b87da8033 0x62c03580b314e6 0x146978ae70636 0x5e00580130032)) (q (w 0x5c0fb84310045 0x1400c800b0222 0xc6a00bc103099e 0x4c0058ae7021e) (w 0x25743ed4017802e 0x90c0fb87830f4e 0x57200bc019002e 0x234058831b070e))) (q (q (w 0x2c61686c1185a 0x3b2009c0170026 0x133c3e8800503de 0x7c0058013002e) (w 0x29b2005c017029e 0x50a009c62f1afe 0x2c00980178006 0x4cc1354013800a)) (q (w 0x24c07084cf1396 0x66002800b0026 0x6b400c816b04d5 0x2e002800b0026) (w 0x42009c0330ad9 0x38c0ea801186a6 0x24c2678005003a 0x2dc2d884188033))))))) (q (q (q (q (q (q (w 0x30400fc0890556 0x1ac0b280d30e92 0x96c0c4801d0032 0x3840028093099e) (w 0x2a415540198016 0x7604483890b92 0xe0c3c1869b00a5 0x7c3d380c50182)) (q (w 0x22408c84e3003a 0x24c267825b0312 0x76002800b01c2 0xaa4529843d016d) (w 0x22400e84df0b96 0x24c267825b0312 0x7607080050016 0x74069801909fd))) (q (q (w 0x2da200ec0190682 0x38c00c801d0116 0x4427440198322 0xe404984cf0426) (w 0x1400c82110016 0xbec22587808023 0x1f6412183810dee 0x84c27284eb0022)) (q (w 0x64404481190032 0x24c267825b0312 0x4607080050016 0x1f743ec854305f5) (w 0x13ac1c086f70fae 0x6bc15084e50486 0x24c267800500ae 0x640a980108033)))) (q (q (q (w 0x120c07e4011815e 0x4409240199566 0x172c26f81da803b 0x34f41a180d7164a) (w 0x24079808504de 0xc047801d030e 0x44002800b0176 0x48405a89c2803b)) (q (w 0x35cc3be401f81ae 0x1e2c3c4878f0f0a 0xe0c1c0804d0dee 0x2d4c01381a68047) (w 0x8dc0118217027a 0x40c06b827100ae 0x62c2e340238f8a 0x1d2409e82171a5e))) (q (q (w 0x8c091878308fe 0x62406b8271014e 0x40c267808f06ca 0x44002800b003e) (w 0x64a00fc01d000e 0x15c2278023974e 0xd4c00940298016 0xa43e2802703aa)) (q (w 0x74003801f0206 0x4c04480d68027 0x4f2009c011003a 0x113c032801d83c2) (w 0x9200fc00b149e 0xdc40c583830d0e 0x9c4053801f0f8a 0x23c092818901ae))))) (q (q (q (q (w 0x440028105099e 0xa343e9401f8026 0x21dc00f8057174e 0x7e005844f029a) (w 0x92013c01101ad 0xdc40c5802704e2 0xe0c00f86870f8a 0x4c0028103099e)) (q (w 0x113c031801c803f 0x260058009149e 0x1f141b8818b0049 0xa941c186870012) (w 0x1406b82710112 0x4400f80bb0006 0x1d2467540098026 0x8c227846306e2))) (q (q (w 0xe0c34380d704e2 0x2ec00180570f06 0x1400580130012 0x2cc00c40038022) (w 0x1408184cf00a2 0x1132004c0030222 0x113c5d387d31256 0x53445286cb0f8a)) (q (w 0x2407681110f06 0xe00580570006 0x6bc69e8017168d 0x240a980028013) (w 0x2882001c0050022 0x19c41c283cd0272 0x5a40c48c6f1b82 0x50c02b84cf05b2)))) (q (q (q (w 0x3382004c0050206 0xffc2514011854e 0xf4251400d801a 0x4406b80ed001a) (w 0x61c3988a730486 0x4a416c81af0012 0x13f40818143099e 0x1400580570006)) (q (w 0xc0d680d08007 0x3582001c0050016 0x1e3c3f787f51832 0x1f540bc8782800b) (w 0xd5c2bf40098fb2 0x234c3eb8ba70a86 0x2600480028017 0x1eaa006c0810f5d))) (q (q (w 0x3400283c90642 0x1b84037806d0042 0xfc0a4400587ce 0x20fc3ea401182ca) (w 0x4e1f388790496 0x5ea00bc66701b5 0x247430f82750d7a 0x5f404c80e501d2)) (q (w 0x65419084f103be 0x1ecc3d6811304da 0x661f386e10f56 0x3e3f4800f0fdd) (w 0x7613a82c90569 0x1fc4066802d0029 0x1c0fc401580ba 0x36145f4828f0a5a)))))) (q (q (q (q (q (w 0x1e06a81090232 0x247413a85a5017d 0x16c0be809901ca 0x44c0ca84f50822) (w 0x1eac3d8877d0f5a 0xec438383e70dc2 0x219413f8cba803f 0x1042010c7f315f6)) (q (w 0x134c41f802100b6 0x189400e83e710f2 0x91c48e40218762 0x12bc008809901ca) (w 0x1c1c0a688a502ca 0x761d88625003a 0x257410381b103f9 0x74111851f091e))) (q (q (w 0xf9c370856f0042 0xa010c3b10e0e 0x175409b801f0a12 0x8e0018009000e) (w 0x1b8a012c3490845 0x5f40ef8cff19de 0x1a3c0c4805b0372 0x1eb41368195019e)) (q (w 0x17542b787ab0efa 0x9428483e70dc2 0xc00380230b7a 0x42003c009099a) (w 0x255a008c14d114a 0xb3415a402385a6 0x18741af402584ea 0x3940ef81d70992)))) (q (q (q (w 0x59426980110132 0x9438383e70dc2 0x1cc1d88625032a 0x187c69940278006) (w 0x26407281c703be 0x1c1c0b284af09a6 0x1b840ca84d50762 0x1fcc039802987ce)) (q (w 0xc2b780270362 0xae1598956804f 0x247416b81c705a9 0xac012822d045e) (w 0x59404c80e5005b 0xf9c43c83810e2a 0x1fa41d887070c4a 0x1fb43f780730b42))) (q (q (w 0x1a7a013c003004e 0xa6439383190752 0x1042017c09f0002 0x111401781970036) (w 0x53445281650292 0xec438385990e4a 0xbe1c087150276 0x1e1414c8cc70e4d)) (q (w 0x2fc402280010c3e 0xbc035807d00ee 0x1e242cc813b013e 0x1e3c19e878d15e2) (w 0x1c1c01387870346 0x40c1c083b10e2a 0x600380090006 0x1e00884c90051))))) (q (q (q (q (w 0x15bc00380730005 0x1f5400180078b7a 0x600480010206 0x6c1bc81c71431) (w 0x2620883b5045a 0x60a980010f05 0x20fa008c2410681 0xa61f388791426)) (q (w 0x21e40148c990fd5 0xc05d81d307ce 0x4c3d34029811a 0xc08281d30fb2) (w 0x5c30d40138052 0x4e0098782802f 0x10440ef837902c1 0x8a41e0817d1ac2))) (q (q (w 0x20442682cf006e 0x3546d4801f00f6 0x21e41c086950baa 0xa60ca83e70dc2) (w 0x13c4240816102f9 0x77c1d887070032 0xf9c3708d6106f2 0x34018c1950822)) (q (w 0x5a002c06f000a 0x74103803100ee 0x1ab442682cf0452 0x21e41c086950032) (w 0x6541d8870707ce 0x1fe400a87ae801b 0xa400285bd001a 0x1b8443c8295032a)))) (q (q (q (w 0x3546d4400587ce 0x2134169800f0fda 0x1fac3d5824b0d5a 0x1bdc34a8011000a) (w 0xc00987830702 0x25fc1f340058002 0x77c0c6827a801b 0x34116816503ae)) (q (w 0xc03983e710f2 0x14243d5400f852a 0x400782430682 0x3e08187e90006) (w 0x40c0028007004d 0x7a003c003001e 0x74c08440118042 0x340407d40138456))) (q (q (w 0x90c1a080110486 0x65400385d50026 0x40c0028001001e 0x2640c740078006) (w 0x8b40b281df03ae 0x1c1c1f38879001a 0x9140c7400d8762 0x16f41a080090efa)) (q (w 0x26121856f052a 0x1e340d18af1005d 0x3404c84450012 0x1e3c03981650292) (w 0x21e40a688a5052a 0x1e1c1d8870707ce 0x32004c789067a 0x1e243c3829500e6)))))))) (q (q (q (q (w 0x63c00d84d8801b 0x52404c84450c3a 0x1b840a688a502ca 0x3e1d8870707ce) (w 0x894111805b09b1 0x1df41228afb001e 0x175400682430682 0x1e1c19e87890012)) (q (w 0x40c1f386e1000e 0x414a8003000a 0x4440bf400182a6 0x8b2000c0030002) (w 0x8c3fb400586fe 0x119c23881d10496 0x115c3a940078666 0x1606c80050496))) (q (q (w 0x1bdc3a589b10015 0x1e9c3ec83810e4a 0x2a6c3e281c9000a 0x59406c814d114a) (w 0x15c0818383113a 0x1600180730006 0x22941f180410239 0x1f4a004c14d0d6e)) (q (w 0x39406f8009020e 0x534452814902ca 0x1fdc623802c8013 0x1a1c3ee80090fe2) (w 0xe0c44e83810e2a 0x1f140b280e501be 0xc0a688a51536 0x4b44d8875e8013)))) (q (q (q (w 0x1e943a380950632 0x1f0c3c0892f0f82 0x5940a480d90012 0xe04392814d114a) (w 0x145ca8003000e 0x16001810300ae 0x1ec43d685a10059 0x22741c087150d0e)) (q (w 0x1e07280df0706 0x2472004c0230fb5 0xb54117802505ae 0x1f5c3ed85a10056) (w 0x1c685821b09d6 0x1c5434387dd0012 0x227400182570702 0x59407280df0706))) (q (w 0x40028b95099e 0x16081800300ae 0x1bac53e81cd052d 0x1f14074805e800f) (w 0x1408184cf000e 0x14543c180030002 0xa980030a12 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h97 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3908 u45 45) u72 72) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2496832 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1074 u81 81),Z2051,(R u63 Z3267 63)⟩,⟨Z319,(R u57 Z1254 57),Z2369,Z3572⟩,⟨Z565,Z1492,Z2680,Z3832⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u108 (R u98 Z1827 98) 108),Z2897,Z4039⟩⟩,⟨⟨(R u65 Z125 65),Z1130,(R u34 Z2125 34),Z3328⟩,⟨Z429,(R u18 Z1305 18),(R u63 (R u15 Z2402 15) 63),Z3635⟩,⟨Z652,Z1510,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z948,(R u34 Z1911 34),(R u57 Z2966 57),Z4063⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1181 u95 95) u119 119),(R u108 Z2203 108),Z3437⟩,⟨Z488,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2476,Z3718⟩,⟨(R u15 Z725 15),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2753,Z3923⟩,⟨(R u18 Z974 18),Z1958,(R (R Z3092 u44 44) u59 59),Z4112⟩⟩,⟨⟨(R Z272 u2 2),Z1217,(R u108 Z2267 108),Z3498⟩,⟨(R u15 Z525 15),Z1411,Z2636,Z3789⟩,⟨(R u15 (R u8 Z786 8) 15),(R Z1769 u33 33),Z2793,Z3950⟩,⟨Z1043,Z2016,(R Z3201 u61 61),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1082 18),(R Z2062 u72 72),(R u63 Z3271 63)⟩,⟨(R (R Z347 u72 72) u79 79),Z1267,Z2375,Z3582⟩,⟨(R u108 Z595 108),(R (R Z1496 u94 94) u95 95),Z2691,Z3842⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 (R u98 Z1839 98) 108),(R (R Z2906 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3337⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R (R Z2430 u79 79) u109 109),Z3644⟩,⟨(R (R Z670 u79 79) u109 109),Z1515,Z2734,Z3875⟩,⟨Z952,(R u34 Z1922 34),Z2978,Z4070⟩⟩,⟨⟨(R u65 Z226 65),(R u8 Z1190 8),(R u108 Z2252 108),Z3460⟩,⟨Z498,Z1395,(R u57 Z2499 57),Z3745⟩,⟨(R (R u15 Z748 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2762,Z3929⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),(R u108 Z3111 108),Z4118⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1231 u72 72),(R u108 Z2271 108),Z3521⟩,⟨(R u15 Z531 15),Z1416,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z793,Z1789,(R Z2802 u114 114),Z3956⟩,⟨Z1051,Z2025,Z3220,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1103 82),(R u57 Z2074 57),Z3290⟩,⟨(R u8 Z378 8),(R (R Z1286 u81 81) u121 121),(R Z2379 u109 109),Z3602⟩,⟨Z618,Z1501,(R Z2696 u114 114),Z3849⟩,⟨Z926,Z1881,(R Z2911 u128 128),Z4050⟩⟩,⟨⟨(R Z165 u2 2),Z1156,(R u98 Z2161 98),Z3357⟩,⟨(R u65 Z449 65),Z1344,Z2459,Z3680⟩,⟨Z694,Z1525,Z2744,Z3881⟩,⟨Z963,(R u98 Z1938 98),Z3007,Z4077⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R u108 Z2256 108),Z3465⟩,⟨(R Z509 u66 66),Z1400,Z2594,Z3761⟩,⟨(R u15 Z778 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2778 u50 50),Z3935⟩,⟨(R Z1021 u92 92),Z1999,(R u127 Z3165 127),Z4123⟩⟩,⟨⟨(R u8 Z307 8),Z1235,Z2342,Z3539⟩,⟨Z542,Z1453,Z2654,Z3813⟩,⟨Z815,(R Z1794 u97 97),Z2872,Z4019⟩,⟨Z1058,(R u8 Z2029 8),(R (R Z3227 u94 94) u128 128),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3321⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),(R u63 Z2390 63),Z3618⟩,⟨(R u15 Z630 15),Z1506,Z2707,Z3860⟩,⟨Z937,(R (R Z1903 u97 97) u109 109),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4056⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),(R (R Z2195 u44 44) u59 59),Z3405⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R u108 Z2466 108),Z3688⟩,⟨(R Z720 u94 94),(R Z1628 u31 31),(R Z2748 u119 119),Z3885⟩,⟨Z970,(R u98 Z1948 98),(R (R Z3015 u114 114) u121 121),Z4105⟩⟩,⟨⟨Z244,Z1210,(R u108 Z2261 108),Z3491⟩,⟨(R u15 Z518 15),Z1404,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u15 (R u8 Z782 8) 15),Z1763,Z2783,Z3944⟩,⟨Z1032,(R Z2009 u119 119),Z3197,(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z315 15),(R u57 Z1245 57),Z2349,Z3553⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R Z2671 u50 50),Z3828⟩,⟨(R (R Z824 u72 72) u79 79),(R u34 Z1802 34),(R Z2880 u55 55),Z4032⟩,⟨Z1069,Z2040,(R u127 Z3255 127),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,Z2054,(R u63 Z3268 63)⟩,⟨(R u15 Z320 15),(R Z1256 u17 17),Z2370,Z3575⟩,⟨(R Z588 u44 44),Z1493,Z2681,Z3833⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2898,(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1132,(R u34 Z2126 34),Z3331⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R u127 Z2414 127),Z3639⟩,⟨(R (R Z666 u79 79) u109 109),Z1512,Z2731,Z3868⟩,⟨Z949,(R u34 Z1912 34),(R u57 Z2968 57),Z4064⟩⟩,⟨⟨(R u1 Z213 1),Z1182,(R u108 Z2205 108),Z3445⟩,⟨Z489,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u108 Z2479 108),Z3719⟩,⟨(R u15 Z726 15),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2755,Z3924⟩,⟨(R u18 Z981 18),Z1971,(R Z3093 u59 59),Z4113⟩⟩,⟨⟨Z282,Z1223,(R u108 Z2268 108),Z3500⟩,⟨Z528,Z1412,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R u15 Z787 15),Z1777,Z2794,(R (R Z3951 u45 45) u109 109)⟩,⟨(R Z1044 u17 17),Z2019,Z3208,Z4137⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1087 18),(R Z2063 u72 72),(R u63 Z3272 63)⟩,⟨(R (R Z348 u72 72) u79 79),Z1273,(R Z2376 u109 109),Z3585⟩,⟨(R u108 Z598 108),(R (R Z1497 u94 94) u95 95),Z2693,Z3845⟩,⟨Z917,(R u108 (R u98 Z1840 98) 108),(R (R Z2907 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1153 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3339⟩,⟨(R u65 Z443 65),(R (R Z1337 u92 92) u94 94),Z2435,Z3651⟩,⟨Z671,Z1516,Z2735,Z3876⟩,⟨Z960,(R u98 Z1932 98),(R Z2991 u50 50),Z4073⟩⟩,⟨⟨(R u65 Z227 65),Z1191,(R u108 Z2253 108),Z3462⟩,⟨Z501,Z1397,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3756⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1735 98),Z2767,(R (R Z3930 u45 45) u109 109)⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4119⟩⟩,⟨⟨Z300,(R Z1232 u72 72),(R u108 Z2273 108),Z3524⟩,⟨Z532,Z1418,Z2647,Z3803⟩,⟨(R u8 Z794 8),Z1790,(R Z2804 u114 114),Z3957⟩,⟨Z1052,(R u8 Z2026 8),(R Z3224 u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),(R u57 Z2080 57),Z3317⟩,⟨Z406,(R (R Z1287 u81 81) u121 121),(R Z2380 u109 109),Z3613⟩,⟨(R u15 Z619 15),Z1502,(R Z2697 u114 114),Z3854⟩,⟨Z934,Z1882,(R u57 Z2922 57),Z4053⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z1158,Z2170,Z3375⟩,⟨(R u65 Z450 65),Z1349,(R Z2460 u44 44),Z3683⟩,⟨Z701,Z1606,Z2745,Z3882⟩,⟨(R Z964 u81 81),(R u98 Z1942 98),Z3010,Z4078⟩⟩,⟨⟨(R u65 Z237 65),(R u8 Z1199 8),(R u108 Z2257 108),Z3467⟩,⟨Z512,Z1401,(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u15 (R u8 Z779 8) 15),Z1746,(R Z2779 u50 50),Z3936⟩,⟨Z1023,(R Z2005 u119 119),(R (R Z3175 u109 109) u121 121),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z1236,Z2343,Z3540⟩,⟨Z546,Z1455,Z2655,Z3817⟩,⟨Z816,(R Z1795 u97 97),Z2875,(R (R Z4024 u45 45) u109 109)⟩,⟨Z1063,(R u8 Z2030 8),(R (R Z3229 u94 94) u128 128),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1121 82),(R (R Z2112 u97 97) u109 109),Z3323⟩,⟨(R u1 Z421 1),(R u18 Z1296 18),(R u63 (R u15 Z2392 15) 63),Z3619⟩,⟨(R u15 Z632 15),Z1507,(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨(R Z938 u17 17),Z1905,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4059⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3412⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),(R u108 Z2468 108),Z3697⟩,⟨(R Z721 u94 94),(R Z1629 u31 31),(R Z2749 u119 119),Z3886⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),(R (R Z3016 u114 114) u121 121),Z4108⟩⟩,⟨⟨(R u8 Z249 8),Z1212,(R u108 Z2262 108),Z3493⟩,⟨(R u15 Z519 15),Z1406,Z2623,Z3774⟩,⟨(R u15 Z783 15),Z1764,Z2787,Z3945⟩,⟨Z1037,(R Z2010 u119 119),(R Z3198 u61 61),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨Z316,Z1247,(R Z2354 u45 45),Z3559⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R Z2673 u50 50),Z3829⟩,⟨(R (R Z825 u72 72) u79 79),(R u34 Z1803 34),(R Z2881 u55 55),Z4034⟩,⟨(R Z1070 u81 81),Z2042,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R Z2059 u72 72),(R u63 Z3269 63)⟩,⟨Z342,Z1262,Z2371,Z3578⟩,⟨(R Z590 u44 44),(R (R Z1494 u94 94) u95 95),Z2682,Z3835⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1836 98) 108),Z2901,Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1135,(R u34 Z2134 34),Z3333⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R u127 Z2416 127),Z3641⟩,⟨(R (R Z667 u79 79) u109 109),Z1513,Z2732,Z3873⟩,⟨Z950,(R u34 Z1916 34),(R u57 Z2969 57),Z4067⟩⟩,⟨⟨(R u65 Z221 65),Z1184,(R Z2222 u123 123),Z3449⟩,⟨Z491,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2485 u128 128),Z3722⟩,⟨(R u15 Z735 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2756,Z3925⟩,⟨(R u18 Z982 18),(R Z1979 u55 55),(R (R Z3094 u44 44) u59 59),(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨Z293,Z1226,(R u108 Z2269 108),Z3505⟩,⟨(R u15 Z529 15),Z1413,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R u8 Z788 8),Z1778,Z2795,Z3952⟩,⟨(R Z1046 u17 17),(R u8 Z2020 8),Z3209,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1089 18),Z2064,(R u63 Z3273 63)⟩,⟨(R u8 Z363 8),(R (R Z1283 u81 81) u121 121),(R Z2377 u109 109),Z3591⟩,⟨(R u108 Z600 108),(R Z1498 u94 94),(R Z2694 u114 114),Z3847⟩,⟨Z922,Z1852,(R (R Z2909 u119 119) u128 128),Z4048⟩⟩,⟨⟨(R u8 Z158 8),(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3341⟩,⟨(R u65 Z446 65),Z1341,(R Z2457 u44 44),Z3661⟩,⟨Z681,Z1519,Z2736,Z3879⟩,⟨Z961,(R u98 Z1936 98),Z3003,Z4074⟩⟩,⟨⟨(R u65 Z231 65),(R u8 Z1192 8),(R u108 Z2254 108),Z3463⟩,⟨Z504,Z1398,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3758⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1736 98),Z2768,Z3931⟩,⟨(R u82 Z1000 82),Z1991,(R u127 Z3152 127),Z4120⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z1233 u72 72),Z2329,Z3536⟩,⟨Z536,Z1447,Z2652,Z3806⟩,⟨(R u8 Z795 8),Z1791,(R Z2805 u114 114),Z3959⟩,⟨Z1053,(R u8 Z2027 8),(R (R Z3225 u94 94) u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),(R (R Z2086 u33 33) u45 45),Z3318⟩,⟨(R u1 Z411 1),Z1288,Z2382,Z3614⟩,⟨(R u15 Z620 15),Z1503,(R Z2699 u114 114),Z3858⟩,⟨Z935,Z1894,(R u57 Z2932 57),Z4054⟩⟩,⟨⟨Z194,Z1161,(R (R Z2191 u44 44) u59 59),Z3395⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R u108 Z2462 108),Z3684⟩,⟨Z710,Z1617,Z2746,Z3883⟩,⟨(R Z966 u81 81),(R u98 Z1943 98),(R (R Z3012 u114 114) u121 121),Z4103⟩⟩,⟨⟨(R u65 Z238 65),Z1200,(R u108 Z2258 108),Z3488⟩,⟨(R u15 Z513 15),Z1402,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u15 Z780 15),Z1751,Z2781,Z3938⟩,⟨Z1025,(R Z2007 u119 119),Z3177,(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R u57 Z1239 57),Z2344,Z3542⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),Z2656,Z3823⟩,⟨Z819,(R Z1796 u97 97),Z2877,Z4025⟩,⟨Z1064,(R u8 Z2031 8),(R u63 Z3235 63),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1126 u94 94),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3325⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),(R u63 Z2399 63),Z3620⟩,⟨(R Z643 u45 45),Z1508,(R (R Z2722 u55 55) u61 61),Z3862⟩,⟨(R Z940 u17 17),(R u34 Z1906 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4060⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),(R u108 Z2198 108),Z3424⟩,⟨(R Z484 u2 2),Z1381,(R u108 Z2472 108),Z3706⟩,⟨(R Z722 u94 94),(R Z1630 u31 31),(R Z2750 u119 119),Z3890⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3071,Z4109⟩⟩,⟨⟨(R u8 Z261 8),Z1213,(R u108 Z2265 108),Z3495⟩,⟨Z522,Z1407,Z2624,Z3784⟩,⟨(R u15 Z784 15),Z1765,Z2788,Z3946⟩,⟨Z1038,Z2011,(R Z3199 u61 61),(R (R Z4132 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z317 15),(R u57 Z1248 57),Z2367,Z3560⟩,⟨(R Z559 u79 79),Z1490,Z2678,Z3830⟩,⟨(R (R Z827 u72 72) u79 79),(R u34 Z1811 34),(R Z2883 u55 55),Z4035⟩,⟨(R Z1071 u81 81),Z2043,(R u63 Z3265 63),(R Z1071 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),(R Z2061 u72 72),(R u63 Z3270 63)⟩,⟨Z345,Z1264,Z2374,Z3579⟩,⟨Z592,(R (R Z1495 u94 94) u95 95),Z2690,Z3837⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2904,Z4044⟩⟩,⟨⟨(R u65 Z128 65),(R Z1150 u31 31),(R u108 (R u98 Z2145 98) 108),Z3335⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R u127 Z2425 127),Z3642⟩,⟨(R (R Z668 u79 79) u109 109),Z1514,Z2733,Z3874⟩,⟨Z951,(R u34 Z1917 34),Z2977,(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1187,(R u108 Z2250 108),Z3452⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),Z2488,Z3724⟩,⟨(R (R u15 Z747 15) u31 31),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2757,Z3928⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R (R Z3096 u44 44) u59 59),Z4115⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R Z1229 u72 72),(R u108 Z2270 108),Z3517⟩,⟨(R u15 Z530 15),Z1414,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R u8 Z791 8),Z1779,(R Z2801 u114 114),Z3955⟩,⟨(R Z1048 u17 17),(R u8 Z2021 8),Z3211,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1094 18),(R u57 Z2067 57),(R u63 Z3274 63)⟩,⟨(R u8 Z377 8),(R (R Z1285 u81 81) u121 121),(R Z2378 u109 109),Z3596⟩,⟨(R u108 Z604 108),(R Z1499 u95 95),(R Z2695 u114 114),Z3848⟩,⟨Z924,(R (R Z1877 u33 33) u45 45),(R (R Z2910 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R u8 Z159 8),(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3352⟩,⟨(R u65 Z447 65),Z1343,(R Z2458 u44 44),Z3670⟩,⟨Z692,Z1522,Z2743,Z3880⟩,⟨Z962,(R u98 Z1937 98),Z3004,Z4075⟩⟩,⟨⟨(R u65 Z232 65),(R u8 Z1196 8),(R u108 Z2255 108),Z3464⟩,⟨(R Z507 u66 66),Z1399,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3760⟩,⟨Z777,(R u98 Z1739 98),(R Z2776 u50 50),Z3934⟩,⟨(R u82 Z1009 82),Z1993,(R u127 Z3154 127),Z4122⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R Z1234 u72 72),Z2341,Z3538⟩,⟨Z541,Z1452,Z2653,Z3810⟩,⟨Z796,Z1792,Z2859,Z3960⟩,⟨Z1057,Z2028,(R (R Z3226 u94 94) u128 128),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1114 82),Z2094,Z3319⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),(R u63 Z2388 63),Z3616⟩,⟨(R u15 Z621 15),Z1504,Z2700,Z3859⟩,⟨Z936,(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z201 1),Z1167,(R (R Z2193 u44 44) u59 59),Z3397⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2465,Z3686⟩,⟨(R Z718 u94 94),Z1618,(R Z2747 u119 119),Z3884⟩,⟨(R Z967 u81 81),(R u98 Z1944 98),(R (R Z3013 u114 114) u121 121),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u8 Z1202 8),(R u108 Z2259 108),Z3489⟩,⟨(R u15 Z517 15),Z1403,(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R u15 Z781 15),Z1754,Z2782,Z3939⟩,⟨Z1027,(R Z2008 u119 119),Z3196,(R (R Z4128 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z314 15),(R u57 Z1242 57),Z2345,Z3543⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R Z2670 u50 50),Z3826⟩,⟨Z822,(R u34 Z1800 34),Z2878,Z4030⟩,⟨Z1065,Z2039,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1129,(R u34 Z2122 34),Z3327⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),(R u63 (R u15 Z2401 15) 63),Z3632⟩,⟨Z650,Z1509,(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨(R Z941 u17 17),(R u34 Z1910 34),Z2965,Z4061⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),(R u108 Z2200 108),Z3434⟩,⟨Z486,(R (R Z1388 u92 92) u95 95),(R u108 Z2474 108),Z3716⟩,⟨(R Z723 u94 94),(R Z1631 u31 31),(R Z2752 u119 119),Z3918⟩,⟨(R u18 Z973 18),Z1955,Z3086,Z4110⟩⟩,⟨⟨(R u8 Z262 8),Z1215,(R u108 Z2266 108),Z3496⟩,⟨(R u15 Z524 15),Z1410,Z2630,Z3787⟩,⟨(R u15 (R u8 Z785 8) 15),(R Z1768 u33 33),Z2789,Z3949⟩,⟨Z1039,Z2013,(R Z3200 u61 61),Z4135⟩⟩,⟨⟨(R u15 Z318 15),(R u57 Z1251 57),Z2368,Z3561⟩,⟨(R Z560 u79 79),Z1491,Z2679,Z3831⟩,⟨(R (R Z828 u72 72) u79 79),(R u98 Z1826 98),(R Z2884 u55 55),Z4038⟩,⟨(R Z1072 u81 81),Z2045,(R u63 Z3266 63),(R Z1072 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
