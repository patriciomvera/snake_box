import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2049254 : Store4 := (node (node (node (node (node (lf 155655) (lf 1450033) (lf 1712289) (lf 3162451)) (node (lf 3154239495) (lf 101167352135830) (lf 129758144315562) (lf 3441023)) (node (lf 6107127827) (lf 7047028807) (lf 112434676543674628493180980) (lf 1335397)) (node (lf 8486322024707362447522) (lf 63228026216531) (lf 3244301) (lf 16107044954))) (node (node (lf 9597689991) (lf 16174686377) (lf 958565) (lf 3293533)) (node (lf 1204243) (lf 136901614297257) (lf 130307900154029) (lf 9664503824)) (node (lf 990878240020267148) (lf 7181279307) (lf 66528306077785) (lf 11677646894)) (node (lf 15637881001) (lf 14832836821) (lf 3260709) (lf 133056611369066))) (node (node (lf 1812062219) (lf 133603213615283) (lf 66528037642343) (lf 3391851)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 13577380161132188794928) (lf 15435874328)) (node (lf 417827) (lf 14027432139) (lf 2072701) (lf 131953610063926)) (node (lf 129205167055019) (lf 16711885013) (lf 3408183) (lf 129205167055019))) (node (node (lf 24740957921293) (lf 12416622741) (lf 1117024664621465768) (lf 3539315)) (node (lf 5838921751) (lf 1745097) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 56628540203047) (lf 5436448785) (lf 8658034801) (lf 15704342595)) (node (lf 1062946280693907596) (lf 68725718605853) (lf 3260741) (lf 1062946280693907596)))) (node (node (node (lf 1335431) (lf 62125695688721) (lf 1859683) (lf 3408215)) (node (lf 79174434898054) (lf 1515577) (lf 68727060930667) (lf 3277185)) (node (lf 50031738707987) (lf 7047159881) (lf 136905641320629) (lf 15704809578)) (node (lf 3288670247) (lf 102158438002440724053245970) (lf 3424531) (lf 15435874405))) (node (node (lf 13355835527) (lf 32439284441139) (lf 1612345848116297798) (lf 3309923)) (node (lf 5570224147) (lf 1531963) (lf 139104127393965) (lf 133050571571216)) (node (lf 157231907782670) (lf 58829979607051) (lf 13872528070710125199416) (lf 128654538260526)) (node (lf 58827026571307) (lf 48934106587207) (lf 3309863) (lf 136355548954736))) (node (node (lf 5033517067) (lf 133602945163411) (lf 66528037642313) (lf 3539307)) (node (lf 116558702747794) (lf 11658900734477227950124) (lf 132507057660081) (lf 16643981336)) (node (lf 1466531) (lf 14027432077) (lf 68726792364093) (lf 12482797626)) (node (lf 8633859947400709554314) (lf 51133398278171) (lf 3522871) (lf 8633859947400709554314))) (node (node (lf 95118293082253) (lf 1499191) (lf 1925227) (lf 3375481)) (node (lf 31337759285257) (lf 5839069255) (lf 134706483585203) (lf 138548935098396)) (node (lf 88859811120682653817520134) (lf 62127843418129) (lf 3227907) (lf 16912449603)) (node (lf 25841409253391) (lf 16980353237) (lf 3342663) (lf 25841409253391)))) (node (node (node (lf 89070240874630) (lf 11879702697) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 44531361882121) (lf 66524279136281) (lf 68727060930637) (lf 85771570872336)) (node (lf 85772310036618) (lf 13490512009) (lf 139104933028053) (lf 16241680498)) (node (lf 7046832169) (lf 1744981) (lf 3408159) (lf 16643981413))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 128108608643239) (lf 3457383)) (node (lf 82814444134824463330082835) (lf 1414163272302936090) (lf 1974385) (lf 286744)) (node (lf 157231907782670) (lf 1679437) (lf 136905641238713) (lf 138550143057966)) (node (lf 58827026554891) (lf 1540279456911376406) (lf 3359023) (lf 138555109113976))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 132506789404873) (lf 3285391)) (node (lf 3691192343) (lf 1441952) (lf 132506990543024) (lf 95667980976156)) (node (lf 1417385) (lf 5436432455) (lf 139104664527069) (lf 126456320278586)) (node (lf 7315234859) (lf 1558296054712647706) (lf 3506491) (lf 7315234859))) (node (node (lf 1140973579) (lf 1396146674501828646) (lf 1630362445917470762) (lf 3187075)) (node (lf 10330573028832560988168) (lf 6912794631) (lf 134156727763122) (lf 12215148598)) (node (lf 100616656707719) (lf 14027432081) (lf 3449251) (lf 15704342614)) (node (lf 1360112928808026126) (lf 16980353181) (lf 3490125) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 133056612294818) (lf 3473755)) (node (lf 6493974569610265067656) (lf 12416639157) (lf 132507057873101) (lf 100065222246416)) (node (lf 10478164980977407000588) (lf 15638012041) (lf 1117027414004367540) (lf 16912769148)) (node (lf 15637749927) (lf 102762974726248130400632852) (lf 3522847) (lf 133056342933606))) (node (node (lf 40133852274697) (lf 92487031301390908245950482) (lf 1044962122311188646) (lf 3211625)) (node (lf 14161207443) (lf 12550815898) (lf 70926084153393) (lf 12482723864)) (node (lf 1319057) (lf 6241787981) (lf 136905574121656) (lf 12214550582)) (node (lf 129204361732267) (lf 48934106603545) (lf 3506479) (lf 129204361732267))) (node (node (lf 11476885643) (lf 4094107701) (lf 136905372803273) (lf 3539313)) (node (lf 3691175955) (lf 680003) (lf 64329148424243) (lf 10469687324)) (node (lf 1368103) (lf 183623811121166) (lf 16980476124) (lf 136351925076026)) (node (lf 15906218155) (lf 68725718605909) (lf 3547567) (lf 15906218155))) (node (node (lf 139279) (lf 101717107957927) (lf 130307900334251) (lf 3416479)) (node (lf 3959660571) (lf 13423403142) (lf 66528306159669) (lf 704547)) (node (lf 127005875364007) (lf 1728595) (lf 3383707) (lf 16912449622)) (node (lf 96768768688294) (lf 1810641) (lf 3457359) (lf 96768768688294))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189365777) (lf 14832836769) (lf 3342675)) (node (lf 122887) (lf 828762948696850582) (lf 1062978719843958954) (lf 3473791)) (node (lf 3959644171) (lf 4899528713) (lf 112434676557187076642734132) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 50033618214931) (lf 3375377) (lf 16241279066))) (node (node (lf 11208302727) (lf 16174686353) (lf 1892455) (lf 3318163)) (node (lf 5570207763) (lf 16711622837) (lf 139104396091597) (lf 126453501706256)) (node (lf 990879889489035404) (lf 7181393995) (lf 66528305946681) (lf 11677679662)) (node (lf 15637749897) (lf 16443449557) (lf 3309861) (lf 136355146301546))) (node (node (lf 2885804043) (lf 133602810945683) (lf 62129454243913) (lf 3441003)) (node (lf 15944596496403) (lf 33539064438813) (lf 13577380161131920359472) (lf 15704342552)) (node (lf 811043) (lf 14832738507) (lf 70926889492573) (lf 133053121708086)) (node (lf 129204361715851) (lf 16711885001) (lf 3424567) (lf 129204361715851))) (node (node (lf 42333143965709) (lf 16443187381) (lf 1080992019110232232) (lf 3178869)) (node (lf 10134634630) (lf 1745101) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 56628003266567) (lf 7583965257) (lf 1729453183732744304) (lf 16107044931)) (node (lf 1433647) (lf 68725718556701) (lf 3293509) (lf 1433647)))) (node (node (node (lf 1204363) (lf 11879702701) (lf 63229100089443) (lf 3424599)) (node (lf 95667176464522) (lf 31339772813337) (lf 62129722712141) (lf 3309953)) (node (lf 50031738707979) (lf 14027399367) (lf 139104664576213) (lf 16107044899)) (node (lf 3825541159) (lf 102158438020455122562727954) (lf 3424537) (lf 15704342629))) (node (node (lf 11208417415) (lf 63225610018867) (lf 1612345848116297766) (lf 3342691)) (node (lf 3422773267) (lf 33539064487979) (lf 1080994218401956012) (lf 136349106503696)) (node (lf 19193348118) (lf 99740291233316286277107722) (lf 13872528070710125068344) (lf 131953073193006)) (node (lf 58826892337163) (lf 47834326425623) (lf 3326247) (lf 138554572243056))) (node (node (lf 80396297311661228071944203) (lf 133603213598867) (lf 66528037642281) (lf 3244397)) (node (lf 1237015) (lf 12416589985) (lf 132506789224625) (lf 16912449560)) (node (lf 1859747) (lf 15906611405) (lf 14020102025498824900700) (lf 12482953274)) (node (lf 8633913990596238000266) (lf 51133398212635) (lf 3211577) (lf 8633913990596238000266))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 59930565173291) (lf 3424633)) (node (lf 48932092846089) (lf 6912811079) (lf 133605898215603) (lf 11677319203)) (node (lf 100617059377319) (lf 62127843385361) (lf 3293443) (lf 737366)) (node (lf 1360113478899417126) (lf 14832803997) (lf 3244363) (lf 1360113478899417126)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 133606435250403) (lf 3359067)) (node (lf 10035389090457605750796) (lf 66524279119897) (lf 68727060930605) (lf 9663963152)) (node (lf 1286173) (lf 14564335817) (lf 139104933028021) (lf 16643981347)) (node (lf 7046897705) (lf 5973385299) (lf 3440927) (lf 16912449637))) (node (node (lf 1122313) (lf 63225878470707) (lf 128108608413863) (lf 3506535)) (node (lf 14161191059) (lf 1414162721943142426) (lf 62129722695761) (lf 1335320)) (node (lf 10805813393) (lf 5436448843) (lf 136905641107641) (lf 102266795671606)) (node (lf 90067113590792198824411146) (lf 1540278906820018198) (lf 3408175) (lf 90067113590792198824411146))) (node (node (lf 10403045515) (lf 1482805) (lf 132506789404841) (lf 3375473)) (node (lf 5838675991) (lf 12349472928) (lf 132506722107568) (lf 100066027552796)) (node (lf 1482921) (lf 5033746447) (lf 139104597410012) (lf 128655343566906)) (node (lf 4094042157) (lf 1558296054712582170) (lf 3522875) (lf 4094042157))) (node (node (lf 25839664226311) (lf 1396146674501828630) (lf 1630362445917274154) (lf 3219847)) (node (lf 1269787) (lf 56630687883271) (lf 133605831098546) (lf 12482723875)) (node (lf 127005875314855) (lf 16174948553) (lf 3482023) (lf 16107044950)) (node (lf 97318524510375) (lf 139103053717661) (lf 3359055) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 11879686289) (lf 827491) (lf 3490139)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 132507057873069) (lf 102264245534736)) (node (lf 10478164998020038606868) (lf 8560262142083443769480) (lf 1135041812513849524) (lf 100067235512366)) (node (lf 12416589993) (lf 14564368595) (lf 3178789) (lf 136354877866086))) (node (node (lf 92368641532038) (lf 92487031319405306755432466) (lf 127558852591782) (lf 3228009)) (node (lf 12013756563) (lf 12550750362) (lf 13577380161132188991568) (lf 704536)) (node (lf 1335331) (lf 7315529805) (lf 136905573990584) (lf 12214640694)) (node (lf 129205167038635) (lf 66526426882121) (lf 3522863) (lf 129205167038635))) (node (node (lf 13624369291) (lf 7852204085) (lf 136905372803241) (lf 3391859)) (node (lf 5838659603) (lf 811075) (lf 63228563054643) (lf 10469720092)) (node (lf 30239724216359) (lf 183623408467982) (lf 3129472) (lf 138550948364346)) (node (lf 11879686285) (lf 51133398294557) (lf 3178821) (lf 11879686285))) (node (node (lf 3154255887) (lf 101717107957911) (lf 130307900137643) (lf 3359103)) (node (lf 6107144219) (lf 15436669062) (lf 68727329415253) (lf 1335382)) (node (lf 127005338427527) (lf 50033618231379) (lf 3424519) (lf 827482)) (node (lf 96768768688270) (lf 1810593) (lf 3490127) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 26941189333009) (lf 14832771233) (lf 3375445)) (node (lf 385039) (lf 101167352037526) (lf 129207784521898) (lf 3506559)) (node (lf 6107127819) (lf 5973352521) (lf 139104933028083) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 63227757748243) (lf 3457297) (lf 16643981402))) (node (node (lf 10134610055) (lf 8855234388183685070992) (lf 57731273252903) (lf 3514795)) (node (lf 1812127763) (lf 16711622825) (lf 139104396091565) (lf 128652524994576)) (node (lf 1812127759) (lf 6107521035) (lf 66527500640313) (lf 11677769774)) (node (lf 1400875) (lf 16443482325) (lf 3326245) (lf 138554169589866))) (node (node (lf 5033287691) (lf 102816619585683) (lf 62129454243881) (lf 3457387)) (node (lf 29139004497941) (lf 68723570860077) (lf 132507057856721) (lf 16107044888)) (node (lf 1368227) (lf 15906480331) (lf 70926889361469) (lf 136351656640566)) (node (lf 129205167022219) (lf 136354006204616) (lf 3473719) (lf 129205167022219))) (node (node (lf 9887652997286160605194) (lf 16443154581) (lf 1117020816129196200) (lf 3342709)) (node (lf 12215050386) (lf 14228750536) (lf 134706483716307) (lf 133051376877596)) (node (lf 56628540137479) (lf 5436416017) (lf 3162371) (lf 16241279043)) (node (lf 26941189349415) (lf 12839492372788973043788) (lf 3342661) (lf 26941189349415)))) (node (node (node (lf 1335435) (lf 97318524526737) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 95667176464518) (lf 31339772715033) (lf 62129722712109) (lf 3342721)) (node (lf 102814874558611) (lf 14564270279) (lf 139104664576181) (lf 16107462768)) (node (lf 7046766631) (lf 16242082003) (lf 3391773) (lf 16107044965))) (node (node (lf 13355901063) (lf 32439150206995) (lf 1612345848116068390) (lf 3359079)) (node (lf 5570256915) (lf 33539064487963) (lf 1135037413930401964) (lf 138548129792016)) (node (lf 19193348110) (lf 129206375243915) (lf 13872528070709319761976) (lf 133052584837166)) (node (lf 32438747488267) (lf 1540279456911474758) (lf 3244331) (lf 136355683172466))) (node (node (lf 10403029131) (lf 6863008549520194945170) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 1677910035) (lf 1507504) (lf 132506990739664) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 14020102025498824769596) (lf 12482986042)) (node (lf 1417261) (lf 50033349713947) (lf 3391803) (lf 1417261))) (node (node (lf 918828892453707914) (lf 31339772796951) (lf 58830516477995) (lf 3449251)) (node (lf 10330573011789929414664) (lf 6912925767) (lf 134156727894226) (lf 11678277678)) (node (lf 96218610196615) (lf 12396716465226405969936) (lf 3326211) (lf 827478)) (node (lf 1360113478899417102) (lf 16980353229) (lf 3293515) (lf 1360113478899417102)))) (node (node (node (lf 4764803079) (lf 11879702673) (lf 128658297348258) (lf 3391835)) (node (lf 10035389090457605750792) (lf 66524279021593) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 51129237020685) (lf 15638077641) (lf 136905641074869) (lf 16644333688)) (node (lf 11879653543) (lf 6241820755) (lf 3473695) (lf 128658296356966))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 127558852821190) (lf 3539303)) (node (lf 10403111059) (lf 102816351084699) (lf 62129722695729) (lf 11677319192)) (node (lf 10805813393) (lf 6241755211) (lf 136904835801273) (lf 12214362166)) (node (lf 90068884532266470469812234) (lf 1777753) (lf 3440943) (lf 90068884532266470469812234))) (node (node (lf 11476787339) (lf 3825639475) (lf 136904835915977) (lf 3457393)) (node (lf 47830433718279) (lf 581699) (lf 1990771) (lf 102265050841116)) (node (lf 1482925) (lf 183623811153990) (lf 16980541676) (lf 131953878499386)) (node (lf 7315365933) (lf 1558295504352788506) (lf 3277117) (lf 7315365933))) (node (node (lf 1140973575) (lf 1396146674501730326) (lf 1630361895557480490) (lf 3375485)) (node (lf 1946378259) (lf 98531217821732469624815622) (lf 2007157) (lf 12483584058)) (node (lf 127004935774343) (lf 14027399313) (lf 3514795) (lf 16241279062)) (node (lf 97318524510351) (lf 139103053652125) (lf 3408207) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 16174686381) (lf 860261) (lf 3539291)) (node (lf 7674638256168252850312) (lf 12416639145) (lf 139104127639757) (lf 9664380944)) (node (lf 990879889489084564) (lf 1663051) (lf 1135043461982617780) (lf 102266258800686)) (node (lf 15637815465) (lf 14832804051) (lf 3195173) (lf 138553901154406))) (node (node (lf 109962438246537) (lf 102816619602099) (lf 127008761233574) (lf 3309929)) (node (lf 14161240211) (lf 102816283967642) (lf 13577380161132188991536) (lf 737304)) (node (lf 319523) (lf 7315628109) (lf 136904768684216) (lf 126456051843126)) (node (lf 129204227498123) (lf 48934106505241) (lf 3162419) (lf 129204227498123))) (node (node (lf 13624500363) (lf 12416622771) (lf 132506789159081) (lf 3424627)) (node (lf 3691175943) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 10469810204)) (node (lf 56628540153895) (lf 1712209) (lf 8658067577) (lf 704579)) (node (lf 15906250925) (lf 68725718605901) (lf 3195205) (lf 15906250925))) (node (node (lf 3154239499) (lf 100617327796375) (lf 129758144512202) (lf 3383707)) (node (lf 50031738724379) (lf 1646665) (lf 68727597867093) (lf 737315)) (node (lf 127005875298439) (lf 47834460741651) (lf 3522823) (lf 15435874394)) (node (lf 96768768655502) (lf 1777873) (lf 3539279) (lf 96768768655502))))) (node (node (node (node (lf 1204359) (lf 62125695688745) (lf 120960776274080) (lf 3359063)) (node (lf 96216999387271) (lf 100617260679318) (lf 1941613) (lf 3539327)) (node (lf 6107389979) (lf 7047094345) (lf 136905641320661) (lf 15704342563)) (node (lf 1384489) (lf 63228026183699) (lf 3391763) (lf 16912449626))) (node (node (lf 11208351879) (lf 1466419) (lf 56631493189671) (lf 3162467)) (node (lf 3422740499) (lf 1116994424628740264) (lf 132507057627309) (lf 131951059927056)) (node (lf 157231907782670) (lf 7181262859) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 32438747504683) (lf 16443416725) (lf 3211559) (lf 133057014022256))) (node (node (lf 5033385995) (lf 133603213631667) (lf 66527500754985) (lf 3506539)) (node (lf 46731190542357) (lf 68723570860061) (lf 132507057856689) (lf 16241279000)) (node (lf 1400995) (lf 15906513101) (lf 68727329366109) (lf 138550679928886)) (node (lf 6862972516324592599178) (lf 51133398278219) (lf 3506487) (lf 6862972516324592599178))) (node (node (lf 86321394720907) (lf 1098979476296319124) (lf 1117024664621220008) (lf 3252619)) (node (lf 12215050374) (lf 1630279) (lf 134706483716275) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 7583965201) (lf 3187075) (lf 16643981379)) (node (lf 26941189316623) (lf 12839492372788570325020) (lf 3162439) (lf 26941189316623)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 1187857) (lf 66524279136297) (lf 68726792478797) (lf 9663873040)) (node (lf 102814874558603) (lf 15638012103) (lf 134706483601589) (lf 16241279011)) (node (lf 3825606697) (lf 14228807826) (lf 3359007) (lf 16241279077))) (node (node (lf 13356032135) (lf 63225475784723) (lf 1612345298024710182) (lf 3424615)) (node (lf 5570453523) (lf 1414163272303001626) (lf 1135039063399170220) (lf 10469212184)) (node (lf 19193315342) (lf 13691871370) (lf 136905641238745) (lf 136351119769646)) (node (lf 58827831894059) (lf 1540279456911474710) (lf 3309867) (lf 138554706460786))) (node (node (lf 11476770955) (lf 8929043885775664726162) (lf 136905372803303) (lf 3342701)) (node (lf 1677910023) (lf 1507488) (lf 132506990739632) (lf 10940022812)) (node (lf 1482915) (lf 8707854109071898132620) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 4094009387) (lf 1558296054712647754) (lf 3473723) (lf 4094009387))) (node (node (lf 1171471) (lf 30239992635415) (lf 1630362445917470794) (lf 3539321)) (node (lf 10330573028832560988180) (lf 5839052807) (lf 134156727894194) (lf 12214255651)) (node (lf 127005338443943) (lf 16174948557) (lf 3350935) (lf 15435874390)) (node (lf 1360113478899384334) (lf 14832738461) (lf 3342667) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 16174686383) (lf 133056343859362) (lf 3440987)) (node (lf 114909770817679) (lf 11511308765289750364200) (lf 139104396091627) (lf 95667175669776)) (node (lf 10478020865789331144716) (lf 15638143177) (lf 1135043461982863540) (lf 16912449571)) (node (lf 12416524455) (lf 7852433491) (lf 3490079) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 63225878437907) (lf 127558852821158) (lf 3178857)) (node (lf 12013723795) (lf 12550815914) (lf 70926084153425) (lf 12214255640)) (node (lf 1319069) (lf 7315497035) (lf 136905574121688) (lf 12214517814)) (node (lf 102816082665643) (lf 66526426882133) (lf 3457327) (lf 102816082665643))) (node (node (lf 13624270987) (lf 4094074931) (lf 136904835915945) (lf 3482023)) (node (lf 47832447000599) (lf 614467) (lf 64329148555347) (lf 10469531676)) (node (lf 98967590600866) (lf 183623811153934) (lf 16980541660) (lf 133053390143546)) (node (lf 11879686315) (lf 1810525) (lf 3350935) (lf 11879686315))) (node (node (lf 3154255887) (lf 1396146124410372118) (lf 130307900334283) (lf 3391869)) (node (lf 1946378251) (lf 15436677319) (lf 68727597867123) (lf 1335363)) (node (lf 100617059360903) (lf 16174948497) (lf 3547567) (lf 16643981398)) (node (lf 792729753094504590) (lf 1810649) (lf 3440975) (lf 792729753094504590)))) (node (node (node (lf 79187223900077411688054791) (lf 11879653521) (lf 893029) (lf 3244381)) (node (lf 7674638256168252833928) (lf 16711622839) (lf 139104127639725) (lf 9664413712)) (node (lf 990879889489084556) (lf 6107537483) (lf 2039929) (lf 11677491246)) (node (lf 12416524425) (lf 16443416787) (lf 3227941) (lf 131957099724906))) (node (node (lf 1138699) (lf 133602945179827) (lf 1908841) (lf 3342697)) (node (lf 14161436819) (lf 33539064504349) (lf 13577312604388730732592) (lf 827416)) (node (lf 352291) (lf 100344827939109294114947084) (lf 1121530463204868280) (lf 128655075131446)) (node (lf 102816082649227) (lf 66526426882073) (lf 3309875) (lf 102816082649227))) (node (node (lf 15944059559947) (lf 16443154611) (lf 136904835670185) (lf 3506547)) (node (lf 5838659591) (lf 1679561) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 30239724199943) (lf 7583965261) (lf 8658067569) (lf 737347)) (node (lf 15906218125) (lf 51133398229021) (lf 3227973) (lf 15906218125))) (node (node (lf 122891) (lf 101167352135846) (lf 129758144512170) (lf 3408255)) (node (lf 3959644179) (lf 5436416071) (lf 68727597867061) (lf 1335386)) (node (lf 6715398561535624495238) (lf 63228026200147) (lf 3457291) (lf 15704342618)) (node (lf 96218677297294) (lf 1777825) (lf 3244369) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b23d9c07703d9 0x19f42c7462d8cfa 0x1ed633685b48b1f 0xae23dbc1070255) (w 0x19b433547b981e6 0x1eee20984348cd7 0x19a22d8c67d0b61 0x149a3dec12f0b1e)) (q (w 0x19ec2ad47bf8882 0x19f433d45798af2 0x10a431686688f83 0x18c2316c4410f7e) (w 0x1f0433447c38ae6 0x119a3e2c55b0f83 0x19f432947c78332 0x156c261867b0f93))) (q (q (w 0x1f362bb85988f97 0x1a1c08387cf825a 0x16c432947d18ab6 0x1f5612382b68fa7) (w 0x15d43ebc6850ab5 0x195c2ca47d98b2e 0x34c35e47db8b6e 0x1f7e083812c8fbb)) (q (w 0x423f0c1af03d9 0x16f23f1c1490496 0x53411c859b0ce2 0xc3c21984648473) (w 0x1f96131851c8b7b 0x4ba3f3c7db0259 0x97412647e981a2 0x1fb60ec85548fd7)))) (q (q (q (w 0x423f7c4970999 0x195c2fc47f18df6 0x156c1ac86830fe7 0x1fde11082d28feb) (w 0x16e42fdc6250bf5 0x15c62b885c28ff3 0x48a309c67d0c25 0x19e42e647fb87e2)) (q (w 0x423ffc5910ffb 0x1bd400846ff8dfe 0x1fee09b87fa8deb 0x169416e856f0bc9) (w 0x200e340855a9003 0x20161f683e905c9 0x1564403c1dd05a1 0x202e0bc81f89013))) (q (q (w 0x7bc406c5730b6d 0x106c20f846e901f 0x204e2ba85c69023 0x182a40ac59704ea) (w 0x20662c988178cda 0x15c42c9481b8762 0x130c2bb8658903b 0x165c4098276903f)) (q (w 0x15dc30848218466 0x1bc637880109047 0x156c2db86570d05 0x16ea413c1ef104b) (w 0x18440f788298aee 0x20b610582d09057 0x165a417c6790ced 0x6640ab45758aea))))) (q (q (q (q (w 0x20ce40d81289063 0xb7237dc6fb02ad 0x1c640ab48358bb6 0x5342b785a48e33) (w 0x169602981fe8adf 0xada41bc5050a75 0x20c241cc2cd03ae 0x51429d853d0a12)) (q (w 0x20ee02c82b69063 0x704240483d8572 0x210610b82cc907f 0x13ba421c7fd0b81) (w 0x104c23f48458a0a 0x212633e85f2908f 0x1824425c6790c29 0x1cc410b87aa8c13))) (q (q (w 0x213e2828536909b 0xd64428c7f30b29 0x1dcc227876e90a7 0x172441183b090ab) (w 0x215e3e1860c9047 0xb422e1c7b50b85 0x157c36247b5843a 0x214c09748598d96)) (q (w 0x15cc2ca812e90b7 0x206c09745b78b6e 0x1e641c0877c90bb 0x15cc2fc835890bf) (w 0x6fc2d282ba90c3 0x218e37680108b4b 0x13322dbc5b703dd 0x5140c14865894e)))) (q (q (q (w 0x133c18a84648307 0x8440fe486789a2 0x3e436f486982d6 0x1894342486b8ea2) (w 0x4ba436c5970d0b 0x8f415b486f8fb2 0xc4c18b84d290e3 0x15ce2b9865490e7)) (q (w 0xac243ac347095d 0xa9a43bc2c7035e 0x197243cc15102aa 0x15404c487b8cda) (w 0x19e42e0487d809e 0x89c15b487f8cb6 0x220e12e82b89103 0x1592442c5c303e1))) (q (q (w 0xc2cd88878ce2 0x6a40d88889829a 0x223621f85289117 0x9ca447c6790cb5) (w 0x1594001487f90fe 0x13dc27045658ace 0x22460eb81ca8acf 0x602449c6790b65)) (q (w 0x8841664181828a 0x1d640d7872e912b 0x15de2bb85d2912f 0x10ba2e9c40908f9) (w 0x52c20b489982c2 0x694243847e882f 0x15402b84849137 0x227624b847e80af)))))) (q (q (q (q (q (w 0x17ca44fc4f509bd 0x13d42ab45f38f92 0x228624b85528f93 0x196a451c2910d75) (w 0x195c322465b9126 0x22960ca81fa9127 0x11ca453c233055d 0x19e432048a9835e)) (q (w 0x22ae14e82cc8c83 0x190a264c4c90955 0x1374237865d0cda 0x22b622884cc8cbb) (w 0x10e23e9c7d303d9 0xe942ac443982b2 0x176c3388600915f 0x22c610084c08c03))) (q (q (w 0x18ba459c4890981 0x67423248b58cda 0x7aa45bc4cd09a2 0xf0c17245c38b86) (w 0x14f4131851a9173 0xefc29548bb8a6e 0x68423148bd89ee 0x14f245fc5370a76)) (q (w 0x224c23948c1833a 0x201e40388749187 0x60a2ddc81f0b75 0x207e1438281032e) (w 0x176a359c6b30021 0x176e16e8003110e 0x31c0618039006a 0x2222443c0ef01e2)))) (q (q (q (w 0xa9a462c2290462 0x231e16882cf0336 0xaf2464c37305c9 0xa7416748cb848e) (w 0x2006400814c919b 0x1b62467c5050aa5 0xbe2468c76b01fa 0xe9427648d3861a)) (q (w 0x14dc0d0853a91ab 0x2366069812a91af 0x164246dc24709e5 0x1f0429548dd8cf2) (w 0x237e27b87c18ab6 0xf3c470c84b0cfd 0xa5407848e38ab6 0xc942ed40f1806e))) (q (q (w 0xc2c21d48e5863e 0x1ffc15848e7862a 0x4ba474c0f911b2 0x12b2475c273103a) (w 0x88426748ed8696 0x23c6244846e91df 0x1852479c44f09a5 0xf4c3db88dd91ba)) (q (w 0xdec2ed48f5820e 0x11140b348f78706 0x156a222c42f0852 0x23ee32b88f98d06) (w 0x16a422288fd8c62 0x37c001856b0c46 0xecc06d832505da 0xd6400c844311ee))))) (q (q (q (q (w 0x18bc2fc842f0852 0x1a0c33686570c16 0xc7c19282ed0d02 0x110e21f84d28033) (w 0x2322222c3c11171 0x3ec1e948b986de 0xb2c29e48c98646 0x13340ee88ec91ff)) (q (w 0x195c30c48ed89a6 0x97c15b46458c8a 0x240e07c812a9203 0x4b2452c8a503fd) (w 0x1ad2436c55b10da 0x91c277490591b2 0x97c15d824c920f 0x242e24f851c9213))) (q (q (w 0x5cc13c81570a7a 0x13b4279825f1212 0xb84187838f086e 0x104c23f82f911a6) (w 0x243624d84669213 0x243e287850702ae 0x9e40ab853b1219 0x13b4277839b047e)) (q (w 0x24360cc82e5121e 0x13cc12f890b02ad 0xb8422a838f09da 0x10f40cc817f121a) (w 0x242420986ed086a 0x121423f832d00b6 0x242600584130dda 0x13cc0e2850f0499)))) (q (q (q (w 0x1bb4209890909da 0x89c278490b8016 0x204e409860e921b 0x14ac13984f51219) (w 0x19f431286690b8e 0xefc1d886070c1e 0x1c9c068872105da 0x1c6c35a82911216)) (q (w 0x243615c871c8c0f 0x4ac40ec81d04e5 0x244e24b87309223 0x97448ac49b02ad) (w 0x245e29d88d7117e 0x10fc29c828904e5 0x18942e386330852 0x89c38d83b10c1e))) (q (q (w 0x246406b86b49233 0x245c1da872105da 0x141c27684f10812 0x2466393871b0dda) (w 0x15842ae89130e55 0x246439786071227 0x206409746079216 0x1f64095490b875e)) (q (w 0x206e40d812a9233 0xce41e9491b81c2 0x247647b88e506aa 0x10da465c1c51195) (w 0x12bc0b9891f88a6 0x6f4287850b02ae 0x1bb4209890909da 0x111448b41bd85c6))))))) (q (q (q (q (q (q (w 0x1bb4490c50709e2 0x181c0de892385c6 0x10bc2238166924b 0x18a42d484110852) (w 0x36c001856b0c46 0x1664317812b01be 0x1a1c34085d90cda 0x1c7c391855b020e)) (q (w 0x11a426a87250dd6 0x1c84176871d007e 0x6540c144478e5e 0x232c4928446924f) (w 0x181c0de872704d2 0x15ac31185a8888f 0x10a4001818d02ce 0x18bc06f80db085e))) (q (q (w 0x1a042cb866d0f6e 0x1c743eb855b0c4a 0x1bac38f87230faa 0x12142048269007e) (w 0x1c9c39082ed00b2 0x111e3038447037a 0x232e48989210e5d 0x1bb430381bd088e)) (q (w 0x19fc2ad41bd85c6 0x19dc303c679088f 0x248608389188cef 0x152c1f081210da1) (w 0x19ec33e86750243 0x1cbc39889130ab6 0x141c28583a7074a 0x11dc39184ed09ea)))) (q (q (q (w 0x121c0de805100b6 0x6f6037886e80a3 0x11de2ad86850c1d 0x249617686858762) (w 0x1c9c1da86b501ae 0x13c43908413122e 0x24a6376850709da 0x1f8c27984790579)) (q (w 0x20c1dd891c9257 0x4c41d883b300fe 0x166430a860b0bf2 0x176433c866d0cae) (w 0x1a1c33f86810d06 0x1c8c2ad80e1020e 0x1c7c495871d05da 0x2841c887250dd6))) (q (q (w 0x1c9c39786ed0022 0xf7447b40a18e42 0x1fc04183bb0a96 0x4c41d883b30cea) (w 0x19ec2cb860f0cfa 0x3843eb855b0c4a 0x142c39882ed0e46 0x3cc05d84f109ea)) (q (w 0x1c7c39387210142 0x4424387250dd6 0x24a439786ed00a2 0x1f8c0ec81c68143) (w 0x232a2cbc4f3090a 0xec2465c2e30dda 0x1ad431283bf0c1e 0x92406080cb0fae))))) (q (q (q (q (w 0x207a48ec6ed0022 0x1c84176891d016a 0x13c428383a70e5e 0x232c050871b0492) (w 0x442cb84130e4e 0xb8c19786ed00a2 0x34c35a405180a2 0x92633b854a8143)) (q (w 0xec22cbc5e505b9 0x19b430585e58142 0x1ad233bc55b0d02 0xbb433b891d877e) (w 0x1c9c491872f0e42 0x12bc0ba891e9247 0xbc21b417582ae 0x5d40a8890f086a))) (q (q (w 0x104c276850f0a16 0x232c491450f85c6 0x14637680510a1e 0x1104287c8fd0851) (w 0x22fa487c72b1197 0x121248ac8d7122a 0x1894307492383b2 0x1a1607086848c1f)) (q (w 0x24a606f80830261 0x1b420e2c1c50fc5 0x2c0e347e387c2 0x15dc343492b849a) (w 0x1722496c55b0566 0x9cc34385c98bb2 0x35c148892f8ab6 0x24ce16382ae9263)))) (q (q (q (w 0x24d61d886570c19 0x195249bc28905a5 0x24e625d865591f6 0x22fa49dc8050aad) (w 0xa8429e493d888a 0x25060158182927f 0xeca4a1c27f0502 0x182c2a5812b0792)) (q (w 0x176433686750b32 0x19ec34386810cfa 0x24b21e4c0e10ab6 0x1c6c123871d020e) (w 0x121427a81a50792 0x19da2ccc22709da 0x1cba33bc8bf076a 0x102427386771196))) (q (q (w 0x1c9c395855f0b32 0xed449a86308b33 0x56441880cb085e 0x55c150827f0502) (w 0x54c4a046318a12 0x1f9428e827f0502 0xf2438d86310cef 0x13c427984f50812)) (q (w 0x1bb439082ed0b32 0x157c2508345090e 0x1c9c24e87310e56 0x1c8c02882e50932) (w 0x5cc0e2892a8b33 0x115c21a8437005e 0x121412f81570a3a 0x166420984ed09e6)))))) (q (q (q (q (q (w 0xb941a2849d0942 0x22fa028c6ed00a2 0x38409541c5873e 0xb9422281c48b33) (w 0x18c63e2852c838b 0x10a2465c91d0759 0x1cbc204892b8882 0x13d41da88bf09de)) (q (w 0x182c3178121075a 0x1a0433e866d0cea 0x2fc059855b0cf6 0xd341c78731017a) (w 0x121c171849d0696 0x1c8c395805106f2 0x2ce393872105da 0x48639784771195))) (q (q (w 0x1441bc80b3038a 0x2ce393872105da 0x1cbc398849d0389 0x1cac05989130abe) (w 0x205c1d740b380a2 0x13bc204850e838b 0x232e29b8917087e 0x23941ad812507a9)) (q (w 0x17e41d980df01b6 0x19b432b86150c16 0x19fc34086830cf2 0xbb44658120922f) (w 0xe7c1cd83790dda 0x2cc24c82e50e42 0x2452090c72700a2 0x244c397853b0546)))) (q (q (q (w 0xb941cd839f0242 0x14437680b30932 0x48605c82808167 0x14f2465c31d0909) (w 0x115c21b8915832e 0xb942508156926b 0x12124a0c39f0a12 0x8fc2774945838e)) (q (w 0xe742ab49478a12 0x252624e850505ca 0x252e197800505f1 0x25022efc5df05b9) (w 0xbe4277843508ae 0x25062098007017e 0x121419780051211 0xe3c17184af03b2))) (q (q (w 0x252405984131282 0xbe2484c6ed00a2 0x10d44a0c437005e 0x10f24a6c43f1293) (w 0x17323e3c4350f8e 0x253e15886078c0e 0xe7c1ce855702e9 0x54c0a8838f05c6)) (q (w 0x252417c8467000e 0x24243e380510dda 0x14da0bac0b30826 0xcbc4a24909889e) (w 0xbe40bf843c928b 0x8fc1208945000a 0x104c4a4845302ae 0x1264172839f09de))))) (q (q (q (q (w 0x14437681750936 0xaca028c0b30826 0x201446740b3820e 0x233a0bac55f0e62) (w 0x118a4a2c73107da 0x4d434b49518332 0x255603c869692a7 0xc244abc4090851)) (q (w 0x20c18e88e508fa 0xf224acc35906aa 0x18a420884290966 0xd8c16e85e30c46) (w 0xecc1c1837b12b2 0x13d4305862f0bf2 0x1a0c45f866d0cae 0x1a142ad83b50d02))) (q (q (w 0xf26176846901c2 0xf4a4acc3b50bc9 0x236c18e871d020e 0x641aa495b88fa) (w 0x256c20484290966 0x1c94375871f0a96 0x19f433a871b05da 0x19fc33c86150cf6)) (q (w 0x17e4340866d0c5e 0x101a4adc6830cae 0x254e1ae836712a6 0xd5418e85d30031) (w 0xf5c1f086d112a6 0x256445f84f512b6 0x19b432b860b0bf2 0xf242ad86810d06)))) (q (q (q (w 0x1c94375871f05da 0x1c84172833109aa 0x1c9c028872b02ea 0xb9402889450e46) (w 0xf262f182dc8033 0x10a427a840909d9 0x19b4334862f0f7e 0x158433d86810cfa)) (q (w 0x97c28e45d38882 0x156a33dc4ed09e6 0x143a2e9c5610ba6 0x178c31186290822) (w 0x174c1dd83b705ba 0x1c94375871f05da 0x1584198846909aa 0x1c9c395872f0882))) (q (q (w 0x6617280190e42 0x10a4217818d0899 0x143e1b788b6831b 0x14ec2e9c3ff059d) (w 0x55c28482a30bc7 0x134422d867d843a 0x144376836f099a 0x22da3dfc01905ca)) (q (w 0x6402887bf1172 0x195c2ca812c8033 0x1e41ac87bf8bf2 0x180630082dc917f) (w 0xb4230dc6250c35 0x256e26889458802 0x1bb422288d70cfa 0xb8c49e850705c6)))))))) (q (q (q (q (q (q (q (w 0x19f600c80510a0e 0xcba487c90f0e4d 0x11fc23e895d80ba 0x18b648e862c92bf) (w 0x1caa303c607055d 0x154a48ec7271256 0x258e285896187d2 0xd624b2c55d0e62)) (q (w 0xd7434b85f900f2 0x1a0c45b83770cae 0x1cbc4b2855b121e 0x259e2a987308d07) (w 0x1a0a4b4c0e10e35 0x1024390872705da 0x14400c867d09da 0xbb4316872a8d07))) (q (q (w 0x23ec2fc462d8e4e 0x1a5c03c87f48bf3 0x18b445b837706ba 0x1cbc4af82ed0812) (w 0x1c8434184f50e4e 0x64171872f12ca 0xf4200cc67d00a2 0x154a316c55b11c2)) (q (w 0xbb4487467d900a 0x238617683548d07 0x241247dc2e312b9 0xacc2e686790b22) (w 0x55c0dd871d020e 0x19ec390894908ae 0xb941a187230ab2 0x97c11381a511f6)))) (q (q (q (w 0x104c279847d09da 0x1bb40288019108e 0x173622784cc8033 0x19e430a80fb07a1) (w 0x21ba33fc55b0cfe 0xa0438d46ed80f2 0x243e09c869691f7 0x19e42c8812d00f2)) (q (w 0x1b4407d83d10c2a 0x257603c812c8c2b 0x5d60ba85610e5d 0xaf44b2c05b065d) (w 0x25541ac496b8902 0x14ea4b6c35d06ee 0x13ac4af496f853e 0x10a24b8c01900a2))) (q (q (w 0x182c31783ad0612 0x156c48b86810cda 0x25c4277840905da 0x1c7c1728391073e) (w 0x641bc87250dd6 0x182e39187270e42 0x94220ac14b0829 0x5140bf42518292)) (q (w 0x10660a5841882ff 0x71a127c149049d 0x51c0e541c7828e 0x7260a381c88397) (w 0x9320c2c1450309 0x5243f5424d8292 0x1a060a388908c5f 0xbd2280c4210a01))))) (q (q (q (q (w 0xb5c19542f585aa 0x6d609f81b48657 0x140a226c41d0899 0x50411d45038842) (w 0x59e09e81668477 0xe2a24ac41f0929 0xb641c4438b85b2 0x6ce09f81b28713)) (q (w 0x103a0b4c13d02d1 0x50c206440f8286 0x10460a18410881b 0x222a11cc1410471) (w 0xb5c47247eb827e 0x224616c88f69117 0xa2b5c56b0005 0x15a4001456d8ada))) (q (q (w 0x15a62bd801e8007 0x12a00fc57d003d 0x161c058404b8afe 0x2c62c480b08af7) (w 0x5322bec59b0299 0x167c0a6457f8b3a 0x16262d0814c8b0f 0xb720a6c5a30299)) (q (w 0x178416e459b8bba 0xcfe2f8833e85bb 0x156a1ccc6050731 0x1a242b1455b8d0e) (w 0x167e34585628b3b 0x16322b1c68d0ac5 0x19e42bd458d8cf2 0x162e336858a8af7)))) (q (q (q (w 0x2c22b4c66d0ad1 0x195c2c240b18cda 0x12e32b804a8b0b 0x7a19fc625067d) (w 0x19c4313401f8bb2 0x168e33885e68b43 0x166a2bfc6730afd 0x199c31d459b8ce6)) (q (w 0xe33380028bb3 0x177a2c3c6670b0d 0x19442c445dd8cce 0xb7632882dc8b13) (w 0x18822efc6230bd9 0x188c2b545e18c46 0xf2631183c88ad7 0x15b22d5c5d70b55))) (q (q (w 0x514008456d8bae 0x53e0a78010828b 0x420a5c14b0021 0x51c008413b8276) (w 0x5260a48010828f 0x422ebc6f70021 0x1c1400845e78e02 0x17c638880108bdb)) (q (w 0x42302c70d0021 0x1c5400846218d9e 0x189638480108c47 0x55a008c6950021) (w 0x340ab40098012 0x3e0078156801b 0x10320abc2db081d 0xb6c208440d85b6)))))) (q (q (q (q (q (w 0x55e20d8156881f 0x103a206c41b0819 0x6642de440f8836 0x13261a384c88823) (w 0x35c1d988570851 0x1ad438d82ed0812 0x14ec21f829f12be 0x182c2ae872f0a6e)) (q (w 0x1c9c390839b06f2 0xb941cf867d0e62 0x24722dec0510032 0x10fc29b872f0a1e) (w 0x22d41d68429076a 0x13bc2048803102e 0x642de837900a2 0xedc1e4450f8e4e))) (q (q (w 0x1c6a305c3ad0776 0x4941ad42838506 0x1fcc313c3d50766 0x200c47c884b102e) (w 0x11f418e863b888e 0xde4028850f09ca 0xb8c1c780bf0e46 0x1c8417680190b7a)) (q (w 0x142400744e58e4e 0x102423f84ef03ae 0xecc30687c30852 0x60c143871b01c2) (w 0x22dc266843f033a 0x5d4395836f09a2 0x2e405f82ed09ca 0x144390838f000e)))) (q (q (q (w 0xb8c393801906f2 0x15643f244e58b7a 0x6640bf82810a62 0x2fc17c84ef087a) (w 0xd0c1c780070172 0x1744a4832f05c6 0x1394209884708fa 0x2382272c0510032)) (q (w 0x23e43f9850f8646 0x194614f871a8b7b 0x13ba32bc0fd1265 0x240a44667817e) (w 0x199c1c7466d801a 0x41c46c466789da 0xf52339c6b50ce3 0x19f608386798646))) (q (q (w 0x238a343c84b088d 0x1e447546898646 0x1a3625185588d17 0x72234ac5310599) (w 0x2e440f46cf80b2 0x3ec36846f7800e 0x1c1608882b88e03 0xf42384c0bd0571)) (q (w 0x1c36223884b0f72 0x2362388c6550981 0x1ad407d88c911ba 0x1ee646e812c8e2b) (w 0x23622dfc56b0b7d 0x215e3eb881f8aea 0x11dc470c0d3075d 0x1caa23bc3b50d6a))))) (q (q (q (q (w 0x238e1a3836f02ea 0x34c472c079025d 0x245e07d859891ef 0x22de39584a3116d) (w 0x13ca46ac39d11a9 0x101a1cfc4ef073e 0xe8c1ae8079121e 0x1fcc276850f06b6)) (q (w 0x235431d88f906f2 0x1b4248ec2ed0646 0x1c8c1eb83ef1192 0x224418285e49267) (w 0x143c1ad807f0106 0x23e43eb87f30c1e 0x247417283310c76 0xc8c20a86eb0e4a))) (q (q (w 0x1c8c393872105da 0x1cba2f2c4e50e52 0x142c28387310aba 0x15742ab8730923b) (w 0xecc070865092e3 0x14ec4b685f7102e 0x3843454651923a 0xa7c09c871b0d2e)) (q (w 0x14ec32884070512 0xe6c4b8872f127a 0x89c48e84ed06f2 0x105417288d5073e) (w 0x1394393872105da 0x88c4aa46518bca 0x1fcc268868b86b6 0x24cc0ba86190e56)))) (q (q (q (w 0x1ca439183230696 0x1c9c39082ed09ca 0x24f62f2865111c6 0x147c2b088b70cf5) (w 0x1efc1ad48b785c6 0x1b4403c80fb12e3 0x25ce09c81370d2e 0x183426987f30d15)) (q (w 0x25cc20389590a5e 0x1414398855f0e56 0x105427688b70e5e 0x139439487230646) (w 0x238c393872105da 0x179649e85e50ca2 0x41c1d9860907a9 0x1c2438d871d01c2))) (q (q (w 0xde41c780bf0dee 0xbb432882e30bca 0x1c9c39087230646 0x23222f2c4e50e52) (w 0x6ca328c7d70c36 0x77425641098212 0x23e2345c4cd09a6 0x1ca439588f11126)) (q (w 0x16bc08485648def 0x74419e83c9106a 0xf5402182ef05d2 0xd542378475079e) (w 0x1fcc449861b06ae 0x1c7c39288f90fae 0xf52021c3230dd6 0x4042b5410991ba))))))) (q (q (q (q (q (q (w 0x37c06d856c867b 0xb9c3e34709825e 0x1bdc2fd840906aa 0x141c48448b78fae) (w 0xbbc17485da927b 0x232432288f092eb 0xfac46a86d10812 0x24e2322c32307ae)) (q (w 0x22dc2838537087e 0x22de394872b0912 0x254c36883e10e29 0x17943958645116e) (w 0x1c8c191872105ca 0x1b42322c4e50e52 0x1c561eb83eb0ca2 0xddc45bc95506ad))) (q (q (w 0xf84464495586ba 0x25dc09b86d092ef 0x212c2fd8955080e 0x191438a84470fae) (w 0x1ca4391832305ca 0x142c2ab464589ca 0x191439888050e2b 0x15241e9464585ca)) (q (w 0x258408382af0e62 0x11bc12384870e3a 0x1ff442586410e36 0x102411384471262) (w 0x13b427886b50e5e 0x19141cd84450746 0xb9439087230646 0x1b422a4c4e50e52)))) (q (q (q (w 0x1a1c499464592a6 0x19461f086508d0f 0x23c425d84091299 0x17d442486410ca6) (w 0x4d420348498912 0xd5c03c869706e2 0x194436889531092 0xc8c2a485e50d0e)) (q (w 0xe3a424c4e50e52 0x1a1c39449338172 0x253606986ec8d0f 0x1b4409a86b50d2e) (w 0xdbc34384070ca2 0x152439088490e56 0xf12328c4e50e52 0x15b4315468785c6))) (q (q (w 0x17e41ab484982ae 0x25e614482ce92c3 0x20c46c833d0c51 0x21bc2ba815700fe) (w 0x1bac38f87d70dee 0x1ad406987290646 0x179421184d50e42 0x15b4301433d89ca)) (q (w 0x3c00488628c07 0xde42784863801a 0x25f63e6812e92f7 0x34c23780790c92) (w 0x1ad424384090d2e 0x23cc26689490446 0xc8c39083c5089e 0x15241b782e30ca2))))) (q (q (q (q (w 0x139439485e5067a 0x1fc1748890867b 0x4bc1d783b10106 0x19463df8356878b) (w 0xa443e047bf80f2 0x1e41b3865092ff 0xd741b888b68ca3 0x1a1e3438548916f)) (q (w 0x1b444c0c0fb11b1 0x101a4c1c1370d6a 0x1c841f689830d0e 0x1f5c2fd88b70aea) (w 0x1ca4191833d0e62 0x155a343c54909ca 0xfb434388b78a0a 0xcf619e87310a92))) (q (q (w 0x7122a4c44f11d9 0x11ba0e2c593077e 0xa2416646878c82 0x1c46244871091db) (w 0x9fa482c7cd1209 0x91c15c4985832a 0xcf619e8722930f 0x1574395893d0e5d)) (q (w 0xe841f487310abe 0x24f61e0893c8743 0x157c2ae872b0e5e 0x24741d085569313) (w 0xcf417289890e62 0x152439743a18bca 0x5d4398872b0aba 0x1794272834b100a)))) (q (q (q (w 0x5d619e83a111c6 0x15262af88b70e61 0x1584398868d0e55 0x5d419e83a10aba) (w 0x5d42a4833c923b 0xf122a4c91d0e5e 0x101c1da86b501a6 0x190c3e688171306)) (q (w 0x121c204846f0c92 0x1cac22784cd1292 0xc8c48e872f0a92 0x1bac39287210e46) (w 0xcc42f284e50e52 0x5d419e83a111c6 0xcf610082d082eb 0xbc603a82f106b1))) (q (q (w 0xd521c3c3871115 0x121c2a543a185ce 0x13960688918878b 0x34c1e88609075d) (w 0x1ca22a4c381077e 0x1024243848912be 0x190e243895e8c13 0x19d426e854b0812)) (q (w 0xf4430b861310f6 0x1c841c0867e8c27 0x1c8c1f586d107ae 0xfae0ba872d05ca) (w 0x143c19186870be9 0x257c394840b0912 0x3ec42b450f8e46 0x1b4433fc6b50beb)))))) (q (q (q (q (q (w 0xa8c15288628d0f 0x247646e83d091c7 0x262635a80fb11b2 0xd5249bc201126d) (w 0x13822f9c4bb0be6 0x111c386888f044e 0x184c083871d0e1b 0x5d439684f70702)) (q (w 0x76446585f28c27 0xbb44af8487095e 0x1cac39384170882 0x18a4173860a9317) (w 0x1374204840d0f8e 0x111c3eb888f0c1e 0x101c1ae898b0846 0xf841ee86d1026e))) (q (q (w 0x1c9439884f70c26 0x11a439783eb0e3e 0x182e0ba872d0702 0x152635a80fb0a91) (w 0x472309c1370d0d 0x3ec2ab86d1074e 0xeec1d6468781e6 0x36c06f83531116)) (q (w 0x183c2ba8919025a 0x111c42583d50fae 0x1bac39286871317 0x4a24c6c3810722) (w 0x3ec4c5498f9032 0x182c4c681370da2 0xb941c886eb0e4a 0x1cb41c0872f07d6)))) (q (q (q (w 0x8cc488460b82ea 0x182e30587209223 0x263624281d9095d 0xb9c4c8c7c70e4d) (w 0xc8c021863b0816 0x101c1ae87210702 0x1cb41f582e50722 0x182c0ba84190e52)) (q (w 0x264e42583d48c17 0x182c309c6130e41 0x71606981c48c17 0x265635a83811306) (w 0x11da4cbc0270289 0x1cb44ccc7210702 0x182e305899b82ea 0xbbc4cec2e91115))) (q (q (w 0x25b44aa8101133f 0x18343e687f30252 0xefc06983af0c22 0x1c8437587250d6a) (w 0x25b61bb869700f2 0x26864af84c51291 0x268e20484f509b9 0x242a31ec3c90c79)) (q (w 0x25b24d2c3bf01a6 0x101c1c082e50722 0x5d439683eb0e42 0x182e4cd872f0c16) (w 0x1c824b6c07910d9 0x266e0ba872d132a 0xeb423788930c19 0xe0419182ed0816))))) (q (q (q (q (w 0x1cbc4cd860a934f 0xbb403c88328c17 0xb9c17689909067 0x1ad403c89a49323) (w 0x1f5c2fd89549337 0x2554428895c9353 0x1c8a4aac3770d2e 0x10244c8460b8c16)) (q (w 0x124c24888009357 0x25ac0dd88e28927 0x138c27a82270a76 0x200c204887b09ba) (w 0xb4a4b5c80712be 0x1ed4471853d0996 0x25bc38d496b92d6 0x138c26e823309ea))) (q (q (w 0x257c401840910f6 0x26b64b5871d100e 0x102426e89050cc1 0xe0448489a109ea) (w 0x1fd2482c7210e46 0x241439389a185da 0x26b41bb869700f2 0xd744b5871d020e)) (q (w 0x1c843918381080e 0xf041f581750e5a 0x24162a082e50c16 0x1cac21f84871271) (w 0x144445085370aa6 0x101c1ae89050e62 0xb9430583c107d6 0x1cc424484ba920b)))) (q (q (q (w 0xf5421a8687087e 0x186c39582e70e4e 0x26a431d840b0ca6 0xc8c02185790fae) (w 0xe0448287290832 0x101c1ae87210e46 0xfac1c881750e5a 0x10e172860b0782)) (q (w 0x155a1f5c5770cad 0x34c43745778a22 0x1c8c30980428c17 0x195e22789488087) (w 0xf5c1f785490da1 0xfbe0ba872d0086 0x152607d83e107a1 0x241627a84f712cd))) (q (q (w 0x17ec26e89ab06b1 0x241440187d710f6 0xd1c1b7869700f2 0xfbc203835d06e2) (w 0x1cbc02187210702 0x1a5a1f7c1750e5a 0x1852482c1351336 0xf4230ac6d107c2)) (q (w 0x111c4c5884b07b6 0x259e48286d101f6 0xfbe391861307dd 0x184e07982270571) (w 0x237a4b5c87b0c2d 0x5d439683b512f2 0x26441d6498b8e5e 0x128c20c8803102e))))))))) (q (q (q (q (q (q (q (q (w 0xe040218175093a 0x15640ba872d0e42 0x262c398804307da 0x262e1f783b50e46) (w 0x26464af834308f9 0x176a1c4c6010711 0x102c23746018106 0xfcc1fa82e49337)) (q (w 0x3ec368855907e7 0x26a61bc83ce87eb 0x26ae23e831d079d 0x26b600c841306f2) (w 0x24324d7c56f0c9d 0x14a2486c0f301fa 0x26c622584c3031e 0xb424d9c4890a95))) (q (q (w 0xb7c4af49b58446 0x26e61918728936f 0x26b620989b71359 0x19ea4dbc22309a5) (w 0x5c1ad49bb8826 0x11f24dec2ef0762 0x96c28049bf8826 0x13ba12dc5270a5a)) (q (w 0xcd41aa45018a1a 0x5c2b643358672 0x5e1ac8355008a 0x10d4331843f04b5) (w 0x102439381570b42 0x198e09982d084b7 0x1384113826d11f5 0xeba47dc2890196)))) (q (q (q (w 0x18a420640a18142 0x270e11182d29383 0xd641aa80450655 0x17662ec864a938b) (w 0x62325c8fb075d 0x26ca00cc9bb05c2 0xc741ab48fb89ee 0x76416f84ae9367)) (q (w 0x104c4df848500a2 0x10f4187843680a3 0x272603f85da938f 0xc4e18983170fdd) (w 0xb42087c10f0575 0x12d429448b19162 0x1a0e3418726896b 0x5fc27782630501))) (q (q (w 0x126c05c80bf001e 0xe3c2698195005e 0x11444e387bb12be 0xb8416f84130032) (w 0x19ce33987209397 0xc7c19289291121 0x19ca494c3d307a2 0x1c8c38e855b0f9a)) (q (w 0x27361bc867a8ce7 0x14400c831d1351 0x14620489cc8033 0xfba4d4c3d70e19) (w 0x18521f7c98b07fe 0x1c841c0872f120a 0x241606f888a8c2b 0x11dc30a89a9080d))))) (q (q (q (q (w 0x1c8c1c083ef06e6 0x1cc4397872d09ee 0x13c223bc6730e42 0x1c6c1bc82470cee) (w 0x18563908685075a 0xecc1e781011209 0xf14266467787a2 0x1024214843f0a42)) (q (w 0xedc33b83790cf6 0x260c20383d70c2a 0x22d4425882f12b2 0x200c22387cd102e) (w 0x1c9439382ed0ab6 0x1c84398872f0dd6 0xdcc17e82e10ce6 0xf16391847702ea))) (q (q (w 0xf1422889cb0d15 0x11dc0ba82df06e6 0xed432588de878b 0x13dc401887b102e) (w 0x14862d0815688ef 0x23c230ac7bb0e4d 0x1904191868900a2 0x6ec2574051888e)) (q (w 0x13dc1c0870c8c97 0x10d428787268cef 0xd7418a830b100e 0x137423b8409080e) (w 0x1cac39884f70702 0xb7c391880310f6 0x102444588f088ef 0x10d41bd83830e52)))) (q (q (q (w 0x34c39383af0f76 0x256435a82ed05de 0x1c941da830d062e 0x1ca2287c2fd0dd6) (w 0xd6419182ed0c2a 0xc2c34b807906ae 0x19ee1ae8375062a 0x11dc396850f080e)) (q (w 0x205c39087310e5e 0x17ec22386411006 0xfbc1e2872b0fae 0x190c25e44778e46) (w 0x1c9c34184410812 0x80402887290032 0xf5c33b82d10e5a 0x1c84398872f08ee))) (q (q (w 0x15cc223884b0ce6 0x1c8c1e2872b11f2 0x260c1f782e105be 0x1c842ad87cd0e46) (w 0x1214325847c8033 0xf160dd82ba80a3 0x11de1af84910975 0x143e2c8884b0a91)) (q (w 0x1fbc4af8451082d 0xc5c21a4643892e 0xb9c17684070e4e 0xc8c344863b07ae) (w 0xdcc32187290832 0xe0400c83ef05be 0xfbe39687230e42 0x282325c35d1161)))))) (q (q (q (q (q (w 0x121c32540a1876a 0xf42325c559080e 0x192c1eb83f10e02 0x183c30d85730142) (w 0xfbc39587d711f2 0x1c8c39083810032 0x1c8c1c089670e5a 0x1bac392872d0e42)) (q (w 0x16ac0b343ef8e5e 0x18ac14a829101aa 0x103c296842d0762 0x1c9c341844105da) (w 0x135439784690f76 0x19ac45a881707de 0x9fa06ac72b1006 0xbbc4ab4295848e))) (q (q (w 0x222c23e843f0e4e 0xc7424b87ef135a 0xf4c394837b0706 0x1b4407d88c907a2) (w 0x1bac39283d707e2 0xdcc391872105fa 0x96c237452d82ea 0xdec17684870646)) (q (w 0x2844ac84cd0e52 0xed418683170626 0x212c320852d080e 0x111c40b88b50cd6) (w 0x13542a0872f1006 0x5d41b987230e42 0x5d2189c01907de 0x1fc098452d8cf6)))) (q (q (q (w 0x11bc2458891020a 0x35412d888b0e52 0xe0c1d582ed05de 0x2844ac86b506f6) (w 0x1c941da830d062e 0x642a0872f0dd6 0xfbc0ba82fd09aa 0x19ac40b87230e42)) (q (w 0x15d422386411006 0x286189872b0fae 0xfc436880fb1251 0x14b4050840707ae) (w 0x1f5c42587f30aea 0x1bac392844711f2 0xfbc0ba82fd0032 0x1c8a00cc7230e42))) (q (q (w 0x6409b86d10cfe 0x21441ab40198e42 0x35614f82cc8143 0x10dc21a802f02fd) (w 0xc4e22c82e484b7 0x1c6c1e282330e39 0x25221e2c29f11c6 0x18021f7c435061a)) (q (w 0x116445d45ab80fe 0x1264266460185c2 0x19ce22a88ba8c97 0x156233bc19b10c5) (w 0xa6c29c467b893e 0x15ac2d4467f8a26 0x144c2ab416782ce 0xaec05d824e8b53))))) (q (q (q (q (w 0xd9c4874683856e 0x200c43d84dc8e1b 0x201e11e82b88e3b 0x24d2417c93510c5) (w 0x144c26e88630812 0x115c49f48b189ea 0x133c0cd853c920b 0x218a487c49708b6)) (q (w 0x134445081d70a26 0x257c23f83410686 0xd0e24b890f08fa 0x26ac1eb8983080d) (w 0x105c3eb85750c36 0x12641b788bb089e 0x64300804305c6 0x2286391872d0702))) (q (q (w 0x243e17082e30085 0xba41d980a7002d 0x5e314862b0792 0x74137832502cd) (w 0x10b41aa80a70312 0x5c20682ed0766 0x12ec2a384dd09c2 0xf8436889530986)) (q (w 0x1c7c39283d707b2 0x5e23b83810dd6 0xd1c25d870d080d 0x15e432984870696) (w 0x13d41e2853a814f 0x11f420484dd09c6 0xf3c18e83d101e6 0x19cc02180a70702)))) (q (q (q (w 0x22d443d80170c36 0x1f5c2fd860f1006 0x22ec21f85790ca6 0x1cc4450872b121e) (w 0x1cb439184690032 0x165c1dc86b4814f 0x59e38f872506c6 0x15b40b3812506b1)) (q (w 0xecc21680a5003a 0x29c39382ed075a 0x5c1e883cf008e 0x186c45a887b08ee) (w 0x200c32985fb0c1e 0x1cac21f85790fae 0x1bac38f88a11176 0x1cc4487801908d2))) (q (q (w 0x1c84391872d0702 0x201424e8558802f 0x10244af401d8086 0x22c426e849f008f) (w 0xb7c22a853709ea 0x64401887b003a 0x1c8c3968381002e 0x14ec14d8968803b)) (q (w 0x117c43140a58a26 0x29e24e849f0086 0x1384113826f0505 0x56406584f50a62) (w 0x1fb418e848282cf 0x235c1eb8863079e 0x29405381670aa6 0x29e21f842d0702))))))) (q (q (q (q (q (q (w 0x1b420b3c2a112d1 0xf5c1f883d1121a 0x89c0b388630cf6 0x14dc29e84f509c2) (w 0xecc0538381014a 0x183c30d88b510f6 0x105c17687d71006 0x1c8c1c0801d0e4e)) (q (w 0x1c8400b80190e5a 0x76252882e802f 0x133421a835d0741 0xf5c1f08644814b) (w 0x1a2426b854a814f 0x194c33a84bb014e 0xc8c39685790dee 0x1ca439584890e46))) (q (q (w 0x22ec21f844f002e 0x29e398890f0032 0x22ea0b3c2ed0e41 0x22d40b38429087e) (w 0x29c393840b1006 0x6400b87290e5a 0x16a443140a7921e 0x254c38042838952)) (q (w 0xe041fa83d48743 0x5c39483230e5a 0xa0c39080a70e46 0x10c00c87d70c36) (w 0x115c22a80a7100a 0x7405242838032 0x10d200ec5370a26 0xf5c1d0835505ce)))) (q (q (q (w 0x186c1c0868907aa 0x1f5c2fd801d0e56 0xc8c05382830e5a 0x5c20c87290e46) (w 0x125200ec7210032 0x12cc0e8818d0bb2 0x11bc23a83070676 0x22d432083550852)) (q (w 0x1f5c40184470bf6 0x74393840b02ce 0x1ca419180a70a82 0x6428f8725002e) (w 0xe1a00bc72d0e46 0xb4469401d86fe 0x29e45c864a814b 0x1c8c3968999002d))) (q (q (w 0x59e0dd82b6802f 0x1852141c0d10255 0x19da1bfc2e705da 0xe1e26684d30936) (w 0x233a1d0c4a50aa9 0x199a1e2c2e50946 0x1c8417684290812 0x10fc4878803116a)) (q (w 0x5d41fac4550e4e 0x10a223bc019002e 0x19d445a854b0c12 0x1c8417685791006) (w 0x1c9c21f873105be 0x6400b817508aa 0x250a23bc47709ea 0x4941e844d7848e))))) (q (q (q (q (w 0xc9404188910766 0x1c841bf835506b2 0x152c24884890e52 0x19d42fd860f0c36) (w 0x1c9439185790fae 0x13d439882fd0dd6 0x5d41e184770a6e 0x10a22a3c019002e)) (q (w 0xdfc4d68727008e 0x121c24484b30e52 0x19d430d88b50a96 0x1c842bc87d71006) (w 0x13d439882df0e46 0x5d41e184770a6e 0x11e2a38019002e 0x14f428483870d15))) (q (q (w 0x1cac45c84590a6e 0xf0c16f890f008e 0x11e00c801702ea 0x4dc20385f90a59) (w 0xf5c00c83c30e42 0x5c0ba83e10da2 0x11e02387310e46 0x11c28283f50a6d)) (q (w 0x6400b81750786 0x660ce8462802f 0x71a023c49905c9 0x145429d437f83b2) (w 0xfd624f8554870f 0xae223bc57705c9 0x38409744b384be 0x10fc10084bc8a2b)))) (q (q (q (w 0xa7c167452d859a 0x152e29786668a8f 0x23ba2bbc0e10f6d 0x237409845d988a6) (w 0x18563dc83d08c13 0x1f1a322c4550a6d 0x197a325c435062e 0x1294431465f8c1e)) (q (w 0x19de17184aa8ce7 0x242a345c381075d 0x2622375c0d30702 0x144c29d46f78702) (w 0x1c844d387288e03 0x1cac1da84450932 0x121c2ae872f0abe 0x1c7e07d86508e1b))) (q (q (w 0x4dc09c86d10d2e 0x20be24e85528e4b 0x155a450c0d111d5 0x14342aa48b18a1a) (w 0x233e3dc89769177 0x1e407d87b91191 0x218a3dcc6970e52 0x1bdc36848d38e02)) (q (w 0x14bc2a946f7826e 0x216a477c4a3099a 0x242e069885b85da 0xb3a486c2a50a79) (w 0x1cc4487c80911c6 0x14d416749298abe 0x10641f787268a6b 0x14d426680a70e1a)))))) (q (q (q (q (q (w 0x1cac1e0844507fa 0xf0c0ba872d1252 0x14d600b83f707fe 0x1cac29a88ef0e61) (w 0xffc1fb84451252 0xb4229ac01707fa 0xb3a386c559098e 0x884431855704c6)) (q (w 0x1cac404870d09a6 0x1cbc2ae85610e62 0xfdc1ff83fd0a6a 0x234a29ac723002e) (w 0x19ec39388e308ae 0xd9c03c87291216 0x1c9435a86970646 0x157c39885350272))) (q (q (w 0x243c00b87230e42 0x1c3600b855f0e62 0x1564392849f1371 0x1c3429e88e31012) (w 0x1c8c2af87310a6a 0x7742aa470d802e 0xb3c29888e30e4b 0x24742cc48d385a2)) (q (w 0xa7c396871b0702 0x234c29b853d0a0a 0xfec1f886d101f6 0x1c84391870d07ae) (w 0x14d400b855f0e62 0x1c6e03c890a8e1b 0xd741bb86970d6a 0x234e2278727080e)))) (q (q (q (w 0x234c09b87e30ded 0x113c22c85e50e5a 0x1c84386872b0a6a 0x251426946f78e46) (w 0x1f8e29e88e3043a 0xfec16787b511c5 0x14d439887e30dee 0x189a37bc70d0e56)) (q (w 0x18cc2fd860f0c36 0x1ca4191840b0852 0xbb439683430702 0x116439385e5082e) (w 0x1c8c390843f089e 0x14d4386872b0dee 0x13340cd86728687 0x144428988b909a6))) (q (q (w 0x1bdc1a185370a7a 0xd0e29a870d0e56 0x179620384cb05a1 0x5d441984510e4d) (w 0x1cb406983bf01f6 0x265435a86970da2 0x15843958139026e 0xd0c39787230e42)) (q (w 0x98c2aa4627802e 0x87426388630c67 0x201422e82d1059e 0x1cc429a86270bca) (w 0x1cbc2b0872b0aba 0x25522f2c0170686 0x14d420388b90d0e 0x156448987290646))))) (q (q (q (q (w 0x1584395855d0e62 0x5c1a1872f0e46 0xec011843a8c4f 0x8840ba831b0e4e) (w 0x134c39682e705da 0x100409c899512e6 0x244c39483230c4e 0x157439885350ab2)) (q (w 0x1c8c39085610e56 0x179400b83430e5e 0x26dc3dc86d08047 0xf5c1fc83f10fde) (w 0x1cac39185e50046 0x1cbc2ae85610e62 0x146a00bc0170686 0xd0e29c80238746))) (q (q (w 0x124a29ac40f0851 0xf4227ec4ff09fa 0x139c24144ff81fa 0x179620987c68907) (w 0x1ada313c1bf0575 0x1212339c745077e 0x112c24946878826 0x40c2b6444b8892)) (q (w 0x4142b5410381fe 0xcec24a46b58202 0x3c00686f08677 0xe6c27646d18012) (w 0x34c35b46f78746 0x1c8e0e082ba8e1b 0x7fa393c4130ded 0x2172340c1fd0d02)))) (q (q (q (w 0x29c222472981a6 0x8640fe40a78782 0x1f8e0b784368f73 0xcba1cdc39b1265) (w 0x2176242847f068a 0xae2469c21b05a1 0x7742ac48e38496 0x242e0cc818491df)) (q (w 0x243e4df84131319 0x244e120850909dd 0xada494c16f03f1 0x4b2499c2bb0176) (w 0x83c433495381f6 0x16ec0f7495582a2 0x22cc0d787d28b77 0x255e05b81488fa7))) (q (q (w 0x13cc276825f0499 0x259e0bc828492b3 0x25a60a3814503fd 0x10d421e819902fd) (w 0x12141bf847c82ff 0x25ce104869a86ff 0x13824c1c23309c1 0x20a40f544e1911e)) (q (w 0xb6c20d88889313 0x263610e82cc9317 0x265601380290879 0x10da4ccc1a109a5) (w 0xd7422149a7889e 0x26a625485588887 0x2222023c873008d 0x1332439c05f00c2)))))))) (q (q (q (q (q (q (q (w 0x12742aa488988b2 0x1bdc28286669357 0x9741fa866c935b 0x2fc4d6853b11ae) (w 0x26b628284ef09da 0xd1623f83450909 0xd624dcc367117d 0xd9c26149cb85da)) (q (w 0x209641281f08987 0x209a4e6c08510dd 0x3841d749cf82c2 0x274e152800893a3) (w 0x1b8a37bc6f70ccd 0x11fa4eac75501f2 0x259415d49d78936 0x6ec4b2c345090a))) (q (q (w 0x18bc46b825d0cda 0x1bdc27780bf0a76 0x38447546f789da 0x6cc2b585ae93b3) (w 0x3400485f08367 0x84410580088b5f 0x844105866c8be3 0x3400486f493b7)) (q (w 0x51c0a281f893bb 0x265a4efc00d0012 0x265e0fd81f900a6 0x265a4eec00f13b9) (w 0x3c4ef49e19266 0x27864f082ba93bf 0xe9428c49e3836e 0x27962ac83a58aaa)))) (q (q (q (w 0x279e277839f0fc9 0x133c26983470959 0x27ae4e382f893d3 0x10da4f6c4130879) (w 0x65c0fc49ef8826 0xe9433d49f18336 0xb9c21e43a5893e 0xe761ce838e93e7)) (q (w 0x2552457c8af0a31 0x127c23f4955894a 0xaea4fbc1b913eb 0x97415b49f9836e) (w 0x145e457851693f7 0x21ca457c8b909a5 0x125c26749fd806e 0x2806191835493ff))) (q (q (w 0x274a501c32306ad 0x93c15c49d38546 0x1414392424f9106 0x281e2828554940b) (w 0x26404e834900d9 0xc9418f889080db 0xd2e1a584aa813b 0x2172504c19703f9)) (q (w 0x27ec1674a0b8382 0x25ee27a897a941b 0x13c2507c2a505a5 0x155a471c8e3017a) (w 0xb921a5c5550696 0x7f21b8c37106ea 0x28464ab80250056 0x275a509c28504fe))))) (q (q (q (q (w 0xc5c4a84a158372 0xae24a8c5390a76 0x285e12f890100b2 0x28660ec81dd03f1) (w 0x286e0fe80550395 0x66c0cb815113e2 0x287e22084bc943b 0x133a510c4970ab1)) (q (w 0xc8c4b04a23889e 0x2896367888292c3 0xa941664a2793f6 0x28ae15285389453) (w 0x202a516c32307a5 0x122449c480b834a 0x6bc23849398abe 0xc5c18687ba945f))) (q (q (w 0x10dc0ce81fc861b 0xbe4003838e9463 0x1fe63fc81ee9467 0xb9251ac2850499) (w 0xb9251bc49908a2 0xa7c13f4a3988aa 0x1d641df86b89477 0xc5618a8466947b)) (q (w 0xb4a51fc29f0a79 0x290e1088a41853a 0xb32522c3230f49 0x1540fc4a478416) (w 0x9fc05b825080ab 0x1540fe4a49850a 0x1341a6806a80ab 0x292e08e81230ab2)))) (q (q (q (w 0x27a429c83a3008d 0x6640fe40478a7a 0x116c4f44a4d833a 0x340078624949f) (w 0x294615282a313a6 0xae415d81bf12ad 0x88410e86d092af 0x1c36386873694a7)) (q (w 0x22ca264c1dd0991 0x3c33648b38abe 0x262e0a1898a8cdb 0xe221d2c1550749) (w 0x4fc0d9438985b2 0x293e0a88a4e8367 0x26c246fc55d11bd 0x107c24949b18ac2))) (q (q (w 0x107620e844a8927 0x232225c41f09f9 0x39a045c08b000a 0x238a046c0e5000e) (w 0x158447d40e58496 0x92e16f864281cf 0x12aa27ec55f0fa5 0x21e4166464383b2)) (q (w 0xe7c28e84ee8fa7 0x238e1be83c88a3b 0x23ee3dd84131281 0x10ce01784331215) (w 0x72a4a0c2990599 0x72e0fc805503b2 0x12b252ac44512dd 0xbb421644ad85be)))))) (q (q (q (q (q (w 0x944003818294af 0x946176879c8307 0x1192012c0250509 0x5e44a84465895a) (w 0x119a52cc285095b 0x1ec252dc437138e 0x71a52ec79d0882 0x297e23f847d00ba)) (q (w 0x26fc02e81d7038d 0x1d404a405d908e 0x15f4290847094c3 0x298e11f827e8a43) (w 0x299623f8345095d 0x299e3ca84410f45 0x344b4c00f12d1 0x29a610582110be2))) (q (q (w 0x24006800f0c45 0x27ae4f5843c8c47 0x29ae3ba84f70ef1 0x2782536c32308e9) (w 0xc8c0504a6f8382 0x9e415b4a718252 0x29d610e80d494e7 0xae253bc0b50571)) (q (w 0x8844554a798d9e 0x29ee25285589157 0xe8253ec38109b9 0xada1d0c4a50a2e) (w 0x4e4167451783b2 0x135c0ca829494ff 0x29ce53981f689af 0x24006800f0295)))) (q (q (q (w 0x2a0e11e866c9503 0x34542c00f0289 0x2a261b386a8950f 0x1e12245c48b0bb5) (w 0xb32545c6e707c2 0x1d12546c87103e6 0xb32547c74309ee 0x2a4e1528a918422)) (q (w 0x24cc15d805b0221 0x2a56069868a80b7 0x14ea54bc6730e6d 0x3d42b64a999202) (w 0xee42cb4a9b81ee 0x5c45418280953b 0xefc345402b8056 0x2a7e1f8811082e3))) (q (q (w 0xd2c4f286770a31 0x9601380248cef 0x2a86123823d0a35 0x2a8e33b81dd13c9) (w 0x2a9653281dd08fd 0x9fa232c46513d1 0x25ec2a64aa782f2 0x15e430d867507a2)) (q (w 0xd0c51f454d8fae 0x24a2554c45b12f7 0x15c0444aab8422 0x14e4011853c955b) (w 0x2ac61528457155f 0x149a555c1c11555 0x1574249841d0776 0x124e1198272883b))))) (q (q (q (q (w 0x14e451582a31501 0x3400786b28a4f 0x2431246b38012 0x1f42515c00f001a) (w 0x6dc49947d180f2 0x3c00481469267 0x8840b681f89567 0x2ad607c86da82db)) (q (w 0x14e255bc12d0fbe 0x2ae61668555098e 0x96a55dc27f14a5 0x196c0f54abd889e) (w 0x17b4205816109be 0x2aec1348233157a 0x6bc0a28a810402 0xadc37a821d10c6))) (q (q (w 0x16bc0a3889d1456 0x19b4007800d0012 0x13d428285131502 0x87444a88411572) (w 0x141429c465b859a 0x18f631e844c8deb 0x2ad2431c40b0ef9 0x116449d4895820e)) (q (w 0xfe4266493b8a62 0x2ad632d893b0ab2 0x22e445782cb080d 0x111429b85110aa2) (w 0x24ec32d8ab50946 0xc8c47a465b8cb6 0x1aec45087369277 0x38406886ba956b)))) (q (q (q (w 0x9cc42182b29573 0x1ccc0d7873e9087 0x474026806a9577 0x3ec36a404d8246) (w 0x1ae4069874a80d7 0x48e55c870c823b 0x1f7a386ca030e7d 0x4255fc1ed0fb6)) (q (w 0x242f64ac1801a 0x16ba2f6c00d001e 0x5842db45af801e 0x2b161df86ea9587) (w 0x156a55fc077157d 0x1e6a4c4c1611312 0x2afa563c74502c2 0x157c47c4abf835e))) (q (q (w 0x2b2e042835a9593 0x38413a4acd85da 0x2b4607c8282959f 0x14022e1c5c304e1) (w 0x6ec4fa45018482 0x170e0b085c293eb 0x16da569c4571219 0x2b5e1008ad5810a)) (q (w 0x15aa56cc085025d 0xe044c14adb80fa 0xbb419187949307 0x93256ec35906ae) (w 0x8541684adf8016 0x1c42571c13915c3 0x2442572c55f06ce 0x2862488c7370246))))))) (q (q (q (q (q (q (w 0xf5c08f4a1982f2 0x2b9e03b812c823f 0x14a2574c7c50a51 0x271c1724aeb94d6) (w 0x2bbe449847095db 0xbd2578c99513d5 0x104c48f45e98bd2 0x247e0ac81610ede)) (q (w 0x2462579c44f0a71 0x2bde0838af58246 0x134257cc0cb10dd 0x2bbc5644afb946e) (w 0x2bf6091812a95df 0x2bfe279839f071d 0x9d2580c15904ed 0x2c160ac8b038246))) (q (q (w 0xb42583c1230f6d 0x4dc3b98b09842e 0x2c3649e88b89617 0x1dcc10b8b0503f1) (w 0xac40d28af70abe 0x16442c987fd0ae2 0x2c160838737160e 0x1b6457b855f1615)) (q (w 0x2c163b58b05058e 0x1e4583c12310dd 0x9840264b0b8d3a 0x986582874a809b) (w 0x2bdc2af88410ee5 0x984144874b0ed6 0x2bde09b82d084c3 0x2bf62e8857515f9)))) (q (q (q (w 0x4c2582c137059d 0x2c461588b0f8ffe 0x14ea589c1070ed5 0x2c5e2848b158546) (w 0x198a58cc0dd0ac9 0x48c1394663842a 0x210258ec7371637 0x13d44464b1f84ba)) (q (w 0x242e013890a911b 0x1bea1cbc3970a05 0x11644574503894a 0x2c8e48887749643) (w 0x140c0d089ff1439 0x4dc46889108a07 0x143416787751146 0x82c37d855704c6))) (q (q (w 0x24463bb87370422 0x140c3b9856112d9 0x155c2ac869d04c6 0x244458982cd15c6) (w 0x1ddc13087790e96 0xfc4468896c8a07 0x8543b9869d0ac2 0xb42488c777042e)) (q (w 0x140c48889ff87f6 0x140e13087790e96 0x84410585a90df5 0x22dc1448b229223) (w 0x2bdc36c80f9059a 0x9843bc85031222 0x144c58a49118e96 0x27fa57bc8050786))))) (q (q (q (q (w 0x2a4c57b86fb0416 0x244428182610ef2 0x215449e88ae84c3 0x1132281c76f0ee6) (w 0xc06215842f0602 0x104c02e84c704b5 0x27fe111869c9223 0x2bde147815b04e1)) (q (w 0x2c560d7833d03d5 0x3fe07f82311259 0x10aa58ac15b1629 0x18ac2be840f0322) (w 0x1f4040856d0aca 0x6460b081eb03e2 0x2c8e0f8826f0261 0x253a592c0a70a79))) (q (q (w 0x1ddc2ae874b1626 0x279c167494f8ef2 0x11a40c8876f0826 0x1c8437c876d0eba) (w 0x4dc16082c509aa 0x3fc4a782c70db2 0x22d42ad88290e6e 0x157449682271006)) (q (w 0x2c4c13087790eee 0x2c5446240ff8e96 0x1dc4591807d0102 0x24b42ba882901fe) (w 0x1db43ae87d70ab6 0x98439087370df2 0xb143bb855d1626 0x253c16386d9026e)))) (q (q (q (w 0x21b203ec74b0ef2 0xa3c58140ff8aba 0x3fc04081e9118a 0x1be43b6875d0c0e) (w 0x69c0d68b130e6e 0x3fe2ae855b0b92 0x9da0c8c0d91631 0x15f40c8813103d2)) (q (w 0x3fc16082ab15ee 0x1f5c2ad85750b92 0x1cdc37c876d0eba 0x69c0d6855d1626) (w 0x1de4390877700fa 0x140a03ec74b04c2 0x7b40f8820102c2 0x111c2af808501ff))) (q (q (w 0x7a62e787fd101a 0x156c2ba88291645 0x48c098428f8fae 0x16e4162c5750583) (w 0xa3c2af80ff0b9f 0x7a415980850e6e 0x1f5a07fcb130e6e 0x103c18041e9858a)) (q (w 0x140c2b7862b0c7e 0x1db40f78201040a 0xa3e28f84d50df2 0x6b40af815b1189) (w 0x644098486d834e 0x81431a857d0f9a 0x1be43b6875d051e 0x4e4168419183de)))))) (q (q (q (q (w 0x8040c8869d051f 0x7a42af886d03de 0x1be43b6875d0452 0x69c0d68b130e6e) (w 0xb142e84191835e 0x6420f4cb13055e 0x64658981e90b9e 0x1dbc281891f1221)) (q (w 0x9dc2af81610ee6 0x164c2ba85710fae 0x64415581230262 0x6bc3b88b130e6e) (w 0x1d2c3bc807d01fe 0x1c8404282610e42 0x25e4249407d84c2 0x1b6409b87370246))) (q (q (w 0x1ff42b882af058e 0x2c4c16085910b26 0x2143ba82330ef2 0x1d2c03e87210e6e) (w 0xa8c167407d84c2 0x9d20c8c6fb01ff 0x138a0f4c1ef126e 0x1034160c4df072e)) (q (w 0x15f42b785a10cca 0xe5e20989ac858b 0x104c277888d086d 0x42e085876a8a07) (w 0x1dcc1f988e71159 0x28bc243848d0ab2 0x15ac462862902ae 0xac43b888d10216)))) (q (w 0x8c4135886d0a06 0x1be43b6875d044e 0x57c0ac876f09aa 0x12f43b9410b82b6) (w 0x10dc44e8487087e 0x137a1f9c413108e 0x18a40a6840d09f2 0x91b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,1425454),(12,1080992019110232241),(14,284756435538809090376894529542),(15,130868802688602808906743815),(17,1135041812513890484),(18,101167351849095),(21,6899911046515666509959),(33,918844286824349742),(35,623997044324500793410673049772),(37,128451098641342737766514699),(38,544755279328478220417351524496),(40,76171182131347189529133243),(42,96768768655499),(43,129207784038539),(45,111612980969628),(46,73450951463264431780536494),(53,837755298705260571),(54,435806883542358030672054009992),(62,138550948839510),(69,11678122127),(70,1491095),(78,247615514129579596624601300998),(80,157785287901198),(82,14564253847),(83,1121528814138884313),(88,127242468005662085500534803),(89,1414180314733232170),(106,16711606448),(114,134156727574675),(115,114852565094406983399596124),(120,84629271881429188815798289),(127,16711590048),(129,15089733922307694616582),(132,1292583126337929242),(133,2305144202706557309503740115679292033693037983733989629991),(135,102815746990219),(142,12482723863),(143,720662262377971805),(144,950360688727310483),(145,1490967),(157,80273610948643),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,99515601338502),(171,194621209362531),(179,129205167079597),(180,10847144912192706764806),(182,1085463728873611399),(184,103367622207080622914215958),(186,133604085973038),(191,8523413684433464967302),(192,1035927981531660455),(193,599232499111751435999570624679),(194,1035927981128999046),(198,7302553858654636807934968194465862),(200,1121490876490842198),(217,163425616307353245215308726278),(218,10994736881380184383498),(222,9597616150),(226,1292599619347955737),(227,837765199746654346),(228,1053937981860438154),(229,8744810635517526139046),(244,767614104159522502347782799374),(284,282280554095039643588122443794),(285,11289920815357093109778),(292,576529479565672540),(293,9335142504913780211913),(294,837769598330101906),(295,8929066406522781909138),(296,1135033558256771143),(301,8560329705972183711912),(304,102266796630102),(321,157233853972505),(327,1441937),(330,1094477526137757862),(352,921139219441970303187357696050),(354,4125806661722910743014263376384913609589063714),(366,14794739153262386675778),(376,1504258905759424519),(378,12027736550504451858438),(384,891425031574052344718489354278),(390,1094503917571219657),(393,1121528814004502732),(394,1117024664621293736),(405,12175328519691929477130),(410,183624683593798),(413,13429788193594314203180),(414,1310769),(415,129661279064764051601571852),(417,76171514204269013099806900),(418,129207784546474),(421,1139544862251368620),(440,14228791441),(447,8670987639222433071242),(451,1121515068766748853),(452,282280555275775397087943393298),(453,12470512453668838203410),(459,1139547611231772903),(460,124523639479311455545344020),(461,14564352151),(462,14832787602),(463,133605831123122),(464,9335169527061702672557),(466,1139547061408850093),(482,76473745663681218024734920),(484,14942313105852063088706),(501,15975443367817631907869),(503,127558852821209),(505,61149619857445746033951021750981148720),(506,139104597401773),(518,194620672491619),(519,194621209395299),(520,136355079839911),(522,15705358563),(523,16242229475),(524,16242262243),(526,4192710258614144095408718211193115768867061794),(537,128106460790951),(540,1044962122311188519),(545,132502963167313),(546,16711885004),(547,3408000),(549,2535600817311215543840439949131810),(550,13282196226605859799080),(562,5111781311226231937892171847663784),(571,1139547609688015048),(577,74055672631994578025996458),(581,153825742750172195952898288657786420150278),(582,549957784193497929607120731413282958934050),(585,11437499272096421175318),(586,13429788193594314162220),(598,75264635363083714307678375),(601,134702725243034),(602,930969599633468180381940777009),(609,13577380161131920097297),(612,130307833077937),(619,73450729886136926427553966),(624,1878064824006098994),(626,70372435378201),(638,309519165923712734181814820878),(639,12765561280206010277917),(640,1139544311555645621),(641,7626787720865035874071287012728888),(647,1292601818639646749),(650,157236001693710),(651,130304678707373),(654,9298276039463032750258),(656,492747810991224017340240771176099479879714),(659,1121530463204958380),(662,13577853078127067930732),(666,108211921663782136115421254),(675,16711606432),(676,1558314196654506013),(677,9187573051525080752340),(678,601692661014597148005957599258),(685,3539072),(689,1837539574789636208),(690,14351864145614343323654),(691,13651153631026661179442),(692,127242025229758921382625287),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,3449143),(697,3481969),(698,3514655),(699,1288079527045980215),(700,3383424),(701,126033542186047456325828627),(702,14315123789751604543522),(703,14499591230488700059682),(706,3481873),(707,14647165183078376472610),(708,14794739135668052885538),(709,3449113),(710,3416349),(711,3383583),(715,15052993570294320398402),(716,157236001693722),(717,14499591248083033849922),(718,1801510777770672240),(719,1819525176280154224),(720,3187043),(721,3187015),(722,102816082608267),(724,139104932823221),(725,247613398103517356855681761295),(727,1089970077414260850),(728,3383599),(731,216198623187353614),(733,316946806048744545341571121166),(734,4722848424660730306640),(735,11326598117525976858630),(737,31131906138138427236147242),(740,3547447),(742,1121528814205984976),(745,1777848),(747,80273610948675),(748,132506990731433),(749,2028448957264014187361744988487686),(750,14647165200672710262850),(751,3318091),(752,3318109),(753,16712106168),(754,74962367014719950362837190),(755,80273610948709),(756,15053002578592818323462),(758,1035926881885814886),(760,98967926202503),(761,38689795678274731679236166),(762,576510785921196057),(764,2744448),(765,3514703),(768,9298280542513911234761),(769,12507189738243388162054),(770,1080944184179867760),(771,576493741612089370),(772,190767012429838),(773,70374582853646),(775,3514711),(777,12549775387),(778,414381199000289294),(781,3514715),(784,702641815480746012),(785,1116991675178483832),(786,1053922586415644778),(787,102816082509963),(790,576511335945879578),(791,837771247731761298),(792,576527279736946744),(793,139104060121269),(797,4722776358269995270214),(798,2434166482744992868098160277864488),(800,3416427),(801,1080994218401956011),(802,1121530463137759433),(805,9150666051479267909830),(808,62127373238289),(810,3022976),(811,1121528813870399688),(813,16980582641),(814,35063092006408789468790858),(815,3039575),(817,11745337489),(819,134156727894228),(821,3449209),(822,98968060395688),(824,1288079527045980185),(825,1116992769119412278),(827,76473708765688922161709228),(828,1558304301049856026),(829,139103993299117),(830,1558304301049856059),(831,1139547610493149365),(832,8633913992245169733770),(833,1089973926376145066),(834,576509136654090295),(835,1094503917571096746),(836,576519582350270546),(837,12618090910408166268950),(838,139104395952333),(842,136905641238704),(857,98967590600728),(858,14942272563556993163270),(871,1053937981860438171),(872,819754099772031030),(885,4243161012903637884942),(886,8590114833),(888,819735405792378934),(890,1139547611231748280),(891,9187577560622870315190),(893,98967590600790),(895,80273610948698),(896,1139547609419415733),(898,842270997323333770),(900,123623216985055448723996682),(902,100953939833753197487767566),(904,4722929494952654798896),(906,139104530170069),(908,1135006073687965820),(909,463918595743883281),(910,576524531696156754),(911,508956790638223377),(913,129205167055002),(914,139104596926637),(915,1094503917571219669),(916,396364600662237198),(985,1360113478899417105),(986,16174653600),(987,157236270161942),(988,1085463728604979342),(989,1094503917638443206),(990,25300221966),(991,43985431379985),(992,576527280542253112),(993,3481959),(994,3088512),(995,9150666051479267770566),(996,16980344949),(997,576522881690370096),(998,3547423),(999,29058351118),(1000,70374851567633),(1001,136351657099437),(1002,133603213631658),(1003,3506304),(1004,2351232),(1005,2482463),(1006,6040510487),(1007,157236270161934),(1008,11142315338119512449038),(1009,1044962122311000233),(1010,1135043461982617785),(1011,20334198798),(1012,157233853964302),(1013,2170465435547780508135207559380998),(1014,139104596893867),(1015,1139543212648366288),(1016,80273610948694),(1017,3481935),(1018,70374113460238),(1019,132503500562592),(1020,1508732266602610702),(1021,139098758217868),(1022,3416379),(1023,2580767),(1024,2028448957264014187371642338213922),(1025,3440768),(1026,16980353224),(1027,102816619602074),(1028,139102986281120),(1029,1040432131049119787),(1030,3481903),(1031,1914056233065955342),(1032,199018786103370),(1033,2810167),(1034,1292563883072208918),(1035,3449175),(1036,2810143),(1037,396364600662245398),(1038,1292563883072307222),(1039,235851082842137),(1040,10588949044705714552854),(1041,1400667868462891030),(1042,576486593645559822),(1043,576487143736918030),(1044,3547439),(1045,1544761063621574670),(1046,11745468576),(1047,1139544861915709645),(1048,9187573042176412975271),(1049,3800425643781877055505),(1050,14315123807345938333762),(1051,1139547611231617208),(1052,102816686686381),(1053,102816283844747),(1054,12550815883),(1055,1062978718233223343),(1056,16174743727),(1057,17833722122377505911554070),(1058,1139547611231699122),(1059,1094504467595583658),(1060,282281160218219458583758716934),(1061,3416411),(1062,1135004421198839854),(1063,1139547611231748312),(1064,2744607),(1065,157785287868430),(1066,1121524407836917846),(1067,70374582861849),(1068,138554572283928),(1069,463918595743858702),(1070,129207784259722),(1071,1089997560506671187),(1072,233651590184974),(1073,1035891143395270746),(1074,1085495067505434797),(1075,9150670557827942449320),(1076,100617059377294),(1077,1035930179346415643),(1078,2028404386284037923464322595741730),(1079,8590114830),(1080,102816619602090),(1081,16616688715103144019930474951534026758),(1082,1135039063399211180),(1083,94905289007684416478355482),(1084,136351858475181),(1085,3449203),(1086,6494024117452704669832),(1087,1670866251771428886),(1088,12550750259),(1089,102816753819802),(1090,1400645325454360590),(1091,3122240455364105195389349438561857214248787978),(1092,1121528814205796553),(1093,247615514018863101733507317766),(1095,3416435),(1096,2028466291749516060052333485178886),(1097,3481963),(1098,10469466139),(1099,9150422825756194070571),(1100,13208332681418425950255),(1101,129207783759915),(1102,1139543212648317098),(1103,1666466560019808306),(1104,252231819058159630),(1105,66526225309751),(1106,96218677321870),(1107,11585073225236054728730),(1108,13355929156954310008879),(1109,16174735529),(1110,1085497268072218825),(1111,132506722140336),(1112,139104530170037),(1113,13577366650333239574576),(1114,3449191),(1115,139104933011676),(1116,16174973137),(1117,139104530301109),(1118,930969599781064652067789275161),(1119,43985162944529),(1120,1121515066820534441),(1121,1914089222441615402),(1122,16616688732438838669006218255830958086),(1123,136351657132192),(1124,1558304301117038621),(1125,129207784259659),(1126,12282306720),(1127,4612167953617241980942),(1128,85767678812187),(1129,11611144337),(1130,133605831188693),(1131,136905573990569),(1132,157236001456153),(1133,1094498968359362743),(1134,2842911),(1135,563016481593032760),(1136,1540279456911474713),(1137,1002761658176755697778466242579),(1138,19193315345),(1140,3210003717241516040217),(1141,252231819058135054),(1142,1441849),(1143,139102986313901),(1144,13356005721448725102666),(1145,1121528813870252208),(1146,414381198463688726),(1147,157236001447953),(1148,3473536),(1149,1094503917638443208),(1150,2941056),(1151,1121523865061040289),(1152,134702725243050),(1153,157234122432534),(1154,1121523315305275561),(1155,1099011914909311159),(1156,1121530463808970968),(1157,1049465169229701263),(1158,136904768684201),(1159,76171292834334579537576138),(1161,1121529913046163637),(1162,1121523865060974759),(1163,1288079527045947421),(1164,8590147606),(1165,396364600662482970),(1166,1292583676697788442),(1168,70374851567638),(1169,1067482319471329453),(1170,576517383058546710),(1171,1035925232752582790),(1172,1040428282691272873),(1173,13208413754460270772294),(1174,576493191252230170),(1175,576491542320398358),(1176,4722911466257004249113),(1177,102816082665619),(1178,1121523315976634537),(1180,563012083009781840),(1181,481935743770910742),(1182,1121529914053157077),(1183,1121523865061089449),(1184,12282405040),(1185,8486331036855090659496),(1186,1712304),(1187,1121529913046130869),(1188,127558852821192),(1189,112163810771143),(1190,70374582853649),(1192,9187577558973266985127),(1193,157236269916174),(1194,9335169526511208620205),(1195,842269347921715334),(1196,8966135548799832473746),(1197,16175169712),(1198,19193348113),(1199,129758144512204),(1200,576519582283071502),(1201,139104530301141),(1202,129207784399018),(1203,1040432681274695830),(1204,54408119017795615619891334),(1205,3039579),(1206,8590147601),(1207,136905573990583),(1208,40686628061198),(1209,6862837375892594237487),(1210,2028456387322249135360833805762570),(1211,1558314197728321565),(1212,1310777),(1213,76171514204269010885206196),(1214,29058318350),(1215,4722911482202137485337),(1216,1288079527045734425),(1217,111829918476942290041921591),(1218,828762948696940713),(1219,133603213631642),(1220,4722830383871055749162),(1221,29922832695026112912244742),(1222,16174743725),(1223,188567989174286),(1224,129758144512221),(1225,1878051077896093722),(1226,127008760782983),(1227,792729753094414482),(1228,1085481871822160041),(1229,13355960682703672369226),(1230,2028466291749552949036331521163270),(1231,247615514129584100224161562642),(1232,576517382991380494),(1233,1666466567536140370),(1234,544983389170769934),(1235,1121528813870399654),(1236,139102986543277),(1237,139104597401805),(1239,13466573562360965169186),(1240,113652604392412726822567977),(1241,183632065593358),(1242,16174547089),(1243,132506722107537),(1244,62127104802833),(1245,76171477315286115515269330),(1246,12619077197077225750535),(1247,1094504467595583690),(1248,222108463186019),(1249,132503500488849),(1250,100957481266341228285886534),(1251,127008761258150),(1252,2028448957264014187361744988528646),(1253,1504258906229702670),(1254,8590319638),(1255,4722830383871055749134),(1256,1540279456911474743),(1257,136901614207111),(1258,1080966175620202523),(1259,1085496717980573866),(1260,391843957598208014),(1261,810746351097077906),(1262,837768498281513018),(1263,810744701695393960),(1264,102816149790890),(1265,102816149790893),(1266,1139547061408858292),(1268,9298244509318241452204),(1269,127008760971398),(1270,1094503917571063974),(1271,1094503917638443174),(1272,101716571013289),(1273,127008760971335),(1274,1139539913509134509),(1275,1139539913509036205),(1276,102816082665626),(1277,102816753819818),(1278,136123913954110099019494177768791812939782),(1279,132503030120464),(1280,1504261105521393734),(1281,1504261105521393678),(1282,1139547611231297709),(1283,139104933011692),(1284,833262699832221838),(1285,1058470169796796554),(1286,102816485294240),(1287,136901010202784),(1288,806241102067851402),(1289,6789226074625692450954),(1290,1085496717980590253),(1291,134702725243019),(1292,1067480117562171565),(1293,70729023428980979902275750),(1294,1053944579802652841),(1295,111225898316026438285582384),(1296,139104396075228),(1297,1121528814205984944),(1298,70729060363004822636822699),(1299,8633918501343362138284),(1300,16711549097),(1301,1053941280395296874),(1302,1558304301117038618),(1303,13355929156955920621615),(1304,8523413671788208767118),(1305,116562394153159),(1306,56221839824645732097507474),(1307,8892398125847945208020),(1308,1121524415823773900),(1309,136901480038566),(1310,1116994968142667834),(1311,136904768684215),(1312,100617126486176),(1313,100617059377312),(1314,1135035757280059467),(1315,12349464749),(1316,8929061902373466046630),(1317,76472675432724834878128272),(1318,128104850071694),(1319,9298280541963685331113),(1320,1121524962492252266),(1321,1085467577835462710),(1322,136905573892279),(1323,1612345848116207654),(1324,75264635363083714307678358),(1325,9150666051479267508390),(1326,9298276032309361516649),(1327,8707921672960638042284),(1328,10035389090457605701639),(1329,1094475876803190950),(1330,9298240006267967209642),(1331,9150639029324163661929),(1332,98967926202510),(1333,1135040155125456982),(1334,1630361895557619754),(1335,129205167063215),(1336,3948013103322144882702),(1337,56524108186546687029100686),(1338,136905372393645),(1339,102816283811987),(1340,8633918497494601662635),(1341,139104395952301),(1342,13651113095330339184727),(1343,1507473),(1344,124806650757288),(1345,842273747646120104),(1346,6641602578041531351174),(1347,810742502202335366),(1348,1089950282312196177),(1349,1116978477884440669),(1350,6899911046516270555303),(1351,9150675031733708955702),(1352,12349464745),(1353,16711540905),(1354,12618090910408166268953),(1355,136351656386614),(1356,9187451429043555442858),(1357,15089733908563463725062),(1358,1010189298486272970121208676377),(1359,1139532212162674826),(1360,9298262511619103187123),(1361,76473708765688922161709233),(1362,9298240006267967250602),(1363,1040432681274720431),(1364,623997044361412269568255492265),(1365,1058472918575866025),(1366,1058470166910853254),(1367,9298280542513306992820),(1368,9298280542513239851177),(1369,810742502403670154),(1370,819702414939930638),(1371,157240632238094),(1372,450583),(1373,8633913996085943459883),(1374,75264524642109965081100456),(1375,3948013091778749390865),(1376,54408008319304680359378960),(1377,3800277003555106373646),(1378,4464630029828476837902),(1379,9150620988537844391975),(1380,28455182449),(1381,183623408468015),(1382,1504258906229653551),(1383,1396163716999208998),(1384,1288061932712206361),(1385,136904701575337),(1386,26391433494550),(1387,97309933486102),(1388,19193520150),(1389,122406174417886808991981574),(1390,100953940049925980071526414),(1391,837769598330101899),(1392,11745362065),(1393,1433745),(1394,563012083009323025),(1395,157233317101585),(1396,576527280542384184),(1397,931007080798042347317307818040),(1398,1040455772965273766),(1399,4612194984566090121258),(1400,127008760971407),(1401,1121530463808970936),(1402,12214861850),(1403,11437526291494759424041),(1404,10134487054),(1405,72846451650961772264423600),(1406,21140783130),(1407,133605830836370),(1408,1396207697397170198),(1409,1396215943801528358),(1410,1507485),(1411,12214861838),(1412,16174669984),(1413,100065222852694),(1414,1121529914053157073),(1415,173174826385422),(1416,2213875024314650247182),(1417,5771845659),(1419,136905506881717),(1421,1396215943801528370),(1422,1396215945814802482),(1423,132503299317935),(1424,1121528812595126448),(1426,1121528814138884280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049254,get4 s2049254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa040c08115b5 0x212225ec1d3034e 0x1f842398a2f008a 0x12d20eac1d303aa) (w 0x155424a87e109ea 0x11d42438337008a 0x16843278157145e 0x754462857d0ade)) (q (w 0xaac13585030ee2 0x1d7411382290462 0x1dbc2a086f90eda 0x13540ad815f02b2) (w 0x12d6589892c83ab 0x6bc0f283f30ee1 0x1dbc0ea84b5034a 0x156c41484470c82))) (q (q (w 0x15e432988030cd6 0x125c26841d582b2 0xfce2e4855a83cb 0x12d6209850b15d9) (w 0x16cc3fe8b130561 0xac4092827489f3 0x111c2ad87fd0b92 0x7944b188b8824b)) (q (w 0x1f14281457d892e 0x1dd40ac81610ede 0x173e2e48b028a07 0x174639b85030ab6) (w 0x87411088bb0df5 0x1dc22bec4970afa 0x1cdc11982270ba2 0x13e409281f08ba3)))) (q (q (q (w 0x19ac0854125835e 0x111c40187fd0c82 0x4940b082330eea 0x7c2085c7370ba2) (w 0x4960d784f9010a 0x9bc58980851621 0x15f43b881af024a 0x1dd408585610ee6)) (q (w 0x532085c7370466 0x7c40f582070102 0x1db43ae8829097a 0x1584281855b0df2) (w 0x1dd439b857d0ee6 0x156c2e787368103 0x4940b081d4824b 0x1cdc119810b0eea))) (q (q (w 0x171c2ba8282824b 0x1cdc35d812304ea 0x231419488f483ab 0xfc436c876b0586) (w 0x1be43b6875d07ae 0x114411084d2840f 0x143445c82e50df6 0x155c25284a30a16)) (q (w 0x9bc3b782070ab2 0x7540b0815f02b6 0x1dc409285610ee6 0x42c15682ab0102) (w 0x8c411482270eee 0x20639b82330eea 0x202085c7d90261 0x1c8439b874b1146))))) (q (q (q (q (w 0x2063bb807d04c2 0x210a092c3f31639 0x6bc39b8b130246 0x15843b9857d0ee2) (w 0x1cdc3a588a3024a 0x1ddc03e82610e42 0x58424641258102 0x69c57b82710ad6)) (q (w 0x37406c81af035a 0x24bc496888f0b92 0x227a06cc4470ab6 0x125c44e85550812) (w 0xacc0d281af0ee2 0x2c6a06ec7fd111e 0x15843b980dd0b82 0x1db43ae8b1301b2))) (q (q (w 0x1dd43bb87370df2 0x20409288a30e42 0x98439b874b0eee 0x48c497408180fa) (w 0x1114322841481b3 0x12a440283e90cce 0x1bec50388b7093e 0x37628282a3054a)) (q (w 0x20dc22283ed116d 0x376040807d01ba 0x171c2ba8085024d 0x1cdc57e88a6824b) (w 0x1f8416241279626 0x824161888f101a 0x1b642c8859500ee 0x4e409b812b0d3a)))) (q (q (q (w 0x58416786f90eda 0x9dc1448259051a 0x1aec09181250926 0x147c2a08b13024e) (w 0x1cdc119865b0ee6 0x1d2c04080dd0eea 0x1f603e82610e42 0x27aa040c7db03d9)) (q (w 0x77424040dd8826 0xc4a093c1d7024b 0x4c626884d3094e 0x259c13f80551421) (w 0x15450941a782f2 0x81e20584e283ab 0x20dc37a83170031 0x118c18b853a8033))) (q (q (w 0x12d212cc67f0a26 0x26bc24a4261893a 0xaae1d3851884df 0x11d2156c4410f95) (w 0xc4e20584470c82 0xb921d3c0390129 0xc8c45443f388ba 0x7bc0ac8a4888a3)) (q (w 0x11e02384ce88bb 0xa6414e88d30df5 0x250a246c2cf00fa 0x12d614f844f042e) (w 0x27a211dc5bf0475 0x6fc08744bd836e 0x4bc3ed81f0821f 0x13e60ec82ba837f)))))) (q (q (q (q (q (w 0x140e16a82d90765 0x5640f381fd002d 0x8ea2bec20100de 0x166211dc1410156) (w 0xd122dfc0e1103a 0xbb444c45cf8826 0x19164fc80168ba3 0x13a627484eb0ded)) (q (w 0x193e16681d70575 0x164233fca170019 0x1f164a9838109c2 0x27323edc4570875) (w 0x6ec4eb48438246 0x22360698ad89093 0x44244cc00d1565 0x1a9a44fc00f001a))) (q (q (w 0x125c3d148a980ee 0x29e415b48bb8f52 0x2a0444c847e91cf 0x340a2827e91eb) (w 0x13e44f249118012 0x54415c866d048e 0x1b8c07d8780923f 0x226444f82bc925b)) (q (w 0x227e3e68952857b 0x1fe44e549378ab6 0x89c30347f982c2 0x253e0b98a488c0f) (w 0x1ce24b1c44f0a79 0x176a4d6c76b01c2 0x5cc14a45db8202 0x26be12088e6852b)))) (q (q (q (w 0x4424f3ca831285 0xaf24fcc005000e 0x3c56042bd8cda 0x97c3364a118012) (w 0x285e08387329427 0x244253cc5110a75 0x225c3d149118cda 0xb5416b8970912f)) (q (w 0x221644282769567 0xdb62ee85ff06d9 0x10da2ffcaa10a75 0x27aa560c1a1032e) (w 0x741e84adb82b2 0x142429d4aed87a6 0x2bf60b08a5695ef 0x34004800f0c41))) (q (q (w 0x2400786048c43 0xe042714b03801a 0x1d7c40044e38466 0x2002588c77b0dfa) (w 0x2006385878d0ec6 0x13b427780bf0c5d 0x2c4e1a282e48c5f 0x179258ac5090a71)) (q (w 0x5644f94b1985be 0x2ce0d780b293e7 0xca6082832907a9 0x4b258ec1d71131) (w 0x227c30e4b2381f2 0x1e7c32d87a2964f 0xc8c38f4b298f4a 0x19b40078afe8e3f))))) (q (q (q (q (w 0x6740ca84369657 0x2cbe3368afe965b 0x1ec437380f910ed 0x6bc3cf4b318eb2) (w 0x3c4884b338eaa 0x54c0aa82249223 0x25ce4b98754966b 0x2cde540889910b9)) (q (w 0x1d2a59cc07b0d39 0x14341a548d191a2 0x20f40884b3b82aa 0x2a045974b3d8572) (w 0x2437f4b2f801e 0x1c0237fc00f001a 0x226415b4b3f8536 0x26fa5a1ca831683))) (q (q (w 0x4ba4dfc68703b2 0x5645314b4580ee 0x2d1e3e6812a94c7 0x34c5a24b498c3a) (w 0x2b9e573869c968b 0x1a7a3fbc29d0fed 0x23745164b4b80f6 0x19b44224b4d825a)) (q (w 0xe860aa83a0969f 0x123252fc49714bd 0x41c3c3448d8266 0x4cc4694b518eb6) (w 0x2cc659887a296a7 0x1e92413c085104d 0x253a5aac75b035e 0x29d44f3494f82a6)))) (q (q (q (w 0x54c55449e7853e 0x245424aa9853a 0x1c941a54a85801a 0x20dc1cd84ec8e4b) (w 0x654166439b8a0a 0x2d6613f894316af 0xa0414281951505 0x114c4f44b5b859a)) (q (w 0x8925aec1510442 0x3ec3a64b5f83ba 0x28fa5b1c6d516c3 0x2cd406a4b65889e) (w 0x82432a84c296cf 0x250c0c18a488cab 0x240c3db86da8307 0x2dae0ce843696d3))) (q (q (w 0xe825b6c7e703d9 0x2dc53b43a18cb6 0x29de0a98ab0816f 0x287a25ac45b0969) (w 0x55448f4a1f8ac2 0x2aa632d8aa8923f 0x21b2558c2e11641 0x107c137486d8282)) (q (w 0x23160a088c484df 0x2a324bdc29f12f5 0x157c3884a8d8532 0x2c860ec88988e23) (w 0x25025b7c66d1681 0x87c5204b71966a 0x2dce14c82ce9483 0x3525bac0d31205))))))) (q (q (q (q (q (q (w 0x28f43a54b778402 0x2dee46c86ca96f3 0x254a5bec8d90d8d 0x1e0c3728b7f80ee) (w 0x19c43c34b818d52 0x25ea338c6cb0eb6 0x2ada4bdc153033a 0x272a5c1c7d70aea)) (q (w 0xd9c27e4b8586ce 0x140e281875c89fb 0x27aa5c3c08506b1 0x24006800f028a) (w 0x75c5a14b899502 0x2d0e5b987d505a2 0x5224c7c0fb131d 0x5e452d4149848a))) (q (q (w 0x21ac4b686a29717 0x2e360d3801690d7 0x1ca2232c46510cd 0x1ab4365825100f2) (w 0x1b2c1df8b8f8ef2 0x2dcc5404b918ef2 0x2e4e10582111716 0xf225cacb09002d)) (q (w 0x2e4c168436b86d6 0x1e5c10486a29727 0x29c607d8a70972f 0x1b8a5ccc1390d59) (w 0xda41b54b9b826e 0xdae03c86ac86d3 0x4e44ea895d0d4d 0x2e7e4168016973b)))) (q (q (q (w 0x253a27ec20909f9 0x3e4157494f853a 0x1c7c3c34ba1858e 0x2e8e3d286e90d5a) (w 0x2e961688201157d 0x13f25d3c0f30575 0x2dfc34d44fd80ee 0x14725bfc74d0daa)) (q (w 0x40b44ba9844e 0x5042bf82390b4e 0x106c20f8a2e82d3 0x74c12b818902d2) (w 0x1f8405982b103e2 0x14643924169835e 0x8e64c289428313 0x5c212bca1b03f1))) (q (q (w 0xa744ef4519931e 0x1f8603c86aa8b4f 0x2d0a4c2c1371739 0xb441678aa3053a) (w 0x33c54d498f96e6 0x38c05a8956819f 0x286e0f982b692af 0x6dc44c4a2f84fe)) (q (w 0x2a8e13c81f91537 0x276a517ca83145d 0x9fc0d38245047a 0x9140a341a782f2) (w 0x81a0a3c2bb0572 0xbb43cc42078702 0x51a5a1c68b0762 0x2fc09041478c4e))))) (q (q (q (q (w 0x48612f8556817f 0x189e05d80bd09e5 0xc6a5cec331110d 0x344361403b8076) (w 0x2eb610e88989757 0x293a5d7c05b0909 0x2af42278437032a 0x15842ae87aa9763)) (q (w 0x2ed60e584d09767 0x1ea25dbc085002d 0x1a7a5dcc55d0abe 0x2eee490886f00f2) (w 0x1edc46e810707a1 0x2efe0688920977b 0x153219ec33d1165 0x1ffc55b454d8c0e))) (q (q (w 0x21de44a808510ee 0x283a459c5091211 0x5844124bc18442 0xb1c07e854c904b) (w 0xa944608a0e8a9b 0x2ece5d987b09183 0x4aa5e1c32311e1 0x1ffc1594bc5902a)) (q (w 0x1e8c2b0879e978f 0x1e142b087809793 0x2f3606881be9797 0x1e6c5e7c5610f2d) (w 0x15841b386aa97a3 0x2c9e593854897a7 0x1a7a5d9cbb91765 0x3ec1414bd595c6)))) (q (q (q (w 0x2f5e36486e70e8a 0x2dfa5a4cb4907a1 0x1d343ad86d50a1e 0x2f66144898c96ff) (w 0x233e3cf892d119d 0x157c1244bdb80f2 0x6dc3364bdd8912 0x2f7e15d82b90482)) (q (w 0x19e03380690391 0x10ea034c16f0fb5 0x34456c47db832e 0x205640a8ad897c3) (w 0x2eac40a4be381a2 0xae25d5c79502c2 0x26e434c4be593f2 0x8845d64be78e82))) (q (q (w 0x904108866c975b 0x2fa60e082b713c2 0x2d3a5f5c19b0031 0x66c2d74b4f9502) (w 0x77429b853d0a26 0xf0c558888908b2 0x156425184769113 0x34c40d4477900a)) (q (w 0x11de444847697db 0x134c20c82cb1649 0xb9c3cc844f086a 0x1aa403c87291066) (w 0x222636380d30272 0x1ebc1d485490f05 0x180417c843a964b 0x15a43cc8159089e)))))) (q (q (q (q (q (w 0x103c0098035031a 0x147c2588977013a 0x1e43d7870f0f1e 0x205c06983b3116a) (w 0x20d431c85a10f06 0xd6c1ac83610b36 0xed41de83b9164a 0x1aa403c87650f1e)) (q (w 0x11de23b86c70272 0x11dc44480fb0f05 0x164c2ca884b0fe6 0x1b1c069812f0b22) (w 0x1dd409c86a900f2 0xa8c3da85ae88ef 0x11dc444cbc1059e 0x1b9409b888888ef))) (q (q (w 0x7ec00b447788ee 0x243622d890c9113 0x25121c3c2a3070d 0xe1c2d78b25843a) (w 0x11dc45c83c1121a 0xa941a1890c88ef 0xd0e32d815308b6 0x126420a844f0a4d)) (q (w 0x13c2404bef894e 0xc40a5832d069e 0x90c0c0808b011a 0x87401e866d047e) (w 0x116c17b8223042e 0x13442e684cd082a 0x13b445c844517de 0x1b02018c3c309e2)))) (q (q (q (w 0xc741ad82ed111a 0x1fcc0f681a50902 0x184430688290f9a 0x215201ec085075e) (w 0x48c01e87371586 0x85c25a8175010a 0x8041e183b50962 0x1054053849909a2)) (q (w 0x149a01ec4451172 0xf42e6844f094e 0xde427588b9088a 0x1f3444640318062) (w 0x13e1768794807b 0x2a02018c0310ccd 0x27a428483ef0442 0xc429783c3078a))) (q (q (w 0x14bc45c844510ca 0x20ac1d8408b8062 0x1ec37880d702c2 0x51417681751476) (w 0x19b411182170022 0x17b4359800f001a 0x80411086fb0012 0x111445784cd094e)) (q (w 0x22c1e183b51172 0x29c018852f0a12 0x101a008c0310a5e 0x116447f40319172) (w 0x2bdc47a408b9562 0x1264268821d0596 0xc445c808b05ca 0x8740984031921a))))) (q (q (q (q (w 0x199c2848b2a8117 0x10544598a808297 0x243445c808b0296 0x1342008c0110062) (w 0x25da018c49b024e 0x1ce43a3873f1096 0x4ac2df85910da6 0x3cc00b8085156a)) (q (w 0x18bc11382bb13c2 0x2cbc24d841509de 0x4dc09184d11642 0x22dc1c3896f0596) (w 0xa2446b893d080e 0x441e085070a76 0x14dc26589448117 0x441e085070116))) (q (q (w 0x20641d9401188ee 0x5d617683b28117 0xc6a01dc2fb0075 0x1ed2010c0290042) (w 0xfec3da4181826e 0x11dc4868b17165e 0x4600883f70022 0x612050c0a1025d)) (q (w 0x97c0c142f7804e 0xa7c5b2896f1286 0xe1c59289de865b 0x134c1a388af088a) (w 0x196c2278a771446 0xd3e20084d0868f 0x21021e2c1d912b5 0x9c0fd83c513a6)))) (q (q (q (w 0x196c5278347030a 0x277c1518840804f 0x293c01381f9078a 0x13144af40278cb6) (w 0xffc29d418586de 0x11de053853e878b 0x129e15282a313bd 0x242c0fd44b59082)) (q (w 0x6e426784c583f2 0xd1c01384b50936 0x612013c01109aa 0x134451184cf082e) (w 0xc8c56e8770868f 0x1df44e5876a896b 0xe04045812e8997 0x17b437f86fb05da))) (q (q (w 0xd0c4f3898d0246 0xf845de44eb89aa 0x27741c0852781a6 0x1bfc38c86210d66) (w 0x48c1da832c8a7f 0x18421d6c3b3075a 0x2dfc08383ad0f9e 0x13541a1865b0702)) (q (w 0x126c24043ad83c6 0x25c43bf81a5063a 0xb1c43b80f911d2 0x1b6c3c386bd0e9a) (w 0x149a1d6c65b075a 0x1df43a886df10be 0xeb412882ed0d82 0x14fc042865b09aa)))))))) (q (q (q (q (q (q (q (w 0xeb626a83430cb6 0x13ac1d6818300f9 0x13541a181e3010a 0xeb44208016875b) (w 0xcb21d6c139026e 0xa7c00884d51082 0x1ce4196c3ff1156 0xb1c2c887fd114e)) (q (w 0x1b6c3c386bd16ea 0x4dc00888950cb6 0x4ac3db806a89d7 0x24244d1843480d7) (w 0x1a2c1d983b505ce 0x16442c9888f102e 0x113c196812300d6 0x149e0088381026e))) (q (q (w 0x94417685490dbd 0x205c1d9853f8702 0x1ac2c885931096 0x4432d83810a4e) (w 0x13ac3a64527826e 0x89c1f5861c89d7 0x1abc36582810a92 0x48c08e80d3053e)) (q (w 0x13ac1c085270196 0xfae32d8011026e 0xcb61f5832d00f9 0x5c10b80d5004d) (w 0xc8c5d5873e87d7 0x2dc07140a18142 0xa0451d80b78056 0xa7c53a8aa91506)))) (q (q (q (w 0xadc0d28b6c89d7 0x3040798017010a 0x14ec1c38265071a 0xb3410084eb011a) (w 0x4426a8343001e 0x2361ff832d131a 0x2af429e80a70831 0x20f40a740a7889e)) (q (w 0x4426a85390046 0x14bc13383ac8183 0x4dc1e080c90182 0xd0c053808d0cb6) (w 0x4426a832d09d6 0x14ec33f8704814f 0x263409b808d014e 0xcb400884d50686))) (q (q (w 0x236196813717ca 0x29e39b8ac30edd 0x234336825f0789 0x4426a8343131a) (w 0x245c1c0850e811b 0x272c29f877c8183 0x165442587f310c2 0x1daa064c12f0b22)) (q (w 0x28609180c90142 0x214050835d09a1 0x226459081bb1446 0xb2c34182890022) (w 0x5c04682a50546 0xcb4275865b026e 0x9a046c01109aa 0xcb4275808d042e))))) (q (q (q (q (w 0x1c62013c01109aa 0xa8c046cb030abe 0xe0459340a1854a 0x157c3c086e30ee6) (w 0xb3415186828193 0xcb60aa868284cf 0x1b8c3a080c10ee5 0xb32060c55f0f02)) (q (w 0x216a1a1c1b7094e 0x1e9c3cc8a8900f2 0x2a6a1c6c6a90eea 0xb3451482670546) (w 0xa8c0db86fa875b 0x99e1668a2904ce 0xc7412881c10d0d 0x1c7c32888bf0f4a))) (q (q (w 0x1de43c3836701f6 0x143e3d586e90d5a 0x1b8c3538bdb0f01 0x29bc28785278abe) (w 0x4dc1d683fb116e 0xaf21d6c0270272 0x82c09b83ff162e 0x3043d3450f8422)) (q (w 0x7045d740c18abe 0x7045d1884c8a7f 0xaf406089010b52 0x84428783fb078a) (w 0x4dc1d682cb0416 0x3060f180270272 0x2e3215ec1590b6d 0x23921d6c2010412)))) (q (q (q (w 0xb417c450f8196 0xa8403483c312ce 0x143c142467f920a 0x16ec32c81590f9a) (w 0x4ba287c0850986 0x16ee03b80818102 0x19662e681dd11e5 0x2292378c09d07a5)) (q (w 0x1bc00b87998382 0x1ece10487b28f6f 0x2e123e7c0d10d8d 0x18244bb481990a2) (w 0x512304c07901f6 0xa141408177048a 0x20ae1508280828b 0x43e505810f0a7d))) (q (q (w 0xeca29fc08b0251 0x15c440b827713e6 0x214607c85be909b 0xb9c5c3485b8466) (w 0x21961c083d490c3 0x59442586f107a1 0x48c4c08bc50b22 0x1e5c22b89488de3)) (q (w 0xb7c191865d0816 0x121c255879f0832 0x1dcc3d3838102a2 0x137432f83b290ef) (w 0x24d421d840905ce 0x1d0232fc53d032e 0x1c2c14d86c50de2 0x1bc614487730f1a)))))) (q (q (q (q (q (w 0x2d34452c0790d4d 0x7740ef879f013e 0x1e5c3788b03093e 0x14ec17e84550632) (w 0x154440288d70a6e 0xf5c1fb83fb07f2 0x21dc581409f8f02 0x5d217ec49d0952)) (q (w 0x197c2c98797102e 0x24fc3a080e10b32 0xc2c04d417588be 0x10d403786a70622) (w 0x1f3422a812d12ba 0xf54205861d0f2e 0x1e7c20c83230cba 0x2c0c24f81dd03be))) (q (q (w 0xbf4172844502ea 0x144428287a70702 0x27c2ab84f50a26 0x26e3b98781090e) (w 0x1e7a04fc9810d89 0xc74191840908fa 0x212c44783d509ba 0x5d42c8809e82eb)) (q (w 0x13d428287a70702 0x5d60f78016813f 0x77e006800912d1 0xbf603c885311c9) (w 0x1e8c3d6899b0f35 0xfe64fd86828623 0x42607d8109122d 0x1fcc1d7809d06ad)))) (q (q (q (w 0x165417782e9102e 0x1e409782fd0b26 0x154606982fc8a23 0x92e40284050495) (w 0xeca32ec1230379 0x69444e465f8702 0x2da4035874c8de3 0x11f41a0895e80d7)) (q (w 0x83e10789e28683 0x10d64a4830b0869 0x2382429c13905a5 0xf842a64877877e) (w 0x43e209810e8a9b 0x238652d8af11461 0x7f2474c3c308c5 0x174c29e48f394d2))) (q (q (w 0x241630783b291ff 0x11122a5c3c10a95 0x20be29d83f7105e 0x156407983d707a1) (w 0xf521e8c5170572 0xae407983d1148a 0xf5c5e4862c87a3 0x29b43d28559140e)) (q (w 0x7641e886191126 0xae407982b7034a 0xd6a1e8c409048e 0x1f342fd81290756) (w 0x1cc43248647010a 0xadc0d281b714da 0x1e9419182b901e6 0x263a316c4090ef2))))) (q (q (q (q (w 0x145c2ac8a0707f6 0x91c1e8862d0c8f 0x91c323878687a3 0x189e3138afe8c5b) (w 0x91c15c862d07a2 0x145c14f89e487a3 0x2d615c80b50502 0x1ab4316c13911a5)) (q (w 0x1eac3d286e90e3e 0x2d615c810d016a 0x111c5d9829f1071 0xc8c1c083d51096) (w 0x3cc3bc87a50f5e 0x2a7c2ac410d8572 0x2d4086883d0a2e 0x151a05ac2b907a2))) (q (q (w 0x4362ac89e507f6 0xf4405a87870a2e 0x1a7c5e5896c816b 0x4340ee828f01aa) (w 0x75c06a410d81e6 0xf44086891f0576 0xfc409b8808821b 0x2f2419183108a2f)) (q (w 0x15d432087d70ac2 0x4b413c8a5b0b22 0x13e416680d501e6 0x10642ac848703ba) (w 0x191e2a3898e8623 0x10a188c0850621 0x12a4188872f0ac2 0x10041ff84610076)))) (q (q (q (w 0x9e420c80d514b6 0x27e409c81dd059a 0x191c1fd855909f2 0x2143e2403b8a2e) (w 0x1cac3b986e30f4e 0x13d428b82270076 0x2a8c32383fb0aae 0xfec2ac81dd059a)) (q (w 0x43405a83d10c8e 0x10e25a83568077 0xea05ac4e1088d 0x4360a881550a82) (w 0xf641ea83290bb5 0xbbc174884b07ba 0xc8c31d84470d12 0xca614e8a908623))) (q (q (w 0x7044808be90d05 0xb321e8c5570cf6 0x11865238329145e 0x179c2eb83810621) (w 0x16bc53286250276 0x2264007800d0012 0x2a0437d8541165e 0x3e37f8b030abe)) (q (w 0x4ee210841b0e39 0x12a609f814308e9 0x18ec09d82d50621 0x111c32084a90702) (w 0x4dc5b9413b8646 0x1a4447b86ae8623 0xd4c1d944a98272 0x120225ac3d50252))))))) (q (q (q (q (q (q (w 0x1ecc26081a5090e 0x1d2a270c3670412 0x8044f044f98fbe 0x70441f84870982) (w 0x1dc4270801709f2 0xd9c1ab831d0646 0x69424044e180f2 0x230c47c44f983da)) (q (w 0x2c7450286828baf 0x1ddc3bc82a30df6 0x66c03e85610abe 0x179e22984d28bb7) (w 0x121c2448a070ef1 0x6dc10589e08c4b 0x19261518b148c8f 0x1a2622b83ef1269))) (q (q (w 0xd2c0d28aef0ef1 0x14240aa84b1056e 0x1dc431284090482 0x189603e89130826) (w 0x1a72344c4130d11 0x80410f877115ca 0x1bd416686890ef2 0x1a72344c457054a)) (q (w 0x9d2316cae50c5a 0x1aec09187e903ce 0x18b410082cd0512 0x157c2ad87cd0b92) (w 0xa0a0f3c7210e6e 0x1aec39b8123103a 0xa2407982270e5f 0x1fb416682bb056e)))) (q (q (q (w 0x79c3bc85050e4a 0x1bec258807d0ee2 0x1a520f3c6250d12 0x6ec37b825b154a) (w 0x1f40f38413072e 0x189434486fb0962 0x1dc4572877883cf 0x77434e8847140e)) (q (w 0x6dc4cb8201041a 0x1bec0f38bdf1266 0x79e03e86250d12 0xb3c10f8a270df5) (w 0x1dc43168ae105a2 0x1dc4572869d0272 0xb4409c8b0a872f 0x1ddc1cb82010ac2))) (q (q (w 0xe5e3bc807d03ce 0x1bec0b7865d11e5 0x189603e86471676 0xadc47381d70fa5) (w 0x1aec14888a1044e 0x18b603e87770e6e 0x15843128721010a 0x12c41cb81e70eee)) (q (w 0x2b0459682cc872f 0x104c4fa85010df6 0x89c45086ba8a03 0x21428084130a3a) (w 0x189c15c45018e42 0x104c28086258482 0x1f41cb81e70e6e 0x79c3bb87371146))))) (q (q (q (q (w 0x14060ee8a6e83cf 0x1bec0b78b6b1251 0x79c0e088470a02 0x1f41cb84130c4a) (w 0xe5e5f4807c83cf 0x1cdc166828901b1 0x1de410882270abe 0x189c549851c8c4f)) (q (w 0x1ef2313c07d0c4a 0x110403785290246 0x1ddc47984f50ac2 0x28a414481970696) (w 0x189c0a884b1059a 0x1dbc0a883970422 0xe5e03e862503ce 0x18941cb86470df5))) (q (q (w 0xbdc0fc439780fa 0x191c03e42f783f6 0x197612082b68c4f 0x1bea344c07d0382) (w 0x105434482110c4e 0x10aa313c1e7072e 0x29bc20a442b91fa 0x79c03e83970c4e)) (q (w 0x189e0428720872f 0x8242118123014d 0x189c3908a7f0d3a 0x69409180808d13) (w 0x8241668b350d06 0x1c84258869d1672 0x1a243b7807d03ce 0x6941fc468994fe)))) (q (q (q (w 0x1a24053808103ce 0x1a741048b3900fa 0x48c40a40a78e42 0x79c3b781610d2b) (w 0x1a2414487210e6e 0x1584313886e8e4b 0xa3a313c1230eee 0x189c15282a3163a)) (q (w 0x1c941fc8123014e 0x1cda053c07d0d12 0x184c13b46278d2a 0x1cdc35d81230506) (w 0x1f5c2b8857500fa 0x176c16746139006 0x15843bb82670182 0x184c133c07d014e))) (q (q (w 0xe5c3ba45db89aa 0x105a1cbc5db014e 0x99c4b645db9556 0x1a7407982410c27) (w 0x85437d8723056e 0x70432381f90422 0xe5c0ac807d014e 0xb34144872e8d13)) (q (w 0x1a7430982410be2 0x89c05d87f1010e 0x3cc029807d014e 0x48c2b08918810f) (w 0x7d416684a70eee 0x29c04382b7036e 0x19ba043c0f300fa 0xa242948123168e)))))) (q (q (q (q (q (w 0x110444c8211059a 0x1ddc27a850d0ac2 0x1dbc25888450696 0x6dc34481e7082a) (w 0x79e053807d056e 0x79c3bc855f15e9 0x9044ed81f683cf 0x29c0f382b50176)) (q (w 0x3cc1cb815900fa 0x99c57a4087810e 0x362043c0f3010e 0xb343bb82890ac2) (w 0x1cdc5ef82111526 0x29c04382b9044e 0x2a4c44c40bb80fa 0x6dc1a5825f0cee))) (q (q (w 0x10dc441852c81b3 0xaec0db8a930df6 0x159c1e3876a83cf 0x1dbc0f3877701ce) (w 0x122423884730816 0x224c43d80d90ef2 0x23e440186530cea 0x1dd420c82670af2)) (q (w 0xaec11381a50176 0x29c25880870572 0x1dc41cb815900fa 0x70444e40878d12) (w 0x2ee31989e4814f 0x190423983230ed5 0x29c3b888e50b22 0x4e434e89e1034a)))) (q (q (q (w 0x48c243821705a2 0x1dcc10b82cd0176 0x29e28f807d010e 0x1dcc053865b0eed) (w 0xfbc48440a7810e 0x195a06cc777089e 0x39e3bb85330c02 0x55412f8a1b008d)) (q (w 0x36407389630046 0x113c21b80a700fa 0x8e04387730eee 0x21c3b9821709a5) (w 0x1f426389e0808f 0x11a06cc0870ee6 0x85c3b94047886a 0x36402340e7810e))) (q (q (w 0x11e03e81c108fe 0x1f406cc0e713c1 0x21041448ae883cf 0x6dc07389e9087e) (w 0x1574535804703ce 0x21c3b9807d0046 0x2ba2011c0a70ef2 0x7040db89e9087e)) (q (w 0x11e10b87790aba 0xb4c04bc0971559 0x5b44f884d313d2 0xbdc26281fb02a2) (w 0x228c02341e7842e 0x1dcc03e873703ce 0x11e01180a7010e 0x134a0f3c2170685))))) (q (q (q (q (w 0x293c0b68a0f012e 0x79c17b84c503f6 0x1f40238777042e 0x8c05380870ee6) (w 0x293c1528476808f 0x85c0f382f7098a 0x1ddc043877300fa 0x8c02384f509ee)) (q (w 0x8e3ba80a70ef2 0x8c20c81c101b1 0x22b4402402380fa 0x156405d82cf080a) (w 0x1dcc20c84970cb6 0x210a023c417010e 0x1c842e687770aba 0x105c04387730046))) (q (q (w 0x2b9a04bc0470ef2 0x29ac26f86610f9a 0x3cc11382230eee 0xadc48082cd15e6) (w 0x1dcc23c83f90576 0x8c3908775010e 0x11c20c84170812 0x80427c40a780fa)) (q (w 0xd5c21f831d099e 0x19a441485fb0a52 0xa442bc855b0fae 0xddc35d869d00f6) (w 0x3cc57340bb86ba 0x29ac2ae80ba81b3 0xa8c47f40bb8ef2 0x25c05d8777089e)))) (q (q (q (w 0x8c3908737014e 0x105c20c80870ee6 0x176437d4047808e 0x11c34181bb08f2) (w 0x106420b80870ee6 0xddc3b9404780fa 0x1344634097810e 0x13609b8181059e)) (q (w 0x7c4053c4390edd 0x12140c281a5104a 0x1ec3b583230ee2 0xd64173831d0d3a) (w 0x25c34e807b06ae 0x156c3eb88290bf6 0x1c8404387730e6e 0x25e1ae80470046))) (q (q (w 0x8040f6807b13fd 0x22740f281a50177 0x1c8402380870ee6 0x2bac3bb416d8046) (w 0x1bec16682890546 0x79e0d082cc8303 0x134c0c0c43f0302 0x20a42bc86690176)) (q (w 0x1f40d281bb0ab6 0x20a40b680870ee6 0x25c01187210ab6 0x606263818083eb) (w 0xb9c0f789cf014d 0x26dc59c40a786b6 0x6042698201014e 0x275c242847f063a))))))))) (q (q (q (q (q (q (q (q (w 0x20a42fd816d03ea 0x15e42ad87d70cd2 0x11c04387730e6e 0x29e0118721012e) (w 0x1ddc2b380ad15cd 0x1dbc3f58abd046a 0x7bc4e7815b02be 0x1a7437d807b04a6)) (q (w 0x87411182210176 0x1cdc3ae876d0402 0x11c3ba80870ee6 0x21ec2ad87cd1052) (w 0x5b601187211006 0x6040aa81d90d05 0x1de40b684d309a2 0x1dc404b80870ee6))) (q (q (w 0x1f405385790cd2 0x68451282a682db 0x196c26982cd07f2 0x36415d41818742) (w 0x88c05d81a501b3 0x1dcc03e816d0302 0x1f344148097010e 0x8c39080a70ab6)) (q (w 0x1ed45e08190812f 0x29e2ae8777004e 0x27ec44184970d9d 0x1bc42dd40bb8c66) (w 0x1a7459c81230c5a 0x2ec1668a7f0402 0xe8402380230e42 0x1f405387790cb6)))) (q (q (q (w 0x11e04b80870ee6 0xb340058059049d 0x1a0c24b82210392 0xe8402389e50df6) (w 0x25c05387790cb6 0x21c3b9807d0046 0x22bc20287148047 0xb340d082d109a6)) (q (w 0x1dcc01186fb0442 0x21e44c64047810e 0x25e04387730cb6 0x155c27880e50739) (w 0x11c120850d02db 0x11e03e8023012e 0x44204bc3230bad 0x98c02c80e5026e))) (q (q (w 0xb3415389fb1106 0x79c03e802305a2 0x4c41a481e080b3 0x1bec17281bb0936) (w 0x10aa072c5090a0e 0x8c07286f70812 0x1f40238779014e 0x1dcc22c845b087e)) (q (w 0x16442a873702c2 0x2f6413840e5810e 0x1bec39b84ef044e 0x116c011807d1226) (w 0x2632098c0870ee6 0x1bec2e481310a62 0x39420a89130ab6 0x29c011873702c2))))) (q (q (q (q (w 0x116c03e80470ef2 0x16442a8773089e 0x105448940e5810e 0x5c1078a6f0df6) (w 0x16422d844f01ca 0x1f401180870ee6 0x1dbc209862480b3 0xadc47381a51312)) (q (w 0x78c10e86fb0482 0x1de405380230e6e 0x1f40438773008e 0x39602c819d0402) (w 0x394098c217002d 0x166043877300b2 0x88410e89af0df5 0x1f401180870ee6))) (q (q (w 0x104c12d40e581ce 0xadc0d289890ede 0x88410e86fb0482 0x1de405380230e6e) (w 0x1f40438773008e 0x39c390820100b2 0x48c13b40e581ca 0x29c2ad40e78e6e)) (q (w 0x21c3b980470ef2 0x189c1368ad88303 0x172439b816101ce 0x362073c1810f9a) (w 0x29c0ec855b0f9a 0x133c03e80470ef2 0x39402c80870ee6 0x104c21a40d9811e)))) (q (q (q (w 0x1dbc26980d913d2 0x11c02c80e501ce 0x8e04387730046 0x134c01183770d39) (w 0x39402c80870ee6 0x36625e89e08047 0x1bc3bc80a7160d 0x16406c81c103f6)) (q (w 0x1c8407280870ee6 0x8e023807d0046 0x1ce439f83810cf1 0x148c4c140478e86) (w 0x172407089d10926 0x185c43d88170c3a 0xd7c2cb40598702 0x1a2c39c407d86c6))) (q (q (w 0xb3c0cd8b1c810f 0x100c18d40a785a2 0x229206cc405100a 0x2b8439540e58272) (w 0x39403c80850d4e 0x55c0d88a6c81cf 0x14d20c0c5a10aca 0x2742b583070c52)) (q (w 0x6461c18323064a 0xf5c3c0892d07a5 0x11bc0d5833a8393 0xf243cf864d14da) (w 0x1e9c19c84131122 0x102428c837b07a6 0xebc3258781125a 0x1e5c4258641102e)))))) (q (q (q (q (q (w 0xbb41a885910b26 0x4bc17382ef05fe 0x1c2c3b186e30e52 0x34c5dc80e70f1a) (w 0x2c0a0f0c7a9077e 0xb3c16882630336 0x79e1f885170aae 0xd442c8884b0391)) (q (w 0x784394812f080e 0x1ea407380d3077e 0x1b141ae8bb303ce 0x26c04f855483c3) (w 0x7d63718781125a 0x2c5c581812705a1 0xd445f683b51182 0x1e9c42583d3063a))) (q (q (w 0x260406488cf0b22 0x1e041f0892d0d8a 0x7840fa87ab0dc6 0x104c2a540c981ce) (w 0x150c237879f11f6 0x4142d083d302ae 0xebc1bd8891106a 0x212c32088170f2e)) (q (w 0xbfc17683510f4e 0x1bac2c8859305de 0x1c2c3b1812f0e52 0x34c3c080e70f1a) (w 0x111419883c3076a 0x2d4c05082ce824f 0xadc436875483eb 0x9d439582270b76)))) (q (q (q (w 0x8041058b1d11d6 0x1d0414482a30142 0x15c42a382cf05a2 0x239409385931182) (w 0x39c3c6876301a6 0x79c0fa86a70f56 0x1dcc36281e10192 0x49e209885c8193)) (q (w 0x1e7c23781ab0929 0x17c02581a5024e 0x15943268157007e 0xbbc1a887970b42) (w 0x19043d388350792 0xdec1c187291066 0xefc2c885950a32 0x25741b080d3134a))) (q (q (w 0x1e04496877306ca 0x1b8c3c6870b0ec6 0x58e0b1842c807f 0xe9424f848307e9) (w 0x1ea45dc803e8357 0x4e4353813701ce 0x46201fc0c90d8a 0x1e020f0c0c7072a)) (q (w 0xf843c041e787a6 0x4dc37180f703ce 0x1e0404f855283eb 0x1eac0e4809b0ee6) (w 0x4b42c8884b03ea 0x4dc37180e701ee 0x1ca204dc03f0192 0x78204fc30505fe))))) (q (q (q (q (w 0xee407683af0122 0x27c1b083c9018e 0x1d8c2cf877301a6 0x1b8c09c86a70f1a) (w 0xfc28f86c5026e 0x205c2c585910b1a 0x324073812d0b26 0x34c1dc80ec81ef)) (q (w 0x1b8c1f181e68393 0x4b42c8884b026e 0x15243c041e781ce 0x7d606980ed0752) (w 0x24408c8545022d 0xbbc2b280c303ea 0x1d8c41a89710ee6 0x4e4353878d0e16))) (q (q (w 0x26c36281370dc6 0x162c2c8884b0b1a 0x79c073812d0b26 0x1dca04dc0c901ee) (w 0xd8404d409f813e 0x4e435380e7013e 0x4dc49680c90d8a 0x4dc496409b8192)) (q (w 0x11a4293409f8192 0x18e4314818d081e 0xb742cd83c90b3a 0x1e343b18bed0772) (w 0x1e5c28f84d50ee6 0x18e4205818c81ef 0xee41c0859b0656 0x1dcc0698bed0a7e)))) (q (q (q (w 0xd941a880f70f4e 0x1a9c09b878d0ec6 0xfc28f86c50272 0x164c45a809b0666) (w 0x324073809f025a 0x24407640f78f2e 0x3b606381e10726 0x15a43d3841315b5)) (q (w 0xe044678013006a 0x1b8c3c6870b1122 0x16743c0877301a6 0x2fb429f83b905ba) (w 0x1e343b1877301a6 0xd941a8812d0b26 0x4dc09c86a701ee 0xccc01f851f0d8a))) (q (q (w 0x324073809f0136 0x2440e4877281ef 0x177406383e30232 0x1a9c3c6876306ca) (w 0x1b1409b86e30272 0x16442c6809b0666 0x27c09685930b16 0x167c2f580c901ce)) (q (w 0x24601f851f0bbe 0x3dc04d83250f01 0x5dc0a340918122 0x6dc1058a728137) (w 0x24cc302805308c2 0x512029c1770136 0x2a0c581883b0532 0x14e04d816b00a6))))))) (q (q (q (q (q (q (w 0x169a04dc61b10c9 0x9144ed81d50c8e 0x9ba04fc053047a 0x27c14340c7866e) (w 0xa74581405380a6 0x6dc15b409f8532 0x14e029827b013e 0x118204fc13b0f01)) (q (w 0x246c3a1405380a6 0x39e28a87428193 0x219a07bc2a70599 0x1aaa0a2c151094a) (w 0xeba0a3c68f0522 0x19ac40b852b09b2 0x3442df82830b26 0x1ffc5d0418d877e))) (q (q (w 0x7561198ad10393 0x35c1d888130925 0x3e458741e7877e 0x443d641f59742) (w 0x7de2af855d0f4e 0x83e0f2819d0fdd 0x93e2ab89010d05 0x99e167825d014d)) (q (w 0x9b614e82990dfd 0x22e070808b0a29 0x118c17083170bfd 0x9be11e8247155e) (w 0x9413e823d11e5 0xea012c27b0292 0x1504004841713ea 0x2a8422f845908aa)))) (q (q (q (w 0xb84222853b0a7a 0x52411e824705be 0x29ec086400984f6 0x67447f403b8cf6) (w 0xec336810d859a 0xee13d823d100a 0x142138c8750681 0x19b41978457082e)) (q (w 0x444550864f05c6 0x13ac2a38137078a 0x2401d8aaf048a 0x14611e827b048e) (w 0x1e5c3518b9715c9 0x1de2088c7950f3a 0x19542af86cb0e36 0x1f14348428786ce))) (q (q (w 0x1e0215ac69f0d3a 0x1eac37182dd919e 0x13d408882b5050e 0xf1400b8085071a) (w 0x13ac2a381370272 0x10fc0288419087a 0x91c113803b155e 0xb413e80cb047a)) (q (w 0x24012827b0292 0x1eac32886ac8013 0xee176865e804b 0x38a028c3ed1351) (w 0x261228009000a 0x11fa071c3c114f1 0x235433341118382 0x8f6065806a8293))))) (q (q (q (q (w 0x277a122c29f1221 0x292213dc9110596 0xa0213ec19517d6 0xb72143c0cb0c0e) (w 0xad63d586e3010a 0x196214ac2a10529 0x20ac0a542a1961a 0xe7c05c80bf0fca)) (q (w 0x91c48388db15fe 0x4e410a82d28173 0xb76222853c817f 0xa04523816b1505) (w 0x5ac12b42f7850a 0x724481425793be 0x2d542dd86ac8393 0x1abc5a286d885ff))) (q (q (w 0x4dc2a343058d22 0x234c5b9866c860f 0x188a18bc1391482 0x234c195cb030ac2) (w 0xcce09c8a4116e6 0x2d5a19cc21b01a9 0xe045de4343853a 0x89c06581c88693)) (q (w 0x72614f8a3b050a 0xb2c311849b09a1 0x2e84113827f0532 0x2c8c2c887fd1662) (w 0x1d6435586e700ee 0xd2e09b81390aba 0xe5e311855d0e31 0x1eba1cecb230609)))) (q (q (q (w 0xe7408e41f783ee 0x2afc3d0439d825e 0xa1e14389188787 0x2dcc1e3c3fb1441) (w 0x135c4bd826e87c3 0x9be14f80d516b2 0x5ac0bb8a8d150d 0x291c17b800904fe)) (q (w 0x241424177853e 0xbde14f80099476 0x1e1c3bc80771589 0xfbe3d886ad0d96) (w 0x12aa1f9c3f3115d 0x22f2202c643065a 0x1404088442b8aba 0x2ee0aa80ba8223))) (q (q (w 0x14620f3c29103cd 0x1584156443981a6 0x6461a88190855b 0x2eca1a8c1c103f5) (w 0xa6c12c40a18142 0x5a6083816884b3 0x1b0a14dc8770d95 0x8741cb445996ea)) (q (w 0x2ecc16782d10532 0x4e42ae8b9088b7 0x11865e9803e88bf 0x158437380f90eb1) (w 0x1584353447793aa 0x250412b44838d56 0x29b212bc21712aa 0x12a436c4427884e)))))) (q (q (q (q (q (w 0x1c6c3be4495826e 0x12963b586bd0d3e 0x1a3c34e85f50d21 0x1af44a6869e894f) (w 0x254c24a44a98ed6 0x1e4255c7d9092b 0x4e409b84a9094e 0x12f60bc8bb4894f)) (q (w 0x1ddc3c280d30c11 0x1b2437386ab0f46 0x286424d845f0f62 0x85c2688139026e) (w 0x13162538bb30802 0xca4267c941072d 0x13142538bb3042e 0x2ecc2f384ce8653))) (q (q (w 0xd2a262c4a70802 0x2b540d2815910e2 0x1aac3bb80d30b76 0x2ecc09c855d0d92) (w 0x129c19480170802 0x7dc5318ad48697 0x1b2c3bc83ef01a6 0xb2c11089110696)) (q (w 0x5c5d981390402 0x642165c4a70652 0x25c445a838102c6 0x1c6c17685930a7e) (w 0x1e14069888d01f6 0x1b9c355879b0eee 0x1d9c38987910d92 0x134c262843f08be)))) (q (q (q (w 0x2ecc09c81370596 0xca400b80850802 0x25dc3d14163894e 0x6463d886e70f0a) (w 0x7dc22887d50eb5 0x15743c383ef0f4a 0x64642586410322 0x16440968ba70739)) (q (w 0x121c0ec849b0322 0x2140b1821d09a2 0x4dc2008329002e 0x58e2538bb30272) (w 0x1b2c37484390ef1 0x15743c341918f62 0xf6c1e442cb8f0a 0x1574355432987be))) (q (q (w 0x2694361434b8d5a 0x11bc0e8833a87df 0x18a4326815708ea 0x1efc1b080ed0792) (w 0xf94051811881db 0x2c4430f856500c2 0x1d7c37e85dd106a 0xdf443940a38ef6)) (q (w 0x221c14980a303c2 0x158407683270642 0x3c43bd875f0dfa 0x1d32051c3bf01a6) (w 0x28c0798895130e 0x164c2c686410b16 0xba417682ef0b22 0x34c4d28729025e))))) (q (q (q (q (w 0x1a7c3bf8783077e 0x4dc3b586bd0db6 0x28e0b185410272 0xf7c40880ed06d9) (w 0x163419188c914e2 0x162c2c886411096 0x3b607d8ab30b26 0x6b400b81310979)) (q (w 0x12c0d287d50ea6 0x14441b0889100be 0x1a943d08795013a 0xbbc07687070f16) (w 0x1ca41bd82e905da 0x15041df80d310ee 0x164c40b85950ac2 0x4c440540ed81f6))) (q (q (w 0x17c0c0804b002e 0xe0c44888350d82 0xf6c1b282ed05de 0x1efc4b883d507be) (w 0x1afc34783231192 0x165407686b10d86 0x2acc2c886411096 0x2cc00b40ed81f6)) (q (w 0x105446d874b04ae 0x405782f50846 0xde441a83890b46 0xf541ef83db06ca) (w 0xc8c46487bf12e2 0x1a743b687750ee2 0x100407d8ab301da 0x12542c8884b0ffa)))) (q (q (q (w 0x609c81630146 0x41430f83e71699 0xba41b088910bba 0xdec3948511137a) (w 0x26941df80d30646 0x1b6434886af0dc2 0x436b86cd0dba 0x164c2ca88170fe6)) (q (w 0x150409c8137092a 0x29c2000c0a302c6 0x1dcc01f879f01a6 0x401fc6c50dc6) (w 0x62b081370146 0x1c2c1df80d30a21 0x158424186c50f1a 0x19ec10788f48147))) (q (q (w 0x125c1fd840107c2 0x2be0b181390146 0x1182059c3fb0ab1 0x3b60b18139078e) (w 0xf1c3b940af815e 0x211c5d681e481e3 0x125c252840107c2 0x3c405787810f06)) (q (w 0x58c09c800101da 0x2bc3b940018ac2 0x2882057c5611796 0x13540b180af0496) (w 0x10e435940af8002 0x3b637d86ff0c42 0x9fc00b80cb0579 0x48442082010502)))))))) (q (q (q (q (q (q (w 0x3b2078c2991282 0xfec1d080f11156 0x426a8163026e 0x10e02184ca8003) (w 0x2bc000803f1795 0x12fa000c1370ac2 0x15645e88425090e 0x5c06c87bb03de)) (q (w 0x8041738211033a 0x6ac4df8238807f 0x4e45b88225163a 0x22c413d40af82c6) (w 0xfc057820b07f6 0xb3410080950066 0x165440685850ae6 0xc744dc846112a6))) (q (q (w 0x1c7c5e480fb0ca2 0x4e435587850f52 0x58c09b80010dce 0x2f4438d87768067) (w 0xa6414e8623137e 0xc7423086c90066 0x1c7c5e480fb0ca2 0x4e435587850f52)) (q (w 0xce09b80010dce 0xfe14c829d0c45 0x534066822f0af5 0xf6c08a83291116) (w 0xdc030801d15da 0x25404980150072 0xe9401f82cd0402 0x26e45e480330f5a)))) (q (q (q (w 0x1ea4230871f0ca2 0x1e44389876702c6 0x3ec09c86ab0d92 0x16542c285911096) (w 0x1e1409b86e712a6 0xd94194401d8002 0x3ec1918b4d0f7e 0xcc45d80b28067)) (q (w 0x1e1400e84b10b3e 0x1d9c3c886e70d56 0x150409c81370002 0x12a4255800182c6) (w 0x1f72000c0010272 0x16ba00ec12f092a 0x5e40a2403381da 0x21a44a089df03fa))) (q (q (w 0x1a5c2538483042e 0x4037808500f2 0x2842000c13902c6 0x290c5b980af80f2) (w 0x20b40008085002e 0x2b840008085002e 0x26d2066cbb70002 0x15743ad40d98002)) (q (w 0x43da40ed8eb2 0x27742a6803281e3 0xfc13686210e32 0x1fdc06682cf0532) (w 0xca08ac00101e2 0xa6401f8a810172 0x43fb80cd059e 0x116a019c11501e2))))) (q (q (q (q (w 0xce01980010fee 0x277452f8ba51455 0x1bfc5b78a8103c6 0x1fdc0198b731422) (w 0x40788b9501b2 0x28445d28b948067 0xcc18886ff01b2 0xfe07880010fee)) (q (w 0xc44006c00d166d 0x43fb80f10066 0x2e401f8a2a8173 0x1fdc019831113ba) (w 0xc445b780f10002 0x43fb80f10066 0xc8c24087a28067 0xe041ea8567063a))) (q (q (w 0x1e1421586bc807f 0x2b9c5be8b7b007e 0x212c447866b0aea 0x89c22388030fae) (w 0xaec15b801701e6 0x82c14489e51766 0xb4416787d503ba 0x2dcc01988d3014e)) (q (w 0x23345b7403f8002 0xfe0008b73007e 0x1dac34e84e10ee5 0xe042a483048173) (w 0x1fcc3eb85750172 0x212c47c8573101a 0x3660198bb9088e 0x47a078c001059d)))) (q (q (q (w 0x4561ea83cf01e6 0xc7424083ef0f45 0x29c0ee81db022a 0x364188800f05a2) (w 0x212c00083810276 0x1f5c2ba80b9088e 0x23e42b9880d0fe6 0xa7406680331772)) (q (w 0xcc5dc84a901e2 0x36444686c681b3 0x20343f985750172 0x2ee447c87d70ae6) (w 0x2ee443740d98066 0x104c44d411581a6 0x1b0c36084c10f66 0x13f41568573101a))) (q (q (w 0x1ae41b382091592 0x45434786c90d8a 0x1f443a541159772 0x1df208cc76b0d3a) (w 0x45408c411f970a 0xfc0198bb9019a 0x20b400740d981b2 0x452180330622)) (q (w 0x1a7c08f8780822b 0x2e1436f41198ed6 0x2e449b86e30d22 0x20343f985750232) (w 0x2e4c47c87d70ae6 0x406c8017022a 0x2e60198bb9019a 0x3c414c88d3001d)))))) (q (q (q (q (q (w 0x405c8a410066 0x2e60008b72801f 0x3343c381910f5d 0xa7407840d9801e) (w 0x4561d2800c81e3 0xe041eb884b09fd 0x1b843b88809088e 0x2f243d0877f0ea6)) (q (w 0x3645b981151456 0x3c401f80330002 0xfa40c482d0822b 0xc8c4c9411f9012) (w 0x1bec22388950702 0xcac2d789dd0dfe 0xcc00080d9023e 0x4545b98469007e))) (q (q (w 0x7c206cc00101e2 0x3c60d78169084e 0x3ec09483ab07a9 0xc8c078874b0daa) (w 0x1af2078c32306b6 0x1dac3a686db16ea 0xfc066826901e2 0x212c3fe80d909aa)) (q (w 0x1fcc40684470c82 0x3c63eb857511f2 0x1d4c37084590ee1 0xfc3eb857501e2) (w 0x1b9c2b086e281e3 0xc8c23b87be822b 0x2f2c24184611792 0x234c597411f8666)))) (q (q (q (w 0x3c2098c0011482 0x3c601f8033023e 0x130425f842517a1 0x120434381ef090e) (w 0xc740d28573101a 0x194445f8b6d0b2a 0x47e1048367025a 0x28a0a2c89516c1)) (q (w 0x1e043b987d708c2 0x4b408f85750f52 0xfc01980cd028a 0x232a0a2c0f101b2) (w 0x1ecc1ab8413034a 0xab440687f30dbe 0x15841b3820911f2 0x3340a286e70dc6))) (q (q (w 0x3c607880d90066 0x1a6a0a2cb5112d9 0x33407884831706 0x2cba078c03f0066) (w 0x452088d30172 0x277205cc0d901e2 0x334416832b1706 0x5c521803f0066)) (q (w 0x45b980010172 0x2ecc0a286ac8173 0x66c59782aa819b 0xb4416785571496) (w 0x406683f10a2e 0xc44007803f0066 0x26c2d7400f8172 0x41c09887d70646))))) (q (q (w 0x344ee86ff1456 0xccc5208b53091a 0x405c8311001e 0x1d62000c03f0066) (w 0x22007c7550ac2 0x640f7818302b2 0x291c16680170402 0x5440aa8001053e)) (q (w 0x29241cd8b988067 0x10240ac82f7050a 0x2e1425b8429085a 0x227c2fe86351396) (w 0xb3c0aa82ed0abe 0x1c6a01fc001053e 0x4e436586ad06ce 0x9b8abe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031799),(1,14647012050793696149510),(4,1121499123901980838),(6,129204697268392),(7,1117024661466521658),(8,16712081522),(11,1425454),(12,76473745663680668939780273),(14,157240968011790),(15,130868802688602808906743815),(16,8560262142083443318919),(17,1491030),(18,9298239956233342238746),(19,16712081569),(21,6899911046515666509959),(24,1085496716772851885),(25,91283234514396166411886606),(29,12618090917005437362198),(30,238050106269721),(31,3712109323713875539810706562195470),(33,1504330933837889550),(35,104581012674739473236803610),(37,128451098641342737766514699),(38,74962293137654617258303632),(39,1053968763756142663),(40,16980222125),(41,1080966727188471920),(42,96768768655499),(43,129207784038539),(44,104878779481598909382877239),(45,111612980969628),(46,73450951463264431780536494),(51,8633859946850014077069),(52,1121523314097250473),(53,157242646298646),(54,435806883542358030672054009992),(62,15053052125886106181698),(64,216198623455789070),(67,103369872709855966212309014),(69,391858252256043022),(70,9298239976027773534337),(72,131950053294161),(75,576520133112717354),(77,9297884163615704801367),(78,247615514129579596624601300998),(79,72540272106373802984562775),(80,1135039059909247105),(81,614090800347968818207290744912),(82,14564253847),(83,12080996512),(87,810742502202146831),(88,127242468005662085500534803),(89,16980476065),(90,576524531696025650),(91,6899911046515666509975),(93,9335137971623983227054),(95,12349464721),(96,9187320821904978485377),(99,307042983687451524422865059874),(100,73146727214986637217415194),(103,123615100178951894835863575),(106,16711606448),(110,1094503917570801798),(113,139104932765880),(114,131952200777743),(115,10552627581334896435214),(118,1135043458022514746),(123,1116992775227048104),(127,16711590048),(129,15089733922307694616582),(132,3357699279667662872605),(133,70370489188366),(134,16711614633),(135,1094503917570973871),(136,1058470169796796589),(138,1117024659453255708),(140,12323506031602051006478),(142,12482723863),(143,5030639293108926615477511426023438),(144,139102986346675),(145,1490967),(146,1058456974986158250),(147,1094503917570834570),(157,4722929496052166516823),(163,1116971876250738704),(164,134156727894237),(165,9187573047675850162344),(166,14905419600110310195234),(167,99515601338502),(171,194621209362531),(179,129205167079597),(182,1139544862452310194),(184,103367622207080622914215958),(186,1360182748199043086),(187,136901748514991),(191,8523413684433464967302),(193,599232499111769452597506064552),(194,1085496718450770129),(198,316949224306243673817505546265),(200,76171476923411917253074958),(211,1040434330609311919),(217,163425616307353245215308726278),(218,10994736881380184383498),(222,9597616150),(223,211692274780913678),(226,1292599619347955737),(227,837765199746654346),(228,9187302798707019702301),(229,8744810635517526139046),(234,4612203964823819755545),(239,810744151738220686),(243,36574249186331140179812377),(244,767614104159522502347782799374),(250,4611951758295139794958),(251,138554706501746),(259,111829881547431942942285874),(285,282270278373146871828672757766),(286,157242646298775),(290,1121496924610199720),(292,576529479565672540),(294,837769598330101906),(295,9335142493365686681770),(296,1135033558256771143),(300,76473745650164369345388712),(301,8560329705972183711912),(304,76473598089726430331855014),(307,12013887648),(311,76171514195260712320164014),(312,9298240006267967512748),(318,42041886280970012701146392644845707433),(321,157233853972505),(323,6789226048229694988314),(327,1441937),(330,9187573050422951600297),(333,12618707921701272477778),(336,1121529914053157037),(346,9298240005713513283631),(352,921139219441970303187357696050),(354,4125806661722910743014263376384913609589063714),(357,138555109154906),(366,136904768585912),(376,1504258905759424519),(379,136901748514982),(382,43985162911761),(383,623992508823116496295116005398),(384,891425031574052344718489354278),(387,16711606429),(390,1094503917571219657),(393,4722884455657577725994),(394,1117024664621293736),(395,12282388625),(406,1089973926376087722),(410,183624683593798),(412,136901479997585),(414,13577524282917670182992),(415,129661279064764051601571852),(416,129758144512209),(417,12282306727),(418,129207784546474),(419,9187568552324171129008),(420,4243165518152532975638),(421,1135043455203942416),(423,132506990280865),(424,1058448728581857422),(436,122407908650548009959440401),(437,138548129792015),(440,14228791441),(447,8670987639222433071242),(451,136903694917813),(453,12470512453668838203410),(454,8929305122039493705750),(459,9298276004824792498305),(460,124523639479311455545344020),(462,10552375365464125464590),(463,133605831123122),(467,82209907541635740163252238),(470,8523224524998146662417),(481,599233705380839017668579549201),(482,136905573728417),(484,14942313105852063088706),(488,9335110968168295088303),(501,16712081454),(505,1085484072120484009),(506,139104597401773),(508,1089973926577488042),(514,73148867591322213893497014),(518,194620672491619),(519,194621209395299),(520,136355079839911),(522,15705358563),(523,16242229475),(524,16242262243),(526,4192710258614144095408718211193115768867061794),(537,128106460790951),(538,127558852821201),(545,132502963167313),(546,16711885004),(547,3408000),(549,2535600817311215543840439949131810),(550,13282196226605859799080),(552,13355929156955450859567),(558,6125886919503658430242193880244238),(559,1135033560740143225),(560,1117024658647949393),(562,623996742093032377854448730280),(577,1117024658647949328),(581,153825742750172195952898288657786420150278),(585,11437499272096421175318),(598,75264635363083714307678375),(601,134702725243034),(602,856757880895007686586844528662),(609,13577380161131920097297),(612,130307833077937),(625,111829881506892948957519927),(626,70372435378201),(628,9187573052623585460403),(639,12765561280206010277917),(641,22951780374),(647,3732416491816081467434044198608913),(648,247615514166491101916758720529),(650,157236001693710),(651,16979959965),(654,9298276039463032750258),(656,492747810991224017340240771176099479879714),(671,3210102802479558344718),(675,16711606432),(676,1558314196654506013),(680,391857152744169489),(685,3539072),(689,1837539574789636208),(690,14351864145614343323654),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,3449143),(697,3481969),(698,3514655),(699,1288079527045980215),(700,3383424),(702,3288653839),(703,14499591230488700059682),(706,3481873),(707,14647165183078376472610),(708,14794739135668052885538),(709,3449113),(710,3416349),(711,3383583),(715,15052993570294320398402),(716,157236001693722),(718,1801510777770672240),(720,3187043),(722,102816082608267),(724,139104932823221),(725,247613398103517356855681761295),(727,1089970077414260850),(728,3383599),(731,216198623187353614),(733,216198623455789073),(734,4722848424660730306640),(737,31131906138138427236147242),(740,3547447),(743,1094503917571121322),(744,13208332681419566800943),(745,1777848),(749,8929282602394975592617),(752,3318109),(753,16712106168),(754,74962367014719950362837190),(755,1085494517749383337),(756,15053002578592818323462),(758,1035926881885814886),(761,38689795678274731679236166),(764,2744448),(765,3514703),(769,12507189738243388162054),(773,70374582853646),(775,3514711),(778,414381199000289294),(781,3514715),(785,1116991675178483832),(786,133605830910133),(791,9003105606937009922230),(792,576527279736946744),(797,4722776358269995270214),(798,2434166482744992868098160277864488),(800,3416427),(802,102815948292142),(804,136905507012789),(812,1121528813870252205),(813,16980582641),(814,133603213615274),(817,11745337489),(819,134156727894228),(822,98968060395688),(824,1288168044376326231),(825,1116992769119412278),(827,76473708765688922161709228),(829,139103993299117),(830,1558304301049856059),(831,1121523313090617513),(832,8633913992245169733770),(834,576509136654090295),(835,1094503917571096746),(837,12618090910408166268950),(838,139104395952333),(857,98967590600728),(858,14942272563556993163270),(872,819754099772031030),(885,4243161012903637884942),(886,8590114833),(890,1139547611231748280),(891,9187577560622870315190),(893,98967590600790),(895,98967590600794),(896,1139547609419415733),(898,842270997323333770),(900,123623216985055448723996682),(902,100953939833753197487767566),(904,563012083009585200),(908,1135006073687965820),(909,463918595743883281),(910,576524531696156754),(911,508965587872096273),(913,129205167055002),(915,1094503917571219669),(916,396364600662237198),(972,1058448728514699406),(986,16174653600),(987,1058448728111038479),(988,1085463728604979342),(989,1094503917638443206),(992,576527280542253112),(993,3481959),(994,35063091929836597465554958),(995,9150666051479267770566),(996,16980344949),(997,576522881690370096),(998,3547423),(999,133048557821975),(1001,136351657099437),(1003,3506304),(1004,2351232),(1005,1044962120432033961),(1007,157236270161934),(1008,136349106503695),(1009,1044962122311000233),(1011,20334198798),(1013,2170465435547780508135207559380998),(1017,3481935),(1018,70374113460238),(1020,31133049948863736691679246),(1021,139098758217868),(1022,3416379),(1024,594245071879327059109264850984),(1025,3440768),(1027,102816619602074),(1030,3481903),(1031,1914056233065955342),(1035,3449175),(1036,10588940061697862934542),(1037,396364600662245398),(1038,1292563883072307222),(1039,235851082842137),(1040,10588949044705714552854),(1041,1400667868462891030),(1043,70371965788198),(1044,3547439),(1046,11745468576),(1047,1139547611298881720),(1048,9187573042176412975271),(1049,3800425643781877055505),(1050,14315123807345938333762),(1051,1139547611231617208),(1052,102816686686381),(1056,16174743727),(1059,1094504467595583658),(1060,1085496717980688557),(1061,3416411),(1062,1042415336882693115867868577814),(1063,1139547611231748312),(1064,3209999211993493815325),(1065,12349472913),(1067,70374582861849),(1068,138554572283928),(1069,4243142982560129671197),(1070,129207784259722),(1071,1089997560506671187),(1072,183631797157935),(1073,1035891143395270746),(1074,12765664862997775466522),(1077,8486340029208656347238),(1078,247607957310063223079140941863),(1079,8590114830),(1081,16616688715103144019930474951534026758),(1084,136351858475181),(1085,3449203),(1086,6494024117452704669832),(1087,1670866251771428886),(1088,12550750259),(1089,102816753819802),(1090,16624574905800796888285198),(1092,96768432914478),(1093,247615514018863101733507317766),(1094,157236001628185),(1095,3416435),(1096,2028466291749516060052333485178886),(1097,3481963),(1098,10469466139),(1099,9150639005139001606187),(1104,252231819058159630),(1107,11585073225236054728730),(1108,1080943082922696719),(1111,132506722140336),(1112,139104530170037),(1113,9187573055923462799541),(1114,3449191),(1115,139104933011676),(1116,16174973137),(1120,136903694557344),(1122,2028404386284037923462673126735878),(1123,136351657132192),(1128,102265051070491),(1129,11611144337),(1131,136905573990569),(1132,157236001456153),(1133,1094498968359362743),(1134,2842911),(1135,563016481593032760),(1136,9150666051479267565734),(1137,1002761658176755697778466242579),(1138,19193315345),(1139,1053945129088696492),(1140,9187559540726467076264),(1141,252231819058135054),(1142,1441849),(1143,139102986313901),(1144,13356005721448725102666),(1145,98967791911054),(1148,3473536),(1149,1094503917638443208),(1151,16712007864),(1152,134702725243050),(1153,157234122432534),(1154,1932092074401251350),(1159,76171292834334579537576138),(1162,1121523865060974759),(1163,1288079527045947421),(1164,8590147606),(1165,396364600662482970),(1166,1292583676697788442),(1168,70374851567638),(1169,1067482319471329453),(1170,576517383058546710),(1171,1035925232752582790),(1173,13208413754460270772294),(1174,131951865233435),(1175,576491542320398358),(1176,4722911466257004249113),(1178,1121523315976634537),(1180,563012083009781840),(1181,481935743770910742),(1187,1121529913046130869),(1189,112163810771143),(1191,1089998115900416169),(1192,9187577558973266985127),(1195,102816082485382),(1196,8966135548799832473746),(1198,19193348113),(1199,129758144512204),(1200,576519582283071502),(1202,129207784399018),(1203,1040432681274695830),(1205,3039579),(1206,8590147601),(1208,40686628061198),(1209,8855274904080005603375),(1210,2028456387322249135360833805762570),(1211,1558314197728321565),(1212,1310777),(1214,29058318350),(1215,4722911482202137485337),(1216,1288079527045734425),(1217,111829918476942290041921591),(1218,1288161447306862704),(1219,133603213631642),(1221,29922832695026112912244742),(1222,16174743725),(1224,129758144512221),(1226,127008760782983),(1228,1085481871822160041),(1230,2028466291749552949036331521163270),(1231,247615514129584100224161562642),(1232,576517382991380494),(1234,544983389170769934),(1235,1121528813870399654),(1237,139104597401805),(1238,12214550551),(1240,113652604392412726822567977),(1241,183632065593358),(1244,62127104802833),(1245,76171477315286115515269330),(1246,12619077197077225750535),(1247,1094503917571096749),(1248,222108463186019),(1249,132503500488849),(1250,100957481266341228285886534),(1251,127008761258150),(1252,2028448957264014187361744988528646),(1253,1504258906229702670),(1254,8590319638),(1256,1540279456911474743),(1258,1080966175620202523),(1260,391843957598208014),(1262,837768498281513018),(1268,9298244509318241452204),(1269,127008760971398),(1270,1094503917571063974),(1271,1094503917638443174),(1275,1139539913509036205),(1276,10470252679),(1278,136123913954110099019494177768791812939782),(1280,1504261105521393734),(1281,1504261105521393678),(1283,139104933011692),(1284,833262699832221838),(1285,1058470169796796554),(1286,102816485294240),(1287,136901010202784),(1288,810742502202146832),(1289,134702188298408),(1290,1085496717980590253),(1291,837769592356388891),(1294,1053944579802652841),(1295,13577348635934797389872),(1296,139104396075228),(1300,16711549097),(1301,1053941280395296874),(1302,1558304301117038618),(1305,116562394153159),(1306,56221839824645732097507474),(1307,8892398125847945208020),(1308,1121524415823773900),(1309,136901480038566),(1310,1116994968142667834),(1311,136904768684215),(1314,1135035757280059467),(1315,12349464749),(1316,8929061902373466046630),(1318,128104850071694),(1320,1121524962492252266),(1321,1085467577835462710),(1322,136905573892279),(1323,1612345848116207654),(1324,75264635363083714307678358),(1326,9298276032309361516649),(1328,10035389090457605701639),(1330,9298240006267967209642),(1331,9150639029324163661929),(1332,98967926202510),(1334,1630361895557619754),(1336,3948013103322346209294),(1339,1135044011537260713),(1341,139104395952301),(1342,13651113095330339184727),(1343,1507473),(1344,124806650757288),(1346,98967590600871),(1349,1116978477884440669),(1351,9150675031733708955702),(1353,16711540905),(1354,12618090910408166268953),(1355,136351656386614),(1356,9187451429043555442858),(1358,1010189298486272970121208676377),(1360,9298262511619103187123),(1363,1040432681274720431),(1369,4496506894),(1371,157240632238094),(1372,450583),(1373,8633913996085943459883),(1376,127008761127081),(1377,3800277003555106373646),(1379,9150620988537844391975),(1381,183623408468015),(1382,1504258906229653551),(1383,1396163716999208998),(1385,136904701575337),(1386,26391433494550),(1387,97309933486102),(1388,19193520150),(1390,100953940049925980071526414),(1391,837769598330101899),(1393,1433745),(1400,127008760971407),(1404,10134487054),(1405,72846451650961772264423600),(1406,13208337187767973240879),(1407,133605830836370),(1408,1396207697397170198),(1410,1507485),(1412,16174669984),(1417,1058470171474722986),(1419,136905506881717),(1420,74962367014719950362878150),(1421,1396215943801528370),(1422,98967926169768),(1423,132503299317935),(1424,130304208887976),(1425,157234122432526),(1428,1053910490579599466),(1431,133602743779496),(1432,777502516148493539412450148399),(1433,8855491099955487432747),(1438,102816283852946),(1439,1139547609419407541),(1440,842272098311569576),(1441,103372086837060417840930838),(1444,414381199000289302),(1445,79170877382671),(1447,9335174031206992150696),(1449,11611119761),(1450,9298212957725321977899),(1453,842274297670369430),(1454,1135039612953878697),(1455,8855504605810728960144),(1457,102265050841115),(1459,9187559513235387695248),(1463,102816418201768),(1464,1080964528030990480),(1465,12282405024),(1466,1288077326143430681),(1467,16711606321),(1468,136351924822074),(1470,1288162541986045978),(1472,10552627567043258761263),(1474,12322934004626560786446),(1475,183623811121199),(1476,127005674012840),(1477,74962256293718160435437736),(1479,1135033559599251544),(1483,8855473062466562695215),(1485,131952200777756),(1486,3122383375952297372136621685297776514333548554),(1487,11611144238),(1488,1414199006430904349),(1492,9298276039463032750131),(1495,1058470169796755612),(1496,623997044324487282064853745838),(1497,138555110064257),(1499,1425423),(1501,79173427617814),(1503,576510784042360857),(1504,136905372278944),(1505,13356005721448725102683),(1506,252231818252861462),(1507,1292565532004139034),(1508,1117024664687747178),(1509,136355549028442),(1510,2029353540382831616014),(1511,1080990363064148070),(1512,1117024664419311718),(1514,11744788496),(1515,10552654602935479500891),(1518,563013732679901276),(1520,157233854144537),(1521,252231818856939545),(1523,8855256889682301468698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2dc85fb0231 0xb3c01f809b0672 0xce2118001053e 0x14f4508819d1451) (w 0x1a3c39483b5167e 0x4e4000829f06ce 0x6544ab8224807f 0x241668b5b0056)) (q (w 0x2842015c001053e 0x412c86b30e36 0xa7c13e40b98846 0xec2066c1530002) (w 0x29240658837076a 0x366000829f050a 0x10b400b84b903dd 0x54c06c815902d6))) (q (q (w 0x205c45a802b0172 0x272c2fe85f71052 0x151c1768139007e 0x26c2a3403f8002) (w 0xce0008033007e 0x3ba04dc5470001 0x172c1e482970772 0x21cc2bf814d0186)) (q (w 0x5a05cc06100c6 0x5cc14a89ef05fe 0x1c6453b867f08ae 0x24c01b80b904a6) (w 0x161417782e9012a 0x164c2ca85510b16 0x34c0978367075a 0x1b2c04d81390d5a)))) (q (q (q (w 0x1da438b87930f3a 0x414f851f04d2 0x1df206cc0330abe 0x1bd41da84570a22) (w 0x28ec524866d106e 0x5a078c001053e 0x2a140f7811982d6 0x2b743be413182b2)) (q (w 0x115c4d586a306ce 0x19b428286f514aa 0x1fcc0988a3b1492 0x4bc0158595101a) (w 0x253a098c001053e 0x414f84570dea 0x3c41048118828b 0x1b041b380d30262))) (q (q (w 0x51435187890e06 0x91400040f18056 0x3c609c80f10233 0x8fc21e882f0831) (w 0x29642568aa7014a 0x1c0412c813916e2 0xa7c07881530a26 0x51406640a58002)) (q (w 0xb4c5b98119019b 0x364052854681e3 0x7ba06cc0330002 0xaec0ac80f30fce) (w 0x4c6000829f0012 0x7bc2dc85750739 0x281c0988a4902b2 0x5c5af820103ae))))) (q (q (q (q (w 0x44c19c8a47059a 0xa7c06c815102aa 0x2a7407740d98002 0xabc11682550ada) (w 0x31406980f9057e 0x69c0ac8174818b 0x2e4062875b0012 0x24c01b806300be)) (q (w 0x162c2c2880d012a 0x165417782e90ffa 0x4bc2a885910b26 0x1ab40698367075a) (w 0x1e4c3ce81390d96 0xb3c06c87690e2e 0xa7c28f82690066 0x249a019c55f0002))) (q (q (w 0x14f422a805f93f2 0x75c22282e50576 0x291c166805101c6 0xa7c00487790056) (w 0xae2af81390002 0x77400b8a0708b9 0x414f8155148e 0x108c2f440b98402)) (q (w 0x1bec12982590ade 0xdc03080b9019a 0x25404980150606 0x26e42ca8585101a) (w 0x1a744688b2306ce 0x1d2c3b686f90d76 0x44c019802b0402 0x200ac1390002)))) (q (q (q (w 0x5406a402b81aa 0xcc2af87790002 0x291c5db40158136 0xaa019c001053e) (w 0x4e41b540c5819a 0x2a9c201812081b3 0x2bc00b870104b2 0xa7c09c80c5010a)) (q (w 0x36401980af8002 0x414f80f081b3 0x406c854681c7 0x2dc5ad40d98abe) (w 0x5406c80090066 0x162200ac001053e 0x24c129803700c2 0x2e41008119012a))) (q (q (w 0x314000829f059a 0x1a9c2ca8585101a 0x26142ce80910d8a 0x1e34000851f0272) (w 0x5407285410e16 0x4bc067812c8067 0x1d8c28f85630d8a 0x16e42ba85410e16)) (q (w 0x564029801703de 0x80400a80e50012 0x414f8033059a 0x1e4496812c8067) (w 0x7ba01bc1390d4e 0x14c0ac801716ee 0x14e000829f0012 0x25404982f113f9)))))) (q (q (q (q (q (w 0x5e411b82010f2e 0x20c45b381f7059a 0x1e343b1811904a6 0xd0c2c286c50e16) (w 0x1d545d081c907fe 0x16443fe880d00a6 0x16543f9829f0f56 0x1a9c03c8113006e)) (q (w 0x5401980910272 0x82c0ba40618002 0x56403080d50402 0x203402987550392) (w 0x1a9c03c80370b2a 0x401987ab0272 0x42a380150226 0x1ba42af86e2802b))) (q (q (w 0x144c2568b708067 0x1b62029c001053e 0x4640b986df007e 0x1ba4029869100f2) (w 0x4e42af8015026e 0x34c36c403f8136 0xb3400b820115aa 0x4dc357803f148e)) (q (w 0x56400a8001053e 0x5404d8b9b0136 0xb345af8a06807f 0x54452383391492) (w 0x417b829f02aa 0x1b6417680a480a7 0x38c057836705fa 0x14c18b86e30d22)))) (q (q (q (w 0xbdc51d8015060e 0xa7c01f82850196 0xc1c019403f8002 0x560008015007e) (w 0xa1201fc3ff0135 0x1f0c2168159047a 0xbb43eb88f90aea 0x21ac09b8001053e)) (q (w 0x26c09b8139002a 0xa7c01f853d087e 0x4dc468403f8002 0xb1c143406192da) (w 0x2be35680f9014b 0xfc14f80610d22 0x5404d8139026e 0x2064472403f8002))) (q (q (w 0x1d4403c811d0e96 0x26c09c803f0d36 0x1eac4ea80a4807f 0xfc030c6e30eaa) (w 0x4dc00a8001053e 0xa7c030403f8136 0x26c09b8001002a 0x29657c896680c3)) (q (w 0x143c21f83ff147d 0xeb41b38015002e 0xfc000829f00c2 0xa7c03c80a50136) (w 0xfe01f80150002 0xfc34880af0d35 0x4e40008015053e 0x1a7201fc09b026e))))) (q (q (q (q (w 0x21434780150c16 0xfc00481790d2e 0x26c09c8001053e 0x2a8441c811880c3) (w 0x14e451f83a316ce 0xa7c004817902e6 0x130c01b40a58002 0x16e42d885750ca6)) (q (w 0x56409b801503de 0x214052843f00c2 0xfc0048179002e 0x26c09c8001053e) (w 0x9ba01bc02b0402 0xdc01f800102ee 0x4645238182806f 0xa7c00c80cd04b2))) (q (q (w 0x17c15d40198002 0x144c08c8b1d148e 0x640048951032a 0xdc183829f0056) (w 0x2d7c05940198002 0x151c0ca81790272 0xdc000829f0012 0x5441340098032)) (q (w 0x560ac80170402 0x28ec02983170449 0x240668001002a 0x144c1e24015806e) (w 0x5452380e30232 0x414f8009019a 0x2600080d5006e 0x270a00ac5f90085)))) (q (q (q (w 0x9c00040198272 0x2472000c0090136 0x15c3cc40098702 0xde090866c8057) (w 0x1f8a015c02b1415 0xfe50a800d08a6 0x27dc0938adf0a39 0x345c581b90222)) (q (w 0x257a01fc413007e 0x6e40934043895e 0x2adc5b1812c80a7 0x1c005808880bf) (w 0x26e07d86d280c3 0x1d02052ca450f0d 0x8ea057c6c509ca 0x1f6402f40b384aa))) (q (q (w 0x13440ce84cc80bf 0x155c27388e6816f 0x3163db812e8173 0x121202fc08500bd) (w 0x101a065c47d1642 0x35c36040cd9322 0x401140cf8e7a 0x3661b387f881ab)) (q (w 0x38e28489470ded 0x1d0439e8a1f0e89 0x3be46e898081cb 0x1b4c34c871f0e7d) (w 0xfa451c40f18e82 0x14c4167411387da 0x23bc0ee83fb0aaa 0x86c3e68b808233))))))) (q (q (q (q (q (q (w 0x1b9407e83d30c3a 0x12041e140fd8f06 0x86c07e86a9063a 0x75c100820b0e5a) (w 0x23bc1f8878307ae 0xcb207ec1dd140e 0x75c07e87570002 0x96a07ec1dd140e)) (q (w 0x185c43d84dd0812 0x1ce208ec38109fe 0x47608e812790b6 0x35c119887f1305) (w 0x4c635786db0da6 0x1d0434c807b1709 0x1fcc43d89830e7a 0xe0427f86190c2e))) (q (q (w 0x2d2c06c869e828b 0x5143c0877d0e72 0x14dc27a8131023a 0x5441008289002e) (w 0x46447783f107ae 0x82c10d865b0002 0x36607e81190a7a 0xcb208cc32d0da9)) (q (w 0x4760ee8a0703ae 0x5c07d80770c29 0xf5c10d820b0d36 0x281c08c8381023a) (w 0x75c47783f103ba 0xcb43a641198002 0x3f406c80010232 0x3540ee8a0703ae)))) (q (q (q (w 0x220c58e82ba81b3 0x3cc07d81070daa 0x22545b140fd8336 0xb4406c88c68233) (w 0x2d2208ec00102aa 0x4c6000812307ae 0xbbc1e982e90139 0xefc2c8891b1096)) (q (w 0x1c3c3a186c70b32 0xf5c09883810f1e 0x2f5a04ec0010046 0xf5c04e87ad0012) (w 0x3f415180010046 0xfc41fd82d1059e 0x13c41bc81308013 0xb441f880fd0012))) (q (q (w 0xfec167826304ba 0xde40e2806a8013 0x401184f102da 0x2f2c10b80ba813b) (w 0x1d3415c80f3031a 0x1af404e8783024e 0x2436d87390f0a 0xa24151825d04c6)) (q (w 0x48c01182d1059e 0x261f883fb0002 0x1bfc04ec8c1118d 0x27459740bb8002) (w 0xfdc08e80090002 0x404e40fd87f6 0x2761fd83f70012 0x2dbc2d7834913b9))))) (q (q (q (q (w 0x2405d80fd013a 0x40118123023a 0x261fb83fb07ae 0x31204ec50511ad) (w 0x215c06a40bb911a 0x1e14176892a818b 0x21444440fd8efa 0x257434c411d80de)) (q (w 0x24643eb80e10aea 0x84450e82cc824f 0x40ee87d28263 0x2f220a2c0090ab2) (w 0x5c5e5800f08a2 0x2e1a098c1311232 0x7f400b805f08c2 0xc6c17382fb0042))) (q (q (w 0x4c424e826105ca 0x16442ca86410fe6 0x65c0d0806b09a6 0x100409c83ff033e) (w 0x46416882cd0246 0x156424380010a16 0x22c42828145165e 0x5845e840218012)) (q (w 0x4c413080e500be 0x48c320857315aa 0x21400e85910b2a 0x6540cd8017059e) (w 0x8410082110442 0x15642438145165e 0x24458811901aa 0x2ba010c0010a0a)))) (q (q (q (w 0x1e45c289cb08c2 0x2be5e887d680bf 0x1a3c34d8bbf0d3d 0xbb402f8be70906) (w 0xb9c3ed405f815e 0xd742008b8705a6 0x2be11085e708a6 0x155a072c2ed17cd)) (q (w 0x124a010c0090042 0x4c62c9857111da 0x4c439c81710e89 0x58e2c988170002) (w 0xb9c22981590875 0xa440648b43159e 0x1e0c3a187ad077e 0x164c2b8881702c6))) (q (q (w 0x4a2064c0011206 0x1640f383d506a6 0x1b9c369838102c6 0x406486db0dca) (w 0x326098806a80b3 0x35402c86b70d8e 0x409180210232 0xd4c08440598cb6)) (q (w 0x1ccc1c086eb1236 0x1d343ab86d5147a 0x35432d80590d72 0x16601081190002) (w 0xed41768ad30ea1 0x205c007868b0766 0x26041c08593018a 0x1ae43a687570daa)))))) (q (q (q (q (q (w 0x48c06a80210232 0x1cf2062c0590002 0x1ac569813101ca 0x354507813907fe) (w 0x39600081230232 0x1b9c36982331261 0x3940b18b75022a 0x396000812301aa)) (q (w 0x4e41ff8ad30719 0x24642b087ad141e 0x58e00081230f4e 0x58c07280c90d6d) (w 0x40918059018a 0x10ea02cc0210232 0x23fc02f846110c2 0x16543f9857501aa))) (q (q (w 0x21400081230252 0x4640008123139a 0x6540cd819d002e 0x164108821f0442) (w 0x81c4b5867c80b3 0x16a437f405f8702 0x4c43c283b501b2 0x1af448181e71036)) (q (w 0x24176805f0db6 0x48c02c80d50232 0x19f202fc2330002 0x217c3be828311ba) (w 0x20c44840c58d82 0x4241ef83bd00fe 0xc8c49d881b12e2 0x1e0c3c7870f0dca)))) (q (q (q (w 0x464176805f0d8e 0x409180d50042 0x8cc191878280bf 0x1ff43f982b31596) (w 0x6bc09485910b2a 0xb9c3408017010a 0x2bc44f5843d000a 0x46406a805f018a)) (q (w 0x8420c80010246 0x213402783b280bf 0x8cc1c08593102e 0x1b0c3d0877f0506) (w 0x48c06a811900be 0x13e01084190002 0x1ce436980ef008d 0x406a804f0d6e))) (q (q (w 0x32027c0210232 0xebc339867b0b52 0x26041c08593102e 0x1adc3a187390da6) (w 0x223c3e4898280bf 0x1f5c2b087ac818b 0x127c3d3800d0a26 0x3142ac8557092e)) (q (w 0x32064c5910aea 0x155c3c2849f0a26 0x1e0c24982910ab2 0x13c02f80c90d7a) (w 0x16401080d50012 0x48c03585930ae2 0x19ec3a9404f8002 0x4242d4832313ba))))) (q (q (q (q (w 0x1ccc0b883810eb2 0x1ae43a687570daa 0x1ac2c98817009e 0x16401080d50012) (w 0x2a12027c0010246 0x1d4c417867b0a26 0xa2414883230eb2 0x1ccc1c08bc50212)) (q (w 0x1ae43a687570daa 0x35401081190012 0x564000812300b2 0x170413b40d9809e) (w 0x1aa2062c233018a 0x196c3d3871f14fe 0xa2414887a10f5a 0x1b944818bc50192))) (q (q (w 0x46400480c50d8e 0x48c02c80d50042 0x36402781590002 0x3264108902818b) (w 0x8406286db0f06 0x13c0ac80010246 0x2374023404f81b2 0x13c369805f1206)) (q (w 0x8402c812301b2 0x35400480010232 0x11e206871c8043 0x22dc027c001118d) (w 0x16600488b1026e 0xa8c00684c9080d 0x15642ab819b0a66 0x145c09b82d1059e)))) (q (q (q (w 0x98c027405f8012 0x4dc167805f0aae 0x1ce2010c0210012 0x293400b405f942e) (w 0x27604e8b4e818b 0x31206cc0371681 0x15d44378ad900de 0xa9408640c58fae)) (q (w 0x242d480d901cb 0x176c01540ef8042 0x426000824e8057 0x1ea2086c0210012) (w 0x118404080a30412 0x25f42ad84831796 0x5c09c8123010a 0x69400080a70046))) (q (q (w 0x2406c802b021a 0x892015c0ef0042 0x70416682cf0272 0x4842ab82b704c6) (w 0x84004802b02a6 0x3f4431877e8057 0x29c2051c76b0f06 0x4545e5846100f2)) (q (w 0x2b8c48c84831792 0xae4473812301e6 0xd3409082650ff6 0x155c2ac84050cee) (w 0x84004802b0002 0x2824153402b81de 0x210410b806104c6 0x44738b3d15c6)))))))) (q (q (q (q (q (q (q (w 0xb342008998821b 0x48411080a7022b 0x13201bc009006e 0x239c000810d0cc6) (w 0x1a340108109006e 0x242ab80ef0056 0xae004802b1442 0xb3201bc1a10875)) (q (w 0x5c10888f3032e 0x1c12026c06f010a 0x23cc2d2822700c2 0xb34144819711d6) (w 0x364571821100b2 0x8401585570a1a 0x401180e10012 0x18610f828e80b3))) (q (q (w 0x2b1c0b08bcf0fad 0x10dc00e8ad50aea 0x6741108195059e 0x8c07082010336) (w 0xa2447541098002 0x5c1138109059a 0x13402c80b911ce 0x155c28680d901de)) (q (w 0x38400480210056 0xfca026c0010046 0x13a02cc4a30442 0x155c28680ef026e) (w 0x3c2027c0090056 0x1564026873900b2 0x36403080010a16 0x8401585570a1a)))) (q (q (q (w 0x47a026c04f0012 0x1a64369874101f6 0x139c5d740598e72 0x2b045cb40b9856e) (w 0x6fc1008161059a 0x402c80e10102 0x21405c81a508f2 0x13451083d1002e)) (q (w 0x40118061009e 0x143406c855901de 0x24010802b0aae 0xadc27389648057) (w 0x101445b8144809b 0x156433d8a7b00a2 0x4010802b0012 0x8601380328013))) (q (q (w 0xae1798165085d 0xae415d8241014d 0x146317853a809f 0x1663a9840b0ea1) (w 0xb92030c4f517b9 0x1e7205cc727061a 0x36623983130912 0x1dec3c78a7d0ed9)) (q (w 0x1b22077c4210836 0x1ddc3d68785152a 0x42630783ae81e3 0x236c57f80bd130d) (w 0x68c23340bd848e 0xf742cb410d8632 0x4460888a64823f 0x5640d289c71625))))) (q (q (q (q (w 0x2a1454089a68243 0x18a427d80468263 0xc94191856b1116 0x51601a8a60808f) (w 0x4fc0a18a6d0e0d 0x4dc0ea86e682a7 0xa2414682cf058a 0xacc0e786c91142)) (q (w 0x16443fe888f114e 0x1e4438981070fbe 0x4720b1c23304a6 0x5963888a030402) (w 0xf2435a83d91459 0xbbc17681570c52 0x5a63c787650e1e 0xd6c1bd83830b55))) (q (q (w 0xd7c1b181690c76 0x25c5e181a502ca 0x1d9438787750646 0x186c2fd84890f1e) (w 0x7dc47c88930fae 0x4420b4c7af0f4e 0x3442dd41118382 0x1d0c3e789cc82d7)) (q (w 0xa4440e416d8002 0x29a0bac0d10506 0x5b439640a781fe 0x5b400481f682db) (w 0x246405483d482db 0x2a63eb861b0202 0x64c18485250c79 0x18a4175815682ef)))) (q (q (q (w 0x1d42b2856b106a 0x2804354839100e2 0xd741bb88b91406 0x1c63c787650e1e) (w 0x1d61c180db0969 0x1aa4403807901cd 0x134405b8219163a 0x29b4243848f00e2)) (q (w 0x7043d08169012e 0x1dd43d7816d034a 0x15d447c88930fe6 0x3cc00481f70fae) (w 0x1e0c08387570202 0x3cc08387570576 0x1f5c2ba8b7d0f06 0x1c600481f70eea))) (q (q (w 0x213a05bc5f91401 0x1052073c8b70226 0x141404e805107ea 0x14658b800101ce) (w 0x1a6204ec9ed00e1 0x35c3a040e780f2 0x409141138d8a 0x1af41df878482d3)) (q (w 0x5b61d883b30702 0x56c567818f03dd 0x165440685930ae2 0x41c042853e82f3) (w 0x8c091838105da 0x1dfc5d887950002 0x196c00884d50832 0x6063cf800103c6)))))) (q (q (q (q (q (w 0x2d520c1c82304e9 0x60444b855d0012 0x1b0a0c0c1e30ea6 0x2ca411380f302ea) (w 0x1cfc2a082b70576 0x294416741758002 0x1e8c01387b50313 0x6040ba87a50aba)) (q (w 0x1e920bac1a50f3e 0x5d60ba855f0012 0x27a20c0ca0d072d 0x1f0c2e8418d8342) (w 0x64e13a818f8b8a 0x20041f1837d0731 0x2543f580e90072 0x1e340d48583028a))) (q (q (w 0xb4a074c07b0ec6 0x6020a2c221031a 0x35c0c941818f6a 0x17b4359840b02c2) (w 0x414482a30da2 0x2ec400887b5059e 0x60400884d50832 0x6940f18001028a)) (q (w 0x8c3da800902ea 0x157c35341458002 0x8ac3f541818d5a 0x9cc0ad815f046a) (w 0x157c3a0418d84ea 0x171a0c9c0010e8e 0x35c0cbc273103e 0xa240c980d50d96)))) (q (q (q (w 0x44c0cb419b859e 0x89c0cd855f0d8a 0xaec15b828901e6 0x51406a8193059e) (w 0x51600481a50002 0xac179801f0c69 0x1fac34d8073006a 0xa2c14682350032)) (q (w 0x63c13a82770512 0x6bc3a4874f01ae 0x3b400886b902c2 0x16401181af0ea2) (w 0x4426a84191762 0x2d54076855f0eaa 0x400481451576 0x660ba81af03c6))) (q (q (w 0x7e0d2888113b1 0x24c075806301d1 0x14ec10084f5012a 0x7c144828b059a) (w 0x163c2c2802302f2 0x22a4068812f0b2a 0x42af86c50122 0x46c03183e48057)) (q (w 0xb2408b838306fa 0x175406180f50162 0x5342c487eb0bc2 0x4fc00f828b04d6) (w 0x56c2c981a9035e 0x4bc2c8858d02be 0x8c01ac07701a2 0x82406880770b6e))))) (q (q (q (q (w 0x1e4c3b487ab0d96 0x6040c980010056 0x1e342af87928057 0x1fac01c88e280b3) (w 0x2441458095029a 0xe60d4813f0d8a 0xe42af80350d95 0x11142db833102be)) (q (w 0x7c14482cd0402 0x205c2c28503075e 0x4bc2c9859502f2 0xed402c819300ee) (w 0xac09180010046 0x2b0a00fc1810002 0x1dc3d5879d0412 0x2400f80208057))) (q (q (w 0x6409c813702ea 0x7c0048bb2803f 0xda41d383c8803f 0x45c08d8063072a) (w 0x30c07a80b10592 0x5342c487eb0baa 0x6bc09f88a10516 0x56c2c9855f0352)) (q (w 0x16442c685b702be 0x34409785950b0a 0x2e74222403580ee 0x6340388051076a) (w 0x162c2b8803504d6 0x1dc09785b70b26 0x1a6c4b98b5501a2 0x4e42af86b90daa)))) (q (q (q (w 0x1d24599800f026e 0x400f8abb0e9e 0x5d40d881af027e 0x24076400f8032) (w 0x640ba81af004e 0x2204450401f801e 0x1dc00f81a5006b 0x2b1c5d482768073)) (q (w 0x19743118b5d082a 0x164c2b881a50002 0x7c4c68077025e 0xe140114051801e) (w 0x1fac06180f50162 0x8042db815f04d6 0x1b9c0288071059a 0x4bc2c98001026e))) (q (q (w 0xa24148801900ee 0xe414681750516 0x1442a0859c80a3 0x162400782910962) (w 0x4fc0ba81a90516 0x640138039051a 0xb5c5654039801e 0x1462ca87f305aa)) (q (w 0x1e4201ac2910069 0x69401c8035004e 0x1dc0978051001e 0x6201ac01f0032) (w 0x1b2201cc00f004e 0x24028c6cb0aba 0x51a01ac0350072 0x9cc14482cd0446))))))) (q (q (q (q (q (q (w 0x3cc09585930ae2 0xadc15d865b044e 0x4e4013834a8073 0x69400f80350072) (w 0x1d1a00fc00f0032 0x9c3a2855d0012 0x48c00f40358002 0x400c800f006a)) (q (w 0x2ec42e185ec801f 0x9745298a81072e 0x3c0f180010512 0x8741108201044e) (w 0x1d1c2ae87448033 0xd2c2dd80d1003f 0xd6000802700a2 0x88c0048019059e))) (q (q (w 0x1b2a00cc201001e 0x15c458d40398abe 0x403b81ed0b6a 0x28410d818100c7) (w 0x80411382cf0512 0x1ce00c800f0326 0x604049c1230b75 0x3c00080730272)) (q (w 0x6600480190402 0x1dc10488a10d89 0x228400f406380c6 0x41a5805100ee) (w 0x18c0c040738272 0x4e403980270326 0xb44166828900c7 0x2400c8227001e)))) (q (q (q (w 0x25cc0fa87aa8033 0x1ce0c080810412 0x2063ce855f0f2d 0x24a04ac0770301) (w 0x400f40938002 0x58403b8bcc803f 0x9c028801f0696 0x1e742ae879a8163)) (q (w 0x4e401380b10187 0x3a60078b5d05a2 0x15743c985210f49 0x3c0768b310466) (w 0x239c075c141003e 0x80c00c81e3090e 0x164432087fd040a 0x1dc00f80d1025e))) (q (q (w 0x3ac2ae80c681eb 0xd741ab88e71662 0x19043f980f509a2 0x4bc2c885950ffa) (w 0x94c03b80d10282 0xa9c101820500c6 0x21e41a580b1003e 0x9c02880350512)) (q (w 0xb4416681370272 0x6400781e30002 0x17b2031c0e90962 0xd410e822101fe) (w 0x3c03182230402 0x4426a84191762 0x294a03bc1e30002 0xd403b816101fe))))) (q (q (q (q (w 0x3c03182230402 0x29b437f40b18002 0x1904008840b01fe 0x62403b81eb0b66) (w 0xd410e82210162 0x3c03182230402 0x1e942ae87a280ef 0x640f188e68163)) (q (w 0x1c200cc063043a 0x38409440c789e6 0x8c165801f020e 0x1ec0f685b90aea) (w 0xd2c00782010002 0x6407680630446 0x407b401980ee 0x66004801880c7))) (q (q (w 0x31a03bc55f0f01 0x3a61bc840909b6 0x408980d70071 0x3e45e340398326) (w 0x24c10482b481d7 0x4e409b8181001e 0xb44049c0190012 0x86c05082ce81eb)) (q (w 0x6040b586ca81ef 0x240c9800f01ee 0x3d410080930032 0x6040b586c48227) (w 0x3c089855f01ee 0x24c00c80090326 0x1d6a007c0f50402 0x1e1a00cc7550abe)))) (q (q (q (w 0x494168407780ee 0x2194159831d034a 0x186c3fe81070466 0x28413985c70b82) (w 0x3c11982cf0512 0x242049c0390326 0x17404087f906ce 0xb4403d820103ba)) (q (w 0x3c0f18b530302 0xc9402540f58326 0x8a443688c510e6 0x5e409e815f0462) (w 0x2f8c4288ab30b2a 0x64c0c0807b025a 0x12e019807700b2 0x73408380f511a6))) (q (q (w 0x1c415482890142 0x24e16780770126 0x416780a707f1 0x17140b0880e81eb) (w 0x1ec42382730102 0xadc0c081dd044e 0x80407b82890142 0x3d416882cf014e)) (q (w 0x8c01c80930032 0x2400780010326 0x87424d83468073 0x1ec07f800c80f7) (w 0x4426a8bc1001e 0x216201cc0390023 0xe4008807b8012 0x44013807a8023)))))) (q (q (q (q (q (w 0x1cc09082768073 0x1241ab4073801e 0xc042078233036a 0x15bc2d6862b0c7e) (w 0x9dc13a82550b0e 0x80c2b888b50fe6 0x16543858091040a 0x157c2db81bf0b26)) (q (w 0x3440158161025e 0x1640c080950102 0x262a015c00f08d2 0xc94115823505de) (w 0x21943e2808b09ba 0x3403881cd0702 0x115417283870a0e 0x64c1e2853d09ea))) (q (q (w 0x1dc07d83ff15a6 0x223c42581370066 0x9c004801d0b22 0x62024c0010046) (w 0x734113804b02ce 0x3c14480a113b2 0x64c00080230072 0x1dc07d8139012a)) (q (w 0x9c00481370066 0x174166404b8022 0x55425088390a36 0x176171800f03c6) (w 0x1ca03bc2250599 0x89c27388470376 0x554250805d0a36 0xf1402482e300ee)))) (q (q (q (w 0x5e42c985710096 0xcc015801d15a6 0x8c0918193012a 0x9c01c800907fe) (w 0x147c0088139026e 0x4600781e30002 0x16c0b884e30eb1 0xd1424080710812)) (q (w 0x80401a81a50b9e 0x7c007849909a2 0x4dc09c80510596 0x205c2c8888f0802) (w 0x4011801d0b26 0x9e0048bb3010a 0x341cf825d0599 0x257c24d8a37098e))) (q (q (w 0x78c000841304b6 0x1524373402b801e 0xd61c0819102e2 0x2ecc05780270055) (w 0x8c00e85950fe6 0x9e00480850002 0x2b1c41981771789 0x15241e9837b063e)) (q (w 0x1e443738a8b01f6 0xb2c00f80010f62 0x117c0618bb30962 0x1c401380c315fa) (w 0x205c45a8503006a 0xd2c2c885931096 0x14409c8137003a 0x7c00081230046))))) (q (q (q (q (w 0x4400480850596 0xa441df8182803b 0x110a013c55d0d96 0x7bc4e58afd0402) (w 0x183441487f30f86 0x113201ac1610c22 0x16845098637030e 0x102420784ed09e6)) (q (w 0xc741ae803109aa 0x2b344e585d115fa 0xef401e85fd0c6a 0xd41d983b106f2) (w 0x58417680270d92 0x12c400f800f08d2 0x332013c0851766 0x2bc015836f0932))) (q (q (w 0x8c1da803d0bfa 0xc600784130002 0xac1bc82e31375 0x17f430880af075e) (w 0x245d980010046 0x17240f4402b801e 0xc401540359052 0x21400f8bb3006a)) (q (w 0x99c57f402b8012 0x374002800710ba 0x30c209802b02b2 0x40918023004e) (w 0x24028801d001e 0x5ac1a540278022 0x7c5d982010446 0x5b2015c1a505a2)))) (q (q (q (w 0x10ec2fb82e7102e 0x48c0118453015e 0x9c0388bb30002 0x7c0b080c302b2) (w 0xb3a018c0090022 0x58a01ac001054e 0xd450680ed134a 0x11a40b0802b0062)) (q (w 0x74042801f001e 0x9c038838100a2 0x8c00880090596 0x2b5c168400f8002) (w 0x4091801d001e 0x15c44768274801f 0x422008c12f0b26 0x85c08a401d86f2))) (q (q (w 0x2400780171766 0x5c5848bb2804f 0x9c015c009001e 0x2ecc10b8062804f) (w 0x9c00780170012 0x11e427780708063 0x2c7c07681cb0926 0x9d40ac81f904c6)) (q (w 0x15c401888410512 0xd2c03c812f0b26 0xac00f8ab90272 0x5c0048bb3042e) (w 0x102421e4035801e 0x70423280b108e2 0x6940448029006a 0x5640fc81fd00aa))))))))) (q (q (q (q (q (q (q (q (w 0x554420828904ea 0x2ecc10b84870062 0x1904013800f002e 0x4bc2c985710b22) (w 0x2ae409c834b00f2 0xd3c0158009003e 0x3c00b8bb3042e 0xfaa00fc02b0012)) (q (w 0x42013c01f001e 0x2ae40ac81fb00de 0x3c00b81f90326 0x62008c009004e) (w 0x4dc06080210192 0xb3c0388ab90057 0x64c00f80010c92 0x24105808d0142))) (q (q (w 0x5c0088211004e 0xac00b4031801e 0x40918193001e 0xb3c0048027003e) (w 0x5c008820b0142 0xae0048027001e 0xf04015814b00e1 0x3c00b82110416)) (q (w 0x56401884310022 0x3240c9402b803e 0x62018c009004e 0x4dc01080311202) (w 0x14ec03882cf1572 0x64c0ac802b162e 0x24105808d0142 0x5c0088211004e)))) (q (q (q (w 0xb3a015c01f001e 0x82c05080010182 0x5c00880270012 0x9201ac01f001e) (w 0xb1433282c108da 0x229c15982c30ade 0x7c28f80f903aa 0x82c046825300b2)) (q (w 0x6411984230422 0x21640c98071006a 0x3c00b8011042a 0xe609e8009004e) (w 0x2410580a11609 0x3c00b8011004e 0x9dc0c58038807b 0x15c4447823311d6))) (q (q (w 0x2c8c2c887fd0b26 0x64c01581ff00de 0xd400c803d0066 0x5c004802700e2) (w 0x9c0c98ab9001e 0x2842f1402b8012 0x82c046801f0a12 0x3c00b80110422)) (q (w 0xae00480270056 0x7c32488e9162d 0x9c004820b011a 0x3c00b80110422) (w 0x7545c740358056 0x216416780c10032 0x64c00f8001076a 0xf4019820b0142))))) (q (q (q (q (w 0x3c00b8011042a 0x1c40158009004e 0x14f400f4039806a 0x5c008820b0142) (w 0xe40048027001e 0x102c23f87a48093 0xb0c2b786650582 0x5743fe888f114e)) (q (w 0xc40ea8591027a 0x147c119890301f2 0x2341298059003e 0x1c4040803d0066) (w 0xb7c2578035082e 0xac108804908c6 0x3c00b80110416 0x9c0c98ab910b2))) (q (q (w 0x2a6400c402b8012 0x234050801f0056 0x84401c80090416 0x9c00780170022) (w 0x8cc07589028023 0x62015c011034a 0x2c5c038802b0182 0x2a4c00082cd163a)) (q (w 0x29c55c81370042 0x3c00b801f0022 0x92015c0090326 0xac41638009014a) (w 0x2ae448185910ffa 0x6407c81a50326 0x6e409b8021036e 0x29c09c802b0142)))) (q (q (q (w 0x5c00f80090022 0x29a007c027001e 0x3c008801f07fe 0x1e12008c55b001f) (w 0x6600787a312c2 0x4c200fc00f10dd 0x522010c6591166 0xd7420383d700c2)) (q (w 0x25c20481a502ca 0x224c3f984891786 0x7ea012c00f11f2 0x15c3e3895f098e) (w 0x53c17082e30386 0xfc12f82430cce 0x374219816f0826 0x104c58c8042804f))) (q (q (w 0x21242298b2e8057 0x2a12018c4130c4a 0x23cc534882d141e 0x108420f82488067) (w 0x8340ef4035801e 0x3c3e540398426 0xfe0dd804c807b 0xca021c00f1399)) (q (w 0x10040218017037a 0xce00780010246 0x1c6437f813b1455 0x1260078009001a) (w 0x1eaa025c00f0fad 0x136007879f013e 0xb3a019c2a30065 0x1c32019c0330802)))))) (q (q (q (q (q (w 0x14607089ad01ce 0x156209818511f5 0x15d4093851500bd 0x35403c800f0fae) (w 0x15dc34c40578002 0x15d402b869f0d36 0x3c06a80010fae 0x166012807080af)) (q (w 0x8c20083fd0276 0x2834534405b801e 0x16c35281c106a2 0x21400b8b090d4e) (w 0x1ab402b840100de 0xeba02bc69f0012 0x176080888b076e 0x42c17482ef079a))) (q (q (w 0x17ec02b835906ae 0xd7440187d7102e 0x1a4c35080330d56 0x8c34c80e10d3e) (w 0x10045844057801e 0x18600789a080bf 0x17ec1ac899d06ad 0x1cec45c87d70722)) (q (w 0x36c07080df0dde 0x4a2031c00f06ba 0x15d444580b50156 0x1f5c1c88071151e) (w 0x1cf444888b900aa 0x184377873b0e8e 0xba4031837306ba 0xc7c192802305de)))) (q (q (q (w 0x4f44424055801e 0x22e2039c13f0282 0xd43c940778722 0x4041e580771116) (w 0x3c17782e90216 0xd5c031805500e6 0xd7401187d70bf6 0xd5c1e683b3001e)) (q (w 0x205c2ba85fb0252 0x5c03188030fae 0xcc02b807900be 0x3c004835d0046) (w 0x15600787f4806b 0x17e00489bf0055 0x18e00786ed00ad 0xc74023805f00e1))) (q (q (w 0xd5c17382e90756 0x1d1c3eb85fb06b2 0x33c377873b0e6a 0x18c06d80e101be) (w 0x15c03c8061006a 0x241ae80230066 0x224402e4035801e 0xc9418f81290f16)) (q (w 0x280c0a982e905de 0x224c1ac835700a2 0x23e440b85750bf6 0xd400c88030fae) (w 0x1e4019802306ba 0x7a00cc00f00ae 0x15c03c8019135a 0x1ad403a40198002))))) (q (q (q (q (w 0x25c20786290ad6 0x1fc041811d034a 0xd600782db0286 0xc741a0892304e1) (w 0xd740048357002a 0x11e007801906ee 0x9c43cb85bd0f3d 0xd4100820d0982)) (q (w 0x205c2bc865306ba 0x5c30d85751006 0x1f5c2fd8047010a 0x3c004801906ee) (w 0x1e740128796806b 0xff41ae80090b7a 0x3c00c83770802 0x146533879e804b))) (q (q (w 0xd61a084870069 0x10fc21a802500a2 0x135400c83770066 0xd626a803480af) (w 0xbb445a857d0859 0x1e7c3ca8803007a 0xd740128035002a 0x3c02b801906ee)) (q (w 0x5c0428054802b 0x1f1c0cc82e711c2 0xd7400a843508ce 0x641bb83750066) (w 0x544138877e802b 0xd7421f84671272 0x243c383750066 0xd600c83770f02)))) (q (q (q (w 0x5442f9831d0195 0xd04138848702aa 0xbb422089390efe 0x1e0401a84350efa) (w 0x2400a87850f0e 0x641bb803306ba 0x4744d94015801e 0x5440ec81dd0196)) (q (w 0x241a0827102aa 0x15600c837706ba 0x10d40238085173d 0xcc2008151062a) (w 0x641bb87d70bf6 0x295c3ca4057801e 0xc8c06c405d80a2 0x15f401e405f801e))) (q (q (w 0x28c02f805100ba 0x22d4019835d008e 0x13447c88931006 0x1c43eb85fb00aa) (w 0x3c004801906ee 0x1b4470806680a3 0xa40ce809910fa 0x119c086841105f2)) (q (w 0x69402884350f8e 0xdd41bb80330802 0x1f5c2fd80550032 0x4741ac4029801e) (w 0x1f1c23382e7033a 0xdd4019835d086a 0x299a02ec01906ee 0x804260803d08d6))))))) (q (q (q (q (q (q (w 0x1740238051023a 0x15402680570052 0x15e43eb86530bf6 0xd74004801500e2) (w 0x3c00c83770066 0x13dc38e401581aa 0x1b0a014c00f0702 0x89c000873f1262)) (q (w 0xdc40148071073e 0xcc3bf87a30f4a 0x2406a80150032 0xa4038403d801e) (w 0x10d4012879b0f3a 0x5c08e8213062a 0x280c5368085034a 0xddc019835d0b7a))) (q (q (w 0x224c06a80150032 0x15401e800911f2 0x10d407e4025801e 0x22d40128781006a) (w 0x641bb80331006 0x17e400780d5002a 0x3f43b54015801e 0xcd419b8248804b)) (q (w 0x20c2b685ef138a 0x17ec1aa8359008a 0x214a01ac00f0fae 0x95420e84c10402) (w 0xd41d488df0512 0x1c7426f89b1070a 0x94209807109ee 0x194c33488b510f6)))) (q (q (q (w 0x1e1c3c085791006 0x1dac3c2875f0dfa 0x541b883910812 0xd74019801906ee) (w 0x9600784690012 0xd6082832507a9 0x19201ec10100e9 0xcfc26080fb03a6)) (q (w 0xf7424883d30a9e 0x15b400185970b02 0xf4445835700fe 0x104c3cb87030f12) (w 0x15d42fd861b00e2 0xa43298675102e 0x10242bc88030fae 0xbbc17482ed05aa))) (q (q (w 0x47c1e74003801e 0xf401a888b0ada 0x1f5c40b85750c36 0x104c03883811006) (w 0xc3c887130f36 0xb5417682e905de 0x2b8c00c4003801e 0x940018b87002e)) (q (w 0xddc00a83710722 0xd740198019011e 0x2e1c4cf83568007 0xe0414d4035810a) (w 0xc3d8841300e2 0x1f5c2fd8803102e 0x2400a80250066 0x9442144025801e))))) (q (q (q (q (w 0x1eac0128a5d0f3a 0x200c45a84090006 0xddc00a87d70bf6 0x3c00480330032) (w 0xa2405f400381aa 0x4c1dd888a804b 0xb9c17c83550d0a 0xeec2254013801e)) (q (w 0x12ec2948631030e 0x4c21d843f08ce 0x5c0128acf02b2 0x17ec30d803d006a) (w 0x19a42b888170aea 0x1c1c3c587610ca6 0x15e440187d70f46 0xe441ba805b0e7e))) (q (q (w 0xcc00c837706e2 0x54001841506ba 0x4e000800f01aa 0x6942cb811d0e11) (w 0x11c410083270642 0x15d4449844908de 0x23e449c84890e22 0x1d7c37e877f0fae)) (q (w 0x102400987850ef6 0x6400a83710722 0x354001835d0066 0x123c4e44013801e) (w 0xbbc2378357007a 0x17ec30d889305d2 0x2dc19188170aea 0x1e7c40187d711f2)))) (q (q (q (w 0x1e043b1870b0f1a 0xe4420480d50026 0x641bb801506e2 0x4e007800306ba) (w 0xf4237807f0915 0x224c17482ef1406 0x205c2ba85fb0c36 0x200c3eb88f9016e)) (q (w 0x1e1c3d587a5014a 0x1de43c987170ed2 0xe4420480030026 0x641bb801506e2) (w 0xe007800906ba 0x38a009c84700e1 0x90c03840158826 0x9627680708033))) (q (q (w 0x1c2019c4f100e1 0x3c49740358826 0x11e0078684808b 0x1c2026c9bb00e1) (w 0x3c2bc40518f76 0x15e00787c080ab 0x111a02dc00f1005 0xe7c038405d801e)) (q (w 0x186007891880bf 0x1c2031c00f10ad 0x179403840658cce 0x1b637b807080cf) (w 0x1c2039c90f00e1 0x2564038407591f6 0x1ee57f807080ef 0x2482040c68700e1)))))) (q (q (q (q (q (w 0x3c5dd4085801e 0x22e27480708113 0x1c2046cb2f00e1 0x43c038408f962e) (w 0x24e0078bbe8123 0x4ea04ac00f1249 0x19240384099801e 0x25e0078096813f)) (q (w 0x1c2050c2a100e1 0x38c038405380a6 0x13e02780708147 0x25fa052c00f0189) (w 0x2e403840a7801e 0x2be26a80ee8157 0x1c2058c4d501e1 0x3c05440b5817a))) (q (q (w 0x860108070801f 0x1c2013c02700e1 0xc4038402b8056 0xfe01f80708063) (w 0x16a00ac01500e1 0xca038c68b102e 0x198c00b40a9844e 0x12c2ba86b7111a)) (q (w 0x48c00f40b78046 0x2de05b869900f2 0x13a05cc11104b5 0x13d405440bd8266) (w 0x2fe482804a8153 0x182060c3b5008d 0x180c1c540c38232 0x25405f8393015a)))) (q (q (q (w 0x184020808305da 0x2ae405f40ad803e 0x31616c82d50eba 0x31606280010e69) (w 0x97c509803f0499 0xcbc018837e8193 0x19417082e300ce 0x66401a807b0192)) (q (w 0x2740bd817d00a2 0x1ea033c005000e 0xd4033806d0192 0x5f400380510332) (w 0x22c0134067813a 0x9e01a807700f6 0x5402f8afb0055 0x217400681f30032))) (q (q (w 0x244013800b00a6 0xd40bf80030012 0x19c04e80510332 0x127c026400d8002) (w 0x5cc13c8a1305ba 0xd1417289c70026 0x8405c4013806a 0x1dc004804d126a)) (q (w 0x2c03d838f0026 0xc2c187832f00ca 0xd14055808105ca 0x202009c00d006a) (w 0xb8400683451296 0x1d2009c0350026 0x28cc012804d0a5e 0x56004800d006a))))) (q (q (q (q (w 0xbc01685311469 0x1d401f80c7000e 0x2340328a3305f2 0x3401a80a3126a) (w 0x28cc0264007802a 0x257c16f8007800e 0x56004800d006a 0xd400a82e312bd)) (q (w 0xc40fe837e802b 0x144ca802f098e 0xb8400682f900ea 0x11ec00482e300e6) (w 0x1601a8013002a 0x1400480070019 0x2d400581c6800f 0x7cc509825b00f6))) (q (q (w 0x1cc4578065032a 0xd416f89c7061e 0x76423d8009001a 0x1c0028013002a) (w 0x1fc082812c800b 0x2b3c02080b2800f 0x17242cc851504ee 0x7f2005c0c50f9a)) (q (w 0x3144ba400d922a 0x166407987228027 0x101c00980c0802b 0x661eb83d907ba) (w 0x20d2012c0c50ad9 0x3142b24027818a 0xb606286b48057 0x6ca017c0c50205)))) (q (q (q (w 0x31403e4031818a 0xfe06280ac806b 0x112026c137009d 0x2ea027c0570152) (w 0x1c4002405181a6 0x11bc0e8803080a7 0x422018c32314da 0x29c022804b09b2)) (q (w 0x1e12022c29101ae 0xf741e74057810a 0x34402140138026 0x98c12e803280bf) (w 0x19608080608067 0x18402180f30c89 0xefc069805680cf 0x1b60b4808480af))) (q (q (w 0x2de406a80570d7a 0x4d400c83ce80af 0x2f5c3f0803d06a6 0x15d43c287b10e26) (w 0x66025861b0c1e 0xa401d80991381 0x1ac435e86cb005a 0xea400d8019077e)) (q (w 0x7c030816d0082 0x454b80230246 0x174307888f015e 0x6600480030096) (w 0x4a00dc0670091 0xf405f86f31116 0x186c30783810126 0x12c2ba88d90082)))))))) (q (q (q (q (w 0x25e2009c01f0106 0x1d3434f8493026a 0x1ac03c80b70026 0x17240258575003e) (w 0x17444780af0022 0x48c00486710046 0xee41de804b0aea 0x14ea009c0010046)) (q (w 0x8a014c8830966 0x1a400b403d80c6 0x1d1c128805f0036 0x10617380230012) (w 0x5c02880690f29 0x223400d803b0132 0xb9c025860f0aea 0x2fc0208381017e))) (q (q (w 0xee01480230702 0x1a7c05280390019 0x2f84472801b002e 0x7c037803b0e72) (w 0xa4011804b0aea 0xed4009803d01e6 0x3600081230032 0x3cc00b87230d85)) (q (w 0x18456c80990d72 0x1af436586b70aee 0x48c0258575001a 0x3600480010046) (w 0x694013848f012d 0x5415d802b0f46 0x3cc08280170106 0x194021801f0aea)))) (q (q (q (w 0x454b804b00c2 0x1e4438980d300ae 0xef41dc87850f62 0x4e00480d5077e) (w 0x5637e803f0ef9 0x1d6c3aa80590ea5 0xed41fd80850012 0x101c09b80c28033)) (q (w 0xed401080050032 0x1d5200cc0e50006 0x5641aa87b9006a 0x1a6c005888b004a) (w 0x1bc03c808305da 0x1d443998105002e 0x7c2fd86f30e9e 0x21403080650086))) (w 0x35400c804b0022 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,209),(2,15772475506),(3,19193880587),(4,253),(5,5050780560014211157016061267214358),(6,942169),(7,6107512851),(8,432),(9,16643727385),(10,1035890592498507798),(11,1425454),(14,1932160244524965910),(15,180238),(16,75264524642104469267742834),(17,1491030),(20,1121515067021893786),(22,1824007879146037254),(23,1842004685469474822),(24,7342497225312351914061631659786246),(25,115461137539186),(26,1837530777085706321),(27,1040440377990258854),(33,385046),(34,4464630028179209642009),(35,48384350666807),(37,428),(38,102814874550386),(39,63473070155292609173970966),(41,8671010096191097200662),(42,413),(43,16644522073),(45,420),(46,416),(47,3691372569),(48,213014),(51,12550774806),(54,745531),(56,517963990832963606),(66,6107389974),(67,103369872709855966212309014),(68,9664159766),(70,98967590600818),(71,136903694655602),(74,56630755123222),(76,563013182521303127),(77,819740900195745819),(79,136904768397426),(80,1121528813869965426),(88,1540367420056559704),(91,12215099446),(94,842259452317016178),(106,86),(114,2039977),(116,97863179329587),(145,1490967),(169,199027308847139),(171,194621209362531),(180,23),(414,13577524282917670182992),(698,3514655),(716,157236001693722),(740,3547447),(745,1777848),(765,3514703),(775,3514711),(781,3514715),(800,3416427),(986,16174653600),(998,3547423),(1035,3449175),(1098,10469466139),(1138,19193315345),(1144,13356005721448725102666),(1163,1288079527045947421),(1211,1558314197728321565),(1246,12619077197077225750535),(1256,1540279456911474743),(1355,136351656386614),(1383,1396163716999208998),(1408,1396207697397170198),(1410,1507485),(1449,11611119761),(1476,127005674012840),(1505,13356005721448725102683),(1514,11744788496),(1515,10552654602935479500891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1dfc01780350679 0x225404181350f02 0x22401080050ca6 0x5402a8061003e) (w 0x1bf43bd87870e9a 0xed406980010016 0xee41de80090006 0x4c00680e501aa)) (q (w 0x23407980288007 0x34c005c06700c2 0x3a200cc0e501aa 0x64001401b844e) (w 0xe00683b50026 0x1abc07980bd0d1d 0x48c48b859911ca 0x12c2ba8001152e))) (q (q (w 0x1af435d800d00ae 0x1b435c40138006 0x2a001c0030d7a 0x39400180010246) (w 0xe00683b50026 0x2c40918045010d 0x252005c04b0c1e 0x74027400d81a6)) (q (w 0x2a009c2910096 0x2e00180d50002 0x1cf2006c00d0f35 0x56401b4019812a) (w 0xa240198acf1712 0x1aac1bc8b53160a 0xb9c5eb88e5075e 0x11c2ba860f0b92)))) (q (q (q (w 0x43a2804b0022 0x3543c2800d01a6 0x182006c00b0006 0x7605b87390136) (w 0x354006800b0026 0x2e00081230006 0x48c04a80530d81 0x1af400086bb0006)) (q (w 0x26435e400d8016 0x2c00686c30d76 0x3600580090d96 0x25404281570061) (w 0x1c02e8641001e 0x183c2fd89bd0aea 0x1aba003c3230096 0x1ae407980fb009a))) (q (q (w 0x34005808500c2 0x2c35e80010246 0x23945ea80168017 0x4439c87cd00be) (w 0x48c011800300e2 0xa8c2e9400d8002 0x18a4003400f811e 0x184033802d0ea6)) (q (w 0xec417780850086 0x19040a9805b102e 0x2c0421e400780ba 0x23c2009c4090036) (w 0x1dfc00f878106a6 0x7400980070f0e 0xb9c0078b890142 0x172440b83b1075e))))) (q (q (q (w 0x174008805b0c82 0x240118003000a 0x3407280010246 0x2143a840078016) (w 0x234176801500ce 0x340728047001e 0x48c01180190016 0x1e00080070006)) (q (w 0x113c04f87b50119 0x5a4038400d81ca 0x1c35e80030d76 0x2f0c00686c4801f) (w 0x27443578013026e 0x186c32085c912ee 0x4436182e70c1e 0x14023804b00ba))) (w 0x48c04a86c1001e 0x1af436580010d6e 0x2c00386bb0012 0x6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have good : Claims4 f s2049254 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R u112 (R u111 Z2470 111) 112),Z3697⟩,⟨(R u15 Z317 15),(R (R Z1390 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u15 Z631 15),(R u34 Z1802 34),Z2990,Z4003⟩,⟨Z965,Z2076,Z3375,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1226 96),(R u34 (R u18 Z2561 18) 34),Z3747⟩,⟨Z406,Z1429,Z2789,Z3910⟩,⟨(R Z722 u94 94),(R u39 Z1855 39),Z3085,(R Z4023 u107 107)⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3493,Z4159⟩⟩,⟨⟨(R u1 Z205 1),Z1268,Z2652,Z3803⟩,⟨Z455,Z1507,(R Z2883 u55 55),(R Z3934 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3177,Z4046⟩,⟨Z1064,(R u112 Z2261 112),Z3574,Z1064⟩⟩,⟨⟨Z261,(R u82 Z1328 82),(R Z2695 u114 114),Z3841⟩,⟨(R u15 Z531 15),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z935,(R u39 Z2015 39),(R u63 Z3269 63),Z4093⟩,⟨(R Z1126 u94 94),Z2339,Z3637,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1192,Z2488,Z3718⟩,⟨(R (R Z348 u79 79) u103 103),Z1394,Z2755,Z3890⟩,⟨Z637,(R u34 Z1813 34),Z2995,Z4008⟩,⟨(R u18 Z971 18),Z2088,Z3405,Z4141⟩⟩,⟨⟨(R u65 Z127 65),Z1236,(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u1 Z421 1),Z1447,Z2799,Z3915⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1872,(R Z3093 u59 59),Z4029⟩,⟨Z1027,Z2172,Z3505,Z4163⟩⟩,⟨⟨(R u1 Z213 1),Z1277,Z2664,Z3809⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1522 u32 32),Z2901,(R Z3938 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),Z3197,Z4051⟩,⟨Z1072,Z2283,Z3579,Z1072⟩⟩,⟨⟨Z287,Z1341,Z2700,Z3858⟩,⟨Z579,(R u39 Z1751 39),Z2948,Z3960⟩,⟨Z941,Z2027,Z3321,Z4101⟩,⟨Z1141,(R u112 Z2367 112),Z3651,Z1141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1213 96),Z2513,Z3724⟩,⟨Z366,Z1404,Z2767,Z3896⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1829 98),Z3003,Z4012⟩,⟨(R u18 Z983 18),Z2117,Z3462,Z4149⟩⟩,⟨⟨Z139,Z1247,Z2624,Z3789⟩,⟨Z429,(R (R Z1471 u31 31) u61 61),Z2859,(R Z3920 u76 76)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1905,Z3112,Z4033⟩,⟨Z1039,(R (R Z2195 u47 47) u59 59),Z3536,Z4167⟩⟩,⟨⟨(R u65 Z227 65),Z1286,Z2679,Z3823⟩,⟨(R u15 Z518 15),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z2909 u119 119) u128 128),Z3943⟩,⟨(R u82 Z906 82),(R u39 Z1959 39),Z3220,Z4059⟩,⟨(R u18 Z1083 18),(R (R Z2299 u47 47) u61 61),Z3595,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1363 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R Z590 u16 16),(R u39 Z1765 39),(R (R Z2961 u123 123) u125 125),Z3984⟩,⟨Z951,(R u112 Z2052 112),Z3333,(R Z4119 u107 107)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2371 112),Z3677,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R (R Z2539 u97 97) u114 114),Z3738⟩,⟨Z400,(R u96 Z1421 96),Z2782,Z3901⟩,⟨(R Z693 u16 16),(R u98 Z1841 98),(R Z3015 u114 114),Z4016⟩,⟨(R u82 Z1000 82),Z2140,Z3467,Z4155⟩⟩,⟨⟨Z159,Z1259,(R Z2643 u119 119),Z3794⟩,⟨(R u65 Z447 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2877,(R Z3924 u76 76)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨Z1053,Z2227,Z3542,Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2690,Z3832⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1668 1) 34),Z2922,(R Z3950 u107 107)⟩,⟨Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4063⟩,⟨(R u82 Z1109 82),Z2335,Z3620,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1369,Z2733,Z3875⟩,⟨(R u15 Z621 15),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2969,(R Z3995 u107 107)⟩,⟨Z961,Z2064,Z3341,(R Z4123 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 (R u111 Z2463 111) 112),Z3684,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1185,(R u112 Z2474 112),Z3706⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1391 u123 123),(R Z2751 u125 125),Z3884⟩,⟨(R u15 Z632 15),(R u34 Z1803 34),Z2991,Z4005⟩,⟨Z966,Z2077,Z3392,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1228 96),Z2594,Z3756⟩,⟨(R u1 Z415 1),(R u96 Z1433 96),Z2793,Z3912⟩,⟨(R Z723 u94 94),(R u39 Z1866 39),Z3087,(R Z4024 u109 109)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3495,Z4160⟩⟩,⟨⟨(R u1 Z206 1),Z1271,Z2653,Z3805⟩,⟨Z460,Z1508,(R Z2884 u55 55),(R Z3935 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3191,Z4047⟩,⟨Z1065,(R u112 Z2266 112),Z3575,Z1065⟩⟩,⟨⟨Z262,(R u82 Z1329 82),(R Z2696 u114 114),Z3842⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z936,(R u39 Z2017 39),(R (R Z3290 u32 32) u48 48),Z4095⟩,⟨Z1129,Z2348,Z3639,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1210 96),Z2499,Z3719⟩,⟨(R (R Z350 u79 79) u103 103),Z1397,Z2756,Z3891⟩,⟨Z638,(R u98 Z1826 98),Z2997,Z4009⟩,⟨(R u18 Z972 18),Z2089,Z3434,Z4143⟩⟩,⟨⟨(R u65 Z128 65),Z1239,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u1 Z423 1),Z1452,(R Z2802 u114 114),Z3916⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1877,(R Z3094 u59 59),Z4030⟩,⟨Z1033,Z2185,Z3506,Z4164⟩⟩,⟨⟨Z218,Z1280,Z2665,Z3813⟩,⟨Z512,(R u96 Z1649 96),Z2904,(R Z3939 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R Z3198 u61 61),(R Z4054 u107 107)⟩,⟨Z1074,Z2285,Z3582,Z1074⟩⟩,⟨⟨(R Z296 u66 66),Z1343,Z2707,Z3860⟩,⟨Z585,(R u39 Z1752 39),Z2958,Z3981⟩,⟨Z948,Z2030,Z3325,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2368 112),Z3665,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1214,Z2525,Z3733⟩,⟨(R Z377 u16 16),Z1410,Z2768,Z3898⟩,⟨Z671,(R u98 Z1836 98),Z3004,Z4013⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),Z3463,Z4151⟩⟩,⟨⟨Z141,Z1248,Z2630,Z3791⟩,⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),Z2871,(R Z3921 u76 76)⟩,⟨(R u96 Z817 96),(R u34 Z1906 34),Z3113,Z4034⟩,⟨Z1044,(R (R Z2196 u47 47) u59 59),Z3538,Z1044⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2680,Z3826⟩,⟨(R u15 Z519 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2910 u119 119) u128 128),Z3944⟩,⟨(R u82 Z907 82),(R u39 Z1971 39),(R (R Z3224 u125 125) u128 128),Z4060⟩,⟨(R u18 Z1087 18),(R (R Z2300 u47 47) u61 61),Z3596,(R u18 Z1087 18)⟩⟩,⟨⟨Z306,(R (R Z1364 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z618,Z1766,(R (R Z2964 u123 123) u125 125),Z3985⟩,⟨Z952,(R u112 Z2054 112),Z3335,(R Z4120 u107 107)⟩,⟨Z1156,Z2374,Z3680,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1222 96),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨Z402,Z1424,Z2783,Z3902⟩,⟨(R Z694 u16 16),Z1850,(R Z3016 u114 114),Z4017⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3488,Z4156⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1260,(R (R Z2645 u119 119) u123 123),Z3795⟩,⟨(R u65 Z449 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2880 u55 55),(R (R Z3929 u76 76) u107 107)⟩,⟨Z830,(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨Z1058,Z2231,Z3543,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2691,Z3835⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1669 1) 34),Z2932,(R Z3951 u109 109)⟩,⟨Z922,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4064⟩,⟨(R u82 Z1114 82),Z2336,Z3632,(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1370,Z2736,Z3880⟩,⟨(R u15 Z622 15),(R (R (R Z1798 u97 97) u103 103) u107 107),Z2971,(R Z3996 u107 107)⟩,⟨Z962,Z2065,Z3343,(R Z4125 u109 109)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 (R u111 Z2465 111) 112),Z3686,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1188,(R u112 Z2476 112),Z3707⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1392 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨(R u15 Z633 15),(R u34 Z1810 34),Z2992,Z4006⟩,⟨Z967,Z2080,Z3395,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),Z1231,Z2604,Z3763⟩,⟨(R u1 Z417 1),(R u96 Z1438 96),Z2794,Z3913⟩,⟨(R u15 Z735 15),(R u39 Z1867 39),Z3091,Z4026⟩,⟨Z1023,(R u98 Z2160 98),Z3496,Z4161⟩⟩,⟨⟨(R u1 Z207 1),Z1273,Z2654,Z3806⟩,⟨Z471,Z1509,Z2897,(R Z3936 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z3193,Z4048⟩,⟨Z1069,(R (R Z2273 u76 76) u107 107),Z3577,Z1069⟩⟩,⟨⟨(R Z268 u2 2),(R u82 Z1334 82),(R Z2697 u114 114),Z3849⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,Z3958⟩,⟨Z937,(R u39 Z2018 39),Z3317,Z4097⟩,⟨Z1130,(R Z2350 u48 48),Z3641,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1211,Z2511,Z3721⟩,⟨(R (R Z351 u79 79) u103 103),Z1402,Z2757,Z3892⟩,⟨Z650,(R u98 Z1827 98),Z2998,Z4010⟩,⟨(R u18 Z974 18),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3452,Z4145⟩⟩,⟨⟨(R u65 Z129 65),Z1241,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u1 Z424 1),Z1453,(R Z2804 u114 114),Z3917⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1888,(R Z3096 u59 59),Z4031⟩,⟨Z1037,(R (R Z2191 u47 47) u59 59),Z3521,Z4165⟩⟩,⟨⟨(R u65 Z225 65),Z1282,Z2673,Z3816⟩,⟨(R u15 Z513 15),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z2906 u119 119) u128 128),Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R Z3200 u61 61),(R Z4055 u109 109)⟩,⟨Z1076,Z2294,Z3591,Z1076⟩⟩,⟨⟨(R Z298 u66 66),Z1344,Z2719,Z3861⟩,⟨(R Z587 u16 16),(R u39 Z1763 39),(R (R Z2959 u123 123) u125 125),Z3982⟩,⟨Z949,(R Z2037 u48 48),Z3327,(R Z4116 u107 107)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2369 112),Z3668,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1216 96),(R (R Z2537 u97 97) u114 114),Z3735⟩,⟨(R Z378 u16 16),Z1414,Z2779,Z3899⟩,⟨Z689,(R u98 Z1837 98),Z3007,Z4014⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),Z3464,Z4153⟩⟩,⟨⟨Z146,Z1251,(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨(R u65 Z443 65),Z1490,Z2872,(R Z3922 u76 76)⟩,⟨(R u112 Z818 112),(R u34 Z1910 34),Z3117,Z4036⟩,⟨Z1048,Z2223,Z3539,Z1048⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2681,Z3829⟩,⟨Z521,(R u34 (R u1 Z1663 1) 34),Z2912,Z3945⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4061⟩,⟨(R u18 Z1094 18),(R (R Z2302 u47 47) u61 61),Z3602,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1366 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨(R u15 Z619 15),Z1770,Z2965,Z3986⟩,⟨Z953,(R u112 Z2055 112),Z3337,(R Z4121 u107 107)⟩,⟨Z1158,Z2375,Z3682,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1223 96),(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨Z404,(R u96 Z1425 96),Z2787,(R Z3907 u107 107)⟩,⟨(R Z720 u94 94),Z1852,(R Z3017 u114 114),Z4018⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3489,Z4157⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1262,(R (R Z2646 u119 119) u123 123),Z3799⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),(R Z2881 u55 55),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128),Z4044⟩,⟨Z1059,Z2232,Z3553,Z1059⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2692,Z3837⟩,⟨(R u15 Z529 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨Z926,Z2011,(R u63 Z3265 63),(R Z4081 u107 107)⟩,⟨(R u82 Z1115 82),Z2337,Z3633,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1381,(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨Z628,Z1799,Z2977,(R Z3997 u109 109)⟩,⟨Z963,Z2068,Z3349,(R Z4127 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 (R u111 Z2466 111) 112),Z3688,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1189,(R (R u112 Z2487 112) u128 128),Z3716⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),Z2753,Z3886⟩,⟨(R u15 Z634 15),(R u34 Z1811 34),Z2994,Z4007⟩,⟨Z970,Z2083,Z3403,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2610,Z3765⟩,⟨(R u1 Z420 1),(R Z1444 u76 76),Z2795,Z3914⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u39 Z1868 39),(R Z3092 u59 59),Z4028⟩,⟨Z1025,(R u98 Z2163 98),Z3500,Z4162⟩⟩,⟨⟨(R u1 Z212 1),Z1274,Z2656,Z3808⟩,⟨Z472,Z1510,Z2898,(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3194,Z4049⟩,⟨Z1070,Z2281,Z3578,Z1070⟩⟩,⟨⟨Z275,(R Z1337 u94 94),(R Z2699 u114 114),Z3854⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1746,Z2947,Z3959⟩,⟨Z938,(R u39 Z2021 39),Z3318,Z4099⟩,⟨Z1135,(R Z2355 u48 48),Z3642,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2512,Z3722⟩,⟨Z353,Z1403,Z2761,(R Z3895 u76 76)⟩,⟨Z652,(R u98 Z1828 98),Z3001,Z4011⟩,⟨(R u18 Z981 18),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3460,Z4147⟩⟩,⟨⟨(R u65 Z130 65),Z1245,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),(R Z2805 u114 114),(R Z3918 u76 76)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3111,Z4032⟩,⟨Z1038,(R (R Z2193 u47 47) u59 59),Z3524,Z4166⟩⟩,⟨⟨(R u65 Z226 65),Z1285,Z2678,Z3817⟩,⟨(R u15 Z517 15),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z2907 u119 119) u128 128),Z3942⟩,⟨(R u82 Z903 82),Z1955,(R Z3201 u61 61),Z4057⟩,⟨(R u18 Z1081 18),(R (R Z2297 u47 47) u61 61),Z3594,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1355,(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨(R Z588 u16 16),(R u39 Z1764 39),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨Z950,(R u112 Z2051 112),Z3328,(R Z4118 u107 107)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2370 112),Z3670,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1217 96),(R (R Z2538 u97 97) u114 114),Z3737⟩,⟨Z388,(R Z1416 u32 32),Z2781,Z3900⟩,⟨(R Z692 u16 16),(R u98 Z1839 98),(R Z3013 u114 114),Z4015⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3465,Z4154⟩⟩,⟨⟨Z158,Z1254,(R (R Z2642 u119 119) u123 123),Z3793⟩,⟨(R u65 Z446 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2876,(R Z3923 u76 76)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z1051,Z2226,Z3540,Z1051⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2682,Z3830⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2920,Z3947⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4062⟩,⟨(R u82 Z1103 82),Z2329,Z3613,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1367 u31 31) u59 59),Z2732,Z3874⟩,⟨(R u15 Z620 15),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2966,Z3991⟩,⟨Z960,(R u112 Z2057 112),Z3339,(R Z4122 u107 107)⟩,⟨(R Z1176 u95 95),(R u112 (R u111 Z2462 111) 112),Z3683,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z113,(R u96 Z1225 96),(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨Z405,(R u96 Z1427 96),Z2788,(R Z3908 u109 109)⟩,⟨(R Z721 u94 94),(R u39 Z1854 39),Z3071,Z4020⟩,⟨(R u82 Z1010 82),(R u98 Z2151 98),Z3491,Z4158⟩⟩,⟨⟨Z194,Z1265,Z2647,Z3800⟩,⟨(R u65 Z452 65),Z1506,(R Z2882 u55 55),(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1929,(R Z3123 u128 128),Z4045⟩,⟨Z1063,Z2233,Z3560,Z1063⟩⟩,⟨⟨Z249,(R u82 Z1323 82),Z2693,Z3840⟩,⟨(R u15 Z530 15),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z934,(R u39 Z2014 39),(R u63 Z3266 63),(R Z4083 u109 109)⟩,⟨(R u82 Z1121 82),Z2338,Z3635,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1389 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u15 Z630 15),(R u34 Z1800 34),Z2978,(R Z3998 u109 109)⟩,⟨Z964,Z2070,Z3366,(R Z4128 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 (R u111 Z2468 111) 112),Z3691,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
