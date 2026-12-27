import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 13893165191) (lf 136904835915977)) (node (node (lf 43431850270731) (lf 1335326) (lf 43431850270731) (lf 43431850270731)) (lf 15906250925) (lf 114912858300615) (lf 7852679253)) (node (node (lf 954848893111279762) (lf 136351656640566) (lf 954848893111279762) (lf 954848893111279762)) (lf 133603213631667) (lf 7852433429) (lf 3178789)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1116994424628641944) (lf 123709890928797) (lf 3162451))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 1908937) (lf 1941613)) (node (node (lf 96216999387271) (lf 11678277678) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 53331750412305) (lf 16712114409)) (node (node (lf 819738705199775878) (lf 15435874371) (lf 819738705199775878) (lf 819738705199775878)) (lf 12685090997) (lf 2040033) (lf 3457327)) (node (lf 53328528793625) (lf 846779546229620890) (lf 1585320401457250336) (lf 3539297))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 120410416439435) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 868387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702993) (lf 132506252353743) (lf 3129438)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 51133398212635) (lf 3391803)) (node (lf 123705863938193) (lf 103916332548268) (lf 893029) (lf 3457387))) (node (node (node (lf 7453250302387237781643) (lf 10469269532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 837765199746654370) (lf 15906513101) (lf 64329148424243)) (node (node (lf 10403111059) (lf 126455514972206) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 12470404363979179180050) (lf 3244303)) (node (node (lf 120409073868947) (lf 1876074) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 6241869909) (lf 3260741)) (node (lf 1384611) (lf 11953940565911115726914) (lf 127558852591782) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 1646665) (lf 132506789159081)) (node (node (lf 43432789811215) (lf 548894) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 936862535504150670) (lf 112434528969722038816768052)) (node (node (lf 17044108140551) (lf 123157785346106) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 2007253) (lf 3309861)) (node (lf 10551681742394114621454) (lf 33539064422427) (lf 1008927827197264028) (lf 3359067))) (node (node (node (lf 10134610055) (lf 119856431841296) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 50033081294923) (lf 7315742797)) (node (node (lf 113811198697607) (lf 12483584058) (lf 113811198697607) (lf 113811198697607)) (lf 792729753094504590) (lf 62127843418129) (lf 1990875)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 16443220149) (lf 2039961) (lf 3211569)) (node (lf 18143888220177) (lf 4094124061) (lf 15101206689) (lf 3359079))) (node (node (node (lf 5033385995) (lf 10201096216) (lf 5033385995) (lf 5033385995)) (lf 58827026571307) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 16241279011) (lf 1812111379) (lf 1812111379)) (lf 7583703057) (lf 123709085556881) (lf 3227907)) (node (node (lf 32437673615379) (lf 133055537627226) (lf 32437673615379) (lf 32437673615379)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3522875)) (node (lf 123156108083344) (lf 175925887434800) (lf 1941733) (lf 3285391))) (node (node (node (lf 112709673787531) (lf 102265050841116) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 15906480269) (lf 1666395641519685682)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 63225878470707) (lf 14295916691) (lf 3375385)) (node (node (lf 981886983818403978) (lf 16242221170) (lf 981886983818403978) (lf 981886983818403978)) (lf 8120639513) (lf 53332555767837) (lf 3211591)) (node (lf 1482921) (lf 1745101) (lf 62129454243913) (lf 3408249)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 100617059360903) (lf 5436416009) (lf 9150666052578913616040)) (node (node (lf 43433863536651) (lf 827422) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 1712209) (lf 1103514964915290292)) (node (node (lf 10256632912558071889926) (lf 12483117114) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4094107701) (lf 1728663) (lf 3309863)) (node (lf 10551960965571011592206) (lf 1414163272303001626) (lf 6376087631) (lf 3342685))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 50033081278475) (lf 110016382146554406048989228)) (node (node (lf 44532435656719) (lf 13825761358) (lf 44532435656719) (lf 44532435656719)) (lf 1450033) (lf 62128917192721) (lf 7852630109)) (node (node (lf 10268876937) (lf 15369617486) (lf 10268876937) (lf 10268876937)) (lf 31339772796967) (lf 15101141145) (lf 3326259)) (node (lf 53328528777233) (lf 4094124077) (lf 106993846205060452603936802) (lf 3539303))) (node (node (node (lf 11476770955) (lf 10201374744) (lf 11476770955) (lf 11476770955)) (lf 58827831861259) (lf 6241787981) (lf 132506990739664)) (node (node (lf 5570224147) (lf 100067235512366) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 132505178546321) (lf 3326211)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 100617260679318) (lf 14698569883) (lf 3440961)) (node (lf 417827) (lf 581699) (lf 1612345848116297798) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 44535523139599) (lf 16309313747)) (node (node (lf 10182981059645553156114) (lf 119858981978166) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031301390908245950482) (lf 16309182611) (lf 3293467)) (node (node (lf 85837127663781805736280076) (lf 131956831289446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101717107875993) (lf 6241820701) (lf 3342667)) (node (lf 1876149) (lf 56630151028807) (lf 66528037642313) (lf 3506553)))) (node (node (node (node (lf 1543626759) (lf 9663922192) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 15638012103) (lf 1630362445917470794)) (node (node (lf 43433863667727) (lf 16107044894) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 53331750412361) (lf 206716307144808)) (node (node (lf 10268893319) (lf 13825065027) (lf 10268893319) (lf 10268893319)) (lf 12416622771) (lf 1843413) (lf 3326251)) (node (lf 2214846493) (lf 12685107371) (lf 53332555735073) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 99740291233316286277107722) (lf 1974385)) (node (node (lf 114910844559497) (lf 15033720928) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688745) (lf 114912858316945) (lf 208914994790492)) (node (node (lf 12416393353) (lf 133054732320846) (lf 12416393353) (lf 12416393353)) (lf 1396146674501828646) (lf 52233044189267) (lf 3506487)) (node (lf 6509830169) (lf 499757) (lf 133056209641634) (lf 3342697))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 14832738507) (lf 132506722107568)) (node (node (lf 10134659219) (lf 119858445107246) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 8855446076609772716176) (lf 3514795)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 53332555817045) (lf 3547567)) (node (lf 1466531) (lf 598083) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 774704907479523466) (lf 131951865233436) (lf 774704907479523466) (lf 774704907479523466)) (lf 11611234445) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (lf 133602945179827) (lf 6241820755) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 16241279082) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614182553) (lf 123709890977997) (lf 3539279)) (node (lf 56628003282983) (lf 13893181639) (lf 108807751488355205353373736) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506557) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 11677319198) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 114912858267791) (lf 7852679221)) (node (node (lf 954862087250813074) (lf 12482797626) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945163411) (lf 1745107) (lf 3195173)) (node (lf 18144022454295) (lf 1116994424494424216) (lf 123709890863261) (lf 3277139))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 1646729) (lf 7584194667)) (node (node (lf 113809185431687) (lf 12214255651) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 62127843434513) (lf 16712114361)) (node (node (lf 1253401) (lf 868419) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 1843353) (lf 3506479)) (node (lf 2214846481) (lf 1548349) (lf 1585320401323032608) (lf 3162467))) (node (node (node (lf 2885804043) (lf 95667712540696) (lf 2885804043) (lf 2885804043)) (lf 8560118009301034123400) (lf 113263389532298) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 1335402) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703085) (lf 123709085573265) (lf 3162371)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3440955)) (node (lf 123705863905425) (lf 4094107697) (lf 958565) (lf 3506539))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (lf 783720904639398026) (lf 14027432077) (lf 63228563054643)) (node (node (lf 12013723795) (lf 11677810734) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 12470512450370236071954) (lf 3178773)) (node (node (lf 120409073868939) (lf 16107044965) (lf 120409073868939) (lf 120409073868939)) (lf 8120639541) (lf 6241869901) (lf 3293509)) (node (lf 1417379) (lf 1679561) (lf 127008761233574) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 5436416071) (lf 136904835670185)) (node (node (lf 43433863553039) (lf 13825064990) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 114363102478478) (lf 136905641320661)) (node (node (lf 30238650343447) (lf 12483076154) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 1745045) (lf 3326245)) (node (lf 10551960966121102983190) (lf 32439015923739) (lf 6510338139) (lf 3391835))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 58829174317131) (lf 7315742765)) (node (node (lf 783705509597364358) (lf 548899) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768688270) (lf 62128917192777) (lf 1990843)) (node (node (lf 10268893333) (lf 119860592590926) (lf 10268893333) (lf 10268893333)) (lf 16443154581) (lf 16711950549) (lf 3162419)) (node (lf 2214830105) (lf 499771) (lf 123709823778976) (lf 3408231))) (node (node (node (lf 5033517067) (lf 113259898847256) (lf 5033517067) (lf 5033517067)) (lf 58827831877675) (lf 5436448843) (lf 132507057856689)) (node (node (lf 3422724115) (lf 16241680498) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 3260675)) (node (node (lf 50029859659795) (lf 136354072559706) (lf 50029859659795) (lf 50029859659795)) (lf 101167352135830) (lf 14832853203) (lf 3350935)) (node (lf 1335331) (lf 175925887434784) (lf 2007269) (lf 3375473))) (node (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 8707854109071898132620) (lf 1666395090623021106)) (node (node (lf 14161436819) (lf 102266795671606) (lf 14161436819) (lf 14161436819)) (lf 63225610002451) (lf 133604958691475) (lf 3490073)) (node (node (lf 981886983751221386) (lf 16643981413) (lf 981886983751221386) (lf 981886983751221386)) (lf 94300641405253634983526424) (lf 6510321741) (lf 3342663)) (node (lf 1876137) (lf 1876173) (lf 62129454243881) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 7047028745) (lf 59930565173291)) (node (node (lf 25840603750407) (lf 1875998) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 53331750412365) (lf 1117027413064843444)) (node (node (lf 100615582834835) (lf 131953878499386) (lf 100615582834835) (lf 100615582834835)) (lf 7852204085) (lf 1630359) (lf 3162411)) (node (lf 1318945) (lf 1414163272302936090) (lf 6376087583) (lf 3318163))) (node (node (node (lf 13356032135) (lf 9664544784) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 58829174300683) (lf 132507057627309)) (node (node (lf 79724190736521) (lf 14630469667) (lf 79724190736521) (lf 79724190736521)) (lf 3288719405) (lf 101553901283135817486237712) (lf 7852630077)) (node (node (lf 12416393365) (lf 126457662455886) (lf 12416393365) (lf 12416393365)) (lf 31339772796951) (lf 16711950489) (lf 3359031)) (node (lf 6509830173) (lf 4094124061) (lf 106994141352965631956762658) (lf 3178857))) (node (node (node (lf 13624254603) (lf 15369175064) (lf 13624254603) (lf 13624254603)) (lf 90067113590792198824411146) (lf 7315529805) (lf 132506990739632)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 132506252353681) (lf 3350935)) (node (node (lf 50031738707987) (lf 15033253984) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14698504347) (lf 3473729)) (node (lf 811043) (lf 614467) (lf 1612345848116297766) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 10469810204) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 44535523106831) (lf 16309182643)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 3522845)) (node (node (lf 88521223397517) (lf 133056342933606) (lf 88521223397517) (lf 88521223397517)) (lf 136901614297257) (lf 6241755165) (lf 3359055)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 66528037642281) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 13490512009) (lf 1630362445917470762)) (node (node (lf 81605370723237347941498886) (lf 16241279006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360112928808026126) (lf 62127843434569) (lf 1693419988130267192)) (node (node (lf 12282175639) (lf 14630469699) (lf 12282175639) (lf 12282175639)) (lf 12685058227) (lf 2040021) (lf 3359023)) (node (lf 53328528793629) (lf 12550824107) (lf 1585320401457348688) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 120410416455883) (lf 62129722695761)) (node (node (lf 6493974569610265067656) (lf 1876003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 123709085573321) (lf 208914994790460)) (node (node (lf 6789122479188201341064) (lf 136353267253326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828630) (lf 52233044189211) (lf 3522871)) (node (lf 6509830161) (lf 499741) (lf 1876069) (lf 3359083))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 123156980039726) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 1728595) (lf 3547567)) (node (node (lf 102814874558603) (lf 15435874405) (lf 102814874558603) (lf 102814874558603)) (lf 8120639543) (lf 53332555817037) (lf 3178821)) (node (lf 1859747) (lf 630857) (lf 127558852821190) (lf 3424627))) (node (node (node (lf 918828891648401546) (lf 133051376877596) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 12322848423588720623630) (lf 8121131123)) (node (node (lf 117108525670547) (lf 12214681654) (lf 117108525670547) (lf 117108525670547)) (lf 102816485367955) (lf 7852433491) (lf 3473695)) (node (node (lf 8117414157133615939732) (lf 16643981418) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 833265998702641304) (lf 123709890977949) (lf 3178833)) (node (lf 56628540153895) (lf 127007486189767) (lf 136905372803303) (lf 3391869))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 15503777927) (lf 136905372803273)) (node (node (lf 43431850270727) (lf 12214255646) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 113813078204559) (lf 8121131093)) (node (node (lf 1237015) (lf 113262180548666) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 14832804051) (lf 3227941)) (node (lf 18144022421519) (lf 1531963) (lf 1008927827197329612) (lf 3293523))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 15638012041) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 12215148598) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 62128917192781) (lf 16712016057)) (node (node (lf 10330428900450345598996) (lf 16107044931) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16443187381) (lf 2040009) (lf 3522863)) (node (lf 53328528793617) (lf 4094124085) (lf 15101305041) (lf 3309923))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 119860459298954) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 132505178595473) (lf 3187075)) (node (node (lf 50029859676187) (lf 14630600794) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 12765570287955625000986) (lf 3473723)) (node (lf 88521156264080) (lf 4094107681) (lf 1876195) (lf 3539307))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 837764100167843978) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 14698586323) (lf 3277077)) (node (node (lf 981870491076804746) (lf 16108003440) (lf 981870491076804746) (lf 981870491076804746)) (lf 3825541145) (lf 6241869853) (lf 3342661)) (node (lf 1482915) (lf 1745097) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 7047028807) (lf 8855486620552901755048)) (node (node (lf 25840603750411) (lf 14630469662) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 114363102445710) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 15369453626) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 14832803989) (lf 3162407)) (node (lf 10551960966121102983182) (lf 11584825526706189451290) (lf 6510338127) (lf 3490139))) (node (node (node (lf 13355835527) (lf 9664503824) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 58829979623499) (lf 7584194637)) (node (node (lf 927820697673220230) (lf 1335363) (lf 927820697673220230) (lf 927820697673220230)) (lf 96768768655502) (lf 53331750363153) (lf 1794235)) (node (node (lf 10268893321) (lf 123159127523406) (lf 10268893321) (lf 10268893321)) (lf 9002857885867424759956) (lf 15101239449) (lf 3277107)) (node (lf 53328528777241) (lf 33539064504349) (lf 1859683) (lf 3424615))) (node (node (node (lf 9597722763) (lf 119856968712216) (lf 9597722763) (lf 9597722763)) (lf 58827831894059) (lf 6241755211) (lf 132507057660081)) (node (node (lf 1812127763) (lf 16643981347) (lf 1812127763) (lf 1812127763)) (lf 97318524526737) (lf 132506252353737) (lf 3285391)) (node (node (lf 32437673615371) (lf 15033213024) (lf 32437673615371) (lf 32437673615371)) (lf 828762948696850582) (lf 14832853195) (lf 3375425)) (node (lf 319523) (lf 175925887369248) (lf 1892455) (lf 3441009))) (node (node (node (lf 112710479093899) (lf 113260167282716) (lf 112710479093899) (lf 112710479093899)) (lf 7315234859) (lf 1695823) (lf 16443662563)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878437907) (lf 16309248211) (lf 3522841)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 53332555702301) (lf 3162443)) (node (lf 1482925) (lf 125358554317000) (lf 66527500755017) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 83572547584016) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 14027399367) (lf 59930564976683)) (node (node (lf 43432789794823) (lf 15435874334) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 62127843434573) (lf 2039929)) (node (node (lf 10268893331) (lf 133053390143546) (lf 10268893331) (lf 10268893331)) (lf 4094074901) (lf 14161600663) (lf 3244331)) (node (lf 18144022470681) (lf 1414162721943142426) (lf 6375989279) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 58829979607051) (lf 131957302001836)) (node (node (lf 88520417992845) (lf 14631067738) (lf 88520417992845) (lf 88520417992845)) (lf 62125695688749) (lf 123709085573325) (lf 7852499005)) (node (node (lf 10805780617) (lf 13825294414) (lf 10805780617) (lf 10805780617)) (lf 31339772698647) (lf 1117015867118911640) (lf 3408183)) (node (lf 2214797329) (lf 4094074909) (lf 106994141370980030466244642) (lf 3211625))) (node (node (node (lf 10403045515) (lf 126454038577176) (lf 10403045515) (lf 10403045515)) (lf 90068884478223274941366282) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 11677491246) (lf 5570256915) (lf 5570256915)) (lf 132503030849681) (lf 8855446076609906966728) (lf 3449251)) (node (node (lf 85232590957988797898440714) (lf 131956428636256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 3825655861) (lf 990912328639266970) (lf 3506497)) (node (lf 1368227) (lf 680003) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (lf 11879686315) (lf 52232104534087) (lf 133605898215603)) (node (node (lf 99516071190675) (lf 12214640694) (lf 99516071190675) (lf 99516071190675)) (lf 102816619602099) (lf 1089990970819895442) (lf 3359007)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3457359)) (node (lf 1368103) (lf 12027628456416746422278) (lf 108807456308923179341512744) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 1712329) (lf 1630362445917274154)) (node (node (lf 96216999387275) (lf 16643981342) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 44535523123217) (lf 206716307144760)) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (lf 12148170901) (lf 1745049) (lf 3408175)) (node (lf 18144022437905) (lf 12550824091) (lf 1585320401457348640) (lf 3490145))) (node (node (node (lf 900812294652502150) (lf 10200793112) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 113813212455051) (lf 62129722695729)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 132505178595529) (lf 208914994659388)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 51133398278219) (lf 3211577)) (node (lf 88521223381137) (lf 103916399665309) (lf 827491) (lf 3391851))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 13758980237) (lf 1990771)) (node (node (lf 12013707411) (lf 11677769774) (lf 12013707411) (lf 12013707411)) (lf 1080961228892078224) (lf 63228026200147) (lf 3383707)) (node (node (lf 120407060603019) (lf 15436914790) (lf 120407060603019) (lf 120407060603019)) (lf 66524279136297) (lf 6510321755) (lf 3195205)) (node (lf 827445) (lf 696397) (lf 127558852821158) (lf 3473779))) (node (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 12322848423588720590862) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 133602810945683) (lf 7852499029) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 133057014022256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1116994424628740264) (lf 121510733455517) (lf 3244369)) (node (lf 56628540203047) (lf 15503794375) (lf 132506789404873) (lf 3416479))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1035941177416278150) (lf 136905372803241)) (node (node (lf 25840603766799) (lf 12482723870) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 114363102478534) (lf 8121131061)) (node (node (lf 17044108140563) (lf 119859250413626) (lf 17044108140563) (lf 17044108140563)) (lf 8929061900174174208146) (lf 1810645) (lf 3260709)) (node (lf 17044242358287) (lf 33539064487963) (lf 1008927827197329564) (lf 3342675))) (node (node (node (lf 13355786375) (lf 113259361976336) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 1663051) (lf 62129722712109)) (node (node (lf 113811198697611) (lf 12482723875) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 53331750395921) (lf 136905574121656)) (node (node (lf 10330428900450345598984) (lf 16241279043) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12685058197) (lf 1646745) (lf 3178801)) (node (lf 6509830175) (lf 4094124077) (lf 15101304993) (lf 3342691))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 119860593516682) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 132506252353741) (lf 3195139)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3506491)) (node (lf 123156108116120) (lf 3825606689) (lf 1908965) (lf 3244397))) (node (node (node (lf 95117487743115) (lf 100066027552796) (lf 95117487743115) (lf 95117487743115)) (lf 1417261) (lf 14832738445) (lf 1666395641519816754)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 32439284424723) (lf 16309199059) (lf 3211543)) (node (node (lf 981886983818403986) (lf 16241279077) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 6510321749) (lf 3162439)) (node (lf 1417385) (lf 1876169) (lf 66528037642343) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 43432789794827) (lf 15033171998) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349391) (lf 113813011087502) (lf 1117027414004498644)) (node (node (lf 30238650327047) (lf 126456320278586) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 1728711) (lf 3211559)) (node (lf 10551960966121102950414) (lf 1414163272303001642) (lf 6510338079) (lf 3539291))) (node (node (node (lf 11208417415) (lf 15369109520) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 58829979639883) (lf 7584194605)) (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 62127843385361) (lf 16242131130)) (node (node (lf 10805780629) (lf 13825253454) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 16711950537) (lf 3309875)) (node (lf 2214830097) (lf 4094124085) (lf 63229100089443) (lf 3457383))) (node (node (node (lf 10403029131) (lf 123155503644696) (lf 10403029131) (lf 10403029131)) (lf 58827026554891) (lf 7315497035) (lf 132506789224625)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 123709085524113) (lf 3293443)) (node (node (lf 50029859659787) (lf 15369764960) (lf 50029859659787) (lf 50029859659787)) (lf 101167352037526) (lf 14698569931) (lf 3408193)) (node (lf 352291) (lf 175925618933792) (lf 57731273482311) (lf 3457393))) (node (node (node (lf 112711552835723) (lf 119857237147676) (lf 112711552835723) (lf 112711552835723)) (lf 4094042157) (lf 44535523139655) (lf 134706483585203)) (node (node (lf 46732801187861) (lf 113261912113206) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 14698569875) (lf 3244315)) (node (node (lf 85837127663781805736280084) (lf 15435907174) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 6510321693) (lf 3244363)) (node (lf 1876141) (lf 1630279) (lf 66527500754985) (lf 3473785)))) (node (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 1646791) (lf 58830516477995)) (node (node (lf 43433863536647) (lf 868382) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 44535523155985) (lf 66528306077753)) (node (node (lf 100615582834823) (lf 136351925076026) (lf 100615582834823) (lf 100615582834823)) (lf 7852236853) (lf 14094483606) (lf 3309867)) (node (lf 18144022470673) (lf 12685107379) (lf 1843297) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 133050571571216) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 99739700883462732043010058) (lf 130307430383788)) (node (node (lf 97317584773263) (lf 15033172003) (lf 97317584773263) (lf 97317584773263)) (lf 3288719401) (lf 132505178595533) (lf 7315628093)) (node (node (lf 12416458905) (lf 131955220676686) (lf 12416458905) (lf 12416458905)) (lf 30239992635415) (lf 1794139) (lf 3424567)) (node (lf 53328528744465) (lf 499765) (lf 126459139874978) (lf 3309929))) (node (node (node (lf 11476787339) (lf 10201415704) (lf 11476787339) (lf 11476787339)) (lf 90068884532266470469812234) (lf 14027432139) (lf 132506990543024)) (node (node (lf 5570453523) (lf 113261375242286) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 8265082710607389065360) (lf 3482023)) (node (node (lf 102814874558611) (lf 133055940280416) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 1810525) (lf 3522881)) (node (lf 1400995) (lf 811075) (lf 1612345298024710182) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 10469851164) (lf 112711552966797) (lf 112711552966797)) (lf 12684992683) (lf 43435743043599) (lf 1099011914909499570)) (node (node (lf 117108257235091) (lf 15369420854) (lf 117108257235091) (lf 117108257235091)) (lf 100617462112403) (lf 1744981) (lf 3408159)) (node (node (lf 6936696433977169445004) (lf 16107044970) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614280857) (lf 123709890978005) (lf 3490127)) (node (lf 30239724216359) (lf 12027736542807803314182) (lf 108807751456828358694338600) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 95667175669776) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 15638077641) (lf 1630361895557480490)) (node (node (lf 113809185431691) (lf 11677319203) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 62128917192783) (lf 206716307046456)) (node (node (lf 12282159239) (lf 1876035) (lf 12282159239) (lf 12282159239)) (lf 16443154611) (lf 1843401) (lf 3440943)) (node (lf 2214846489) (lf 12550758555) (lf 12986944728738600452128) (lf 3514795))) (node (node (node (lf 1138699) (lf 10200834072) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 120410282221707) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 114912858284177) (lf 208914457788476)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 1396146124410372118) (lf 51133398278171) (lf 3359035)) (node (lf 123705863938201) (lf 103916399599773) (lf 860261) (lf 3441003))) (node (node (node (lf 13624500363) (lf 10469228572) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 14832771277) (lf 64329148555315)) (node (node (lf 14161191059) (lf 15369355310) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 63228026183699) (lf 3162383)) (node (node (lf 120409073885339) (lf 868453) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 53332555816989) (lf 3227973)) (node (lf 10773348927599370633250) (lf 827477) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 17043571204107) (lf 286750) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 12322848423038629232654) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 133053121708086) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 6241820693) (lf 3522847)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1116994424628740248) (lf 121510733389981) (lf 3260753)) (node (lf 56628003266567) (lf 15503843527) (lf 132506789404841) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x260e41582bf11b5 0x261616482bd103d 0x261e1e883d70ba1 0x26260e681d30ba5) (w 0x122a4c5c41d07d9 0xa5a4c6c48f082a 0x20243d4498f810e 0x1bd640486f49323)) (q (w 0x26560c589938e9a 0x256238fc7ed0e3d 0x1d324cbc9510bce 0x264c1e649999012) (w 0x26760a8818a9337 0x227448b858b034e 0x12e4245499f9296 0x1b6c3ab49a1814a))) (q (q (w 0x1d524d1c3cf0eaf 0x269637e83cf0db2 0x1d444d3c7ed0fd5 0x26ae1e7869b1353) (w 0x26b63f587ed0f99 0x24224d7c2c9079d 0x1b6c3f949b182a2 0xfb24d9c6ff0d3a)) (q (w 0x202438d49b58a4e 0x1fac3f68798936f 0x69c2c785a09373 0x26f62f386989377) (w 0x1b024dfc6f50f29 0x1f9a4e0c6dd100e 0x1fac34e49c39012 0x202440347eb8daa)))) (q (q (q (w 0x271e3608795138b 0x26443f349c98b42 0x179c4de85d11397 0x1cfe404873e939b) (w 0x273e4b884b11061 0x274644c84b11031 0x77c3b187930e11 0x1b5c3d749d387c2)) (q (w 0x1fbc4eac5d70f5f 0x2766118834a93af 0x1b044e2c9c50fcd 0x1c6e4cc871a93b7) (w 0xd2a4e1c9c30e65 0x8d430849dd86a6 0x262e22b898a93bf 0x20243e549e1891a))) (q (q (w 0x12e425f83ec93c7 0x44c181834a93cb 0x27a621e83ec93cf 0xa5237fc6db0dfd) (w 0x26dc3e549eb83fa 0x27be15e83ce93db 0x1b64408c8110d81 0x1bea4f9c6fd13e3)) (q (w 0x21e24fac7210fa2 0xea443749f78752 0x4141a549f98796 0x175c0fa835093f7) (w 0x27fe0a8818c93fb 0x22324f0c9e1091d 0x223a500c58b0b1e 0x2806500893d0b26))))) (q (q (q (q (w 0x221c501c24d052d 0x68c4154a059106 0x1e542d04a07834e 0x282e1ff89429413) (w 0x1c04395c7f50e55 0xce2178c1df05e2 0x17643074a0d86b6 0x10f42434a0f8832)) (q (w 0xf22509c4b71423 0xc943494a158756 0x19642308652864b 0x2866012803c942f) (w 0x19123d4c9e30f51 0x188c2f3869f135a 0x287625b83ec9437 0x63a50fc415080e))) (q (q (w 0x1d32510c1a10216 0x140c4c54a238e7e 0x289e10985dc944b 0x28a61e68993031d) (w 0x28ae3fd87fd0f2d 0x1e72516c6dd0ff1 0x28c63aa8a2f8f3e 0x1f443ba4a338b3e)) (q (w 0x1dda51ac80f0eeb 0x1b5439b47778f3e 0x1fec3fe874e946f 0x5640ae80109473) (w 0x28f640487889477 0x1b643a34a3f8f2a 0x290e3fe87409483 0x29043c64a458dee)))) (q (q (q (w 0x22a451d89069483 0x22d645a80109477 0x28ec0af815702b6 0x291e51e87f89477) (w 0x42524c8b90021 0xffc24348a99152 0x203640686c09497 0x14744da46d58daa)) (q (w 0x293636b8720936b 0x59a527c7530532 0xfb20b3c1690016 0x20243994169896a) (w 0x29464d4869c8e67 0x622529c7330e99 0x28dc37c49b39366 0x192436d87d494ab))) (q (q (w 0x2296452801094af 0x1b0439087d1101d 0x1c9252cc2990e43 0x84c1a84a5b8db6) (w 0x297e3fe87fa94bb 0x1a9a36cc6d90df9 0xd6c4ac46fd8476 0x1fdc3814a6191e6)) (q (w 0x1cb239ec1df0e7a 0x1b3638382f30d9a 0x1c2a531c75b07c1 0xf32369c1df0da6) (w 0x7641a8470b9462 0x28ac2d14a6583aa 0x293e52783cc9457 0x1e54533c8090ee5)))))) (q (q (q (q (q (w 0x29ae3fe878a94d3 0x622536ca550311 0x1dd437d4a6f8dfe 0x1c7e38f873694e3) (w 0x123424380590155 0x121c22c83ec94e7 0x18253ac4b50b56 0x29de22c857902ce)) (q (w 0x29e646b85951105 0x201a53dc213055d 0x201e36083cd1332 0xeec43b4a7d8776) (w 0x22742c9894a94ff 0x2a0e2f385d49503 0x2a1644e85951275 0xdaa543c9a5031d))) (q (q (w 0x421b5c96b0e7a 0x2994008473d9142 0x22c645880109143 0x29964a8858f1129) (w 0x226c544c5af112d 0x2a362d789529517 0x2a3e545858f12ae 0x2a46449858f129d)) (q (w 0x22e645c858f1101 0x24f2549c57f02f1 0xaaa54ac871028a 0x2a660538a9784be) (w 0x183a10dc1d50435 0x2a6e32b8653083e 0x243c44a814310e9 0x2a7e4f9818e953b)))) (q (q (q (w 0x2a862e385cb0d4d 0x2a8e08982ff0695 0x2a9620e84210cb1 0x123c20e845709b1) (w 0x1b5c3e74aa7891a 0x21c42b2893c9553 0xf941f484d89557 0x2abe33d869c955b)) (q (w 0x1f9c558c8090f75 0x190c4d6869e9567 0x2ade201848c956b 0x2ae61d9824d0725) (w 0xdfe1c081e906fd 0x1f6a1c0c2bb079d 0x15c05d47db8fda 0x20243eb4abb80a2))) (q (q (w 0x2af64cc87ba9013 0xf2a55fc4010069 0xeec35e8ac19472 0x2b1655887f89587) (w 0x20243e54ac78c32 0x1f643fe87349593 0x1af451687d68e6b 0x1f5e17483b30cce)) (q (w 0x2ad2516c5c90c6d 0x1fa255ac6230bce 0x1d341e54acb94be 0xf2c5118390959b) (w 0xa6c38f8338959f 0x1b0a38fc2e9049a 0xc3808ad18fea 0x9241278ad383be))))) (q (q (q (q (w 0x2b5e33e869c95ab 0x1f6256cc67b1139 0x20243f347d98ffa 0x199c39a833a95b7) (w 0x2b7615886568e6b 0x175a56fc24d0535 0xd6c4bd4ae183ea 0xa5c38d83cc95c7)) (q (w 0x2b9e15d83ab15cb 0x1b0e36286c30005 0x1eaa362c7eb0ffd 0x1eec30e47eb9486) (w 0x19ec33447bb8dba 0xcf44e1869e95d3 0x2bb613a826495d7 0x1d0438ec7fd0e39))) (q (q (w 0xd641ad885c8e83 0x2bc6511839295df 0x9344744af38796 0x12f41f64af5922e) (w 0x2be6174839495ef 0x1af236dc6db0e91 0x1a723a4c56f0766 0x7f42eb4afb86be)) (q (w 0x12c415f864895fb 0x2c062f3869e95ff 0x1d4a3b9c9e30ee5 0x163c44546d78dae) (w 0x165444749e38b1a 0x1f3a4f1c9e3125a 0x163c42746d78dae 0x163c4424b03907a)))) (q (q (q (w 0x22e40084b0591e6 0xf2c529833a9173 0x42c536833a94a7 0x1fd43804b0786be) (w 0x220a584c1df0f02 0x225a585c8db0b1e 0x1f02586c9530b1e 0x2c3e3a287c18fa2)) (q (w 0x2c4613b827d0555 0x2be2589c22f0555 0xe423f5c5d70fd6 0x2c3c1c94af985d2) (w 0x1ff43de4b158c3a 0xe4c587861a962f 0x2c6636d838e961f 0x1ef24f6c9ed052d))) (q (q (w 0x187c14b871d8e3a 0x2c6e31086508f7b 0x1d6c3c0c7f50f01 0x1db258ec3e109c2) (w 0x10dc3ad876d8fea 0x179434f4b1f87c2 0x239415d88349643 0x2c9614582bd1647)) (q (w 0x1afa4c2c9851645 0x14641f64b238c46 0x2ca628b83f9164f 0x147c594850307d9) (w 0x2cb631186469657 0x86a3d6c7ed0f59 0xffc24747ed93b2 0x2cbe2bc83ec93b3))))))) (q (q (q (q (q (q (w 0x2cc601780330a2d 0x1074599c50707d9 0xcc2444b3588be 0xfe42434b378056) (w 0x2cee0f682dc9673 0x194432b823b0c1d 0x146428f83ec967b 0x2d062008516967f)) (q (w 0x1a725a1c52f07d9 0x188456e4b4595b6 0x2d1e16f835095bb 0x2cfa5a4c1e70705) (w 0x14141f64b4b896a 0x2cbe2bb8b2e8a0b 0x1afa5a6c43b0911 0x1f0430e4ac7958e))) (q (q (w 0x5a625d8168969f 0x1c9225dc4c1090d 0x8c410d472594ae 0x1fb63f6835094af) (w 0x2502420c8410021 0x1afa5a8c9310b22 0x1d6a36ec6dd0ff2 0x1d6e1f0800315a2)) (q (w 0xb9e17082e715a5 0xfb20f0c1e10021 0x93458744cd899a 0x2d4e180835095a3) (w 0x16aa5aac3530691 0x17142db4b57883a 0x1c2e385859c8b6f 0x161e2c383e90b11)))) (q (q (q (w 0x1f4a2c4c4b10b41 0x21c41047d38f3e 0x1b3636681de96b3 0x1bda5adc9bf0b39) (w 0x271434e4b5d8ffa 0x2d7e33d89c58d82 0x202a5b0c9c70b39 0x1b042a18b6394d6)) (q (w 0x2d9e2c5855d16cb 0x10a621484310eb5 0x10c619d8a55031d 0xf2a5b4c3bb0795) (w 0x119431b4a5194a2 0x150c36e87888c6f 0x11ec534859a8dbb 0x188c30c4b6b893e))) (q (q (w 0x9c20d803c96db 0x106e2fd8658804f 0x26743c5cb5d0f15 0xfb25aec1510a8e) (w 0x19625b7c5310a5a 0x1a7c5b8c2b10bca 0x2d0a5b9c369079e 0x131c2664b438a56)) (q (w 0x10bc0a28546899b 0x1944140863696eb 0x26fc2d04b778cb2 0x2dee0a1818a96f3) (w 0x2df640a81971075 0x151a5bfc3ff0a2d 0x2c4c1574b818aba 0x12340158a729627))))) (q (q (q (q (w 0x17402a848a9707 0x151451f859c970b 0x1e763e9879c947f 0x1f4e2f484ab0c85) (w 0x1b5619d86d50e6d 0x62a39bc9f30315 0x127c3214b7996f2 0x2e260328060970f)) (q (w 0x2e2e10785ff0bb9 0x86a5c6c4990b41 0x202c3604b8f845e 0x2e4e2b78b609723) (w 0x202a5cac55d16c1 0x202e36087fb0ffa 0x1d941f04b978d72 0x2e6601b813a8ecb))) (q (q (w 0x1afa5cdc7f90d75 0x1ea42e84b9d9472 0x1b6c40947a98c86 0x2e863608395173f) (w 0x2e8e4de89ad0c85 0x1d5c5b44ba58bce 0x1d6439d4ba78f42 0x122c01684868e77)) (q (w 0x1004014848e9753 0xecc1c84bab9682 0x2ebe2608ba8975b 0x1fee3fe87fb0d7d) (w 0x191a3fec73b067d 0x276c4de4bb1893e 0xd2c017821a9767 0x203c3604bb58692)))) (q (q (q (w 0x1f3e3e787d1101f 0x276c34f47d18c86 0x2ede2f385d093b7 0xd2a5dcc237069d) (w 0x83c2ee4bbb81ca 0x1d7e3af83e0977b 0x178a5dfc4030bc5 0x18324efc5db13be)) (q (w 0x5442a34bc1846a 0x145c08d85349787 0x1d8e3b183e0978b 0x17e24dcc9b90d31) (w 0x2f1e2e885d7044a 0x167a5e4c1a71105 0x2f2e044847b14d2 0x1b025e6c79f0f19))) (q (q (w 0x26643c44b9f973e 0x23845d988e48f13 0x2e9e5d3859c9333 0x167a5cfcb9f0721) (w 0x2d8c2a249c7938e 0x17ec3284b638d82 0x1e364f8878c979f 0x1b024f8c089153d)) (q (w 0x2240c64a35946a 0x28661198a1897a3 0xc1a2dbc1db0b6d 0x75410c430783b2) (w 0x1a3e2e5868e8433 0x16e2348c5cb0d21 0x76418245b983b6 0x9860eb8260860b)))))) (q (q (q (q (q (w 0x98a132c1d704c9 0x75410e426383ae 0x283e2e38a0e843b 0x1a4a192c5cb0649) (w 0x171c30645cb8b96 0x18462e386108c1b 0x183a31ac5c90c69 0x75c576460f8b8e)) (q (w 0x9560e782548d27 0xfda2fac5bf0be9 0xf4c21c43f787a2 0x10de1e984368873) (w 0x17da12bc1cf04ad 0x16fc2fc45f78b7e 0x1a262e186888bf3 0xbba179c1d105e5))) (q (q (w 0x170431842ef83a2 0x13861ea84e08c63 0x94a271c3d509c5 0x7341024253839e) (w 0x80e0e68202840b 0x16ca1fac3d107e9 0x74c2d845b383a6 0x16d60e985b48b63)) (q (w 0x2672510c58f1441 0x162c5c0499d8b26 0xbc60e882f095db 0x29da1b5c8cd06d5) (w 0x73c56a4a778b06 0x10a61e9842895ab 0x2de25c0c58b1729 0x162c51f4b798b1e)))) (q (q (q (w 0x29d61f18a74947f 0xa5e9c4b10b45 0x1b4400146cf8d9e 0x1b1e36380028da3) (w 0xa364c6c90005 0x1c040ef40038d96 0x1c0638181de8d97 0x77a381c70503bd)) (q (w 0x1c240ef47058e0e 0x1c1e3ae83e083bf 0x1b021f0c76107c1 0x1e7c37546c19026) (w 0x1bb63ac86ec8dd7 0x1e8a379c7590de5 0x1fd43b347098fea 0x1b7e3fa86de8eb3))) (q (q (w 0x1c4a386c7f50e19 0x1fdc36347138fea 0x1c063fb87008d8f 0x1b22383c7f70e0d) (w 0x1f9438146c98fca 0x1d763f2875e8e07 0xa3afc7c90efd 0x1f2438240038f92)) (q (w 0xf863e483e08e0b 0x1e12378c7930de1 0x1e4c36747618f26 0x1d8e3c987628d9f) (w 0x1cc238cc74b0e31 0x1d2c36847318e96 0x7560ea80108da3 0x420f2c1e50021))))) (q (q (q (q (w 0x72c00841db83b6 0x75e0eb80108397 0x420ecc1d90021 0x22b400841e383c6) (w 0x1d9e44080108e97 0x423bfc8bf0021 0x231c00847859196 0x1e7e43180108f27)) (q (w 0x423d1c8cf0021 0x207400847c99186 0x2600481f28023 0x7ca006c00d03e5) (w 0xf5c2d9400f801e 0x16c61eb85b083e7 0x7ca2d9c3d70b69 0x16f42d841f38b7a))) (q (q (w 0x16ce2de85b28b63 0x283a2dac5c50b71 0x16345b545b9846a 0x1fd62c98b5c8fcb) (w 0x29d23fbc46714ed 0xfbc243481387d6 0x218e3118642903b 0x1962440c8e30bce)) (q (w 0x28b414081e70c1e 0x2eb245fcb3d115b 0x237c59348c3828e 0x232e1e1869a918f) (w 0x233e006800903b1 0x1244263888111c9 0x21942c185ab1103 0x2e445548a431186)))) (q (q (q (w 0x164c4414a0f901e 0x283e16f8a0f14eb 0x2dcc1d589850799 0x1f9c46188650382) (w 0x1b044e08a430eae 0x16a453a81931722 0x234c2918843141e 0x16dc33b86ab05be)) (q (w 0x230e47088d9118e 0x235a507ca7511b1 0x1f4213842f0912 0x29de0a8818d0a92) (w 0x220a593c3a90795 0x51c4324a7794ee 0x2d762ab85830a8a 0x16ac0c9850f14ed))) (q (q (w 0x1b645e6888116ba 0x238c40788111552 0x234c53a84db11d2 0x238447488c30d56) (w 0x220629088d9118e 0x195a461c42f16c9 0x164446b4a7788ca 0x2d7626384b51332)) (q (w 0x266646c8a751331 0x26f25b2c2b10799 0x17bc4e94b6b9596 0xec42b08bad8bda) (w 0x1f9c35d86b90d32 0x29d45c889c114be 0x2d744cc8b3d0c42 0x1aac2e588d30612)))))))) (q (q (q (q (q (q (q (w 0x235446e88df11d2 0x11241f488e1113e 0x220433c88d9118e 0x295c1a843b18a42) (w 0x1c07287ec8b97 0x22064e0874c81cb 0x191a4ccc3ef0911 0x1b5c3234a758f9e)) (q (w 0x2f56288834a96bb 0x1cba5ebc78b0319 0x1aa41d84bd98d9e 0x11fc538818c8763) (w 0x2f7602c844497b7 0x28b25efc48d090e 0x2f8632886590502 0x23945b687c1101d))) (q (q (w 0xb243234be391c6 0x2f9e1dc86d297cb 0x51c35f8a470a8d 0x277a5f4c3b30aca) (w 0x1ddc2d6847907de 0x2fae46f881117c6 0x2fb61d586d70799 0xf325bac56516e9)) (q (w 0x28d423d4bef973a 0x13240e085aa946b 0x2d741e64bf18b06 0x2fce11586d296bb) (w 0x235a5fac881079d 0x2fde213842f1496 0x2fe61e789a90d3d 0x195c32882b10bca)))) (q (q (q (w 0x17940fa85e097f7 0x2ffe12589d297fb 0x2fde1d88bf711c5 0x151a600c8c708be) (w 0x51c2ab8c010f1a 0x1aac469858310ca 0x10bc5f54c01918e 0x124426384b511ae)) (q (w 0xec647188c70762 0x20c0c64beb97ee 0x1e0c40f88830006 0x35c43284e317e2) (w 0x152412885610aca 0x23541c983910a8e 0x220a40fc193113e 0x1cfc51e881f02a2))) (q (q (w 0xda41e5874d0dea 0x2fac29188430756 0x30041d885ab0326 0x231c471865d11d2) (w 0xec629086ab11a6 0x277240fc5fb16ed 0xac45f749dd85be 0x17ec32886590c42)) (q (w 0x2fbe3118be897d7 0x236253ac62314e9 0xec61d88bf78d52 0x145a600c04b086d) (w 0x101428b4c0389e2 0xec43548a0e980b 0x10a626f84288763 0x1b76311842f0db9))))) (q (q (q (q (w 0x195a603c8810795 0xac435f8c098c42 0x303640586bc9817 0x752607c6610d79) (w 0xb7c4fd4c118056 0x304e1b48b5e93f7 0x305638087b50be9 0x16bc4de8ab316d9)) (q (w 0x18b44e94ab38cf6 0xb7c333462d8c5e 0xda41d58a50982f 0x306e1d588069833) (w 0x30760a285650a89 0x40a072c0eb01c9 0x307e0c0817d01b6 0x1942610c02d0a2d))) (q (q (w 0x304c4214c238bca 0x239c609c8e90a46 0x741fb4c258762 0x30a60fa85dc984f) (w 0x28bc2cd4c2b8bca 0x30be11685f4985b 0x1862618c9c50d32 0x6e41e54c338b5e)) (q (w 0x1924113869a986b 0x188c35c4c378be6 0x18c63e386309873 0xff43e3c5fd0bb5) (w 0x2c6e2f28b1a9877 0x176a61ec5ad0ccd 0x1e0c2714c3f87fa 0x106420a86509883)))) (q (q (q (w 0x138c3b087a4882b 0x85c2f14c4383e6 0xac41e74c45880a 0x11ec6138478988f) (w 0x31265e48b60984f 0x269c6184c4b8aba 0x30c638387b5101a 0x30be34c8c2f0d39)) (q (w 0x30f2626c33305dd 0x1ed46174c3d85be 0x9bc35d4c4f8e0e 0xc2c0ef862f0c8e) (w 0x1d8c3d285b10cce 0x2d7c61b86990be2 0x20344d387db0cf6 0x203c5548b9114be))) (q (q (w 0x31461e38b5e986f 0x199c33280d709c1 0x31560ae873c98a7 0x30c424c8bc90b41) (w 0x28bc46a88dd0cf6 0x315e2e686391022 0x239a62cc1190a2d 0x23644748c570d52)) (q (w 0x315e2b3856b1896 0xee435d82710799 0x23742cc836303be 0x11421c4c5b913e) (w 0x173c2d7847d08f2 0x1dbc3c08c5b18a6 0x17b43ae876314c6 0x2d7c33d86990bde)))))) (q (q (q (q (q (w 0x1b043ab88d511ba 0x297c40689a70fb6 0x15ac40887771722 0x127c61885cf8ace) (w 0x15ac46a88dd0932 0x2382618c67b0ace 0x239c4748c570b9e 0x173e62588d90d52)) (q (w 0x30dc3118c510c8d 0x16842e788e5137a 0x1aa4473867b1862 0x235446e856b0ace) (w 0x312c46c88e9113e 0x2044517880d134e 0x30122e7c80f1552 0xeac35d4c31823e))) (q (q (w 0x11542268618986f 0x314636987b89897 0x30e22e7c5cf1891 0xe41214c578cf6) (w 0x178c20c85dc8487 0x308e61185d098b7 0xf3a62ec1050a2d 0x3cc0764c5f8e9a)) (q (w 0x318e26685aa98c3 0x318a632c42117c1 0x147c6124c678a32 0xec22e7c5cf11b6) (w 0x17f45f04c258a3e 0xb2432445fd87c6 0xc041a44c698946 0x15fc2be83ec98d7)))) (q (q (q (w 0xd4c33c86a698db 0x1d5c52f83cb0d7a 0x12442cf87a10f2e 0x1c5412a4beb97d6) (w 0x127c4e442558e06 0x2fae2fd8bea98df 0x1862638c2ed0cd1 0x143c2aa4c738d62)) (q (w 0x19445f0845b18eb 0x31de2da85fb0bb6 0x17742ed80330431 0xd3c18c830698f3) (w 0xd4c1e74c7b86a2 0x31fe1a986a698fb 0x32060d085291085 0xfb2641c60507d9))) (q (q (w 0x176a642c5250a36 0x180461f4c878c02 0x31f61588c7c987f 0x204451781a70b39) (w 0x322e1d583ca9913 0x124463b815918a9 0x1e542b785a110ca 0x176c20289c116c2)) (q (w 0x21962e785b50bf6 0x219262ac3ab0799 0x173c29488430342 0x31bc64085ce90cb) (w 0x199a432c86511ca 0x1b4c129868305ca 0x227e44f88dd0e32 0x1d942b386810d71))))) (q (q (q (q (w 0x191c13485eb113e 0x10ac3e9861b0c86 0x2f8c24f86230866 0x16bc46a88dd11ca) (w 0x1f6c4e087f90f96 0x238c5c88b17101a 0x11bc6398c52913f 0x1edc3c08c73978e)) (q (w 0x124c2b3876314c6 0x16bc2d08b610932 0x1f6c3d689c10f2a 0x32045c88b17101a) (w 0x2194470889f0c72 0x173c34a88d511ba 0x220c46d88d911ce 0x32045b0486591c6))) (q (q (w 0x236c43285570b9e 0x18fc35f48659106 0x31de3688770913f 0x3206365871304a5) (w 0x323640687db0cc9 0x21962e7852110c9 0x474647c2ff06a1 0x324e2f285d49923)) (q (w 0x10a25f6cbed0c91 0x6e45c0442989ba 0x173c2948843192b 0xeac385486590ca) (w 0x219643288da992f 0x14a44218c9511b5 0x148443248438b9e 0x124432b48658b9e)))) (q (q (q (w 0x2fae1d58bea9933 0x62a2fec41d0bf9 0x210c5fb4c9b8216 0x1f3c324484390ca) (w 0x219429783b08f9f 0x2072297c5cf1086 0xffc2ed45cf884e 0x21960258b1e9087)) (q (w 0x1ca258fc5af0ba1 0xf3a394c2cb0e02 0x17ec10d4bf78c82 0xb8c3334c9d8c0e) (w 0x15c2454c9f8d06 0x328e33d86989943 0x1394652c11d16fd 0xac1f6873d0432))) (q (q (w 0x1234210843b0882 0x8d41ff88df1496 0x3de07b80ec8e7b 0x145a46fc67b0d79) (w 0x1c1c3b44ca789b6 0xb0c16386d28e0f 0x17bc0fd85d29953 0xcc6198869a9957)) (q (w 0x122a656c30b05e1 0xfbc2e84caf884e 0x32ce01582189963 0x1f863b187e10d11) (w 0x2cca624cc4911b5 0x2ff434f4cb588b2 0x32de03e848a97fb 0x292c65cc45b0ca1))))))) (q (q (q (q (q (q (w 0x121a65dc4b70bf6 0x12dc57b4cbd8a1e 0x32fe25e8b3895ef 0xffc5258bdd0919) (w 0x2ff65fe833c97bb 0x2f7a660c6210ca9 0x22b2661c3e307f2 0x32e45f048ad88b6)) (q (w 0x22b64568b3c9973 0xbba282c4590a09 0x1e742d04cc58e5a 0x1cf42488cc78c86) (w 0xffc42185e30bca 0x186c3e988648e7b 0x203c5f18b171552 0x235446e85af1722))) (q (q (w 0x238c47286230a5e 0x235c39e88da90cb 0x1140c6473d8a5e 0x2f8e128814d0c3a) (w 0x188c432873d11c1 0x238c2b5856711ca 0x236c624855d11b2 0x21962fd88428e7b)) (q (w 0x1744664c5e517c1 0x123424583ef0876 0x333624285549997 0xe2c30d4ccf8a2e) (w 0x136c332866b0d62 0x634082813d199e 0x16bc665807d153e 0x1684248886511c2)))) (q (q (q (w 0x1f643d686ff0f2a 0x203436089c1162e 0x1ab446985571722 0x23642da873d11c6) (w 0x239c46d8c490aba 0x18621c5c52f11ae 0x1db42d78be3086e 0x19445318c4f0c42)) (q (w 0x16842f2840f0922 0x269c37f87950d32 0x203436089c1162e 0x23a433d86391722) (w 0x159c46a88dd0716 0x238c35688d30ad6 0x157446c85b50e7a 0x14bc47388db1892))) (q (q (w 0x14be20785d08717 0x1cf61d582e914a5 0x2364354838b1105 0xe2e46d8c490aba) (w 0x1782469c217177d 0x13d246bc2170806 0x3845bf48dd8a06 0x10844ef48e181d2)) (q (w 0x1f9c34c48e38bb6 0x26e64dc85a097c7 0x8621fdc3fb190d 0x116c2434c49845e) (w 0x16845fb869e990f 0x270451789a70e9a 0xe2a5fbc811101a 0x2cfa1c5c8db1792))))) (q (q (q (q (w 0x309447348db97e2 0x309633d8a509793 0x2f241c585211825 0x29041c9438b8716) (w 0x2f2603e84889483 0x304e17787310ec9 0x1f0a668c10b0861 0x2f5c5ba47c38eee)) (q (w 0x334e36d839297af 0x178a66ac73b0679 0x17ec2ed4cd79706 0x1a46284869099b3) (w 0x18b266dc3290d4d 0x1a6a66ec6870d0a 0x157464b4cdf94c2 0x2e9e2b78ba699c3))) (q (q (w 0x338e1dd856f0e15 0x3152672c3691201 0x1112519c55d1466 0x1afa673c48f0972) (w 0x140c4f04ce98766 0x18b2675cb410802 0x31522f9c5f10be6 0x1b5c5964b9d973a)) (q (w 0x27c262848a8daf 0x33be053848a99db 0x33c60a4814d0da1 0x33ce1b183b70795) (w 0xedc1e583130d79 0xacc15b86ca99eb 0xeac5788c5499ef 0x52c0a786ce95e3)))) (q (q (q (w 0x160c2c083ec99f3 0xe941b083ca99f7 0xacc15b81de99fb 0x3c00688a499ff) (w 0x19ec3324d0191ee 0xac1508c489a07 0xfa43548bde9893 0x34060048d009a0b)) (q (w 0xaaa683c0a10559 0xb3c1554d0985aa 0x3436053848e9a17 0x343e589821d055d) (w 0xaba688c033055d 0x19da349c2ad0d26 0x82c2ee42fd85fa 0x345622b84449a27))) (q (q (w 0x5ea680c8f71a01 0x2fe268bc0f902ae 0x17525fcc2bd0bce 0x6024e5c69f1396) (w 0x87268cc17d01b6 0x82c1534d1b846a 0x5ec141807a9a3b 0xac45964d1f82f2)) (q (w 0x1b161a986c49a43 0x348e0a285930319 0x2984692c529109d 0x32dc0c44d2786b2) (w 0x278c1c887470db2 0x2c2c0fa82ae996f 0x22e42a88baa9a53 0x23841ff848f00aa)))))) (q (q (q (q (q (w 0x2c12695ca0113c6 0xe8c1e64b47968e 0x34be1a88b049a5b 0xa6433581fd168d) (w 0x1f543e58a5b1012 0x2acc5324b47965a 0x1204642889d13be 0x2a4444c89e3084e)) (q (w 0x1aa42da889b161a 0x2e945324d319402 0x155444e8ad91a56 0x28045488b35190a) (w 0x226c3118d310922 0x226427286a9161a 0x12e425f84c507da 0x12fe50089e31522))) (q (q (w 0x2e962aa80e11171 0x22742d78ad91399 0x34ce354889a9a63 0x3214586881d1a62) (w 0x12fc4f18a4b14ca 0x20765488a011132 0x2c3c0ac83b310bd 0x2a3c311824d1172)) (q (w 0x4f45d48b85110e 0x155435686a9161a 0x278c5258a651402 0x2c8c562861a9a6b) (w 0x2a3c1d98623049a 0x1ab43548887161a 0xecc5684ac59402 0x31b4562885e95a3)))) (q (q (q (w 0x26845858d350aae 0x29945008a91103a 0x278c25f88991496 0x207625f89e31672) (w 0x2b1620080a30911 0x2c5c14b8add0c35 0x17443d887ab14b6 0x2c3454785e5049a)) (q (w 0x15543568b77110e 0xfbc5258a650d52 0x278c243848b00fa 0x308a59cca911402) (w 0x2b443a286210f5e 0x1aa45868a8f1572 0x221c42f8c239402 0x2ce409e816102b2))) (q (q (w 0x122c1f780a51616 0x2804277881d090e 0x12fc4f18a4b14ca 0x22e404f848a903b) (w 0x12fc4f18ac5103a 0x1004051848c903b 0xfb428d88ac9a6b 0x12341ff83f91a6f)) (q (w 0x207425f843b1522 0x178a69cca0113c6 0x221c456871f03ea 0x341444d85b50d5a) (w 0x2c34632843b07da 0xd7c0528b0b00fa 0x26d45818c85113a 0x4745828a910876))))) (q (q (q (q (w 0x13bc69c84850a2e 0x110425f8d351172 0x12fe4f18a01103a 0x22e238fc1f50531) (w 0x34c2632c11d023e 0xfb4354889b0a36 0xfbc1ff83f914ca 0x278c500843b1522)) (q (w 0x207458684bf1132 0x22745598d329a0b 0x10ec2138a91190a 0x207458689e31402) (w 0x16d2698c4bf1132 0x32144718d338d52 0x299269cca011522 0x12fc6828d391a62))) (q (q (w 0x28044f1881d0876 0x278c5d58ba4897f 0xba439a481d9402 0x226c547888715b2) (w 0x2c141af86a90d5a 0x145c0828a0118ca 0x26d45818c85113a 0x1542aa47359522)) (q (w 0x1104243848f166a 0x278c5488735174b 0x2cd440e47359402 0x10ec2438ba5103b) (w 0x278c54885170e6a 0x297c59147359402 0x168c44c8bab8f2e 0x2c8a682c491096e)))) (q (q (q (w 0x11aa515c4b11456 0x5c435f80630c42 0x1e843cb86f314be 0x11ac13f807880c7) (w 0x89438140798cae 0x175c2e8875d01de 0x1bcc4c8876f02de 0x92c40287f9086e)) (q (w 0x2b1c58786bf04a2 0x168c25680790c42 0x11b42248d0500c6 0x2264448888910fe) (w 0xecc0d8856f1456 0x2b82031c81910be 0x2c143fc83511322 0x321456c87d70e92))) (q (q (w 0x2a3c42f856f00c6 0x39c0ac88871136 0x155435686a9027a 0x223c50085371522) (w 0x22e41f78b0d097e 0x1cd428989e30802 0x1ec43ab8c5480c7 0x195c2f282b10ba2)) (q (w 0xecc51588990ca2 0x1aa454786ad110e 0xfb442f84650362 0x155c59a850718da) (w 0x223c5008a9100c6 0xfbc58684bf1032 0x18e4f1873507f2 0x29c44c8b391615))))))))) (q (q (q (q (q (q (q (q (w 0xecc59a848b1456 0x18c58686ad110e 0x31b442f81b10aae 0x28044f1873507f2) (w 0x12fc40c888f1522 0x1e459a8b8480f3 0x1e603189e31522 0x321452f8ad90e91)) (q (w 0x15bc2d18d050f2e 0x217c24883b30362 0x5745c288871136 0x1e42aa86ad0d52) (w 0x28044f18a9100c6 0x2c3425f8819111e 0x188c69b889880c7 0x17342b783b3158e))) (q (q (w 0xfe421d8481084e 0x3be174866680f3 0x217c07d81c91a3d 0x15344438a8f00f2) (w 0x147435686a90aa6 0x10ec22083ed1172 0x1cd420083f900c6 0x223c50089e31522)) (q (w 0x190a031cb0d097e 0x2b642f386651592 0xba46974079913a 0x174c33581f505be) (w 0x190c3e589911012 0x1a0c34089d281f7 0x186c332824b02df 0x22e20b8cab11012)))) (q (q (q (w 0x2c2c0d8c0a70152 0x5c43e58b2d057e 0x278407d85eb0bd2 0xfb4224850f0a22) (w 0x222443f89e31522 0x221c27284ef1122 0x12c458686230d5a 0x226444784bf1032)) (q (w 0x2804276889b151e 0x1e4292806309b6 0x223c44c84b10c46 0x136c58684bf1032) (w 0x28042768a8f1136 0x2dc42e8407980c6 0x1efc52d87ad140a 0x188430d40fb8f8a))) (q (q (w 0x2c2c235824d01f6 0x1f445c80a7009a 0x121c2458ba907de 0x1e465f83ed096e) (w 0x1ab42a5854f110e 0x13bc58689e31522 0x18c2768a8f09ca 0x296c38f40639402)) (q (w 0x3ee381876e80f3 0x18943138437061e 0x187c332866b03f2 0x2ac440482950c36) (w 0x5c63ea87cb14b6 0x32141f68c3b11c5 0xffc548843b0b6a 0x13b44f18063112a))))) (q (q (q (q (w 0x3352112ca0109ca 0x1a6458287f306be 0x2b64581810518ca 0x32144da8b7f113a) (w 0x178c2f281f5044a 0x2a4444d85b50bb6 0x10ec031889507fe 0x1aa44f18a010882)) (q (w 0x13bc2aa42259402 0x2a440158b351172 0xffc2478a4b1402 0x22541128d2b13c6) (w 0x16d42f1454b80c6 0x278c1ff854b0a9b 0x280403188950d52 0x2804354854c8a97))) (q (q (w 0x278c031889507fe 0x284c57f88988aa7 0x107c4db83ed0f96 0x9342ed829b0bca) (w 0x1ab44438b0d0b6a 0x292c25f88191522 0x280444786a900fa 0x123c2a580a71616)) (q (w 0x18c44a83ff044a 0x8962a981f513c6 0x152c11284e51749 0x2a44031889507fe) (w 0x2baa031ca0113c6 0x176c2f185e503ea 0x12fe3f38b20844b 0x25641af8d330449)))) (q (q (q (w 0x41428e851b1606 0xffc5d28c65160a 0x2a4450080630b1e 0x28022a5c9e316fe) (w 0x207452545538d52 0x176c21083ed0876 0x2e942a585530b6a 0x278c54883ff16fe)) (q (w 0x2074243454b9402 0x278c5008ba50a2e 0x1ab448446259522 0xd7c082833b05d2) (w 0x31945828c8512b2 0x26d45818517174a 0x28044f186250876 0x189e031858f1522))) (q (q (w 0x189c39987e7155d 0x2c14642895906be 0x2c0c28b8ba518ca 0x255c312843b136a) (w 0x278c50080630b1e 0x189650086a91522 0x1314415808715cd 0x5644388c23032a)) (q (w 0x93458189e3027a 0x163c50086ad1212 0x1204456462780c6 0x193413d82aa8903) (w 0xb3c54d464d945a 0xd4c52846f383ce 0x1bcc1328d0f0696 0xecc45f84830c9a)))))) (q (q (q (q (q (w 0x189c4388b0b032a 0x12042aa80e702b2 0x256433d89cd12aa 0xfbc5488c850a0e) (w 0x2c341f4895707f2 0x152c5328553151e 0x100445c851d1606 0x1ab448489e30c4a)) (q (w 0x144c031858f1402 0xecc43844818c4a 0x189e2ab857d0d7a 0x50c2aa857d10e1) (w 0x3484155464d827a 0x2b444008b0b1552 0x1c7e1d986230d76 0x264455c8d290bad))) (q (q (w 0x1cce40287f90db6 0x92c17285ef1611 0xe4c1c885d118a6 0xecc36d89911012) (w 0x189c43888050ff2 0x253450085370afa 0x13dc031858f116e 0x21c3de45ef8cf6)) (q (w 0x1db45858437049a 0x194c53182af0562 0x175c2f285ed03ea 0x14dc4f1846d0ba2) (w 0x163c4a6891d1402 0xac462a462780c6 0x2ae458582ab0e6b 0x189c3d887570db6)))) (q (q (q (w 0x1af435d84550c42 0x131441581970e66 0x12441d9871f12aa 0x16c0ae8b8510e2) (w 0x19ec2f7855500aa 0x2424326851b12b2 0x120401f84410d5a 0x29945008b0d151e)) (q (w 0x278c31283ef0a96 0x18c2c7855312ae 0x1d5c4d7448189ee 0x7d41a985d70f62) (w 0x2c8a2f7c3510696 0x155439f85570ff2 0x189e16f80e70722 0x1ebc29489970ba1))) (q (q (w 0xe440858745109e 0x17bc58282e9196e 0x122c05388b90c4e 0x2c344ab840107de) (w 0x152c5328553151e 0x65c35689090766 0xfb421d89a11056 0x2a4431283f90902)) (q (w 0x18c2c789e31402 0x17ac2f4816e8bdf 0x124424187a90e3e 0x2c3c122824b0bde) (w 0x22dc4a6891d0766 0x2a3c224895707de 0x188c356890914ca 0xfe424083ed161a))))) (q (q (q (q (w 0x18c2c78a910c4a 0x278c500854b0aa6 0x5740ac88b882df 0x10ec2008c6d0aaa) (w 0x18941fc848107da 0x17be50089e31522 0x2b44585851302dd 0x2a3c58689550c46)) (q (w 0x50c2a58a650aa6 0x1ab448485ef10e2 0x18c2c78a010c4a 0x2c141748cb682df) (w 0x189e031810518ca 0x14a4333867b12b1 0x42c3a1884f0fb6 0x163c1748cb70722))) (q (q (w 0x39c2aa464d80c6 0x17940fa8b7706a2 0x183a38fc5d10bae 0x81c1508a170d4a) (w 0xe4416f83510696 0x2c1438f87b10db6 0x22e40cb86270c9a 0x2c2c4d080a71056)) (q (w 0x5bc25b848b1846 0x17bc43881430766 0x10ec54786ad1212 0x154c4ab848107da) (w 0x18941f7840107f2 0x163c50089e31522 0x5be2a58a6500c6 0x19142e9828d0c35)))) (q (q (q (w 0x120655487af0f82 0xa2c4c187250531 0x152c0538b0a8a97 0x10ec24384b90922) (w 0x7d40158c851172 0x176c2f188e30bca 0x278c54889e100fa 0x139427780630b1e)) (q (w 0x18e40b7850f1402 0x2a440d889e08a97 0x280427284ef13c6 0x5c20d8c16f0a1e) (w 0x12444848b2d049a 0x27c24389830d5a 0x278c236803f0882 0x136c45b894d0a6e))) (q (q (w 0x6c4585850f12ae 0x152c5328a8f161a 0x13b4031858f0b6a 0x2d1a0b8ca0102de) (w 0x2c2c288895709b6 0x152c5328a8f161a 0x28040b784ed0b6a 0x18c2c781b11306)) (q (w 0x12442a784868363 0x22e401580a30362 0x143c27789e302e2 0x278403e8a0102de) (w 0x280427289e31522 0x5ba0b8c16f0a1e 0x28720d8ca010a9e 0x6c42a5c487197e))))))) (q (q (q (q (q (q (w 0x2a44287817112aa 0x1394031858f13c6 0x27b2031ca0102de 0x2cb20b7cb2d049a) (w 0x2c8c4008aa90592 0x6c61ac8a5282e3 0x7622a9c8dd1681 0x345424645ef81c6)) (q (w 0x189e512848c8c4b 0x19361d3862b0d75 0x101e28b8417080d 0x9ac569471f89de) (w 0xb2436b8c548e4b 0x1cce109834e8daf 0x1d0e0eb81d5055d 0x122c1ff805f1a1d))) (q (q (w 0x8d410c4745891a 0x1fb23a4c5db0bc6 0x1d041c9476d81ce 0xea40d783cc8e83) (w 0x1e5e2788c608edf 0x2d023d4cd2711e5 0x131441547bd8a06 0x1f5e15e82bb12aa)) (q (w 0x1872400c5ad0c3d 0xffc2f1481d8e3a 0x260e1ff87489173 0x7f412685af0fd5) (w 0x8c4183834a8fd7 0x26be63d821b03d2 0xa524f1c8dd0a2d 0x7e456949ed857a)))) (q (q (q (w 0x1e742d141f983fe 0x16bc33245a3965a 0x284e15f88229403 0xfd250ec4270911) (w 0x1362383c3d10e0e 0x123c24583f908be 0x19a63ec8668944b 0xce2515ca5b0529)) (q (w 0x210c4ae4a5185d2 0x2dfa532c5c50b8e 0x189e1ff89d90c4e 0x2a3e281850f13c1) (w 0x122a38dc71b0529 0x16f45694a91887a 0x31dc21b4aaf87ae 0x26bc0158c7a958f))) (q (q (w 0xac01685e29593 0x2b8633d869a95a3 0x182573c2bb18a9 0x12446574aeb848a) (w 0x2b2e56586ba95ff 0x12f45f084190919 0x2c0e2fd85dc897b 0x2c1617083af071d)) (q (w 0x1aea584c67b1291 0x16bc3334b0b8c46 0x22c04c8818961b 0x222c04388269643) (w 0x29e41c54b219642 0x2d1e29080629673 0x308e0fe87210535 0x2a7a630c49f198d))))) (q (q (q (q (w 0x7f452c4c658132 0x31de1dd887094b3 0x2414445814310d9 0x22640a18878996f) (w 0x50c4384cc79226 0x34162b7859c99ab 0x191268ac49f08f5 0x2c643604d21857a)) (q (w 0x1c5a693c3ab1633 0x1e12694c2530d9e 0x34ae4b4800d0012 0x243400680091151) (w 0x2fbe2178bee9a5f 0x240eb81d5054d 0x1546084d31801a 0x34ba608c2ab054e))) (q (q (w 0x1aac1824d2f801e 0x3c6984d378742 0x2400687669a63 0x34e6449800f1126) (w 0x28b2565cacb0d35 0x34ee329865908c2 0x34f611b8231054d 0x21ba69fc3ef0bc5)) (q (w 0x24da6a0c56f0aba 0xe0a6a1c4a10962 0x10843074d458a42 0x35262ae859e9a8f) (w 0x101a6a5c42f08f1 0x8441a84d4d89e2 0x354635288429a9f 0x20da6a9c67b1271)))) (q (q (q (w 0x1aac4f14d558cf6 0xe840718d3693c7 0x35662d788f89aaf 0x1ea6adc39f055d) (w 0x35045554d5d88ce 0x357e31188969557 0x358656882150559 0x75c69c82091a0d)) (q (w 0x752104c25904be 0xaac15380a1013a 0x2743b342098412 0x16d42ee4d638142) (w 0x133c1f64d658d56 0xbc15644cf8992 0xb3c69c4d678052 0x10845e04d6985a6))) (q (q (w 0x35ae3488bc18d4e 0xd2226bc3e909ad 0x28c3b34d6d853a 0x127c2cf4d6f813e) (w 0x35ce2f386449ae3 0xb6469c4d75857a 0x33c6264d7785ae 0x1d643654c4d8616)) (q (w 0x35ee2fd86529af3 0x28d62c8842f1469 0x22326bec07d0555 0x10bc2a34d7f885e) (w 0x134626883ec9b03 0x3b24d1c2b11345 0x188c3e84d83823a 0x165c0318ce08fa3)))))) (q (q (q (q (q (w 0x3616210861099c3 0x186a6c3c6a5047e 0x15744464d89849a 0x363630185dc9b17) (w 0x363e26180a50915 0x27562d789d5101d 0x2a6a6c8c41f0c21 0xc1a6c9c1ef050a)) (q (w 0x19be18f866f01d6 0x36562bc843f0aa9 0xc1a6cbc057054d 0x38e1a7834901c6) (w 0xab23a2c0a70e89 0xf8c5b74d979b2e 0x13042698b209b33 0x38c1cb83489b37))) (q (q (w 0x8ec11a82ac9b3b 0x12f61f184bc9b3f 0x326a6d0c6071a75 0x6ec4474c9b832a) (w 0x23ba503ca071032 0x2cfa6d1c8fd093e 0x2644774da58af2 0x18de2e486369b4f)) (q (w 0x345a5e1c5931785 0x3c4674d17877a 0x353e08f8d4e919f 0x2f4260ec5931839) (w 0x16445ba4bd18b2a 0x27fe2c989fe96eb 0x31826d4c58f1021 0x74c5574c618b1a)))) (q (q (q (w 0x204e1f48812955f 0x1d123f0c5c30fc1 0x73c6944745800a 0x2f065508bc09a53) (w 0x3682671c1b319c5 0x17043164da183ce 0x28ce2c58a328c5b 0x33722f9c5bf0be5)) (q (w 0x7340fc4cdd8b82 0x2eb62df8bac83f3 0x278a68ac58d1a29 0x16346b849e38d5a) (w 0x1bce0f786f29ae3 0x26a461c5911185 0x34ba6d5c6c90dc2 0xa46104d2f921a))) (q (q (w 0x36b61088c7a9843 0x346a6d7c5af0ba5 0x21b26d8c0330bb2 0x9926d9c8170942) (w 0x36d61538d9704f6 0x34ea6dbc3e31459 0x17243294db98bca 0x36dc3074dbb8b8e)) (q (w 0x36f61098bc09b6f 0x18426dfc05b1821 0x75a62dc5dd18b6 0x31442fb4dc1823a) (w 0x370e2fd86a68bef 0x371641584a31259 0x371e05480a70ecd 0xd2a6e4c2f70691))))) (q (q (q (q (w 0x20f26e5c6a7063e 0x179c4c04dcd8236 0x179c4bd4dcf92e6 0x3c3a14dd192de) (w 0x3400787a29ba7 0x187a6eac96d0012 0x11a45f04dd7885e 0x3840b24dd98ca2)) (q (w 0x365c01480ac9bb7 0x109401e4ddd855a 0x377e08d834a884b 0x25a26f0c583167d) (w 0x34aa6f1c96d0cf6 0x3400787a30cf6 0x76a695cde30012 0x1714004800d001e))) (q (q (w 0x379e17a88ce9bcb 0x24e26f4c00f03a9 0x25f26f5c8370946 0x9ac6404ded8cf6) (w 0x406080832c9bdf 0x2cfa6f8c67b1201 0x179c34d4df38876 0x50409f86d09beb)) (q (w 0x5065d58d70827f 0xe825d5c1090da1 0xd2a6fbc3bd05ea 0xbc1a54df9823a) (w 0x1d92635c30118d6 0x1543b34dfb9952 0x145c20b8b329bfb 0x37fe10882ae9667)))) (q (q (q (w 0x37e26fbc15b1bed 0x3841a54e0185fe 0x37f2701c2ff0742 0xafc40c4dfd8052) (w 0x36de6db8d3a9c0b 0x379a703c2130691 0x38261a5834f041e 0x3042405c80b11bd)) (q (w 0x1a443534e0b82c2 0x383e174833a9c1b 0x3846408877708fd 0x20f23a0c741052d) (w 0x3692709c84d0b26 0x3856709806310a6 0x385e007800903ad 0x27fc70cc14310dd))) (q (q (w 0x20745014e1b831a 0x93458a481d849a 0x38762d78942962b 0x387e496842f1279) (w 0x3862710c4cb07d9 0x10bc3fa4e1982a2 0x388e2fd8c788feb 0x3896475824d11f5)) (q (w 0x389e0318b611211 0x38a60318b6112ad 0x3400780091491 0x51c0a8885e9c57) (w 0x16442c9888a9c5b 0xa5c4fa89fe9c5f 0x38ce00680109c63 0x1dfa715c94f1c55)))))))) (q (q (q (q (q (q (q (w 0x2574006800f0012 0x38c60438e309c6b 0x2f6a515ca2b0d81 0x10c3924bdb8b2a) (w 0x326a71bc299052a 0x14241924e398286 0x38f615e83cc9c77 0xf2a71fc4c50ca9)) (q (w 0x75a720c359033e 0x24b2721c1150232 0x1e2c60e4e458132 0x1426284868e983b) (w 0x5ec0bb80730b09 0x23ec0fe896e9c8f 0x2fd2724c2991406 0x7b45a44bf586b6))) (q (q (w 0x392e2518a749693 0x302520ca410a8d 0x5f2726c2870502 0x9347184e4f8aae) (w 0x39462b387629c63 0x2f9a729c3691869 0x9e41324be7876e 0x395665487e284f3)) (q (w 0x1d9244fc89f138d 0x1a2272bc56b0ace 0x1aea72ac3131caa 0x15ac7284e5997ce) (w 0x85c08b834e9ca3 0x397632e80e29cb7 0x1d925dfc215177d 0x6c1024e5f8be2)))) (q (q (q (w 0x80a730c295052e 0x367c62d4203803e 0x1a5c35d4d9f8bba 0x1940bb4e638c8a) (w 0x1a6c35986449ccb 0x1b2c3868e609ccf 0x14e427c8b1c9cc3 0x2ade0518ab68a73)) (q (w 0x2a5a58ec07d195d 0x1f0430d4e69813a 0x39b605382aa9cd7 0x39be05482110559) (w 0x2e343698e5716c1 0x1d344e0879519e6 0x11042454e719382 0x5343614e73813e))) (q (q (w 0x36361058d8c9ceb 0xf32318c7030c61 0x34ea56ec6bf15ba 0x203a73bcd7b04f6) (w 0x195a73cc6231cd6 0x334c3604e7b89a6 0x163c0d38c0699a7 0x39f65f88b6e8b1f)) (q (w 0x39fe35f86150a8d 0x3522740c07d0559 0x43c3614d498962 0x3a1625a8b6e9d07) (w 0x346a743c4a51bf5 0x1c343654d1b8056 0x14ae2958c629d13 0x133a745c4b10c8d))))) (q (q (q (q (w 0x2f42746c5ab0a5a 0x10342fc4e8f93e6 0xfb2748c5d30bae 0x3a4e32b8aa508ca) (w 0x1b2c73ac1491ce9 0x3a0e0868e829d2b 0x2c6274bc55d0d79 0x160c5a14b19849a)) (q (w 0x19fc33345838b56 0x16c63d281df0b62 0x3a66049808d0d9d 0x1962749c5071d25) (w 0xadc14a4e9b8982 0x320a74ec2f103f2 0x320e32b86590c66 0x320c268c4cb09a1))) (q (q (w 0x3a86126838e9d3f 0xe4c1c780d31959 0xfc424c8478995b 0x10e63b887650872) (w 0xd246cb8d670bdd 0x35aa751c2130e66 0xe42752cbc1063e 0x1bd439f899d13f6)) (q (w 0x27ee0a883cd0e9a 0x3a9e6cb8265054d 0x2ef2754c55716c1 0x6f40be4bbd847e) (w 0x3ab63dc8e909d57 0xaf460d4eaf8da6 0x3ace04c89fe9d63 0x38a75ace9919fd)))) (q (q (q (w 0x2c7430e4eb7840e 0x3ae6082834e963b 0x3a3275dc4c91685 0x9343a04e8d8386) (w 0x3af633d887a8e83 0xbca75fc35b10cd 0x15744a54ec197b2 0x3026604897e9d87)) (q (w 0x1bbe36486ef02a9 0x27d60c789f50535 0x7d414882ad0715 0x3b02762c2b100fa) (w 0x2b92760c1d101a6 0xb141e74ec78576 0x2c4a765c3571d93 0xeec4364ecd814e))) (q (q (w 0x3b461aa86ca9d9f 0x3b4e04780950ddd 0x3b56142827d1af5 0x20d276bc0a9055d) (w 0x350e6a18827093e 0x24aa76cc6030bc1 0x16842ae8edb8942 0x15746064edd8b3a)) (q (w 0x181c16c8658981b 0xb341554edf898a 0x369c4424ee184b2 0x2bbc67288449b4f) (w 0x3b8e45986ee99cb 0xab2772c099031d 0x201a773c2d1040e 0x3470b4ee9857a)))))) (q (q (q (q (q (w 0x3c00681649c2f 0x3bb62af8b609dd7 0x3bbe15d808b15c9 0x3bc641c835b1041) (w 0xd225d8c2bd1761 0x1e746b84ef383aa 0x1e745c34bb19762 0x15744144ef59ae2)) (q (w 0xe0644083809def 0x251a440c3bb10f1 0x1d9277cc879028a 0x301a2b4c56d0ad2) (w 0x15b6442889d06b6 0x2f9a03cc079069d 0x54439b4efb86ce 0x1b0408280789dfb))) (q (q (w 0x51c4364079953e 0x83c0714eff9256 0x1b6414789fe81c7 0xeac4088c1b19a6) (w 0x16fc34c4f0182a2 0xd4c1a74f038b86 0xe2414b4f0583ea 0xa6478283ce9e0f)) (q (w 0x3c2616f8dde9e0b 0x151a785c6d91a45 0x2e444e38a6b0896 0x1c0b24f0d8ab6) (w 0x2f9c72b4165800a 0x240078e329e1f 0x3c461dd887c9c67 0x3c4e002800702d5)))) (q (q (q (w 0x5e278ac15111d5 0x4ea2bec57d01fe 0x5644584f1781fa 0x7647794f1982ba) (w 0x2bd657a897a9de7 0x377a088c6e70221 0x1f82373c36d05f2 0xaf45fa47e1881e)) (q (w 0x33dc38682049e37 0x3c7e1748b9e9e3b 0x205a790c49f14e9 0x76a791c1b30376) (w 0x1512792c5b7042e 0x1b3a214c5470852 0xef469c4f278086 0x188c49b4f29877e))) (q (q (w 0x3afc43e4f2b926a 0x23bc1ad893a9d7f 0x34041ad8dd49e5b 0x2400787929a03) (w 0x246c4e94f2f801a 0x274a798c93f1166 0x3cce4628963124a 0x3cd6158807d0181)) (q (w 0x3cde32982851a75 0x5e279cc55d1289 0x370a141c3c10506 0x9d470b4f3b8d1a) (w 0x3cfe0fe8dae9e7b 0x2ae2702ce051131 0x245c43e889d0286 0x244c12689769e83))))) (q (q (q (q (w 0x20cc0b788349e87 0x2644434f459046 0x5bc44c4f47920a 0x284c489416f910e) (w 0x24dc15f88269427 0x27ce4f98e1a9e93 0x23c27a5c19710e1 0x6e441e4f4d9702)) (q (w 0x2445a4f4f834e 0x20ea7a8c00f001a 0x217a7a9c1a10336 0x3d4e7a9883d035a) (w 0x3d42797c9651e5d 0x20bc7194f519282 0x3d562b788789c67 0x5dc0be850d0205))) (q (q (w 0x167476e8ef68a1b 0x3d6622c80609eaf 0x3bda7adc45b0cad 0x108c01e4f5d810e) (w 0x19e03380be8847 0x76a7afc3e90a69 0x25ea7b0c11d023e 0x5742aa4f419e82)) (q (w 0x24e425088369ec7 0x3d9e0758b7e9ecb 0x238a7b4cb5f12f9 0x21d27b5c3ff14ca) (w 0x3daa7b6cebd137a 0x7a40714f6b8b9a 0x329e1f78ca681c7 0x25fa7b7c5c70bb5)))) (q (q (q (w 0x26f44ae4f699ed2 0x3cbc6ea8de71a56 0x35544de4d2b85ea 0x273e41c89cf106a) (w 0x3dc646780090fd9 0x37a600680091bd1 0x27827b9c5e713b5 0x17fc69d4f7587fe)) (q (w 0x195c22d8bde9eef 0x241a7bcc3ff1496 0x1f3a7bdc869028a 0x37b458647cf8bce) (w 0x2c2a7bec97d12ee 0x25c44b9896f0cf6 0x3dfe2588b2c9617 0x3e065bd899d10dd))) (q (q (w 0x1e27c1c623172d 0x47c2f74079810e 0x1947274f858692 0x83c11d85dc9f0f) (w 0x20e4745897e9f13 0x27242b78db29d17 0x2c8c4a34f8b96c2 0x3e3e33d8bb29f1b)) (q (w 0x352a212c2410849 0xdbc6e54d4b8b22 0x2e362c68b8c9b97 0x2a6a6a4c58b1a91) (w 0x16fc2fb4a9b9b76 0x32060e78c808bef 0x18c26f7c1cf1bdd 0xf5429c46318b82))))))) (q (q (q (q (q (q (w 0x3b8e48d8ee28a73 0x320a173c1d105cd 0x7bc74f4c8383de 0x31962ca8c649d3f) (w 0x38426b5caa11ad5 0x2a847524e118b22 0x3a3e2ca8e8e9d4b 0x36626fec0e11bf9)) (q (w 0x16446c04d9987ce 0x3a4e6dd8e929b03 0x303274fc2d71d3d 0x6cc5d3458b8b16) (w 0x10a62c88428974f 0x135a21cc58d0871 0x354c4de44d787ca 0x25c22c6c9371266))) (q (q (w 0x273a2c8c97f1efa 0x188c41949cf8962 0x23746104c0d8c8a 0x3e4e13d8e169f23) (w 0x1d027cac62312a5 0xafc41947418766 0x21a27cbc24d1e86 0x15527ccc9070aca)) (q (w 0x6744264f9b8a06 0x205a7cec88d1052 0x65c691419d833a 0x2df65be883c9f3f) (w 0x3e8644c819510f1 0x6765be81950339 0x35ca296c52d18c5 0x26b44de4fa38c46)))) (q (q (q (w 0xbfc0ec49ad9ae6 0x3e9e1098c5a9f4b 0x373a662c0031989 0x2c2a7d4c9db16be) (w 0x36dc54d4b0b8766 0x1aec2b28ebc9b6f 0x2c2635d8b090d7e 0x3c8c4158f4b111d)) (q (w 0x3c8e7d48f689d7b 0x3d2e4848b9310d1 0x36da7d4c4af0ec5 0x8d47534d939b26) (w 0x3eb669d8db71f57 0x1c1a7d0cfa110b1 0x21c2011c5d30046 0x2c2c43a4faf832a))) (q (q (w 0x1dac1fa4b0b921e 0x17ac2f489d29f63 0x1a142b886b893a7 0x77c2548fa89f67) (w 0x3ea6632888e8953 0x3ada7cccf9911bd 0x128c0b74eb783d2 0x225c70288191116)) (q (w 0x50c1c8416f9642 0x132459f4fb58766 0x38ee71d86768993 0x335a7dbc16f1131) (w 0x348a66bc3ff0982 0x241c4348823010e 0x3eee28983509f73 0x225a652c4f11949))))) (q (q (q (q (w 0x1bc2354a05940a 0x217c0d488189f7b 0x22320cec19d16fa 0x221a0d4ce2d1c32) (w 0xfbc5db4b7d9f72 0x3efe12c8e169f73 0x3f061a485ef069d 0x25fc4bd86231d15)) (q (w 0x269c4e789c89d17 0x26fc4ff49cf901a 0x3e3c48a4fc39a92 0x365a7e2c913121e) (w 0xc0c6fc4fc7840e 0x3f2e1b48bf89f93 0x30c05f8065038d 0x3f36119821a838f))) (q (q (w 0x216442a8f8f10b5 0x211a7e7cf2306d2 0x1aa44834fd18372 0x21641d58e529fa7) (w 0x12444cc4fd59226 0xbfc08e87ec9faf 0x3f6e3558fce9fb3 0x250c42683691ee5)) (q (w 0x1d347ea86a90aba 0x3f3c7a789c116c2 0x3e3c3bf4fcf9fb6 0x295c6474fd58f0a) (w 0x1947554a579546 0x2e4c5c08f6d1476 0x2d842ab89c10fce 0xe1477489cf0746)))) (q (q (q (w 0x44c52b4eab8716 0x22547c7889a94af 0x3f547558f6d834e 0x251a52bcfcf14ae) (w 0x2262755cb810d5a 0x3aae7558f8f834e 0x33fc4034a5794ae 0x2d8472b8e5117ce)) (q (w 0x201c1d183a09fb7 0x3b3477082b11a56 0x2742c68a99170a 0x273c63787e70922) (w 0x163612f89c11392 0x3f5455183531e45 0x3db452b8fcf0b1a 0x46c450458d9d56))) (q (q (w 0x295e6fd8d72939f 0x1aea2c6c6ab0b19 0xeac60d867b0c7e 0xe9c4034d2b92e6) (w 0x1d8c3b281df1952 0x261c4c48bb309fa 0x12ac7818d2b0bce 0x1eb41b38363094a)) (q (w 0x27245b087e70ff2 0x3db44e0880d1e46 0x201a695c58d1f8a 0x1aec5d682711f1e) (w 0xd8c2b585670d32 0x3c8c40587e70ff2 0x25c449288c51382 0x34ac1d5897d1bda)))))) (q (q (q (q (q (w 0x2452695c58d1f8a 0x3ac63d4dfb8756 0x12ac66e4eab86a2 0x26245d98d730c92) (w 0x27043e585e7130e 0x3dcc1b3880d0f5a 0x26265c08fd2930f 0xb0c67986a91e61)) (q (w 0x15ac2b384ab058e 0x27245c08c1b0e9a 0x26264c489c116c2 0x22547b983c7130d) (w 0x16346958989034e 0x2e0435489468b1b 0x19406049879f1e 0x261a4c4c1bd013a))) (q (q (w 0xf322c6cd2b0b1a 0x19744d7471b8e36 0x3cc0de813a930f 0x2e3c7e680be99bb) (w 0x26c36f8a62971f 0x273c42046df8956 0x34ae0de8176939f 0x7840f281230705)) (q (w 0x217a4e7c9cf1de6 0x3994766c1b3034e 0xc1c18d831d0326 0x3db60d3888a9ccb) (w 0x1d9a7c7c1a71129 0x3b340ab8fc5834e 0x77c00c8f269f9f 0x27c2138aea9e4f)))) (q (q (q (w 0x16bc49d8b6d0c36 0x25ec03286231e42 0x1f2c58b887d1d16 0x26044e08b9119c6) (w 0x25fc15e89750d56 0x3f643d14aeb91d2 0x3ac44744aeb95d6 0x1634575891712fe)) (q (w 0x2a641588ce295d7 0x157c4e3849f1276 0x3a2e575858d12fe 0x2745898ee11ba9) (w 0x1e5412f8d491072 0x3a2c43e8df71382 0x2bac12f858d12fe 0x3c86356894a9d17))) (q (q (w 0x360a745c58d1d16 0x109c07c854309b6 0x3b84773848b1baa 0x20e4248893b014a) (w 0x15746a489c71ae2 0xbfc4bf8eed10fa 0x2f344e087950f46 0x16347458f211022)) (q (w 0x157444f4d8395d6 0x27043fc8c1b0756 0x3a2e3ca8588913f 0x1b2421380d10a91) (w 0x26c03286e100c2 0x2e841228e8b1072 0x41400c834b05be 0x22744cf815113fe))))) (q (q (q (q (w 0x2bac145846d014e 0x20445e686d9007e 0x24a44a58eed10fa 0x1d341e78353119a) (w 0x360c48b897f1382 0x15644e94e8b8b1a 0x127c6b886490ab6 0xe9c1d28e8b1276)) (q (w 0x25ac49488cd100e 0x25d44e087cb0f2a 0x252c6c1891712fe 0xc246ea49d38b1a) (w 0xaac370825b0e06 0x2334236809b1dce 0x27401f828b12d6 0x31bc49d409b9072))) (q (q (w 0x27fc00c809b0dc3 0xb0c163889d133e 0x252c4e982b10592 0x245c40886d915d6) (w 0x26e2c6897f1b06 0x110424584911391 0x1b8404d8aeb014e 0x1b7a04dc58d12fe)) (q (w 0x17ac2e846df8962 0xe9c1d286630da6 0x15246698ba109c6 0x1c1c02280430f02) (w 0x12ac36f876514c6 0x20343d68811179a 0x645b085591392 0x3bf478686d913fe)))) (q (q (q (w 0x25ac49488cd1022 0xe0a36fc151018e 0x3b410383230266 0xc0c2788fc906a2) (w 0x18fc6194133823a 0x155460d897b084e 0x13bc5b089c90aae 0x11b444e86df1296)) (q (w 0x2c5c09989810516 0x1e8c370897f1722 0x2bac6c189170136 0x26e2c6897f12ea) (w 0x1b7e43e8eed1295 0x26c2c6815b02c6 0x16345ca894a8dc3 0x2e7c08289dc8e07))) (q (q (w 0xea444e87370b1e 0x5744cfc91710fa 0x4f42c686e10e06 0x58436f46e18136) (w 0x163437087a302ae 0x5644cf46df8136 0x1b843d186df0e06 0x26e04d813d0b1a)) (q (w 0x26c36fc1a71139 0x362c5b0409b8b1a 0x1b866a08b608b1b 0x22b2381c05f1941) (w 0x267e246848b07f2 0xaec1c0835300f1 0x267e04f899e80f3 0x101a4e9c09d1a11)))))))))) (q (q (q (q (q (w 0x31940828aeb91ba 0x12444cf4c339256 0x2c04d89c91866 0x2e0403c88291282) (w 0x159c27040798b1a 0xe8c397880b0ec2 0xb7c06b83a105de 0x1f6c1c28667191a)) (q (w 0x25122c6c67b101a 0x1d34679858d0b5e 0x236412f832f1382 0x2e044a1894900f2) (w 0x17b47ed40798d56 0x2d7c679869906ce 0x1d3440689a70cf6 0x17b4609458d9382))) (q (q (w 0x33cc2b386990cce 0xcbc5b08c4b0cf6 0x31c49f891b070a 0x20343ed89a70b5e) (w 0x2e4458b89c10e9a 0x22d44a489451286 0x1e63558b8100f2 0x3f1a46cc3671d91)) (q (w 0x116c59e499f85a6 0x2f7c24383e307d6 0x1aec1388bac9827 0xeac60d8cf30d32) (w 0x1f9c3a685670cf6 0x2d8422889c10ff2 0x81c1534c339392 0x246c6194ca185a6)))) (q (q (q (w 0x241c4a489431166 0x17526a0c0791702 0x246c5d68f310816 0x26244144d839166) (w 0x365c0fa8d830582 0x22d24c4c2b10922 0xd9c426898913ce 0x33cc1e58e5306a6)) (q (w 0x1eb4555856b0ace 0x2d844e48c1b0e9a 0xeac2cb89c1101a 0x32b41468d829313) (w 0x159c1e582b3056e 0x24fc1d58c1b19e6 0x20343d689c10e9a 0x272422886c10db6))) (q (q (w 0x250c32e832f16c2 0x26244f3c9070716 0x2e044a189071a82 0x2324738407980f2) (w 0x262633d8d53124e 0x350649388c91fb5 0x1a6435d85e51981 0x360e35680789983)) (q (w 0xda472986b51389 0x1ad64e0874d16c2 0x216c424883f0b19 0x3c0c08d86b510aa) (w 0x3944d789c10fce 0x2d842ab838b0aaa 0x19ec2048d408b1b 0x276c34c88ad06ce))))) (q (q (q (q (w 0x33cc65c85e50b8e 0x272478184910b1a 0x27043f3874d0136 0x16366c1838b00f2) (w 0x396235ac0eb1775 0xf5c3288e570c42 0xd9c0e885e5081e 0x2d7c5748699191a)) (q (w 0x20343ed87f90cf6 0x27043f38f030922 0x16e424389889777 0x196466082671b6a) (w 0xac41b38fad0cae 0x24541d58c1b0796 0x1d342aa84db1776 0x12445b085570ff2))) (q (q (w 0x27043f38f031392 0x187412586d29313 0x249c46489791cae 0x1ac433d8409122a) (w 0x276c34c88ad06ce 0x109c65c85e50b8e 0x12446798f031312 0x27243a687e7162e)) (q (w 0x16344e08b9116c2 0x102604d80791b06 0x1022072c0e5135d 0x1b8203cc0790d52) (w 0x1b82204c07902b6 0x1e420489cf02ae 0x15bc40544098d5e 0x58c3cf87850776)))) (q (q (w 0x21da0afc15f02c2 0xeac669824d1726 0x2e122c6c5971e96 0x274c4e48f8b0922) (w 0x16c0ae858d0716 0x72c619458d827a 0x22a43c2874b0efe 0xbc433d8cc08dc3)) (q (w 0xc2c158822704d2 0x2e7c4038cd30796 0x1fe42488f030756 0x3d2c4e4874d0fce) (w 0x31c0ac85971382 0x4f4197858d0dc2 0x1e404d840902be 0x2bf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,59485062437019639940388342522091995207),(19,109412682498185),(49,1835103),(51,62870636653077122505597064),(60,5030607089437723988158236232237088),(77,74962256289190918019096670),(113,8929264565456276480169),(114,599232500034115663481835536518),(119,13651113095330338922551),(123,64383048328715367900954771),(125,12212194965348715659298),(128,4949432886693967323635782427803794),(136,14462490561363849658374),(153,9150679535886447886483),(159,123615100178952994481725446),(160,34156102444244794721402912),(175,5030636814204615128913001768009760),(178,119857237680263),(179,119859250954395),(180,1026944424327389391),(183,72543150073184821929435166),(184,4169446096401391386641),(206,85772108693537),(212,119857236893723),(216,2213857014314589954070),(227,554660008236408864685138469000),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209362531),(252,2089335797133173826439968242941962),(257,10847144907794660253719),(258,10847144912192706764806),(260,56523923687580200839815198),(268,819750800968704134),(269,1035923583082487942),(270,1035927981128999046),(274,69823804902845401987997718),(289,70124486732194071539032209),(297,10994520702001000833034),(298,2150183021712667094620374800023562),(299,10994736881380184383498),(304,102266259734699),(305,95669055742090),(306,102266125508746),(316,102266058154122),(321,544750745893543643508466991252),(371,2028404386284037923462673126735878),(375,11289668611578937106450),(377,11289920815357093109778),(382,9003105606938620502163),(386,1089971177462849682),(387,1089973376486105234),(402,136355885252793),(408,113643491678315715204898855),(437,614054529363309102598229131288),(447,136351858475160),(448,423369154452783121),(453,11677712430),(472,1094498417932353582),(496,14794739153262386675778),(506,1468216364308684806),(507,1468229558448218118),(509,1121523315976560841),(515,1035943376841785478),(522,132506990485703),(525,1121528813870252208),(529,92369178402950),(530,128103306305670),(532,57491443542417847953778846112267059206),(536,232749654376493142173167042574),(539,12175256455500821782538),(540,4549806655356813774617112663118893514687528970),(576,1052283189531956009201350492207),(596,18777373889420711654804180977653661713),(605,1085491219147604166),(606,132505044328590),(607,226515032678456),(612,125359426773137),(614,1085492869623087313),(615,1026944424327389329),(616,1085492868750647441),(619,1008923428546789520),(624,1522266157712302098),(625,1522279351851835410),(642,1026942225236975816),(644,16645005554),(646,465519862336850895076083253388),(661,9187564041576979857568),(662,8892357587952867737753),(663,13208332681419164295238),(668,30226650790620134361333778),(677,8892357580805170086086),(678,133056410730662),(681,8929206030203710750855),(692,123314123386407213708361757),(694,9150404767373192331294),(702,66196547657538609962229900),(705,9187505493131415257245),(707,123160135155868),(708,12987016787982039646225),(709,63778184716348),(711,53330340937759),(712,111834788989416825252872242),(721,34156102444244794788413472),(728,549957784193497929607120731413282958934050),(729,194621209395299),(730,1982691),(731,1884387),(732,136355079839911),(741,69520060747405050101547142),(743,114363101438023),(759,98416425255046),(761,299615645683329272013247643682),(762,13282160193960348811304),(763,297137347494716228791800496162),(764,13282196226605859799080),(766,16175128777),(774,1080992019110232232),(775,1117020816129196200),(776,1117024664621220008),(786,8043712772873949134986),(787,1040456872140914830),(790,279807395206457740615961870370),(792,277331515939561726010775109666),(794,16108069036),(795,15906611372),(806,1711431637256331309),(820,1878064824006098994),(823,134704335896755),(836,13724918087124272185396),(839,136355885498580),(840,16443654324),(841,837765749099577482),(858,116010826260627),(864,3539038),(865,14351864145614343323654),(866,209469381222516),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,423369154989801494),(875,4169446089802912104465),(876,3514655),(877,3547451),(878,279806791112572900514021892156),(879,136347495702561),(883,133602945179801),(885,3514649),(886,3547417),(887,1825580289944514897476308764278790),(888,3318043),(889,9150670557827942441133),(890,3383583),(894,1121530459983323305),(895,3547423),(896,14499591230488700059682),(897,114363102224523),(898,14794739135668052885538),(899,30226244894692669781499910),(900,3187043),(901,3579091739246187642912),(902,3186983),(905,3186987),(908,3350827),(909,2213825487468602114080),(910,2973999),(911,8486488675484553076870),(912,2482270),(914,16616688737389691836617105506075492358),(916,2271877479334687806636249575604240),(917,3186995),(920,3350835),(921,1040432681274695830),(922,175933739196448),(923,423355959239458838),(925,3547447),(926,4243016880121228558358),(927,3383611),(928,32340942606690650733887502),(929,788210208669253766),(930,936862534161784971),(932,8523413684433464967302),(939,3547457),(940,3187015),(941,2028448957264014187361744988487686),(942,14647165200672710262850),(943,3285329),(944,3318099),(945,14942313105852063088706),(946,15052993570294320398402),(947,80273610948638),(950,69519986919883712622649478),(951,1441184319573041169),(953,3023183),(954,3481935),(955,3514703),(959,1035908187906162790),(960,3187027),(962,1089951383434608754),(964,2842945),(965,2842911),(966,2842718),(969,1080944184179867760),(971,73448811289628777125167251),(974,3023201),(977,1116972981198831736),(980,123157516910649),(982,3449191),(983,3481959),(989,1860046026913169450),(990,117111881121927),(992,3481963),(993,2974031),(995,1085494518957547718),(996,80273610948714),(999,4464621029226762076208),(1000,508965588745044048),(1001,13577312604388663763017),(1003,8265082711149895884847),(1004,3416435),(1005,3449203),(1008,2434178864865653283477311055216692),(1010,4169401060405050687502),(1013,284758551601656718154589921306),(1014,8486326530506415587462),(1018,264946977058585753522872246294),(1019,68010231737543660301041803),(1021,229255422902332),(1022,1950088878576943126),(1024,1630427866859126826),(1027,51681073430560),(1028,3383667),(1029,544998783139414076),(1030,3440734),(1031,3473502),(1032,3506270),(1033,1013423729370775712),(1038,32644945066125572801159182),(1039,9187564043226448634064),(1056,684627416971264024),(1057,127558852821199),(1073,1657386792460812368),(1074,1121528813870399695),(1088,131951865233469),(1103,4169401061505367498784),(1104,824241204979908742),(1106,819735405792378934),(1108,837749804301860922),(1110,74962293182703809416749256),(1112,927821796849270862),(1114,981864992377716826),(1116,127008761307302),(1119,74962293182703809416757448),(1121,481935743771099215),(1123,1013422079767593006),(1125,13872496542763148877873),(1127,1026919683100868776),(1129,1040455772629557383),(1131,1044962121035997319),(1132,1441218403963764753),(1133,125359426347153),(1134,133055538421906),(1135,1711434386572542012),(1136,127007485812883),(1137,9150666051479402201286),(1217,8523413689381267292294),(1218,131953073455153),(1219,569508639874179046496250413171),(1221,125358554357963),(1222,113813011112078),(1223,11142049619144025038865),(1224,3383655),(1225,2629919),(1226,11843233051280771596310),(1227,9150621011627119288416),(1228,936862535503691847),(1229,157783945510944),(1230,10551947470165694996502),(1231,1085468127255666827),(1232,932357836364963985),(1233,238056146141216),(1234,157783677075488),(1235,3449209),(1236,3088705),(1237,4464634540572849602592),(1238,4464634545524142039088),(1239,599232499111764944048062873734),(1240,8264979067335235330075),(1241,299616550422010319259375419406),(1242,15302492313),(1243,3383599),(1244,36574286156395327020204064),(1245,193520556703775),(1246,1693419988130340967),(1247,2892063),(1248,3383390),(1249,3088695),(1250,66528238878776),(1251,436900847076114464),(1252,53332622835744),(1253,4464580496828504932390),(1254,4464634545523806453830),(1255,1116993322700849286),(1256,1080943081916342302),(1257,1085463728873414795),(1258,4243233078744483151910),(1259,1697913690944749606),(1260,127007486197902),(1261,66527433572408),(1262,100615380738099),(1263,74962256293719262832951494),(1264,1026937277166174350),(1265,108864201736338),(1266,1026937277300465809),(1267,330792680374056865423200676055248217522208),(1268,8412670174545636294795),(1269,11142297321521979711530),(1270,1360149213027319846),(1271,1441214006924009504),(1272,3468343687822224572433),(1273,65892212976519090115174414),(1274,232746933813729620145547165710),(1275,1080949679992578107),(1276,96722109052197495193927712),(1277,455617246170844980279215652895),(1278,108205613165563492789141574),(1279,10551947470165694996494),(1280,13651113095330943262802),(1281,11142315338119512449038),(1282,11142671185711993176078),(1283,15033565217),(1284,1855536379099480096),(1285,981898531575742554),(1286,1396182408629731366),(1287,119858445148206),(1288,936862535705477259),(1289,8855274904080005603375),(1290,175925820325936),(1291,132506722082992),(1292,109962371203209),(1293,4464621031426389114928),(1294,936862535235256395),(1295,72846267160992591470190726),(1296,10551974489564368805902),(1297,2629947),(1298,72543814313632103021019278),(1299,1044962122311065775),(1300,28411970586423007132172302),(1301,423364756406353958),(1302,15906472108),(1303,3514721),(1304,2892097),(1305,3579078221850168655904),(1306,481935193277063182),(1307,3449143),(1308,3121473),(1309,707150362641645626),(1310,3383643),(1311,3579082731498653351962),(1312,232760536037143348928926007322),(1313,3416379),(1314,2580767),(1315,3121499),(1316,1008886590141939808),(1317,127007553347786),(1318,3481903),(1319,2213825487468333629454),(1320,11437499272096421175334),(1321,2213861520664204410902),(1322,2547999),(1323,4103501831972760588003893858323376422833782818),(1324,3800452647788931833870),(1325,3547439),(1326,1040432131183337622),(1327,3416445),(1328,1117015865104793657),(1329,14315123807345938333762),(1330,15369625702),(1331,3383631),(1332,2892111),(1333,3416411),(1334,11474018946079592202254),(1335,15975024500064722796558),(1336,2744607),(1337,7674777888649368436870),(1338,508965588073840688),(1339,1085489020191482032),(1340,113261375381550),(1341,1040432130981970062),(1342,51680267993117),(1343,10469851197),(1344,136354072559711),(1345,13208413754460270542886),(1346,136353267253343),(1347,28411823012470417455759374),(1348,63228831621150),(1349,133047819984926),(1350,1008869545362612320),(1351,125358487232654),(1352,936862535705018507),(1353,66196252509633430609363084),(1354,8265123215508995563547),(1355,842269899086741643),(1356,932347939015483531),(1357,9150670557827942449320),(1358,1035930179346415643),(1359,423355959239426062),(1360,16711983288),(1361,842274297670213779),(1362,16174882992),(1363,8855446075509857976462),(1364,3481969),(1365,123159933321309),(1366,1080987070167130256),(1367,29922832695026112912244742),(1368,3383659),(1369,4464630041924447559754),(1370,4464621031426389311544),(1371,1040445877024596103),(1372,11585037195888474431514),(1373,6494024117452704669832),(1374,2974017),(1375,7637699726526800527495),(1376,209460992081952),(1377,522468138068213789),(1378,936862535503716487),(1379,1825610005947136739023415943446534),(1380,599232499111764944048062873743),(1381,4464634542775094181944),(1382,226503422312480),(1383,2213875032012842336282),(1384,127008760782983),(1385,2028404384168011861222355525255174),(1386,2170465435547780508135207559380998),(1387,1693419988063002680),(1388,136347294523422),(1389,3088755),(1390,114859759865078811290206240),(1391,11142315338119445266446),(1392,1693419988063158328),(1393,136346555850807),(1394,2213825487468602064910),(1395,1441184319505956881),(1396,1666398390298755122),(1397,73148498570856949995421830),(1398,1558298803491651610),(1399,136349642858551),(1400,265738769112760346),(1401,2213875032012305465370),(1402,1116994973847191595),(1403,1085492868750647503),(1404,11585073225236054728730),(1405,1693419988129865753),(1406,13208332681418425950255),(1407,113808983597131),(1408,1693419987928932408),(1409,1121528813870399654),(1410,1414162722278776874),(1411,299598114081900267279946555406),(1412,114856882069391935814860860),(1413,940907578724448779548335480934),(1414,13651113095330943262770),(1415,32644945174212514352021530),(1416,103915594293390),(1417,96218677321870),(1418,32644945066126123295170586),(1419,3416427),(1420,3948026603128125538351),(1421,132505110683753),(1422,109415461452963107158966287),(1423,13208386729564038815814),(1424,113259361722383),(1425,1711429987989159996),(1426,131951059410991),(1427,1441184320109936669),(1428,8412728722990328021142),(1429,1026944423991804054),(1430,1657386792460615728),(1431,1026944424931451080),(1432,14094229639),(1433,1026942225169875094),(1434,15302631633),(1435,936862535503896711),(1436,13825851438),(1437,1080963428250878096),(1438,74962293209726508034818248),(1439,15302664396),(1440,115462613680263),(1441,136904500322508),(1442,203967528075320),(1443,2039903),(1444,136351858401432),(1445,125359426773199),(1446,8080610766820489085070),(1447,1914089222441615402),(1448,125908712800351),(1449,1094477526070509718),(1450,100617260679225),(1451,123709823721632),(1452,6715263390866586460175),(1453,1292586425678266400),(1454,4169450593402606714912),(1455,66528171769912),(1456,53332622934048),(1457,423388948615282714),(1458,175933739204640),(1459,53332421525578),(1460,175925618802717),(1461,1715937986267193447),(1462,1630365194696540234),(1463,125359426732185),(1464,132505110650929),(1465,113650834045464184061427737),(1466,12765628834200219279389),(1467,1085495068847743184),(1468,3579028655864109285398),(1469,86441664356061815668711446),(1470,708167595791297950662873440288),(1471,127007687565462),(1472,6510305312),(1473,7674777888649368625296),(1474,114363102093451),(1475,13577312604388730871887),(1476,61057026490673648194666635),(1477,1085494518957400233),(1478,1585320400450560032),(1479,569515288634114005683500318854),(1480,3407966),(1481,53332622442525),(1482,53332622925856),(1483,63778922938460),(1484,55616491349509745386070151),(1485,226507180834876),(1486,3984911084076289884192),(1487,423371354281492506),(1488,423370803921633306),(1489,36574286196933771651768400),(1490,8412701701392563749003),(1491,53332622639133),(1492,114363102478471),(1493,1012654900665982928595003260938),(1494,2454431560583041301546289728946210),(1495,1085491219147604103),(1496,34156139337732942140399648),(1497,544999334170386526),(1498,8486331036855090659496),(1499,13208413754460270772294),(1500,824256049930616982),(1502,1040455771153162409),(1503,1040455772629491847),(1504,9187577558973266985127),(1505,12765561280205473407007),(1506,74961665912330613857763511),(1507,7302553858654636807934968194465862),(1508,936862535504150543),(1509,1967626492089843368627883596832785),(1510,3514715),(1511,1121528814205984976),(1512,10551893412126692425745),(1513,12987016787981905428497),(1514,116010826260658),(1515,2170450587824091512782729209135118),(1516,11326598117525976858630),(1517,23879015370781403396653070),(1518,1040451374650351820),(1519,981899081869263046),(1520,132506722107596),(1521,226507516444776),(1522,1657386792527724561),(1523,1842027227269890082),(1524,3984920108318981578781),(1525,616566985867583821208428699680),(1526,4169432579004030124064),(1527,34156102430733446083469341),(1528,123708816728209),(1529,123616539322239865447612450),(1530,544987235649716256),(1531,4464621025928226996256),(1532,4464621029224211669024),(1533,8892393607397393236000),(1534,931024609816913641789425377302),(1535,145657470096019569166547312004427082432546),(1536,12175256455500821782571),(1537,133603951558803),(1538,127007687098503),(1539,51681073496096),(1540,9150521906047507890285),(1541,14020610977884839313457),(1542,13577452218725958025232),(1543,14020043460559512240179),(1544,792729753094414482),(1545,74962293182698311858643142),(1546,2271889873848535090615370251567138),(1547,1666430276203339874),(1548,544999330545926169),(1549,51681006321696),(1550,1292583126337576989),(1551,544757697290793403921059741836),(1552,14094033031),(1553,3800452647788864684046),(1554,544998780857417760),(1555,827042477460491789297842208840),(1556,127558852821031),(1557,127008760471591),(1558,1932097572764876880),(1559,113652309244507547402813512),(1560,127007687368839),(1562,1441205211099496473),(1563,208914994790459),(1564,1711431637659377756),(1565,132506655146185),(1566,1666456668710273139),(1567,136904701657289),(1568,1801502528748806162),(1569,4206317070399232958482),(1570,127008761110663),(1571,175933739171872),(1572,100067437764751),(1573,1630361895557636173),(1574,1378133375638200343),(1575,62476170260689030679343860028145205314),(1576,13318999609771288756258),(1577,111838108835827811588194388),(1578,175925820260384),(1579,14020070494803673833564),(1580,115462009725063),(1581,9150666051479267508390),(1582,14094483479),(1583,226503153811488),(1584,4169450606599229530144),(1585,8892357587952868163744),(1586,355810211233259542),(1587,1085492869623152800),(1588,1657386792259280913),(1589,1094477526137757831),(1590,1026942225773822109),(1591,508960090515693600),(1592,13651113095329265180691),(1593,1247046469598402444110914919839952431605977935049799202810015844524104),(1594,990912328102371482),(1595,123155772080189),(1596,8560329705972183711912),(1597,8929061901822569136274),(1598,175934277034016),(1599,136905574121529),(1600,247605539200129040543652315146),(1601,9187564032779745624237),(1602,16711975116),(1603,1067467474789310662),(1604,53332622934047),(1605,175925820325920),(1606,522480785271013458),(1607,842273746773524627),(1608,102816619479187),(1609,1612416766616059942),(1610,6510305305),(1611,3579091739246120534048),(1612,132506990280785),(1613,86441664338046867269173273),(1614,9187564044322335940742),(1615,1666395090622799925),(1616,1085468127255675049),(1617,206716307136616),(1618,1094501716937072787),(1619,10067009607),(1620,15089945614031377539106),(1621,13208413748962376736809),(1622,52174511276858908223245567086349860904),(1623,114363101986891),(1624,1612398074985767010),(1625,819750800968704143),(1626,125359158288584),(1627,927843788289327131),(1628,132506722107595),(1629,1121528813870244045),(1630,116012437070026),(1631,132505044336841),(1632,940948077776200273081398100028),(1633,119860727767241),(1634,1338782651207984607975840436797446),(1635,1080966175620202523),(1636,132505111461993),(1637,886437913989574825051809439842),(1638,66499000698578623949652111),(1639,66499000698578620929720463),(1640,232749654376493142173167067150),(1641,423371354281426970),(1642,8264843959344266731547),(1643,72846304045480686325710992),(1644,1121528813870399686),(1645,1121523863249158325),(1646,55616380669045303061651592),(1647,931005871208383140415272714336),(1648,436899195593818144),(1649,53332622573597),(1650,136351656902713),(1651,65894168840374084862853258),(1652,1711427238203187229),(1653,1026934524561440903),(1654,1085481323206942859),(1655,936862535503962251),(1656,123615100291544634567647238),(1657,175929981050912),(1658,1711543786435682336),(1659,14315123789751940145186),(1660,122407096840658888262115334),(1661,1026944424931295389),(1662,1441184319908610073),(1663,14905419600110645796898),(1664,9150404814659709632569),(1665,1666398390298886226),(1666,1585320401456857117),(1667,792729752825897095),(1668,1085463728873414798),(1669,1085463729074946190),(1670,932356186829086859),(1671,8486322025257252274310),(1672,896312544523829383),(1673,1044962122311000233),(1674,12322934001327489499150),(1675,8117409665079062012051),(1676,8117414157133615882380),(1677,1049465169229701263),(1678,1040428282691272873),(1679,544755278406032920444406988938),(1680,1657386792527921199),(1681,10551947455322220896270),(1682,136904230830104),(1683,51681006338090),(1684,163425616307353245215308726278),(1685,56825306493165181198278796),(1686,175934544412704),(1687,837768498281513018),(1688,8412526042313250930856),(1689,1859803),(1690,114363102011527),(1691,56826413423925238221193362),(1692,98967590600734),(1693,132506721845420),(1694,101716571013289),(1695,127008760971335),(1697,1080977169931051089),(1698,1013411633064902808),(1699,136355080093864),(1700,12987016787981838319633),(1701,12322906976431257542726),(1702,8966153560996902494342),(1703,100617260753031),(1704,1121523315976560825),(1705,1089984367642452046),(1706,1089950282781990928),(1707,56826413423925238221193367),(1708,8486321992267675230262),(1709,842269348727054478),(1710,995390085313699978),(1711,7584194590),(1712,1040455770549117063),(1713,788210208870621214),(1714,127558852501670),(1715,96768768532615),(1716,1085466478122491934),(1717,75264561576132708304060583),(1718,6789226075725338370219),(1719,932325396946477086),(1720,12987016787981905813536),(1721,13577348635934797389872),(1722,13577348635934797389871),(1723,1085466478122246174),(1724,12064621012759039246370),(1725,1121528814205984944),(1726,96768768688143),(1727,981843547941068830),(1728,12765628834750780792858),(1730,136355549880488),(1731,16108036281),(1732,13355929156955920621615),(1733,119853277749278),(1734,1121523315976298665),(1735,1013423729169260689),(1736,1117024664621293736),(1737,9150670554526656102568),(1738,8302021236950171861131),(1739,96768768655499),(1740,15101141145),(1741,1085491219280551951),(1742,8929075413172348158118),(1743,74962256293718159898493070),(1744,136905372336297),(1745,8855364996965891448886),(1746,125359426871515),(1747,927841582420713487),(1748,28723388447),(1749,1582191371073917348503010435743750),(1750,73146875099735434166681735),(1751,13208386729564038815782),(1752,128106460790951),(1753,7600761199081552486428),(1754,1067455378080784550),(1755,9150670554525783654568),(1756,132502963716201),(1757,16175112368),(1758,75264635363083714307678375),(1759,792729752087707787),(1760,824252750187544710),(1761,1121530463808970936),(1762,8265069165717538734161),(1763,932341339932188702),(1764,828762948898177171),(1765,1121523862846480534),(1766,100615447625752),(1767,9150675058121249792105),(1768,1117019159009247337),(1769,564555066033151200969620537478),(1770,1116991675178483832),(1771,13355924648408021327914),(1772,132506722107533),(1773,981870491076845706),(1774,7600851288121161212048),(1775,101167352135833),(1776,125359426871453),(1777,136355684065397),(1778,124806650757288),(1779,8412557571359201657000),(1780,1026919682631073959),(1781,8929151952371149840465),(1782,1090003059340124272),(1783,247606446115881703097323814922),(1784,1116992770998689846),(1785,1026944424797135051),(1786,13872496542763753201720),(1787,6899906541816393212043),(1788,101167352135827),(1789,133053390143549),(1790,85222285762590),(1791,824254950485901447),(1792,102816686727315),(1793,6936818046012461760659),(1794,1080943078694838302),(1795,1040432681274720431),(1796,69823878640316744065187990),(1797,8080516174183870578843),(1798,1121529363692978356),(1799,11437499272096421175318),(1800,409871001766641678),(1801,119856968753176),(1802,121506236194840),(1803,1026919682631098536),(1804,981870484633411611),(1805,708167594684214036332414230542),(1806,8486484121854260568154),(1807,8265123242997524987979),(1808,8892357580805304287377),(1809,75264524642109965081100456),(1810,837769589873303595),(1811,1008908577286864928),(1812,1089994262777135136),(1813,1008905284121591904),(1814,85768014356507),(1815,13825204315),(1816,264946673646399610962649014289),(1817,810742502202146832),(1818,1035926881885814886),(1819,3367548648892260790728930442054176270729756678),(1820,86441664356074460052430873),(1821,9150679559528296947890),(1822,1441214007192444960),(1823,8892393620597305114769),(1824,1441184869798633497),(1825,94018513068170),(1826,8265069139324829949967),(1827,4543799557155107736773363735101585),(1828,91282385702865980080119822),(1829,4169446097500835807249),(1830,8744693534779314937998),(1831,6936696433977169379421),(1832,14942313113000029519938),(1834,2434178864865948503441732438204450),(1835,15052993577442286829634),(1836,123626685103568789487026210),(1837,1040432681274515591),(1838,6863017558368784269427),(1839,1010195646232350740450671951938),(1840,411078048925814595148352666896638757109794),(1841,940945655496914586780666634288),(1842,4908803691883431086592124913459233),(1843,931042135182631542382517485616),(1844,842269899086766219),(1845,1914089222441812010),(1846,932341891634380939),(1847,932345739992227975),(1849,986402681496150155),(1850,117570471193471488694116358),(1851,9187564043776405405867),(1852,508965588342390826),(1853,1085497267669303441),(1854,1026944420635943057),(1855,7708172336237054321208571025776666),(1856,96768768655375),(1857,117570471175457090184601610),(1858,1026944424126046361),(1859,18777373921608059924081185396179214370),(1860,10884029392041627942946),(1862,1026944424863801489),(1863,355801964828901393),(1864,891425031574052344718489354278),(1865,132505983910064),(1866,16616688732437931716369072554770653190),(1867,1711431636585504828),(1868,122406174417886809864421391),(1869,1085495068646301872),(1870,27587114687310060686760324231953522432033471741962),(1871,1121528812594897041),(1872,11585037196439035723823),(1873,1040432681274704047),(1874,75264561576132708304052391),(1875,837766299459616934),(1876,121502545199136),(1877,8929174493463661822102),(1878,1010267275345448851108805279782),(1879,487304290122605574901487157182466651111458),(1880,508958438899179552),(1881,86441553765684210439553055),(1882,2028404384168196360188290884845583),(1883,8929061902373466005673),(1884,101167352037399),(1885,1121521666642026641),(1886,123155772473377),(1887,1116992773615460380),(1888,282270278373146871828672757766),(1889,1117012562409168989),(1890,51680335159311),(1891,2213820981119524413454),(1893,1441182120080048145),(1894,10469777441),(1895,113260167282749),(1896,117269494108169190139822114),(1897,14955417426364607916704153666395979791),(1898,1121528813870096557),(1899,932341341542989959),(1900,1121523314097201318),(1901,8043708210992957235217),(1902,106393515834298360599412753),(1903,1121528812259319953),(1904,842269349196734606),(1905,539769060099315557196938428422),(1906,86441664446142054620454934),(1908,508958438966288416),(1909,68916815309192502525001883),(1911,2914855805465093472273),(1912,1116992772810154000),(1913,828762946549137542),(1914,34156139369260889183739936),(1915,981863890114289680),(1916,8855419025868774957083),(1917,15089981642829000548386),(1918,3468397745861227175958),(1919,8043708243427744768027),(1920,3468397745862233817119),(1921,25233924197),(1922,792372905794208177751364730894),(1923,91276150149420264703877134),(1924,101167351930931),(1925,15827716260403152658446),(1927,247617327739620402908436430882),(1928,136349911810109),(1929,119859250946183),(1930,6863008500583537827867),(1931,55617266144289887205113992),(1932,8080601732130087682126),(1933,4464621024276342235168),(1934,16949685320931284633034605010952142854),(1935,4243174508307478405146),(1937,74962330121229046781820984),(1938,1022417731935420554),(1939,16616688715104353277841031299877453839),(1940,851283145185796126),(1941,131955220652110),(1942,1117005969499996217),(1943,1080962878159519856),(1945,594245071879327059109264850984),(1946,7674566190327541407759),(1947,132506721951920),(1948,119853881761885),(1949,9187573055923462537397),(1950,1026919682966642856),(1951,108203104088588605979025455),(1952,11585672273262237646895),(1953,1080966172666880043),(1954,594267439220617219798177284110),(1955,927843781712404495),(1956,8855364976073895190575),(1958,981884780834897952),(1959,10201341985),(1960,981883686357368922),(1961,85772108308513),(1962,1080949679992873053),(1963,106393515834324199324500000),(1964,66800715464475091397607563),(1965,1085481873164558512),(1966,65891770268190812672352271),(1967,1117015866649149592),(1968,124806851911818),(1969,8117553796212875042955),(1970,8929151952371149709393),(1971,1040445325389774995),(1972,9150675063618673557560),(1973,1117024664487215311),(1974,113256207859745),(1975,127008962789574),(1976,569521333595312034896233693334),(1977,544997684231782456),(1978,1040456872476926094),(1979,1085494515601866921),(1980,8892371094902654230704),(1981,8043618171433854951451),(1982,111834567619415312622739506),(1983,13577312603838504894481),(1984,708167594684214036332414230550),(1985,522479686363365468),(1986,828762947891421322),(1987,56825417187140971892138077),(1988,1040455771018895529),(1990,114856808282388700995469372),(1991,126450683093025),(1992,1089990966390153351),(1993,1067478468093370536),(1994,123152886505568),(1995,72542412014223955658661931),(1996,940900323176949429703350386746),(1997,990912328840593562),(1998,981868291314892833),(1999,10551947454772330766350),(2000,1080949682677350433),(2001,13577348635934730281008),(2002,842273747645841542),(2003,74962256293718160435437736),(2004,8264573734019970367510),(2005,8597020504648110669993),(2006,74962293182680717524852908),(2007,8264843959342521901081),(2008,1837511533753065478),(2009,1711434386102722589),(2010,1414162721943052317),(2011,8855364999168068542494),(2012,13208765039629923311714),(2013,109413689344166),(2014,71334740861516989502693515),(2015,8412557569709665771688),(2016,828762947891314822),(2017,279803768687194748272108511246),(2018,657601420891791393),(2020,133603012305043),(2021,4464621029223607566361),(2022,1035923583015133318),(2023,6899780417384910430241),(2024,837753100084658209),(2027,932356183070220359),(2028,8486344547653704114310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e82178cedb1051 0x1aac0af44099346 0x16345c089e68b1b 0x2e1476e458d82be) (w 0x2d843ca84911dee 0x16c4e989c11392 0x26c2c68079139e 0x1b8671d8df88b1b)) (q (w 0x1e42c680e701d2 0x57c35485b702be 0x225c6c0888a80f3 0x163656c8c8c82bf) (w 0x221c56c83ab0b15 0x35da3a5c88d1136 0x1e7e2cb8a07034e 0x37dc1b68e650699))) (q (q (w 0x27c0608b8f0f3e 0x2bac03284c50e06 0x165c50381931f8a 0x26267a7811b1d9a) (w 0x3f643a5c1a70e95 0x262603c809b1312 0x268e766815b1f9d 0x3f1457584c51709)) (q (w 0x3d3c08d8597140e 0x26247a7811b0eda 0x101a3b6c0790136 0x151421384db19da) (w 0x3a724c4c55d15da 0xeac1268b190c56 0x1afc0a98687112e 0x362c1d589890b16)))) (q (q (q (w 0x296c4e087f90cba 0xfc5c88a6b0d82 0x221c4448891111a 0xcbc7e2811b034e) (w 0x165c5038f4f0136 0x262603c81539f1e 0x262418181130f2d 0xe2c7a78ecd0d56)) (q (w 0x54a3cbc76d00f2 0x4ea0a9c0791346 0x36c2e5834d1f9a 0xe2c0a980e701c2) (w 0x64c3b687971e9e 0x46c3f640db80f2 0x3f143568e651e9e 0x1e42cb80db140e))) (q (q (w 0x101c21d855482a7 0x202c27789b50aae 0x224c44d88870756 0x54c0898fd9034e) (w 0x1aa403c80db1e9e 0x5647e2415381b6 0x3b340a985cb82ba 0x375a06dc07901b6)) (q (w 0x183c69d41538b5e 0x274c55d825b0076 0xb547a78193133e 0x16323b6c597140e) (w 0x136c0d3889b1516 0x44c7c782ff01da 0x3b347a78fc501e6 0x36c3b6874b0b1b))))) (q (q (q (q (w 0x19523a5c09b00f2 0x16141f1845f0c1e 0xf04038828502f2 0x13ac103836d1c8e) (w 0xc0c07683510696 0x44c079874b0d56 0x3b3416a876d1f8a 0x64c2cb8f4f140e)) (q (w 0x13ae04d80db00f2 0x30a3a5cdbf1f89 0x147450f8139014a 0xb546fc8517080e) (w 0x16e42e48e3e8273 0x145c203813906a2 0x39c07080e905aa 0x3d3c50382d50e96))) (q (q (w 0x1e40c9859709d6 0x224a09cc09b01b6 0xec71044eb834e 0x27455d857d0182) (w 0xee16a89d300ca 0x13ac01d86ab0b19 0x3d3c2cb8a071d9a 0x1e40c980db0272)) (q (w 0x1314203458d8136 0xb5456c83ab1982 0x27043fc87e70226 0x3f140d388871136) (w 0x3b3427581930076 0x36c7a78597140e 0x1e409c858d0136 0x64c01d8fc509de)))) (q (q (q (w 0x165c5038ecd09d6 0x4e404d80db1e9e 0xc0c076458d80f2 0x44c079858d09e6) (w 0x64c04d803b1f8a 0x165c5038f4f01b6 0x1e409c84eb1d9a 0x1e409c8ecd0b96)) (q (w 0x1e62628e728077 0x22744a581a71729 0x27741c840db8076 0x4e63aa87470796) (w 0x1ab463d80290d25 0x13ce00380050d52 0x38bc44685951255 0x10ec56484888b1b))) (q (q (w 0x188c24087ee8b73 0x378c2f389bd0b5e 0x25744b0896912ca 0x18c59f88c712da) (w 0x120425a85b88903 0x147c3548b47000e 0x120608f840100c6 0x16e610880a90d25)) (q (w 0x24c2240c0050902 0x18a2e5c8930b2a 0x3f2c41e474b967e 0xaf44d6476d9132) (w 0x24d449b8d530c46 0x24ca3b6c76d0b2a 0x3d123cbc8950b2a 0x3edc5928b210346)))))) (q (q (q (q (q (w 0x64c2d584910992 0x18c29185cb0eda 0x29e43cb8b47150a 0x172c3a585791b5a) (w 0x47c00380630902 0x381450d44818d52 0x132644c88971106 0x226c44b8ad91619)) (q (w 0x22642ca89368edb 0xabc11b8fbe9107 0x1ab424048c7855a 0x2d042a78bae8903) (w 0x212a4c4c063023e 0x2eb24d6c83d0b2a 0x1a1433d8247124e 0x1a7434f81cf1e8e))) (q (q (w 0x26dc4d382950532 0xda41e7874d0ea2 0xac43198f710612 0x8346a38a17167a) (w 0x2a140038c7b03ea 0x131c22483e30f2e 0x2d1c3548c630326 0x15e41f48523135a)) (q (w 0x18c2e5811f0e96 0x91e240898914f2 0x226c42f83bb1849 0x91e35682468903) (w 0x21a2279c21109e5 0x91a3a8c3ab0776 0x13b42a6424789e6 0x91c10b8c31080a)))) (q (q (q (w 0x250c2c98894848f 0x251c7ce8bf889e7 0x2afc05184c90b26 0xbe41a98383047a) (w 0x91c5408351069e 0x18c1d88523168e 0x8f608f874b07c6 0x13cc11e802b151d)) (q (w 0x8f608f8b41048e 0x2d0411e80a9151d 0x1c5a084f5023e 0x47c123858d0f7a) (w 0x224c2c98940847b 0x8f6123823d0a9b 0x3e422a9c0070aa5 0x10046094989800e))) (q (q (w 0x2d1c3a584c70b1a 0x1d2e031823d048e 0xfac5a88445175d 0x91c3a5800500c6) (w 0x361c1a6423d847a 0x1d2e45c86750bc2 0x146427a86710bc5 0x8f410b8c31080a)) (q (w 0x8f60318007048e 0x22c2123c3ab1d41 0xe424e7c7670b2a 0x164c45a49dd8756) (w 0x164c44c49e78ece 0x5a42434a1f928e 0x29e603185190a26 0x365a55fc0590919))))) (q (q (q (q (w 0x284459f4b518562 0x279c2a680630a26 0x2d2c2c6823d023a 0x1aa4031858d0a9a) (w 0x2fe40cf84c8971f 0x132604f8a0f06d2 0x12d40b484e71651 0x148428c8324941f)) (q (w 0xc0c2788fc90cee 0x10f4677432580c6 0x139c33983ed0fda 0x122c05384c88ce7) (w 0x148c21e8a811c26 0x279c3398b290a42 0x153450785b7064a 0x147c11e84f3143e))) (q (q (w 0x16343548063171e 0x2acc44c43258d52 0x2522264c8951136 0x13cc55984c90b26) (w 0x164c44b44c9943e 0x14845404673928a 0x2e3e5b58c569653 0x25a44b08de312da)) (q (w 0x24e25cac95d12ca 0x165449a4bbb8b2a 0x2eec44d4bf9912e 0x280456d89bc9777) (w 0x18c2908a850cf6 0x2e3e33d8b8e937b 0x30ce2e58da500c5 0x33064a485931135)))) (q (q (q (w 0xd441a981f51395 0x15445080e70696 0x121c1f7850f0aaa 0x2cfc21d848b14f2) (w 0x27324e5c23d00c6 0x16bc55985cf8b9e 0x33b64b489611bc6 0x2e8a4e5c5e71396)) (q (w 0x179c4b08de30c46 0x272c24881691747 0x2b1a4e5c0630a32 0x2c5c0c48b6d0212) (w 0x9443d887ab0dfe 0xecc0fa8b0f0bae 0x564073887d06a2 0x4f402a87a3018e))) (q (q (w 0x1f41f7850f0aaa 0x64c2458a79090e 0x16bc2d584490876 0x245c3118169167e) (w 0x2334494898110ba 0x272c4b6897b113a 0x11b43568537047a 0x1eae03185190a46)) (q (w 0x16945978ced12d9 0x1eae031851f0f56 0xd4c0fa89d70d39 0x2284073834b06a2) (w 0xfbc2878ccf00aa 0x10ec245848714f2 0x5a411e8063167e 0x37b44be85af165e))))))) (q (q (q (q (q (q (w 0x1eac4b2897f12ee 0x1eae031851f0a32 0x39c58586c50695 0x333c02a88a102b2) (w 0x122c2438a790a1e 0x8f40318b3f0876 0x25cc33d895d0d5a 0x25745978169064a)) (q (w 0x146428f87ab12ea 0x21b2362c32500c6 0x241478c87ab8766 0x136c23a84270aaa) (w 0x16bc4de89cd1566 0x2dac2ab86bb0cf6 0x2a1433d8b8f0c46 0x1e5c4418bf91776))) (q (q (w 0x1ab4192823d0d8a 0x4744f34475968e 0x163411e8a110a2e 0x136c50086728d8b) (w 0x27342d786728f63 0x20243d886c507de 0x5a433d86990fce 0x16340318519167e)) (q (w 0x13cc2f38cc10a9a 0x2ca423a8a1f064a 0x32e2192c06308ea 0x22fa23ac8ad0b8e) (w 0x1194362cbe10b8e 0x1ec660983f9167a 0x1fb41a882a11f59 0x333c02a88a101ce)))) (q (q (q (w 0x29e459e850f0c66 0xfac2bc84bb0916 0x148428f86c508ea 0xc9403184c1047a) (w 0x5fc0e248ad8d5a 0x40c5c2809f117f 0xc0c17c89e70782 0x18c2d5823d0d56)) (q (w 0x19ec5a28b0c937b 0xda416f89bd1982 0xa846db49bd9c26 0x26f43f68351040e) (w 0x11a4339848b14f2 0x2cf4319846508b6 0x146428f8b3f1502 0x18c26085210a46))) (q (q (w 0x8f42a684f3064a 0x172432848ad915a 0x47438f49bd8b8e 0xa7415080608e3f) (w 0x14444d78c7b1f5a 0x24124d7c43f1b2a 0x309424083ab0b2a 0x26bc0ae8bbb06d2)) (q (w 0x172c59f8a85064a 0x64c11e871f139e 0x1aa40318523135a 0x11a435688ad0b1a) (w 0x147c59f8b3d0c66 0x18c19285210b56 0x3694456858d0b96 0x22b403185cb0b1a))))) (q (q (q (q (w 0x26be2e58b3e8903 0xc9424084c7115a 0x2e142aa432580c6 0x3dbc47144818882) (w 0x76c7b08c02915b 0x2dc66b48e38b6a 0x319c45c82131ef2 0x32d421d88e313be)) (q (w 0x164290851f167e 0x299452583ff091a 0xc942e6823d00c6 0x3d243a0890491c7) (w 0x5bc2ca8cb710da 0x5be5908bf91106 0x13b428785b513bd 0x24142ca88868e83))) (q (q (w 0x2eec61283ab1397 0x2a141b486a90d5a 0x148c4d685ab0326 0x172c6d288e300c6) (w 0x18c29088e300c6 0x26ba471c8e30b1a 0x238c03184c1098e 0x273e15e8bec935f)) (q (w 0x275e03185a911c5 0x3edc0b785951e31 0x361c399416f8b1a 0x15540b78b39144e) (w 0x22b44c584cf0a26 0x2d5c29085190e82 0x18c35685b513ae 0x172c4d788e3064a)))) (q (q (q (w 0x1634354823d0b1a 0x5be47180630b4a 0xc942e68a65167d 0x18c471816f096a) (w 0x1a4c02d855482df 0x38e5de80e2847b 0x5bc442859511dd 0x19ec60c89ac864b)) (q (w 0x16ac54285230326 0x16564e580630a42 0x172c03184c7167d 0xce46158642898f) (w 0x1f7c3ee873b1552 0x14e23a0c35f15d2 0x190c06885bd0be2 0x2aa4707866718ae))) (q (q (w 0x1fbc39d880914be 0x1a743f987e70fd2 0x112433d835f0e82 0x148c59f8a85135a) (w 0xba42e580630a42 0x220c3118491064a 0x272c2da8595098e 0x14e65fc8bbb0d5a)) (q (w 0x2a144d6835f1569 0x14e43cb85210a46 0x165424884c71106 0x2eec03186ad17f2) (w 0x2b0435d4325864a 0x5bc60c8844898f 0x2c1c42a45398cf6 0x42c42b4595912a)))))) (q (q (q (q (q (w 0x20247078b0d0eda 0x1a743f987e70e76 0x14e4174859515de 0x4f403e81930cf6) (w 0x42c5368e0e8a73 0x240444e885d15de 0x1f40c9816f0a72 0x92c5d64539827a)) (q (w 0x269c1c98fb30d3e 0x1be41d98a4314be 0x624170887b0dee 0xd7c0858b0702b2) (w 0x25e447f89810f0a 0x216c44d89271192 0x64c0b7853912e6 0x26ca0c4c13d00fa))) (q (q (w 0x211c577867b0216 0x23ac48a8887122e 0x64c356816f0312 0x12042aa813d00fa) (w 0x122c0318baf0b56 0x1884224850f064a 0x292c2438b3d0d8a 0x148419289bd1be6)) (q (w 0x626031851f0a46 0x3064263835b1089 0x12060b786210756 0x11ac0b980b50389) (w 0x37cc2458555167e 0x2d603185230b56 0x2d44ae8ced12c9 0x16ac0c9867b0902)))) (q (q (q (w 0xc940c48f6b0a46 0x5ce03185210b6a 0x1fac10e8db511d1 0xfbc09e81e70502) (w 0x2ea424385550c6a 0x25d44bd8df3016a 0x5bc0b9890112da 0xc940c48f6b0d5a)) (q (w 0x2d603185210b6a 0x1fcc03e813d14dd 0x42c34f848b0aaa 0x23fc4c08df306be) (w 0x25a442d889b1b9e 0x1484192816f12fa 0x27320b9c0630a46 0x16bc33d848707de))) (q (q (w 0x244448b89131be6 0x1ab405a890d121e 0x16d41928f6b02e6 0x16ac0c981890a42) (w 0x153c65e40b580c6 0x18a05ac325016a 0x2e8c4b6417382d2 0x3dac0b9895d12ca)) (q (w 0x12442da85210a32 0xc9405a80630982 0x5ce12287ba816b 0x2f7422d8c490cad) (w 0x62652588b91eea 0x5bc442859311e1 0x16fc0fe8dee864b 0x175c35d86190096))))) (q (q (q (q (w 0x186c17482e30ba2 0x2c341f786211956 0x13cc6098b3d0b5e 0x2ac44048a5f0312) (w 0x1a743f387e91322 0x146428f8e1306be 0x16340b780630a46 0x2a0433d83250a9a)) (q (w 0x16d405a86731982 0x16342e784c88313 0x13cc2d78a1f0cf6 0x16340c48f6b1982) (w 0x16d405a86731502 0x174c1988b0c8313 0x1f344c88809134e 0x179c2d786430f96))) (q (q (w 0x287c7b5862309e6 0x16d40c484910982 0xc942c680630ce6 0x2d46608a810cf6) (w 0x62615882a6816b 0xcc64838593110d 0x2d603185210169 0x116c5fd44818d52)) (q (w 0x2cfc2c68a4b098f 0x148c709835f0a9a 0x120419285211502 0x132603185ab0326) (w 0x1afc085853b1119 0x1cfc52f81b10722 0x19dc3a6874f05be 0x30641d586790796)))) (q (q (q (w 0x304c59e850f0c42 0x147c2c684c90b6e 0x148c709835f0a9a 0x64c19285211502) (w 0x1aac19880630b56 0x2ff20d8c481016a 0x1efc082873b134e 0x19c45b68b7f0f8a)) (q (w 0xffc45684270b5a 0x9e423544c99496 0xec43a28db5054e 0xfbc54181f503fa) (w 0x5be0b78063090e 0x7d42788c5d0679 0x2a4153848513ce 0x91412683b10556))) (q (q (w 0x5bc213843d0c3a 0xac439d89911562 0x2c0450d87f30fce 0x287c31184c909e6) (w 0x163435583310362 0x2cfc28f8673016a 0x148c709835f0a9a 0xc9403185211502)) (q (w 0x16340318b4b0902 0x30cc05ac4810a9a 0x6c64de8da482df 0x2cfa13cc5b51ed5) (w 0x2d42bc8557172a 0x6c413c80630a42 0x2d40b780630a42 0x169405a416f8d52)))))))) (q (q (q (q (q (q (q (w 0x2f720b7c16f00c6 0x1ec40d8ca4b08b2 0x163405a80630982 0x13ca13cc16f0a9a) (w 0x9e450f8f6b171e 0x2a042ab86730b6a 0x5bc05a858d1982 0xcc41d58b228763)) (q (w 0x2c043f486ab14be 0x3854525835f09e6 0x16342ab8523196a 0x19cc1d88a81064a) (w 0x2d42a68279143e 0x1634661816f00c6 0x2d403185a502de 0x2832031c0630a42))) (q (q (w 0xb8c50640b583fa 0x23f405a897082df 0x7540f08c5a816b 0x9e61dd8b2283c3) (w 0x2a8205ac0b511c9 0xc960f881eb06f6 0x23ec4338ab911d5 0xdee311861c8663)) (q (w 0x21a448882791225 0x12061178da08763 0x121671185fb0bba 0x343a264c52310a5) (w 0xeec0b844f384be 0x14e64b283ec82e3 0x334a29dc0df0205 0xaf448988811e86)))) (q (q (q (w 0x18c15882ab0716 0x211c0d588688a9b 0x15e603189c08a9f 0x301a2c6c78d1b01) (w 0x306a2c9c0630756 0x9fc16e459580c6 0x15147c689448b97 0x173e0318a5f14d6)) (q (w 0x15b2338cdb50cad 0x89c382456d80c6 0x33d413485c30f06 0x1af427d84e318aa) (w 0x138e06b81d10796 0x1bd44a28eb31269 0xf34578874d049a 0x217c5f788988ce7))) (q (q (w 0x18c446888b112e 0x173c27183908e83 0x297c52183ab0726 0x138e37b86f50e9a) (w 0x18c3a08e191c36 0x297c1d58adc8b9f 0x1d1637a874d0dee 0x1db60d18199102d)) (q (w 0x215c4258bef1099 0x18c3a081951f42 0x24c43fa89608f2f 0x42c42947b19282) (w 0x5442a247bb91ee 0x302c50a454580c6 0x1efe1d5874d0ff2 0x1f160318a611382))))) (q (q (q (q (w 0x24b22b6c3ab0ad9 0xd6c3df47cd9eda 0x18c442889d1382 0x1f760d389528f7f) (w 0x1efe3df81a70f89 0x24b449b889f1255 0x291c59147c580c6 0x387c44783ab1786)) (q (w 0x1f7e4aa893d12a6 0x223209ccbcd0271 0x1f7444b47e9834e 0x28f452f8e7e8fbb) (w 0x2bcc645874d0e9e 0x212c67d83691dfe 0x148c28f83ab1276 0x24d4498892b0a42))) (q (q (w 0x1fae0318557125a 0x1cd23f7c2b10b29 0x360439ac78f0eae 0xb5441447f39c5a) (w 0x1d143398bd10716 0xac44468e190756 0xb5441947f580c6 0x1d143398bd10716)) (q (w 0x38b43f988970756 0x3a4c67d82b10fea 0x155c2d2851f137a 0x1cd4749467380c6) (w 0x387c447845f1786 0x19cc2c2893d12a6 0x19ce3f585070aae 0x21bc6748a391915)))) (q (q (q (w 0x213467d862306d2 0x1cd64a089471296 0x1f4122854d0b29 0x38b41d585cf1482) (w 0x4e22a6c063085e 0x2f0c08287bb0756 0x33ec44987b102a2 0x1cd421785570a9a)) (q (w 0x9445041398aae 0xabc05e87f70266 0x20cc122810511f6 0x2bcc7c08e390716) (w 0x138c03e80990112 0xda4233816710ee 0x33ec70c83ab0b9e 0x225c4bd8857167e))) (q (q (w 0x147c2d3813912c2 0x155c2d285210a46 0x1f7c03186ab0cba 0x962ab87eb0ce6) (w 0x33ec42581ab10d9 0x24b449885230a3e 0x4e6031878c8267 0x38b452044679b02)) (q (w 0x21ba271c063085e 0x138c2a6c88d0332 0x21da271c24d0756 0x2ce427188970332) (w 0x3a4c67d819d05aa 0x1694291851f137a 0x93459c419d8aae 0x5447498a4105aa)))))) (q (q (q (q (q (w 0x223c503845f0756 0x161449e89531c3e 0x4cc2838557033a 0x67c41d413380c6) (w 0x138e3cb8741033b 0x33ec449819f10a5 0x1f7c291851f09c6 0x962ab80250266)) (q (w 0x18c0a383b31481 0x18c7544133885e 0x16960dc885689c7 0x200a2d3c06316c1) (w 0x18c64b45cf985a 0x1e7c37387be8ce7 0x165c3398f4f0a52 0x117c2ab8e930562))) (q (q (w 0x9428385970b0a 0x1b9e3e687c48ce7 0x226424f85cf1645 0x1f7403183ab034e) (w 0x19cc37385970b4e 0x9601285970aae 0xda45ba8789079d 0x245c423854f10d2)) (q (w 0x2434290852319f6 0x153c64489088a9f 0x2ddc74984210562 0x241c4868b350aae) (w 0x9444389051222 0x2dd22a7c0630d56 0x244443483b1148e 0xac40b982aa8763)))) (q (q (q (w 0x168c1c5807d0f2a 0x127c5d887e51ae2 0xec46f08909034e 0x221c2a789130c46) (w 0x241c217890d0aae 0x1aac01289051222 0x934099402580c6 0x3904085899482e7)) (q (w 0x1fbc32b43b180c6 0x168e0318c228a9f 0x3aca2e7c7e91279 0x29da339c74d0dea) (w 0x16344a946e788be 0x20ca2c6c063125a 0x18c36e47358592 0xd740fd833c8dbb))) (q (q (w 0x1d061ba8dde86bb 0x271a3a2cd5f1131 0x6640ce478d80c6 0x1e5e7ca8954833b) (w 0x1e323cfc3591869 0x127c4a347b1893e 0x10bc5b647bf9256 0x7ac2e38c788f8b)) (q (w 0x16944a947df8b8a 0x21c40cc888e8b4b 0xb5415647e59d9a 0x222c24f88988fd7) (w 0x1fd671683908fe7 0x201a3fbcce5079d 0x16b43e2480380c6 0x20f40d5885e900f))))) (q (q (q (q (w 0x2026291819d833a 0x213240bc0631721 0xd64426486d86d2 0x221c60e8b7c9107) (w 0x5c244fc90710d2 0x3be45eb41718946 0x238e03189771132 0x239641881fd1041)) (q (w 0x3dda474c4a11795 0x18c390495d83ce 0x23a603188e88e43 0x2d6a4c5c2151a0d) (w 0x69c443499180c6 0x2d8449649959212 0x72428649ad80c6 0x26ce24f8976935f))) (q (q (w 0x178a4e0c20b1db1 0x26ca4e3c405042a 0x18c23f847d085e 0x56c0ab88b09367) (w 0x6960d288e89397 0x399a474c25f03ad 0x68c5e849cd8bce 0x25c40fe88fc93af)) (q (w 0x2036031880c93cf 0x2062500c06317e9 0x25620d7c85f035e 0x69c44246df8dbe) (w 0x18c5b14a1191e6 0x287e6bf88969437 0x6ba0d2c42f0349 0x354c49d41af8eda)))) (q (q (q (w 0xd446a78dc09473 0xd4c16f8ace9483 0x291e109873306a2 0x63a0c5c0630315) (w 0x18c2d0418f80c6 0x1676031859c8b43 0x6420c6c0630319 0x18c2a3419180c6)) (q (w 0x150e03185428a8f 0x166a2cfc0630b3d 0x18c2a4459b80c6 0x28260318a088a93) (w 0x11f223dc06308f5 0x18c23c447d80c6 0x11fe031847e88f3 0x2a7a514c0631451))) (q (q (w 0x18c5434a6d80c6 0x29de0318a7c94df 0x1c2a218c0630861 0x18c2c4470b80c6) (w 0x29e60318b5e8b13 0x1b5253ec06316f5 0x18c4e246d580c6 0x1b0603186c0938b)) (q (w 0x203a408c0631021 0x18c613480f80c6 0x2a160318ba09503 0x2fa239bc0630e6d) (w 0x18c5f54a8780c6 0xe2e031838a953f 0x349a4e4c0631391 0x18c6714ab180c6))))))) (q (q (q (q (q (q (w 0x1f4603187d0956b 0x32324eac06313a9 0x18c4dc4ab980c6 0x2b060318bb29373) (w 0x2e5a563c0631935 0x18c70d4acf80c6 0x202e031880a95bb 0x38e2577c063173d)) (q (w 0x18c7254af380c6 0x2c1e0318e789603 0x2c62585c0631cfd 0x18c53a4b0f80c6) (w 0x2c660318eb094eb 0x2962515c0631455 0x18c5d34a5980c6 0x2ce60318ec49653))) (q (q (w 0x27c25a2c06319a5 0x18c78049f180c6 0x2d2e0318f1a968f 0x3ba25abc06319a1) (w 0x18c78f4b5b80c6 0x2d860318f2296bf 0x3da25b1c0631ee5 0x18c7c14b6b80c6)) (q (w 0x27d603189f496ef 0x34124f9c06313e5 0x18c7ab4b7b80c6 0x276e03189da96fb) (w 0xea5c7c0631725 0x18c1c0403b80c6 0x26e031809a8703 0x2fda5c8c06318dd)))) (q (q (q (w 0x18c3e74b9380c6 0x2e560318efc8f9f 0x36a5cbc0631dc9 0x1a446e1406380c6) (w 0x2e7e0148dfe81b7 0x2dd25d0cf0b1021 0xaac1c54ba38272 0x2ebe5ea8676974f)) (q (w 0x87240ec42f1039 0x346c1554bb18056 0x7d47484bb3854e 0x2ef6044818e9777) (w 0x21ea5e5c43b1495 0x9641444bd59cfa 0x26fe4df859e97af 0x35925f4c06502f1))) (q (q (w 0x322a240c5fb0902 0xe2a5f5c9ff1326 0xd4c1588bed9d46 0x2fbe1e68e3d0796) (w 0x6325facb491d4d 0x1dbe0a1876f1326 0x319a5fbc09f0919 0xbdc6fc4bf99d26)) (q (w 0x167c22a864685ef 0x2fee25287950f96 0x11f25fec6ad1291 0x18cc7de4c038132) (w 0x124c2ad859e980f 0xefc0388bd69817 0x135622b84d497af 0x183260cc3bb10f5))))) (q (q (q (q (w 0xb2441b44218842 0x306e0a1818c8c1b 0x168260ec2371d6d 0x1bd45044c23945e) (w 0x13e406a875a984b 0xa561118294984f 0x13fe27f80c90eb5 0x11c00f82230e49)) (q (w 0x63414c8297019a 0xc4437f8a5b031e 0x30ae2778b7e8e4b 0x33400f80470da1) (w 0x2e5c0c68299052e 0x30b604c86f5136e 0x83c2ff83710485 0x2f3c140841a8487))) (q (q (w 0x30d611685f69867 0xf3214ac2951cc1 0x1c963ab83cf0e4a 0x41c09280c90315) (w 0x1d5c52d8f048193 0x31be0d3889a98bb 0x31263cc4871271 0x4f40c84c89966a)) (q (w 0x325e37f86c0991b 0x6645ea41918322 0x31bc4ab89691136 0x31be2bc874c97ab) (w 0x32de1588c9b8792 0x36fa65eca5f102d 0x4c40624cc18016 0x226a661c07302f2)))) (q (q (q (w 0x2f565ea88370346 0x2f5442d819f1135 0x33465c0894897ab 0x200a669c7910ae9) (w 0x9345424cd78562 0x1684534847c99c7 0xeec71e4a69893e 0x263e15f898e99d3)) (q (w 0x762676c26f0da5 0x123a677ced7014e 0x1dcc23e4d058c4a 0x84417f81d48ee7) (w 0x2902683c34f0696 0x16bc4bd4d1b84be 0x1e2e3c585489a4f 0x374a58fc7af163d))) (q (q (w 0x223a6a0c00d0012 0x351e41589531c62 0x289a6a9c2e91225 0x25c447e87330d4a) (w 0x35fe26686509abf 0x29c623d8a7117a1 0x27fa6c1c6050cb1 0x317a6cac1510f16)) (q (w 0x21c0c64c5f8af2 0x243c52c88ea9b7f 0x29141c94dc19c92 0x24245938870948b) (w 0x2b362bc8acc9ba7 0x23cc4278a950761 0x37fe0da83809bc7 0x1cca707c7db1019)))))) (q (q (q (q (q (w 0x67c1d84e138236 0x3856554880e8763 0x195a334c669102d 0xdc0614e1b898a) (w 0x2d3c4074e218142 0x366467d852c969f 0x388e2ae859c8a5b 0x62a717c2710d7d)) (q (w 0x17fc32c4e319326 0x1cc26580c49c73 0x38fe07981789c77 0x203a66dc32119b5) (w 0x15e45cd4e498f82 0xa9a725c6231737 0xc125d8c2ab1762 0x33c3664e5381d6))) (q (q (w 0xf2c19c833d076e 0xb1c16187570e76 0x1b32730cc5f0d82 0x127c2d046cd861a) (w 0x399e1648f7e9ccb 0x14b260ac22b1829 0x1ddc408452d837e 0xac42f289aa9ce3)) (q (w 0x12324d5c6570ca2 0x10bc5a74e739892 0x63c087813e969f 0xef4698413f831a) (w 0x10bc2a44e79877e 0x3a2e65e86be9cff 0xa6414d8f971425 0x641258ad29427)))) (q (q (q (w 0x1cdc0c683930086 0x205c52188110db2 0x29c60448a709d3b 0x3aa63a687e716e5) (w 0x125624d84950ec9 0x16aa758c56f0f19 0xc545694ec59d26 0x494114801504de)) (q (w 0x63c09383cf0192 0x8a61d58e8a8193 0x298a18ac67b159d 0x32d2569c4a7095a) (w 0x105e245848d082e 0x2c9a745cb0b0725 0x16bc55c4ec98332 0x3cbc190834a9d9b))) (q (q (w 0x3b6610389651bce 0xd2c16f8ea50b21 0x1f6c3ab83cb06a6 0x3b6e1d1880d0d82) (w 0x3b7643c81991131 0x3b641df86ab1db6 0xd4c5b54ed98426 0x379c797834b06de)) (q (w 0x383c2c84edb92ca 0xe8416f83411d4a 0x81c3558edb04b2 0x286a76cced90426) (w 0x1594653c9d5194e 0x56c3c94edb92ee 0x3b6c4a34ee582ae 0x4f44b881f502c2))))) (q (q (q (q (w 0x84476c8ee510f2 0x3b6e355821312fa 0xac4166876d14ed 0x15412c88790556) (w 0x3b9444c8edb0f26 0x25da76dc2111db2 0x1aac2b2897d194e 0x4f44b88163128e)) (q (w 0x25fc6f68ac2994f 0xdb41b78fa10d56 0x15941a5887906a6 0x329c3c98161128e) (w 0x259476d8de71e5e 0x21e4103821303ea 0x2b0e1088ed91dca 0x9f47974ca7869e))) (q (q (w 0x34f619082a71a7a 0xac441a81a318bd 0xd4c15782a7013a 0x2b0c12f8ca71132) (w 0x3b661588c5e9bdb 0x22640d18353054e 0x2b0c46380a1106a 0x1e4c4b28ca705ea)) (q (w 0x3df276dcded05fe 0x2b4440689710fb6 0xb7c4b288c70b6a 0x37b417f879305ea) (w 0x2b0c5a9897f194e 0x3cbc12c8eda96a7 0xbd46538b5306e6 0xdb41b88f2e96a7)))) (q (q (q (w 0x2b0c5a9835086e3 0x32606483ca9587 0x29b403e8d1b0549 0xd140828899033e) (w 0x216411b8ac30686 0xb725a9c3711e5e 0x97c6cb82af013a 0x97c02a83a0994f)) (q (w 0xd140148c9103ca 0x346e1908ac30686 0xaba6f6c1e9194d 0x2d4c68d8ded1482) (w 0x2d4e5618343068a 0x376a68dce310795 0x2e7c1d08ee500aa 0x259435688c71a7a))) (q (q (w 0x7b45618343068a 0x1cda463cb5304b2 0x21e45a9c8990332 0xd1c1d0813d1dca) (w 0x2b0c5cf8105055e 0x22640d189f09a7b 0x29c04e8937106a 0x380c3c98d3d1bb7)) (q (w 0x2b0c5cf88c7020a 0x21e477c8b52973f 0x4144b28e791132 0x15944054b539586) (w 0x9f479783bd10f2 0xe5c1a4820716a6 0x25f44a38b9f0746 0x25fc46386ab0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x34f6700879296a7 0x2b0c463825f1f09 0x84469e4ded96a6 0x2d4c463825f1bda) (w 0x47408f879296a7 0x36f26f6cac31a7b 0x383c3334e318652 0x3b960d18a6c9db7)) (q (w 0xaba773c07d14d9 0x2b0c082825f1bb6 0x1db44f84ddb9bda 0xe8473c8937106a) (w 0x15415080a7013a 0x37b412f810512ca 0x81c56183471132 0x2a5c6f6476d9bb6))) (q (q (w 0x38c4797476d8eda 0x2d4c463876d04fa 0x97c5cf8ddb040e 0x66453b476d9bda) (w 0x2a5e2b28876918f 0x245a561ce490c3d 0x2f0c4344b5386b6 0x27e25cfc85f10de)) (q (w 0xfb24fcc9070a9a 0x66443e4ddb8a3a 0x251c0a889129bdb 0x3ba622a86309c63) (w 0x2a123fec7fd0d81 0xb4c68e4eed85d2 0x136620e84d89dfb 0xf4c1eb86191245)))) (q (q (q (w 0x1a2627e86889dff 0x1fe41d582290d76 0x3a540c64f018af2 0x43c1aa8357074e) (w 0x29b462f88030dfe 0x4143134f058d82 0xe943654f0b92d2 0x3c360c38e830722)) (q (w 0x1cdc36a8e751da1 0x1b0436d82e71e1a 0xd5c047809505cf 0xf341e78f05074e) (w 0x26d2768c5790e9a 0x42c5374f0587c6 0x67c5ab4f0d86b2 0x55c0bb4f1986b2))) (q (q (w 0x3c7e04c847e9e37 0x3c861a582df15dd 0x223a749cb351d25 0x29b43a2888b18c2) (w 0x69c5c84c61940e 0x27445887671492 0x1f4082852118c2 0x181c3b685e50052)) (q (w 0x31867068235069e 0x3182791c5130bc1 0xbd41a182ff1532 0xc0434886fd0602) (w 0x2062348c34305ea 0x217c44b888b02e2 0x19246a18dc482e3 0x5c40c786fb1552))))) (q (q (q (q (w 0x1ab428685e51556 0x1db470981c91aca 0x36c65382b104fa 0x15403e81051d46) (w 0x27450380a7009a 0xc042108e0c82e3 0x14361a1842185ea 0xa9c1678aa1119d)) (q (w 0xc0434881710a1a 0xd1c1a182f505fe 0xb3c467417184be 0xbd465082a70a1b) (w 0x5c629081708d23 0x251a37ec49f14e9 0x67c44748e391c6 0x2542630cf4f109e))) (q (q (w 0xaf45964a8d951a 0x2fc65f88b42994f 0x350e44c87450c89 0x7e26e2c11f1f49) (w 0x19ac2e9868309be 0x1ab4545888d0cce 0x1ebc44d88911112 0xe2c40b880f0fb2)) (q (w 0x233c133825d0d22 0x36c2f28607112a 0xd1c17a82df1c1a 0xd0c5508dc5007e) (w 0x97c3484f2f8602 0x3d1658689449e63 0x301c536843d1641 0x161c74f82890c9e)))) (q (q (q (w 0xfa403786330fca 0x3cbc0828c850a42 0x383430388cf04ba 0x37145508f310716) (w 0xd0c1808d9d0d5a 0x26ba037c2f5068e 0x32141f4811b1d3e 0x3674037806b0a42)) (q (w 0x383430388cf073a 0x2a8417a82ff0602 0x1ae1a38dc50686 0xaba037c3a31005) (w 0x5c46e2825f068e 0xa261c581719b8a 0x32121cec11b0339 0x33ec0be858780da))) (q (q (w 0x14cc0ce4d9d82b6 0x64c550860b1b3a 0x18046ce839c8c17 0xc04706860b0842) (w 0x1ac5508dc505ea 0x31821cec3430326 0x3ea21cec39d0236 0x155c305c9ad0b4e)) (q (w 0x26b61ce8289020a 0x5f4097850b0205 0x161c17a82ff02fe 0x37144d68aa102b6) (w 0x2aac30545878686 0xa2408285870d5a 0x22041e64289873a 0x182e15e89368b0f)))))) (q (q (q (q (q (w 0x2262144c5210511 0xe5c144488196b6 0x26b66c5888e8513 0x1352275c4eb129d) (w 0x2ec503441f883e 0xe5c1ce44d58326 0x36762da88b8873b 0x3b6a797c737111d)) (q (w 0x2a2e44d88951516 0x15e453687cb1a85 0x1f404f8b251db7 0x17941ce8dc5020a) (w 0xe2c17a83431c1a 0x1ac0b882890602 0x321425c81c69e63 0x3d26550811b0a42))) (q (q (w 0x350c0438c0d1069 0x1f2c7a48b251db6 0x108411d82410af2 0x17941ce8dc5020a) (w 0xe2c17a83431c1a 0x1ac0b882890602 0xa241a38d9d1e62 0xaf462f406b8602)) (q (w 0x9064d3880c82e3 0x692144cc9713fd 0x41479041a58aba 0x24b40b988708603) (w 0x2aac484893d12a6 0x226404c88e282e7 0x30d21a1c93710f2 0x6241c5439d881e)))) (q (q (q (w 0x160a0c4cca7165a 0x3cea210c1c10986 0x1a345d748e386de 0x190a5d7c36f05f2) (w 0x3a9a321c40b081a 0x1232606cd31040e 0x2e7a22bc48f08ae 0x290c53583910766)) (q (w 0x2e7e70c8add0dee 0x15162a286611d2d 0x290c5358a5f0722 0x15744ff81510dee) (w 0xc061808736986b 0x145a035c06b069d 0x10ec2474dc5823a 0x382276dc0a90802))) (q (q (w 0x79c301820f1e46 0x1ac1a44e0986e6 0x181e303865880d7 0x836106837300d5) (w 0x29ca790c5c91f25 0xaf47a14f2397ee 0x3cee0038fd89e63 0x90a38fc0070e3d)) (q (w 0x1594099424385b2 0x3c360cf8f0c8267 0x2cf2749cdbb1d25 0x73c12a4b3d937a) (w 0x1dbe0cc876e84ab 0x3c8a60ac5bf1829 0xf546134f23800a 0x330e0de8cc2984f))))) (q (q (q (q (w 0x177a3a5c74b16fd 0x83c1b9834f0a26 0x1a5401d46038c06 0xf9e1f38f048077) (w 0x1d2a06dc1ed01b5 0x1a545b0474b87fe 0xaec4cd818c96c3 0x2641c5499b810e)) (q (w 0x3d261ad88849e0b 0x3a027a5c2b31829 0x279469a4e818562 0x2a6e13d8a9a9eaf) (w 0x21f44a58b7512f5 0x2cfc31986569ed3 0x4f47274f6d83de 0x2f022a1c5490a86))) (q (q (w 0x544538466f8cde 0x20ac236893d1c3e 0x2f067e8890894e3 0x393e7a98faf109d) (w 0x178a7a9c3591599 0x5ec0ce4f6f8426 0x42c4784f718326 0x1c40bf4f73909a)) (q (w 0x59c02781809eef 0xa0c0bd404f82d6 0x211c1b4891682cf 0x864117895c8507) (w 0x3df61af89c48433 0x344e689823b1a39 0x28ce4468a33110d 0x63273fc1511cfd)))) (q (q (q (w 0x2ee256ecadd1ef6 0x1540b54bb9845e 0x254c53889089eff 0x2b2538c88f125a) (w 0x6327c0c0070016 0x26b43c64c97992e 0x254c3cb8b4e9f07 0x1f927c2c93d125a)) (q (w 0x337a7c5c19302fa 0x337e4aa8959132e 0x23aa7c6cf491139 0xd6c4bf4b5396a6) (w 0x37d444e4f9191fa 0x38b45a24df5912a 0x3e561ad8c8a9f27 0x1f0c23d4f979296))) (q (q (w 0x4240c747c38c32 0x3ea61a98acc9f3b 0x3eb644c82c91031 0x30940c64a339466) (w 0x3ebe08a8cdc984b 0x223a7a7c9b51e9d 0x39144474fb39f06 0x226404c89369c8b)) (q (w 0x3ef603e8a209f6f 0x5ea7dfc11501d9 0x1574495404f809e 0x3f2e5d68c149f8f) (w 0xaba286c2d30a19 0xaec4144cef99de 0x3f3e039817c9f9b 0x1924322849f1e55))))))) (q (q (q (q (q (q (w 0x2e761d58b9c9fa3 0x9a3acc7590f65 0x9e06080bf037a 0x14b27e9c51f1679) (w 0x1f423f4fd5937a 0x3f6e02080c89fb3 0x181a7eec49f1225 0x2614401460785a6)) (q (w 0x168424c8e569fbf 0x38bc1654fe18b3a 0x38be24c849f1cae 0x1afc67a82710d95) (w 0x3f8e1e683cb044e 0xe3c023826904a9 0xda444e42558722 0xd4c6ef8fe5907a))) (q (q (w 0x2bdc55f8cbe9fcf 0xb4469c4abf87f2 0x397c4ed4fe9859a 0x2c8c1e4856b1952) (w 0x1a1c3428a5f0e9a 0x225c72588170af2 0x2264448887f1112 0xde411f889d1a76)) (q (w 0xe47d781e706a6 0xe8c10487e5111e 0x1cc7a743799fd2 0x268c3b380f302ee) (w 0x223c44980a1013a 0x5ea4d1c1930fca 0x55c0798e5f966a 0xe406188930412)))) (q (q (q (w 0x1f941bc89a31fd2 0x32f413c43798326 0x202c299889c84f3 0x224c44d8e8d0aae) (w 0x39f442f83bb0d56 0x29e21bcc3791126 0x22324d1c89d06d2 0x3d3e3a2888b169e)) (q (w 0x1941d0831d02ed 0x226a7f5c15b04be 0x224c3558bf11346 0x268e0ce883d18c2) (w 0x32d265eccbd1645 0x363e6c78e8d0a62 0xde64d181e906f1 0x3fb64d185230fc9))) (q (q (w 0x29d45918599111d 0x3e341e383c50a66 0x28dc09d81050676 0x205c406803714be) (w 0xbec18c88850ece 0x3f40c982df05ea 0x3c6e0798f1a878b 0x3fa469c820900e2)) (q (w 0x147472342099e52 0x1ab44498e7d02ae 0xe7c72f4e4781fa 0x1d9c0508e210556) (w 0x3fac07e88931c8e 0xcb433c8b769c43 0xf1418a889d06ee 0x388416a88990e8a))))) (q (q (q (q (w 0x26b410480fd1fd6 0x1aac3568e7d1136 0x64c4d18893112e 0x8261bc8fed1e52) (w 0x2d7a1bbc3b31d15 0x1a8c33b43798766 0x3b1a1e2c3031f92 0xe2c40c8a07049a)) (q (w 0x1a8e03e8dc71ade 0x32942db83c50dc1 0x20f21e2c30309e2 0x2b940da86e18a46) (w 0x206412682bb0d46 0x1f46e38d6f0716 0x268e7d688028d47 0xf1444387510d45))) (q (q (w 0x202a351c8970d56 0x29ac5854e218776 0x15e440b8f930ff2 0x1aac44383b31c5a) (w 0x217c597888d0aae 0x2c2e44b889319f6 0x33ec42f85571c41 0x148444d8893113a)) (q (w 0x10bc23d4b0b9616 0x386670c8f7a9c43 0xf82716c24d1689 0x3c544784e478892) (w 0x20d40d187249cbf 0x23144b18925164a 0x3b1e3e086189d17 0x174278ac4a317c9)))) (q (q (q (w 0x1c6a640238046 0x36cc2af82f09a9b 0x20ea178c5a71392 0x114c30c455f86d2) (w 0x88c2e9444b8896 0x118420d4223845a 0x318c50344539af6 0x2bdc6c14d7b8326)) (q (w 0x28545e04d8387da 0x16bc4874bc1879e 0x356447d4db39222 0x3ca612689ea9ab3) (w 0x17e27bdc41109fd 0x1c5c12b4f938f72 0x3f262988b2e8e2f 0x375c02383f30eb5))) (q (q (w 0x112c20584df09ba 0x230c2d78d8108fe 0x1f043ba842f1c42 0x112e4088bcd101e) (w 0x1d6e41a81a31131 0x68c40a882f0a59 0x6dc4e44fe9833e 0x179465841b78942)) (q (w 0x3fae0a885489963 0x1c927f6ce150c91 0x2d8a7f7c2bb010e 0x2a345b64ff186d2) (w 0xd3a7f9c95512a6 0xeec43a4b37966e 0x12240188b369feb 0x37d656c8df48063)))))) (q (q (q (q (q (w 0x68c41c89cd1061 0x317c1e48bd51bea 0x1f9c3e586c10eae 0x3e8c4bc49cd8af2) (w 0x2cda7d1c9731302 0x317a014c0310052 0x67c44e4031930a 0x3e3c4cb4b3790ba)) (q (w 0x1b7c15e8fed0f9e 0x22640d38954932f 0x1b024cbc9971fef 0x2c644aa4ff99fde) (w 0x17ec46b4ffb9212 0x34ce69988d291af 0x147b0874b0aa5 0x235c69988d3042e))) (q (q (w 0x322c4c9899c8e97 0x264e0038dac91af 0x34ce44a8b471285 0x2aac44f8b9f0d45) (w 0x40c1a6817905be 0x1aac5d786a51e26 0xe2c46e85b70ca2 0x10ec22d845d18c2)) (q (w 0x2a401581c9084e 0x149426d850500fa 0x34d45d48c850a52 0x47c5a087bd19d6) (w 0x14843a58007137a 0x16841a9840888bb 0x253c5508dbb18c2 0x12442908c850a52)))) (q (q (q (w 0x117622e8409896e 0x296c0fa8f5d0531 0x274436085a7069e 0x47c5a0898509da) (w 0x20ba282c45d0516 0x10ec1f685390962 0x124401485050aa6 0x1174292811f0f7a)) (q (w 0xd4c01840299392 0xa622e828b0052 0xaf42488b4d0a71 0x154c2928c5f1392) (w 0x117408f84010f7a 0x308a018c0290146 0x27bc56287550922 0x141f58965088a))) (q (q (w 0x2d043de84ed1eae 0x11741a98031023e 0x19bc1a540298052 0x1d2c08f8b41069e) (w 0x3a945da403188ba 0x1d2c1068c6b00d6 0xa2c014803108ba 0xd405c848c8053)) (q (w 0xab408f8401154e 0x117429080a90422 0x322c55e861c806b 0x24243cb8353049a) (w 0x10ec46e86ab0062 0x27945628953084e 0x1ef45a0845d000e 0xa44a78c85023e))))) (q (q (q (q (w 0xc629080350716 0xc44158ff9111d 0xa445b894d123a 0xa601a838b0a42) (w 0xa4018c52918c1 0xdb478b40298a42 0x2e657b8c12806b 0x13ca106c0050b71)) (q (w 0xa9a1f5c005014e 0x11761088259059e 0x182279c8090fc9 0x2e1421e80690e06) (w 0x18fc1144069813e 0x2cea282c5950f1a 0x8fc62d45b983d2 0x3174360423f8bba))) (q (q (w 0x166c31d83148cdf 0x3962351c5790f2a 0x8b443088730c76 0x191c1888cec8c77) (w 0xc2c2d8474b8d76 0x1d2c311862f0be6 0x17c472b8e510c76 0x21cc5608699045a)) (q (w 0x159c33d886b10c2 0x15e43fc87e70f96 0x21f22d8c80d0fb6 0x21c443e85b114f2) (w 0x15e43518be28b63 0x21f433d88710b62 0x157c53c45b18a46 0x16aa2afc87d0b62)))) (q (q (q (w 0x1f4444c45b19d0a 0x23d44768e9c8be7 0xc2c0e780cf0666 0x2d145778737058a) (w 0xb161d58595159a 0x18be6dd84531909 0x18ee6f48de51605 0x210c45c864f1ce5)) (q (w 0xbc67546a387fe 0x1d2e45c89831966 0x923dec45707d9 0x20be59a88098362) (w 0x1ef217ec4f105f9 0x2c6a3dec3ff14ca 0x3a420348718922 0x74c6eb88c090e7))) (q (q (w 0xa8c682489f839e 0x1e324c2c8b907fe 0x2a6c5d949bd8aba 0x2a9e3f18f009537) (w 0x186c5588ca90cbe 0x203c3e08623160a 0xeac72586c10db6 0x2a9e6548aa6957b)) (q (w 0x322c57781830675 0x1cec3ab835505c2 0x15d20c1c3ab0d82 0x2be42558fb502a2) (w 0x2a9c3c8876505d2 0xeac36086db1952 0x15d60c1822908a2 0x2af432f87e10c89)))))))) (q (q (q (q (q (q (q (w 0x2aa4582861b1562 0x1b0436d880f0f82 0x11441d58e4b09fa 0x2ffa3c8c6230452) (w 0xd5c2288791081e 0x2aa450a8a750c8a 0x13f43608757101e 0x188c11483ab1c96)) (q (w 0x11e47b5893a8f23 0x13823f0c7770c2e 0x19ac5b6853d01aa 0x10342f489750fc2) (w 0x20444b589290eca 0x205c3ec880f0f82 0xeac72584fd0c72 0x1e1c48b86230452))) (q (q (w 0x312c2d785f68a7b 0x1f04320853d07b6 0x2a9c6548229101e 0x233416189170c46) (w 0x22721edc96b058e 0x16d41ed87d10aea 0x2a9c32e82e915f2 0x24a44668791157a)) (q (w 0x13f436086db12d6 0x188c11483ab1c96 0x22721edc91712f6 0x60e48b83db0306) (w 0x63c0c580831ce9 0x68c1648c5e87b7 0x73c0e9861a8a7b 0x18f431f89b88aeb)))) (q (q (q (w 0x1e1e39082968bef 0x7d41ad8c8b1cc1 0x239c51385dd11fe 0x1f4415e85e51b9e) (w 0x16d44b388c914ea 0x1f8636087571302 0x26e624882c914e9 0x25a45f88583106e)) (q (w 0x37ac4b488da957b 0x2f345ba887b08da 0x21ea562c97d1022 0x2b1444d4b0591b6) (w 0x7043064ac58c72 0x148475489808c1b 0x2cee67e8e949637 0xda45a0c5211301))) (q (q (w 0x29b43e08b1c969b 0x124c7e54b1d901e 0xc5c13784fd081e 0x317c4e289db1392) (w 0x249c4648acd1c52 0x216c1b481b90b2e 0xd641e18cac970b 0x259c15982b71916)) (q (w 0x93436086db0eae 0x1d5c62a88e712f2 0x24520dcc1b90d82 0x216c0dc8b9f8d5a) (w 0x2ed63108e1a8373 0x6e442d8c951291 0x156424c87648373 0x28bc60585a71392))))) (q (q (q (q (w 0x2d341e54be39022 0x216c5ea86c10eae 0x30625a6c1b912ae 0x3fbc41b8b4d11b6) (w 0x255c5ea86c11136 0x259c49388c90372 0x148c0dcc8e712d2 0x2d6c3568dfa969b)) (q (w 0x15225ffc8e717aa 0x388a605c73701a2 0x2e044ab4c23945e 0x2d345ea8bff1292) (w 0x31ae24889c897ff 0x20445e6814b1815 0x1e469a87849817 0x32560638c0b1292))) (q (q (w 0x2d345ea89c912ad 0x16cc139861c9967 0x17542e8829303f2 0x12cc20783ff12e6) (w 0x1e943bd859d08a2 0x2bc4ab8e990d86 0x20343d68811145e 0x109c236880f0f82)) (q (w 0x131424683ef0916 0x200c1888bff12fa 0x1c94049808d18be 0x2d345ea86c1124e) (w 0x32cc47389671192 0x122c2138bd5192a 0x9ce5ff897d098a 0x16ce5a6855d12ad)))) (q (q (q (w 0x6e44b483f91bb5 0x1314246848b0876 0x1cc03284448ef7 0x51443d81bd0182) (w 0x1dec4a485b30a8e 0x122c21382730562 0x13144088bcd0372 0x255a139cbff12fa)) (q (w 0x16ce5a68bd516f6 0x2cc2c7835319b9 0x3cc0bd81790746 0x155c2d9887b037a) (w 0x1e14082813d0b3a 0x28c04f8a6d031a 0x255c0dc827300fa 0x28bc36c8b4d17aa))) (q (q (w 0x330c4da40b39022 0x249c39282b112d2 0x4f44b388c90d82 0x1b644738099031a) (w 0x24e44e484910372 0x255c2ce85570166 0x2d345ea8811145e 0x306c5cf89488373)) (q (w 0x6e443d814504e7 0x2cc49c8099031a 0x2f5447388110db2 0x249c4648ff88167) (w 0x2cc41b8bd512ce 0xcea059c89b11ce 0x1cec0858737070e 0x34b41d041b98d82)))))) (q (q (q (q (q (w 0xabc158802f0bde 0x1d3409e807d0556 0x2cc2bc873714da 0xa7469d45b3820a) (w 0x1ab45ea8cd08ef7 0x4f439b889a91cf 0x226a5a6c10517aa 0x20dc49c8b7b977a)) (q (w 0x2cc12f8e691cda 0xd1c19f88fe973f 0x2ef60fa810505be 0xabc5de806f0741) (w 0xac444d8a6d00fa 0x1b0436c873b173e 0x2cc12f81051022 0x226a037cbd5169a))) (q (q (w 0x16ce0378bd50b66 0x1ab403785131a09 0x1e941f881f2969b 0x21436186cf14c6) (w 0x352c41b84f70102 0x124426984cd1c42 0x25a44b389271192 0xb545bd88368103)) (q (w 0x18a44be80810cae 0x375c5a786210c46 0x2f540598b4d1272 0x1e140638979020a) (w 0x25242d9824500de 0x20443bb86d90d5a 0x239c4ab880f0f82 0x1f4536889a80df)))) (q (q (q (w 0x4145ea806f0103 0xd64299885a80df 0x2161a9806b11fe 0xda447f811710b5) (w 0x6fc55e45b386b6 0x16cc04289808f4b 0x2cc6b382b118be 0xbc473895717aa)) (q (w 0x14844ab402f80de 0x21675188fe80df 0x2b34158835306b6 0x24541d580b30b2a) (w 0x4140c7889a8b67 0xbcc0478bd891cf 0x3c2c19c8939061a 0x43c086807d1672))) (q (q (w 0x249c4648737031a 0x2af6360873b0dfe 0x249c760814f17f9 0x79c7d54b4d870a) (w 0x2e7e18c8a5c96f7 0x2ef6247805f1a09 0x2f9c72583131599 0x17ec73b4bd99952)) (q (w 0x32561ad8acc97ff 0x2f544e44cb397ce 0x24545c08bfc99bb 0x2f542bc874d18aa) (w 0x33b62078c1497fb 0x12441f7846f18f1 0x39442d34c79884e 0x34b616084ad03be))))) (q (q (q (q (w 0x3c840528309106e 0x7d411082a7055a 0x2f544b389271192 0xac405986570c0e) (w 0x36b666e849117fa 0x20dc27b84a70e0d 0x2040528d830042 0x102c243848d08b6)) (q (w 0x11b46d685d507de 0x1eb45ea896912ce 0x106c4b98657101a 0x124405986590bca) (w 0x2065fe82b119ba 0x41428b84ef19a1 0x2843c2889b14da 0x129e5ea80b3013a))) (q (q (w 0x13de122861d12f1 0x31e423984a70556 0x188440787c107de 0x2ff415880b30cae) (w 0x2047b289390922 0x1c9c717447399ba 0x2abc36186d104de 0x6345368049003e)) (q (w 0xc243c2889b018e 0xab423f8f210142 0x88459c82a71b2e 0x11cc2ea85d103ea) (w 0x20449c8f650942 0x195c32c89730bca 0x249c46486070836 0x1eb45ea828b12ce)))) (q (q (q (w 0x1dd42bc87f9101a 0x124440886d9101e 0x2cc5fe82b119ba 0x322c21786ee8103) (w 0xd6c087897916d2 0x1245ea89271192 0x16cc1098c8e88e7 0x239c23988ff0076)) (q (w 0x11fc063818d14da 0x28449c87851136 0x2f5405980a5013a 0x203c3ba85790e9a) (w 0x2044c088110db2 0x2364696447380fa 0x129e2bc874d19e6 0x1bbe10882130075))) (q (q (w 0x17545a68abd12e5 0x1ca444d822b021e 0xf2c19e891504de 0x23fc1ad8a0d1916) (w 0x11cc15681f50dde 0x20343d68a370516 0x33cc05986390562 0x129c41b85790e9a)) (q (w 0x33745fe80811302 0x2324493896717aa 0x6340218d2888e7 0x4343598b4d0c3a) (w 0x1a6c506833d021e 0x1ca411582211136 0x322c1e5891504de 0x249c464835b12f2))))))) (q (q (q (w 0x269c059828b12ce 0x203c3e0880d146e 0x2f5467988110db2 0x16ca383c5790e9a) (w 0xec5c28113191e 0x29405089390f0a 0x23fc3778d97055a 0x20dc2398c790e0e)) (q (w 0x18e40408981094e 0x2cc4b389271192 0x2ff41588cdd17aa 0xaac21384f68103) (w 0x24e441b80a50916 0x25f424f84b10c7e 0x2cc5fe82b10102 0x3374248880f0f82))) (w 0x103 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,7261360160768999016160686343028808),(18,133605495619790),(19,515043206896254627164032450700),(20,136903090692231),(23,133053457555570),(24,16711942177),(26,55315034689386229911437448),(29,1035928528602734689),(39,544759510679549847462585991314),(49,9150621008333282263137),(51,62870636653077122505597064),(52,936862535705043083),(53,1121499123901980838),(55,136905438937184),(60,1085487920612253835),(64,16241279073),(66,73148535311206219086970934),(77,9150666050926625734753),(89,16241770610),(90,767595368392434672892147269682),(92,614091105752709612240172081350),(100,3568508561317665513105349144517811958295216138),(109,9187568552323835166893),(113,8929264587446643253417),(114,599232500034115663481835536518),(119,13651113095330338922551),(123,64383048328715367900954771),(125,12212194965348715659298),(128,4949432886693967323635782427803794),(136,14462490561363849658374),(153,3948013102774603825181),(156,347),(159,8296213649545309759541139105619982),(160,34156102444244794721402912),(169,109412029908202684592807978),(175,12766074691113890070554),(178,119857237680263),(179,66497783078335928956305556),(180,1026944424327389391),(183,11437526324480443850790),(184,62126165450784),(185,67707889606679159437525039),(193,1116994970223255607),(196,13577569341453932257360),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,17044175241230),(206,10470228001),(210,3948040130970779901969),(212,119857236893723),(215,10470162465),(216,1040453024588890319),(219,53331615752209),(220,18438295717155610491609113),(227,554660008236408864685138469000),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,74962256293718157952106630),(241,95117554827398),(242,99515601338502),(249,194621209362531),(252,2089335797133173826439968242941962),(257,10847144907794660253719),(258,10847144912192706764806),(260,842269347316768798),(262,932347389729431687),(268,8892371075109162901638),(269,1035923583082487942),(270,1035927981128999046),(273,1612345298024603689),(274,69823804902845401987997718),(276,7248511035),(286,4462672394016633341968360865579150),(287,9150666051479267647654),(288,377),(289,8892371075658583056529),(291,1414189110826254383),(297,10994520702001000833034),(298,52174349017582079009859655311515041832),(299,10994736881380184383498),(304,102266259734699),(305,95669055742090),(306,102266125508746),(313,708174846689587192673876549646),(316,62129588371485),(321,1116994972370288697),(324,409860003831472142),(330,411078048925822023393198867443441444667426),(354,55010072661427373574668305),(371,1115127104275570395223909618900013957127421958),(375,11289668611578937106450),(376,8043708243432174264352),(377,11289920815357093109778),(379,101167352160403),(382,1099011914909261971),(384,55617339480852335115362330),(386,1089971177462849682),(387,1089973376486105234),(394,66528171884636),(402,136904567079064),(408,94907539848284707880296474),(417,72543592885121180508741664),(430,11437526317883373985814),(437,614054529363309102598229131288),(440,8855270421928506237040),(443,7708172398799445101611547197939738),(444,517946396431851546),(445,1630365194696343594),(447,136351858475160),(448,30789479956497),(453,1425454),(462,297137347494756763937762803746),(472,270246216292581401),(482,133604555808915),(493,7890565457472423925014783756255249),(496,14794739153262386675778),(499,1646745),(501,8486434621845811880075),(506,1468216364308684806),(507,1468229558448218118),(509,1121523315976560841),(515,1035943376841785478),(516,136905372606671),(522,132506990485703),(523,1026942225035681934),(525,1121528813870252208),(527,8855486617253091852491),(528,9187505493131348123793),(529,92369178402950),(530,128103306305670),(532,57491443542417847953778846112267059206),(536,16926990841650492131688462),(539,12175256455500821782538),(540,4549806655356813774617112663118893514687528970),(549,19109822912281631034617071769791774734),(553,1121528813870227632),(555,113813212414094),(558,8892172917275381571719),(563,481935743771074586),(570,9150670554527931392200),(572,1504246261309063238),(573,1504246261309063182),(574,1504246261309030414),(575,1504245711217672206),(576,1121528813870080169),(578,9187564043226314096814),(586,123314603015258981840576578),(595,2454419179369148992811811387736081),(596,18777373889420711654804180977653661713),(605,1085491219147604166),(606,132505044328590),(607,226515032678456),(611,72845455400665603111321632),(612,15369773080),(614,1085492869623087313),(615,1026944424327389329),(616,1085492868750647441),(618,8264934056631018258465),(619,1008923428546789520),(620,1080987069898653840),(624,1522266157712302098),(625,14831853600),(629,15369764897),(633,1277985),(639,16617236399593237087901235419493253126),(642,508960090381312032),(644,16645005554),(646,8892357563211104788655),(661,9187564041576979857568),(662,1085492869622636697),(663,13208332681419164295238),(668,1080980472493310064),(669,954879131560116373),(670,62126165319697),(673,856711332602670283501880361034),(674,63145347798261896322271409214503411743),(675,1558296054712582170),(676,1558295504352788506),(677,8892357580805170086086),(678,119857237147681),(679,1085497266527494176),(681,1089990970483851399),(687,1116978477213294620),(692,123314123386407213708361757),(694,1116992767105695774),(698,199018853261347),(700,413),(702,66196547657538609962229900),(705,9187505493131415257245),(707,11806997156854105505824),(708,1585329197751205905),(709,63778184716348),(710,8265069139327850340378),(711,53330340937759),(712,111834788989416825252872242),(713,3959881760),(714,3959816224),(717,193520556802128),(718,193520556802080),(719,1585320401323032608),(720,193520556703776),(721,463901001343385614),(722,123155503726625),(723,6510313504),(728,8412728728487885799577),(729,8929264565452048056352),(730,1982691),(731,1884387),(732,131953543487632),(741,1080961228623446157),(743,123159932780577),(759,98416425255046),(761,1080922741420982302),(762,13282160193960348811304),(763,36574286196934320937377824),(764,13282196226605859799080),(766,16175128777),(769,1121523315976364201),(771,1121528812326477993),(773,1080977165501472815),(774,73148313846684093688717361),(775,1117020816129196200),(776,1117024664621220008),(786,8043712772873949134986),(787,1040456872140914830),(790,279807395206457740615961870370),(791,136905372786864),(792,277331515939561726010775109666),(794,16108069036),(795,15906611372),(797,75264524642111064458494120),(801,1657386792527667271),(806,1711431637256331309),(820,63779392602162),(823,6752183897313234911246),(824,8892267494516890919078),(825,97019654687312215718232095),(836,13724918087124272259124),(839,136355885498580),(840,596756014607177867081553363110),(841,837765749099577482),(849,8892371099300633428145),(858,116010826260627),(864,432),(865,14351864145614343323654),(866,9150670554527931400392),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,2312442301262406305528384630046738),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,30790016974870),(875,4169446089802912104465),(876,3514655),(877,3547451),(878,34156102421726247030218812),(879,136354475212833),(880,15099740184),(883,132505983885488),(885,3514649),(886,3547417),(887,824254950284402785),(888,3318043),(889,9150670557827942441133),(890,3383583),(894,508965588275159088),(895,3547423),(896,14499591230488700059682),(897,114363102224523),(898,14794739135668052885538),(900,3187043),(901,436899745416740896),(902,3186983),(905,3186987),(907,14905446625006609326090),(908,3350827),(909,2213825487468602114080),(910,2973999),(911,1035948324644380819),(912,303),(914,8782530966338077492384473463119886),(916,2271877479334687806636249575604240),(917,3186995),(920,3350835),(921,1040432681274695830),(922,79172421369905),(923,17594266632214),(925,3547447),(926,4243016880121228558358),(927,3383611),(928,136901480038553),(929,788210208669253766),(930,16107020318),(932,8523413684433464967302),(933,69823878815969773849264296),(936,12483526717),(939,3547457),(940,2957639),(941,131951059927073),(942,14647165200672710262850),(943,3285329),(944,3318099),(945,14942313105852063088706),(946,15052993570294320398402),(947,80273610948638),(950,1080966727188471920),(951,2176931990524217401358),(953,1661872248266997774),(954,3481935),(955,3514703),(957,8892375574860365389991),(959,1035908187906162790),(960,3187027),(963,26391433527310),(964,2842945),(965,1292583126337929242),(966,53332488618016),(968,19940712114008344720112716849116217378),(969,1080944184179867760),(971,131956428611680),(974,3023201),(975,1441205211099488281),(977,1116972981198831736),(978,616567287877948044395919843435),(980,123157516910649),(981,927827290380279867),(982,3449191),(983,3481959),(984,508960090381475872),(989,1031424380426772503),(990,8523350638987691802726),(991,8855419053355559501905),(992,3481963),(993,32644945174223510810738702),(994,13355951674954057736271),(995,1085494518957547718),(996,80273610948714),(998,123159127375905),(999,544997684231667760),(1000,62129588469840),(1001,13577312604388663763017),(1003,8265082711149895884847),(1004,3416435),(1005,3449203),(1006,15033253921),(1007,127008962429102),(1008,74962329553711171363274784),(1010,15033663521),(1012,119853277724705),(1013,1085463728604979342),(1014,8486326530506415587462),(1015,11878752288),(1017,1080977166776803358),(1018,11585257889863274291250),(1019,11807033199947459985440),(1021,229255422902332),(1022,30239925518358),(1024,1630427866859126826),(1025,4026925088),(1027,13356465088610716835919),(1028,1094501717876883664),(1029,66528171753532),(1030,420),(1031,424),(1032,428),(1033,1013423729370775712),(1035,416),(1038,267427390608980068933149515790),(1039,9187564043226448634064),(1047,1094501718346670298),(1056,684627416971264024),(1057,127558852821199),(1073,1657386792460812368),(1074,1121528813870399695),(1078,981868289771388985),(1080,132498466873425),(1081,8486430100651850752134),(1088,1080896899072131102),(1089,981868287690743863),(1103,199017712181283),(1104,824241204979908742),(1106,819735405792378934),(1108,837749804301860922),(1110,1117024664487215302),(1112,927821796849270862),(1114,981864992377716826),(1116,127008761307302),(1119,544750442739634438176733528204),(1121,481935743771099215),(1123,3221479453),(1125,13872496542763148877873),(1127,1026919683100868776),(1129,1040455772629557383),(1131,3357573164581626568726),(1132,1441218403963764753),(1133,125359426347153),(1134,133055538421906),(1135,1711434386572542012),(1136,127007485812883),(1137,9187573055923462529205),(1138,8486322008206566809616),(1140,842269349062525062),(1198,132506654736553),(1217,8523413689381267292294),(1218,69823804992964681522307210),(1219,569508639874179046496250413171),(1220,133055537864839),(1221,1040428282691068039),(1222,113813011112078),(1223,11142342353119804121105),(1224,157786428899360),(1225,8929061901823173116039),(1226,123157785034785),(1227,74962256289213454383177761),(1228,936862535503691847),(1229,2213820975621899239441),(1230,10551947470165694996502),(1231,1085468127255666827),(1232,932357836364963985),(1233,1080943079432912926),(1234,157783677075488),(1235,3449209),(1236,3088705),(1237,72846488431799449416040480),(1238,123159932805150),(1239,4543725271080200331882919317602444),(1240,8264979067335235330075),(1241,100954160811876113608917006),(1242,15302492313),(1243,3383599),(1244,114906549280785),(1245,193520556703775),(1246,53332421509152),(1247,1292586425543950368),(1248,1121523314097250473),(1249,3088695),(1250,8121122872),(1251,127008761045127),(1252,6510215200),(1253,7600900817820719300686),(1254,74962330076145770970939440),(1255,4169432579004030115872),(1256,1080943081916342302),(1257,1085463728873414795),(1258,517972787932479526),(1259,1288072926217846801),(1260,127007486197902),(1261,8121024568),(1262,172627285393434),(1263,74962256293719262832951494),(1264,1026937277166174350),(1265,108864201736338),(1266,1026937277300465809),(1267,8855473083357954695207),(1268,8412670174545636294795),(1269,11142297321521979711530),(1270,1360149213027319846),(1271,1441214006924009504),(1272,355801964828868625),(1273,8043483010116975058958),(1274,14206428078128464511811598),(1275,1080949679992578107),(1276,11806898094157930905656),(1277,455617246170844980279215652895),(1278,108205613165563492789141574),(1279,10551947470165694996494),(1280,66524144861216),(1281,11142315338119512449038),(1282,11142671185711993176078),(1283,15033565217),(1284,226505905537056),(1285,981898531575742554),(1286,1396182408629731366),(1287,8966144564246968131734),(1288,123157516566561),(1289,91282754655808581957632014),(1290,175925820325936),(1291,132506722082992),(1292,109962371203209),(1293,50583642456090),(1294,936862535235256395),(1295,119852069642270),(1296,10551974489564368805902),(1297,2629947),(1298,72543814313632103021019278),(1299,1044962122311065775),(1300,2213825479221526577166),(1301,26391433527334),(1302,15906472108),(1303,3514721),(1304,2892097),(1305,594277112176988896339578585118),(1306,481935193277063182),(1307,3449143),(1308,1117025762320228430),(1309,707150362641645626),(1310,3383643),(1311,3579082731498653351962),(1312,6752310067930112245898),(1313,3416379),(1314,1292566082363932698),(1315,571983612963129055019895357466),(1316,1008886590141939808),(1317,127007553347786),(1318,3481903),(1319,2213825487468333629454),(1320,11437499272096421175334),(1321,2213861520664204410902),(1322,2547999),(1323,4103501831972760588003893858323376422833782818),(1324,463901001410535438),(1325,3547439),(1326,1040432131183337622),(1327,3416445),(1328,1117015865104793657),(1329,14315123807345938333762),(1330,15369625702),(1331,3383631),(1332,4169401053257620783118),(1333,3416411),(1334,17594266599438),(1335,2066251526631850164238),(1336,554663031657915667515135623200),(1337,7674777888649368436870),(1338,62129588273200),(1339,3221487645),(1340,8121114680),(1341,1040432130981970062),(1342,10551803340134145040406),(1343,10469851197),(1344,100957333674368742474727496),(1345,13208413754460270542886),(1346,32438948806682),(1347,486438792501616669),(1348,63228831621150),(1349,1089997561445892126),(1350,1035951067315855456),(1351,125358487232654),(1352,936862535705018507),(1353,66196252509633430609363084),(1354,8265123215508995563547),(1355,85769021268059),(1356,932347939015483531),(1357,5030634339232965133009376467329192),(1358,1035930179346415643),(1359,75264524642039040540368928),(1360,16711983288),(1361,842274297670213779),(1362,16174882992),(1363,2434171436923296868801944423374882),(1364,3481969),(1365,123159933321309),(1366,1080987070167130256),(1367,29922832695026112912244742),(1368,3959832618),(1369,4464630041924447559754),(1370,6509953053),(1371,1040445877024596103),(1372,63779392733266),(1373,6494024117452704669832),(1375,8892357580805170077835),(1376,66528239034471),(1377,58830449360938),(1378,599230985297843990335903637583),(1379,10551785325185745502233),(1380,599232499111764944048062873743),(1381,4464634542775094181944),(1382,4026990624),(1383,7785513052),(1384,127008760782983),(1385,117269494288329120636485649),(1386,2170465435547780508135207559380998),(1387,1693419988063002680),(1388,136347294523422),(1389,3088755),(1390,86446239720617418101612558),(1391,11142315338119445266446),(1392,1693419988063158328),(1393,136346555850807),(1394,2213825487468602064910),(1395,1441184319505956881),(1396,1666398390298755122),(1397,73148498570856949995421830),(1398,1558298803491651610),(1399,32989308665882),(1400,265738769112760346),(1401,10551803352778528759833),(1402,1116994973847191595),(1403,1085492868750647503),(1404,11585073225236054728730),(1405,1693419988129865753),(1406,13208332681418425950255),(1407,113808983597131),(1408,508965587066945553),(1409,1121528813870399654),(1410,8929251076095253299228),(1411,62129588420650),(1412,114856882069391935814860860),(1413,123709890822174),(1414,13651113095330943262770),(1415,481918149437308975),(1416,103915594293390),(1417,96218677321870),(1418,32644945066126123295170586),(1419,3416427),(1420,62126366777376),(1421,1020135741275584099382970286105),(1422,515045622238861879591110434838),(1423,15680250435441118732358),(1424,113259361722383),(1425,1711429987989159996),(1426,131951059410991),(1427,1441184320109936669),(1428,6510018589),(1429,1026944423991804054),(1430,1657386792460615728),(1431,1026944424931451080),(1432,14094229639),(1433,1026942225169875094),(1434,15302631633),(1435,136349643374625),(1436,3288653839),(1437,3568255355678995814374085643310471410817900550),(1438,9150670557827942711496),(1439,15302664396),(1440,133056007438450),(1441,136904500322508),(1442,32989308600346),(1443,409860004838113311),(1444,136351858401432),(1445,544997681010171936),(1446,599219500502282900991121776646),(1447,486447589735653418),(1448,96218408640561),(1449,1116994974383554617),(1450,100617260679225),(1451,16926990841650492131713038),(1452,6715263390866586460175),(1453,62126433886240),(1454,4169450593402606714912),(1455,517946946456313882),(1456,1090003066655023160),(1457,66528037625912),(1458,175933739204640),(1459,53332421525578),(1460,175925618802717),(1461,1117025764601888824),(1462,1630365194696540234),(1463,125359426732185),(1464,132505110650929),(1465,113650834045464184061427737),(1466,12765628834200219279389),(1467,63779258589276),(1468,3579028655864109285398),(1469,1049440979571302569),(1470,12987489725869653237792),(1471,127007687565462),(1472,6510305312),(1473,7674777888649368625296),(1475,13577312604388730871887),(1476,61057026490673648194666635),(1477,1085494518957400233),(1478,1585320400450560032),(1479,6509821981),(1480,62128917176352),(1481,544997683828817952),(1482,409860003831472150),(1483,10551893420373096783894),(1484,55616491349509745386070151),(1485,7785513020),(1486,486439341250707488),(1487,8523229028602338467990),(1488,409845160357371918),(1489,481935193209561117),(1490,8412701701392563749003),(1491,96768432914478),(1492,114363102478471),(1493,1012654900665982928595003260938),(1494,2454431560583041301546289728946210),(1495,1121529913046130869),(1496,8486322025807343861928),(1497,8597218666330316988586),(1498,1085481321462112365),(1499,13208413754460270772294),(1500,100617193595030),(1501,891425033308082321392344514600),(1502,981898531509198990),(1503,1040455772629491847),(1504,11806925115755426414640),(1505,12765561280205473407007),(1506,74961665912330613857763511),(1507,7302553858654636807934968194465862),(1508,936862535504150543),(1509,1040451924406165709),(1510,3514715),(1511,1121528814205984976),(1512,10551893412126692425745),(1513,12987016787981905428497),(1514,16241279009),(1515,71333523232276441975726225),(1516,1012669108237898796818969673760),(1517,23879015370781403396653070),(1518,1040451374650351820),(1519,981899081869263046),(1520,132506722107596),(1521,123314123386406114666496032),(1522,1657386792527724561),(1523,1842027227269890082),(1524,66496823744058005491163275),(1525,3357573164581626568718),(1526,1040432681274703918),(1527,11806956639300933353504),(1528,1121521666641600657),(1529,123616539322239865447612450),(1530,74960263838165128617181336),(1531,936862535235281035),(1532,8892357587952062562464),(1533,15200626076826045120544),(1535,1121528813869990059),(1536,12175256455500821782571),(1537,12322785372643577421855),(1538,127007687098503),(1539,72845898136035275971076235),(1540,9150521906047507890285),(1541,409868250168680467),(1542,68915634731086982579347628),(1543,14020043460559512240179),(1544,792729753094414482),(1545,74962293182698311858643142),(1546,277330306866150144393750085666),(1547,1666430276203339874),(1548,133051376877629),(1549,10551803340134145040398),(1550,8929061901823307538601),(1551,544757697290793403921059741836),(1552,14094033031),(1553,235851754463264),(1554,3579028655864109285390),(1555,2028471242300489109506482273075206),(1556,127558852821031),(1557,1040451924338589843),(1558,8377647825138995449960361045000223),(1559,113652309244507547402813512),(1560,127007687368839),(1561,1121528813870252205),(1562,284755528844340787814806577166),(1563,208914994790459),(1564,1711431637659377756),(1565,132506655146185),(1566,1666456668710273139),(1567,136904701657289),(1568,1801502528748806162),(1569,4206317070399232958482),(1570,127008761110663),(1571,175933739171872),(1572,100067437764751),(1573,1630361895557636173),(1574,1378133375638200343),(1575,62476170260689030679343860028145205314),(1576,13318999609771288756258),(1577,111838108835827811588194388),(1578,175925820260384),(1579,14020070494803673833564),(1580,115462009725063),(1581,9150666051479267508390),(1582,130872972157180921396854798),(1583,3758489632),(1584,15033630753),(1585,8892357587952868163744),(1586,355810211233259542),(1587,1085492869623152800),(1588,1657386792259280913),(1589,14026547232),(1590,1026942225773822109),(1591,321),(1592,13651113095329265180691),(1593,1247046469598402444110914919839952431605977935049799202810015844524104),(1594,990912328102371482),(1595,123155772080189),(1597,8929061901822569136274),(1598,175934277034016),(1599,136905574121529),(1600,247605539200129040543652315146),(1601,9187564032779745624237),(1602,16711975116),(1603,1067467474789310662),(1604,68916925971635947659427976),(1605,175925820325920),(1606,1288114707659669518),(1608,102816619479187),(1609,1612416766616059942),(1610,66524480462880),(1611,17594266632206),(1612,132506990280785),(1613,4026990640),(1614,9187564044322335940742),(1615,1666395090622799925),(1616,1085468127255675049),(1617,206716307136616),(1618,1094501716937072787),(1619,1657386792460615727),(1620,15089945614031377539106),(1621,13208413748962376736809),(1622,52174511276858908223245567086349860904),(1623,114363101986891),(1624,1612416773058781282),(1625,123617129618051872816644128),(1626,125359158288584),(1627,11878760504),(1628,132506722107595),(1629,1121528813870244045),(1630,62129588371516),(1631,132505044336841),(1632,96768768565387),(1633,544756488992145071750031548561),(1634,1338782651207984607975840436797446),(1635,1080966175620202523),(1636,132505111461993),(1637,886437913989574825051809439842),(1638,66499000698578623949652111),(1639,66499000698578620929720463),(1641,123313975794438577060413468),(1642,8264843959344266731547),(1643,11878760480),(1644,1121528813870399686),(1645,136904768463029),(1647,931005871798895180185370263648),(1648,436899195593818144),(1649,481917599077490714),(1650,136351656902713),(1651,65894168840374084862853258),(1652,1441214006319906845),(1653,1026934524561440903),(1654,277330306866190676790396420130),(1655,7637758287067730985106),(1656,123615100291544634567647238),(1657,175929981050912),(1658,1711543786435682336),(1659,14315123789751940145186),(1660,122407096840658888262115334),(1661,1026944424931295389),(1662,1441184319908610073),(1663,14905419600110645796898),(1664,9150404814659709632569),(1665,1666398390298886226),(1666,981898531508961418),(1667,6899911046515867697290),(1668,1085463728873414798),(1669,1085463729074946190),(1670,932356186829086859),(1671,8486322025257252274310),(1672,896312544523829383),(1673,1040455770481967273),(1674,12322934001327489499150),(1675,8117409665079062012051),(1676,8117414157133615882380),(1677,2213861508018545573910),(1678,1040428282691272873),(1679,544755278406032920444406988938),(1680,1657386792527921199),(1681,10551947455322220896270),(1682,136904230830104),(1683,1116958686003912803),(1684,163425616307353245215308726278),(1685,56825306493165181198278796),(1687,837768498281513018),(1688,8412526042313250930856),(1689,8486484114704213336096),(1690,114363102011527),(1691,56826413423925238221193362),(1692,98967590600734),(1693,132506721845420),(1694,1080964526017429616),(1695,127008760971335),(1696,8412526041763293757582),(1697,1657456611247390750),(1698,1013411633064902808),(1699,554640662471541211962236330016),(1700,12987016787981838319633),(1701,12322906976431257542726),(1702,1094501167113879699),(1703,100617260753031),(1704,1121523315976560825),(1705,8855274888140710928435),(1706,1089950282781990928),(1707,56826413423925238221193367),(1708,1035927977571672118),(1709,842269348727054478),(1710,995390085313699978),(1711,616566683452012788372642512950),(1712,1040455770549117063),(1713,788210208870621214),(1714,127558852501670),(1715,96768768532615),(1716,1085466478122491934),(1717,75264561576132708304060583),(1718,6789226075725338370219),(1719,932325396946477086),(1720,12987016787981905813536),(1721,13577348635934797389872),(1722,13577348635934797389871),(1723,1085466478122246174),(1724,12064621012759039246370),(1725,8892357585203551666209),(1726,96768768688143),(1727,8892393620598714802388),(1728,12765628834750780792858),(1730,136355549880488),(1731,16108036281),(1732,13355929156955920621615),(1733,119853277749278),(1734,1121523315976298665),(1735,8412728721338912678033),(1736,1117024664621293736),(1737,9150670554526656102568),(1738,27506087995559712257204238),(1739,96768768655499),(1740,15101141145),(1741,1085491219280551951),(1742,133056410804390),(1743,74962256293718159898493070),(1744,136905372336297),(1745,8855364996965891448886),(1746,125359426871515),(1747,927841582420713487),(1748,28723388447),(1749,1582191371073917348503010435743750),(1751,13208386729564038815782),(1752,128106460790951),(1753,1035930176594927674),(1754,1067455378080784550),(1755,9150670554525783654568),(1756,132502963716201),(1757,16175112368),(1758,75264635363083714307678375),(1759,10551749296938616569873),(1760,91282385720947998554710030),(1761,1121530463808970936),(1762,115462009970835),(1763,932341339932188702),(1764,828762948898177171),(1765,1121523862846480534),(1766,100615447625752),(1767,9150675058121249792105),(1768,1117019159009247337),(1769,96722330548270654896406560),(1770,1116991675178483832),(1771,13355924648408021327914),(1772,132506722107533),(1774,7600851288121161212048),(1775,101167352135833),(1776,125359426871453),(1777,4543799548086983461980589080707103),(1779,8412557571359201657000),(1780,1026919682631073959),(1782,1116978477548183583),(1783,247606446115881703097323814922),(1784,1116992770998689846),(1785,1026944424797135051),(1786,113648177664726846157553694),(1787,6899906541816393212043),(1788,101167352135827),(1790,85222285762590),(1791,30789479899153),(1792,102816686727315),(1793,6936818046012461760659),(1794,1080943078694838302),(1795,1040432681274720431),(1796,9187519005578155712681),(1797,8080516174183870578843),(1798,1121529363692978356),(1799,371),(1800,409871001766641678),(1801,1040432681274695833),(1802,369),(1803,1026919682631098536),(1804,981886983817388059),(1805,1085497266461343889),(1806,8486484121854260568154),(1807,8265123242997524987979),(1808,12322906976431257542670),(1809,193520556793888),(1810,837769589873303595),(1811,1008908577286864928),(1813,1008905284121591904),(1814,481918149437284378),(1816,8855419042361449373723),(1817,810742502202146832),(1818,1035926881885814886),(1819,3367548648892260790728930442054176270729756678),(1820,1085494517749383337),(1821,72845344589573134576918664),(1822,1441214007192444960),(1823,66496823744058005826723980),(1824,1441184869798633497),(1825,94018513068170),(1826,1008919572671488015),(1827,14795212040019890470978),(1828,363),(1829,63779258589244),(1830,8744693534779314937998),(1831,1008892088638775327),(1832,14942313113000029519938),(1833,1089987120515678387),(1834,2434178864865948503441732438204450),(1835,15052993577442286829634),(1837,1040432681274515591),(1838,6863017558368784269427),(1839,8043618185727237677083),(1841,940945655496914586780666634288),(1842,1585329197751590944),(1843,1657386792460754961),(1844,842269899086766219),(1845,1914089222441812010),(1846,932341891634380939),(1847,932345739992227975),(1848,335),(1850,117570471193471488694116358),(1852,68915745429563624255717533),(1853,1085497267669303441),(1854,1026944420635943057),(1855,104576031409769848825667615),(1856,96218407903247),(1857,117570471175457090184601610),(1859,18777373921608059924081185396179214370),(1860,10884029392041627942946),(1861,130875075059018910893596686),(1862,1026944424863801489),(1863,355801964828901393),(1864,891425031574052344718489354278),(1865,16175046832),(1867,1711431636585504828),(1868,122406174417886809864421391),(1869,1085495068646301872),(1870,1193225992035504769351963476334033625973735442),(1871,1121528812594897041),(1872,11585037196439035723823),(1873,1040432681274704047),(1875,837766299459616934),(1876,15201202598604196544537),(1877,8929174493463661822102),(1878,1010267275345448851108805279782),(1879,487304290122605574901487157182466651111458),(1880,53331682918429),(1881,86441553765684210439553055),(1882,2028404384168196360188290884845583),(1883,8929061902373466005673),(1884,101167352037399),(1885,1121521666642026641),(1886,123155772473377),(1887,1116992773615460380),(1888,282270278373146871828672757766),(1889,1117012562409168989),(1890,1085491219214500000),(1891,1914089222441812042),(1892,1441184320109928477),(1893,1441182120080048145),(1894,522480785875066962),(1895,113260167282749),(1896,2028436574840827119644608366379039),(1897,14955417426364607916704153666395979791),(1898,1121528813870096557),(1899,932341341542989959),(1900,11878727712),(1901,986402131606364295),(1902,131951865233441),(1903,1121528812259319953),(1904,842269349196734606),(1905,539769060099315557196938428422),(1906,17043906764814),(1907,78617229123606),(1908,277331515939638287204440408098),(1909,68916815309192502525001883),(1910,517946396431958042),(1911,2914855805465093472273),(1912,1116992772810154000),(1913,828762946549137542),(1914,34156139369260889183739936),(1915,981863890114289680),(1916,8855419025868774957083),(1917,15089981642829000548386),(1918,1085494515534741673),(1919,24294293571),(1921,25233924197),(1922,95662813470735),(1923,91276150149420264703877134),(1924,101167351930931),(1926,247724369865023502),(1927,247617327739620402908436430882),(1928,136349911810109),(1930,1657386792527716369),(1932,247725469376651278),(1933,56826413324833400894414988),(1934,16949685320931284633034605010952142854),(1935,12322780866295170981919),(1936,130304208887976),(1937,936862535235518603),(1938,1022417731935420554),(1939,16616688715104353277841031299877453839),(1940,91277847448039477437923375),(1941,131955220652110),(1942,1117005969499996217),(1943,1008859095236821014),(1944,1080966168439021611),(1945,594245071879327059109264850984),(1946,7674566190327541407759),(1947,132506721951920),(1948,119853881761885),(1949,1035930730914758803),(1950,1026919682966642856),(1951,108203104088588605979025455),(1952,11585672273262237646895),(1953,1080966172666880043),(1954,111833681617250121631350834),(1955,927843781712404495),(1956,100063678767134),(1957,277330306866150144393750110242),(1958,981884780834897952),(1959,8855419053356230197278),(1960,981883686357368922),(1961,32989040082969),(1962,1080949679992873053),(1964,66800715464475091397607563),(1965,1085481873164558512),(1967,1117015866649149592),(1968,124806851911818),(1969,8117553796212875042955),(1971,1040445325389774995),(1972,104581233963596472277131295),(1973,1117024664487215311),(1974,1085491219214500013),(1975,1040455772025577647),(1976,8117414153834745462817),(1977,8043600154838469697559),(1978,1040456872476926094),(1979,66497856833785376934101137),(1980,8892371094902654230704),(1981,136128400686889749762659555718424179056646),(1982,66528238559257),(1983,981886983751221391),(1984,113259563843727),(1985,8265123183072328810526),(1986,8855446081557708406826),(1987,56825417187140971892138077),(1988,1040455771018895529),(1989,8265132240304329556001),(1990,136351656124446),(1991,126450683093025),(1992,1117024661197946937),(1993,15053083657681976754216),(1994,1441218405171912736),(1995,96723216136065094663987232),(1996,940900323176949429703350386746),(1997,990912328840593562),(1998,10551681742394047447047),(1999,10551947454772330766350),(2000,1080949682677350433),(2001,111230326079604005322760240),(2002,842273747645841542),(2003,74962256293718160435437736),(2004,12415631392),(2006,131951059410974),(2007,6789108968389117878408),(2008,1837511533753065478),(2009,1008926168667389982),(2010,1414162721943052317),(2011,1080977167783157775),(2012,13208765039629923311714),(2013,109413689344166),(2014,10552181678238582693913),(2015,7748434236364347834515),(2016,828762947891314822),(2017,279803768687194748272108511246),(2018,657601420891791393),(2019,981897974974750798),(2020,1026944424931451033),(2022,981863889644167215),(2023,66498484090639526938230929),(2024,111230030769504917283151920),(2025,9150670557827942850768),(2026,1085491219214344345),(2027,932356183070220359),(2028,1504280895925338182),(2029,29233222134314315883359020191889915563454123655183),(2030,8855274878243026100282),(2031,1080959577744703520),(2032,123323420558933361697505312),(2033,960756330244685100811729256480),(2034,136349642858526),(2035,1116993324847669278),(2036,8892344039765488967711),(2037,12765556771658043711519),(2038,62129386946608),(2039,1072086299601811589398001868817),(2040,66528037625881),(2041,109416642148230388211515466),(2042,126454307012669),(2043,131956428636193),(2044,30225580672271335360290833),(2045,8855446063958139985952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaae1568db10919 0x11ce62a878915d9 0x216a155c2ab0cb1 0xd6c1b488ff1c26) (w 0x255c5a083530166 0x2245f544f78102 0x2f5427b8c5e8e0f 0x28044c044f78562)) (q (w 0x2044ab8bd50a42 0x1e267388d4a8f0b 0x212473c5211b09 0x17944ed835306be) (w 0x148442d8a171302 0x13dc4b48523167e 0x216059808112ae 0x3dac3f08ac51271))) (q (q (w 0x25f45ea85b512f2 0x2044ab8521010a 0x26042d986ad1292 0x2044ab8bd50a42) (w 0x2b341c386d4810b 0x33ec60c435f8e6e 0x13de040895712d2 0xb246e78ebb106d)) (q (w 0x255c4b48a7510c6 0x16ce24880850102 0x2cd42d98c6712f9 0x25e4040895712d2) (w 0x1e123f0c5790f96 0x25264be88370592 0x24541da80951699 0x2bcc7208a6d0daa)))) (q (q (q (w 0x216c0858ac706b2 0x70c44d887b1272 0x255c5ea81c10986 0x1bfc2bc874d0102) (w 0x27c444d43b58d82 0x226a50bcbd51272 0x285e42d8a170216 0x226c0448d2304e5)) (q (w 0x24e450b852d10f6 0xed441b89490982 0x25a436086ff0fc2 0x9ce040895717aa) (w 0x255a1dac52310b5 0x216a3f0c0810a46 0x2f542bc87e11636 0x2044ab82730fc3))) (q (q (w 0x33ec13c887a9273 0x2044ab89690aae 0x9e649c897d12f2 0x2b1c0c783591fb5) (w 0x70c44d885b0216 0xb24306883710f6 0x1e143a686e90dfe 0x9e42d585790d82)) (q (w 0x2f544b389271192 0x25f4139808112ae 0x2da458242739272 0x25a4298885b06b2) (w 0x9cc040895717aa 0x21ea13cc5790e9a 0x2044ab83bb0f4a 0x28041ac898110b6))))) (q (q (q (q (w 0x20dc164880318be 0x9e64bc8bd504f2 0x28041588a9b1b6d 0x2f8430286091302) (w 0x25a413c897d099a 0x2044ab8bd50166 0xf941f1832f010a 0x3fc442d40b384e6)) (q (w 0x25a45a18b6f1302 0x2144b9808112ae 0x1be040806e84e7 0xda441b8e8d10b5) (w 0x26047d18b610592 0x1f2c040895712d2 0x216042897d0af2 0x1f8c59186891c95))) (q (q (w 0x259c4648bd90786 0x9e62bc87f917aa 0x17940178dcb1c19 0x9e42ca8645122a) (w 0x2f541a9836106ca 0x2cc47f85790f96 0x21ea017c6950c46 0xbc1e78b690c1a)) (q (w 0x25e4042853310b6 0x2f544be85790e9a 0xed2017c08112ae 0x16ac0178bd51d52) (w 0x1bc4c0808112ae 0x1f844ab402f8af2 0x2c8c4bc406f8102 0x15e41f187f909ee)))) (q (q (q (w 0x155c037897d04e6 0x16cc4bc402f805e 0xbc4be85790f96 0xbc2d48b3518ce) (w 0xbe040895712d2 0x2d22037c6971599 0x20613281e30226 0x381c75182f90a19)) (q (w 0x2ce76a83c0810b 0x2174089c67b1581 0xe2c106884083c7 0x339414686ab078a) (w 0x77c3b1840b1506 0xc4c342822704d2 0x2d8c3e886450c3a 0x20fc2f386231582))) (q (q (w 0x1f2c22488511092 0x203c3e087af0af2 0x109c290885d10ae 0x214c59f884b087a) (w 0x9cc59e885884e7 0x2cfc28f852108b6 0x1464429884b02d2 0x27fc41e427390aa)) (q (w 0x1aac4268193108e 0x1f423286a918ce 0x2cfc28f848b167a 0x1464429884b02d2) (w 0x9cc29086c10dfe 0x7d41a78ce484f3 0x21741f785131506 0x121c1a988550a42)))))) (q (q (q (q (q (w 0x9cc13c885916c6 0x212c0b4880f0f5e 0x217442a851910a6 0x14840f142738a42) (w 0x9ac5d641e3805e 0x1a6435d861b0622 0x13e43f387f90f82 0xc5455c8579101e)) (q (w 0x2cf4310867b14f2 0x21742248849107e 0x216213cc8550b5e 0x9cc017827903c6) (w 0x2cfc290851f10aa 0x1464429884b02d2 0x19bc1c541e390ae 0xa8408e82b10326))) (q (q (w 0x21047bc8c671892 0x16d44c48f6b1172 0x116421e85210cba 0x292c21d8f7500fa) (w 0x212c28c816903c6 0x211a139c853167e 0x64c15886ab0b2a 0xbc22c8f7918ce)) (q (w 0x78c525843b04e6 0x2cfc425851902d2 0x16b45b6427390a6 0x1f041398859115a) (w 0xffc42b8521101e 0x5a40f18a4b084e 0x78e429884b0a32 0x9ce33d82410d31)))) (q (q (q (w 0x20f213cc5ad1159 0x289c67243b59e3e 0x176c1f783b50716 0x1f9c3ba86990bca) (w 0x29e42178579101e 0xbc2da884d0cf6 0x148442e86ab0d5a 0x35fa1dac1e310ae)) (q (w 0x1aec2f288590c42 0xeee42986991c96 0x19ec27bc6a9005d 0x148442e85190776) (w 0x215c2bc87f90fce 0xeee1da88470756 0x203c1f787751a95 0x16ce31c84a313be))) (q (q (w 0x20ec302c8db1029 0x214c12681331dde 0x4ce1d5885703c6 0x1e3c32b875716c9) (w 0x2a1c0a385470c42 0x212304c3ab0aca 0x544162870706a6 0x182441d883d0c0a)) (q (w 0x64c35781330716 0x10bc1da884718ce 0x215c0f183bb109a 0x18164298519099a) (w 0xbc1d9c3b31015 0x155c67d88091076 0x147c42984cd0c0a 0x211c290885d0a32))))) (q (q (q (q (w 0x201a302c3bb076a 0x205440785b30f82 0x188c543883b11b6 0x2134217860510b2) (w 0x214c1da88470776 0x78c42b85210a3e 0xeee33d8e4a876b 0x1f2c189868514ad)) (q (w 0x15e44ed8ac10936 0x212441f86230fa2 0x214c59f844910a2 0x21742f381e310ae) (w 0x21641da88550a42 0xeac27c86bc8b67 0x193433382e5175a 0x1f9c3fc87db0d32))) (q (q (w 0x19ec2bc880d1572 0x212441f802f0b5e 0x181642e88550892 0x3db46db8b7b0cb1) (w 0x315409982b10716 0x21340128c670326 0x11b436087570d52 0x146426688470c0a)) (q (w 0x215c0f183b50b66 0x4ce2908853167e 0x18842d7842f1d8d 0x2cf4017884d101e) (w 0x215c42a86ab0d5a 0x13341da81e30a3e 0x4cc42985190b66 0x1aac01741338a42)))) (q (q (q (w 0xed61f28abe83c7 0x16522d9c2df1c0d 0x1f12302c2c90346 0x16642a346098b5e) (w 0x156c531459988f2 0xa341c7460d8ab2 0x2ac2337c2e914a2 0x4cc427468985d2)) (q (w 0x208404488ee8d53 0x20e4044893a8d7b 0x1e3e4e4888e8f0b 0x160a3d2c77908f9) (w 0x4ca266c581099a 0x1ecc74845818216 0x1f42468b208b07 0x1f461f78a1c8f8b))) (q (q (w 0x211a357c65d0d5d 0x130424547e18216 0xf9420c80b88fc7 0x1f7c3a540b98c1e) (w 0xe4220cc28b07cb 0x34321d6c3ad05ca 0x23841ff87a300ba 0xabc12f87a28c1f)) (q (w 0x27544bd474b9922 0x3a428b87df87de 0x1743ef8d0c900f 0x1d2c0fa88070f46) (w 0x183c4ba86ab005e 0xabc03e8c968c1f 0x1f7e03e8d0e8e97 0x63403e860f1a1d))))))) (q (q (q (q (q (q (w 0x1c09e88110db2 0x183e2e6889d01c2 0x21744ac8d8f1071 0x25b40ca819b032e) (w 0x2274307819590fa 0x23844ba460f82ae 0xcc682460f8c1e 0x186a019c0a91dae)) (q (w 0x188c1dc85af1902 0x25ec0a787c10622 0x1d2c40788031296 0xe144b586ad139a) (w 0x1aac017821f0516 0x20e444e81a30562 0x25fc4ba8b13014a 0x8ec6b282a705a6))) (q (q (w 0x3b0c2d3421f854e 0x26e4243474b92b2 0xfbc3e08b6d084e 0x25fc2d789d5101e) (w 0x8d44ba8d3b12f6 0x87c0fa820b0542 0x29441c86ab005e 0x62210fc1e71626)) (q (w 0x99c0d18ecb0952 0x25fc41c86810d06 0x143405286671baa 0x343c10e82df05f6) (w 0x380c1d089011762 0x25b4466896b1252 0x16bc2e68007043e 0x1d5c30786ab005e)))) (q (q (q (w 0x1f2c40687db0d82 0x39e20c4c97b0af2 0x68c43e88030562 0x1f405288391f3e) (w 0x1bfc356894b12da 0x3752254c3a30d82 0x12a45888d0f05ee 0x1c10f85cd0312)) (q (w 0x1ab41ff8d048313 0x25d4005821f0952 0x17bc7b348078312 0x6244ba88070742) (w 0x626307800b000e 0x201e17f82fb06f9 0xc846ea84a91621 0x87c0c488070742))) (q (q (w 0x1e8a0c4c89d0c1e 0x2db44bf40338066 0x343424684c1084e 0x203c1f789590f82) (w 0xfac2d789d500c6 0x12a6053800512ea 0x176c246864f1b21 0xabc0fa84a907fe)) (q (w 0x16d401980a71cda 0x1ab4355802f12f6 0x252a019c21f0312 0x2ae20c4c97b146a) (w 0x1f0430c88c30d62 0x1e2210fc42f101e 0x1c541f9875d0a5e 0x10bc56182531a52))))) (q (q (q (q (w 0x3f4a254c80d0f5a 0x2bb40c489590922 0x137425480470086 0x18a4315821f09be) (w 0x182430c897f0c42 0x203c5618bcd0f82 0x16bc4a5842f1022 0x1aac017897b0d5a)) (q (w 0xe144b5892912ea 0x87e019893b0516 0x2d3c24884a31811 0x14be4bd894b0312) (w 0x183e050809d0f45 0x1ac64b6852d0b01 0x230c4ba84fd1d99 0xbc2da84dd1ede))) (q (q (w 0x298c35889010d56 0x8443e814f0d86 0x11fc7cf8bd107de 0x1dd436c897f12b2) (w 0x128c24e84a1092e 0x203c40889f11816 0x23344b589290312 0x68c4bd894b085e)) (q (w 0x1ab449d889d00fa 0x1b7c4b68bf8892f 0x2cda24ec19305aa 0x22744b68ded1cfa) (w 0x12744bf849f12b2 0x24ec03e81890922 0x127624b88390d5a 0x112c358cd4d005d)))) (q (q (q (w 0x25ac49483f70b9a 0x11fc0108105119a 0x24ec217880f0eea 0x11442b08a6287ef) (w 0x1b0c368876b07ee 0x6342058021029e 0x29b43ba86d908fe 0x24a40c4880f1022)) (q (w 0x252c21788cd12d6 0x1274063893b12f6 0x1ab424b88390c1e 0x4fa0c4c89d00fa) (w 0x3cc3b2887d032a 0x13ec4bf80ed0bd2 0x19ac333865b09b6 0x175c2e883370bca))) (q (q (w 0x24a403e83ef0906 0x2a43d188cd12d6 0x42c42e8105014e 0x25fc25b89b4827f) (w 0x25b409f84870c46 0x42c42e839f053e 0x1f6c3d68c911202 0x109c40886d9101a)) (q (w 0x1f0430d844f0c42 0xbc2d78ac3101e 0x2a43d188b912ea 0x16d4151889d014e) (w 0xcc122897b0d56 0x624019839b0312 0x62405288391dca 0x345a09fc07d113a)))))) (q (q (q (q (q (w 0xef407c81771aba 0x64c0d781ed02ae 0xcde7d68c5e832b 0x142419643f79f1a) (w 0x3b744014137826e 0x303a205c91313ee 0x15e45778a1b0ff2 0x19241e389da889f)) (q (w 0x15e43e585f10936 0xd9c3168e628907 0x1d9465483c906c6 0x36645858e8c8793) (w 0x126e04c8c96892f 0x126c4958b471209 0x14261388630893b 0x183e40c819f1029))) (q (q (w 0x183c0da81a31079 0x183e6e889768347 0x952316c15113b9 0x192611382e906aa) (w 0x3d8a355c09d1711 0x1ff2403c44118da 0x1ff677682e90526 0xc1a276c4ed005d)) (q (w 0xbe401743078cba 0x1a36346802e85f3 0x1a3a33bc677005d 0x19742da468f8cba) (w 0x19d633a802e8b6b 0xc12336c66d005d 0x197427a43058cba 0x139e273802e89eb)))) (q (q (q (w 0xba278c4f1005d 0xc0c017468b8d16 0x202632e8c7a8607 0x35aa41bc65d1591) (w 0x19746aa483b8cba 0x216e32e8b609083 0x2c2243dc65d16d5 0x19742c8489b8cba)) (q (w 0x22b632e8eb68b23 0x2622072c65d01c9 0x197475548c98cba 0x154e32e855291ff) (w 0x2baa48aca0f005d 0x197407149278cba 0x96012802e81c7 0x36a49cc65d1471))) (q (q (w 0x197460e40db8cba 0x238e471802e9293 0x23724abc65d1c19 0x197454548dd8cba) (w 0x25a632e8d9c92cf 0xba4b9cbaf005d 0xf140174979994a 0x20be417802e878b)) (q (w 0x264a17ec2fd005d 0x1974729497d8cba 0xbe042802e9303 0x3a32042c65d026d) (w 0x9a41e641379f92 0xccc36583a7071a 0x1b6c3ab835706aa 0x19764fb8912871b))))) (q (q (q (q (w 0x2b324c4c1bd1525 0x163449e49938752 0x273670f8ff29373 0x215a233c56508cd) (w 0x36e434d49dd8a52 0x27c65c0884e93bf 0x51e0a3856506ed 0xdde16882cd0019)) (q (w 0x4ca4fbc4910b3d 0xba436a4a0f8a46 0x286e5a788ee942f 0x28e640785af1cd5) (w 0x186a52bc933126a 0x203c3e08b4f1c3a 0x2a2e1228621150f 0x2ac41d5865f0d75))) (q (q (w 0x1fe43e0861b1b66 0x2a2c3568579101e 0x91452b82450c42 0x16945c0465f8c42) (w 0x25143a0852112a6 0x4cc1b4869a9517 0xedc4a98fd5175a 0x157454b85610772)) (q (w 0x25ec33d83150d76 0x230449186211516 0x20344d3894512de 0x2a2e35685790ff2) (w 0x254c7ea8f7d0265 0x19ec18a855d152e 0x1692549c6ad128a 0x14844a98b810a52)))) (q (q (q (w 0x2a2c47d8a9312f6 0x251431a839b0c42 0x1184224865f0d5a 0x30da545c27b145a) (w 0x1fe43108a9b8cf6 0x2a2c4888abd8af2 0x2547ce4abf8cbe 0x1b4442b85a5112e)) (q (w 0x159c47d84390e82 0x8a416f82e905da 0x112429089531562 0x248c4af8537145a) (w 0x9ec132803f1182 0x244440887770db2 0x91452b896f1516 0x197c55f897b0c42))) (q (q (w 0x20222d2ca8b0d5e 0x16d41098f6f0a26 0x197e13d82610016 0x23ec2428a9312f5) (w 0x3dc463247418b6a 0x41408d8323112e 0x2a2e49a83510692 0xa6a549c5131b95)) (q (w 0x7d444b80990e42 0x1d045c58f211516 0xe6c12f84610716 0x18dc51686350732) (w 0x914310805b0d5e 0x24d42d285b504f6 0x1d061098a408e43 0x29fc545c0f902fd)))))))) (q (q (q (q (q (q (q (w 0x19ec0eb835b1596 0x192c4bd8f211ac2 0x177458185e50bfe 0xe641cf85b50c42) (w 0x28b423486350c6e 0x9941cd874111f6 0x1694390827b04c6 0x269c1ad869a957f)) (q (w 0x2a2c54b86b90ffe 0x3c844bd85e50cf6 0x8540ea8bff1a76 0x23ec55f829d0416) (w 0x28b431a84690e82 0xe7c1cc839b0c6e 0x2514390826504c6 0x1ae62d2827b0c42))) (q (q (w 0x244432f868911f5 0x91435c86ad04ca 0x2ffa35cc5a504f6 0x2402390cb03053a) (w 0x1a6a54bc9170d12 0xeac5cd42418482 0x1dec2ee4abf96a6 0x19ec55f82408ef7)) (q (w 0x1c843bd85e5152e 0x91431086350cbe 0x9ec13085a50b6a 0x36d432585dc8483) (w 0x24145a789068cbf 0x2afe0138b20952f 0x1fe418a8f110d7d 0x40235fcaab0af2)))) (q (q (q (w 0x1a3c35f852306fe 0x24ec29788388203 0x9c55f8ce513b6 0x1ab4080817f01fa) (w 0x17fc3258f210716 0x8643a485dd0bca 0x16d41228621090a 0x16c00580050b4a)) (q (w 0xe6c1cc805700a2 0x11841f4863704be 0x9ec1208635145a 0x35940fa8a2a804f) (w 0xe2c05f82b10c96 0x15c0288245038a 0x108c2e48c6304be 0x9c5c5863708c2))) (q (q (w 0x1431a85a50b6a 0x9ec1208a2d07d2 0x14cc09780848203 0xe642e48c630202) (w 0x28b41f486370736 0x16d40138b8b1e42 0x9ec12086350b4a 0x1ab431086be8203)) (q (w 0x17ec5498cd8825f 0x864080812e8433 0x18d40138b8b1e42 0x16d42d2824104f6) (w 0xa6c2ec87c48203 0xac452d8d3b017e 0xe2c0fa8a2b0d82 0x3f4191803d0692))))) (q (q (q (q (w 0x2e2c790810102fe 0x18d41f18461004e 0xe6c12f8637145a 0x14402b82410732) (w 0x9ec122800500b6 0x387a013c5a50b6a 0x2fc5be81c518c6 0x4be34f81888203)) (q (w 0x4bc05f8d7b0201 0x3584356803d19ca 0x4061cf83991516 0xc5449c8f6915b1) (w 0x20445e68aab159e 0x4bc0428c62825f 0x1f0430e810101ea 0x20344078a2f134e))) (q (q (w 0x91431085c91022 0x11841f186ad0d72 0xe6c3a0872107d2 0x35840eb8a8b0bca) (w 0x1dec2ff8f210c96 0x18d42d285b504c6 0xe6431b8a2d08d2 0x9ec0138265073e)) (q (w 0x2165a7894a804f 0x35b2080ca971221 0xbc7908db705f2 0x98413285c9133e) (w 0x4be13d863503c6 0x4020c4ca1b11f5 0x34ec1588101942a 0x914310874d097e)))) (q (q (q (w 0x9ec31a81e309ee 0x6220e2c579004e 0x4bc122862106b6 0x62601381c506a6) (w 0x4bc0c4835b11e1 0x9c27b81c506a6 0x24ec042897a825f 0x13dc1228621025e)) (q (w 0x16dc4b94085804e 0x31bc080412f91c6 0x2ffc6e182b106a6 0x9843038f210d1a) (w 0x18d40428a2d08c2 0x9c0f184f704f6 0x4020c4c621048a 0x1d5c158864b18fe))) (q (q (w 0x62410e86c11b6a 0x99400282450c42 0x181c790812f0d1a 0x28b423081e304c2) (w 0x13dc13d8635010a 0x2c7c4074027804e 0x2161f789451416 0x40643a8d231129)) (q (w 0x16bc5448ba110ed 0x1bfc3d781010ba2 0x654080c6c1101e 0x18dc3038f211516) (w 0x29403e83ef08d2 0x2141cc839f03ae 0xa7c69d85e51752 0x1ab40f182630916)))))) (q (q (q (q (q (w 0x152c25b870304ca 0x28b42e483e908b6 0x276a0c4c02704f6 0x5fc079819599ca) (w 0x62409f8d7b0202 0x11a431b8a41010a 0x17241f4854b07de 0x75c15180a500fa)) (q (w 0x78c356839f1752 0x1794132839b0732 0x116c245829f1a76 0x28b425b870304c6) (w 0x16d44c2827b004e 0x99413186ad03c6 0x9ec51684b70e06 0x275443a4027804e))) (q (q (w 0x2754487408590ee 0x9c31a41019222 0x2a246c4402784f6 0x5f20c4c895112e) (w 0x36ba0e2cd1902d6 0xe7432242198bce 0x391c3c142418c8e 0x23aa130c4e1190a)) (q (w 0x98e488890f1e7e 0x241213dc4ab1d0d 0xbe648989091722 0x285a1cecb9111dd) (w 0x108e42c88fd06b2 0x2212230c2e919c5 0x339453c44bf8342 0x148c479452f9202)))) (q (q (q (w 0x219c53c8b8f19ca 0x2e3c43345a59202 0x23cc0d68b8e8c6f 0x219c2948521108a) (w 0x219c0d98636835b 0x4cc0d585a48c6f 0x219c31b88f30a46 0xf8c7af41ad835a)) (q (w 0x29e42918ce48b4b 0x148448046378d2a 0x69c47946378c6e 0x4c405e46b98c6e) (w 0x23cc35c8b808d7f 0x1ab447888850c6e 0x2ae42d68f6a8d73 0xe9c369876509f2))) (q (q (w 0x190447c88ef079a 0x23d447e8ac11cca 0x1d3447588ed1146 0x169c22885790f2a) (w 0xd8c207863711e6 0x1c0e480869706ce 0x15e43f38ca31201 0xe9c5f98c5e8e83)) (q (w 0x19fc03786970eca 0x1b4c72b406f8cfa 0x23cc47688a311ea 0xac432c46978c6e) (w 0x1c0c34b83a7079a 0x1bc4e2836306ce 0x11443a085e5081e 0x69c4dd85a70922))))) (q (q (q (q (w 0x24042bc874d0f2a 0x23cc47688a311ea 0x1ae447588850c6e 0x6ac291884480df) (w 0x6ce43381b311e6 0xf0234bc5231421 0xc841be470384fa 0x1d060c985aa86fb)) (q (w 0x6ce0d988f711b5 0x21140d981b51041 0x12fc47941b38d2e 0x6ce34b88450366) (w 0x78a0dac8eb0b26 0x148c67281b50c6e 0x15ec01244bf8a42 0x105620a87c68d2f))) (q (q (w 0x39b23a4ca43102d 0xadc757477b84b6 0x79c12c8bb08f8b 0x26165308dd28f8f) (w 0xd6c34d89a90795 0xcec10183389417 0xb5c03880c48407 0x286e2938c609423)) (q (w 0x642516c1191491 0xae414c47fd8ffa 0x61474186cb03ee 0x2a5e1a98c8a8573) (w 0x2afe3118a3911f1 0x188c51c8a4b11f1 0x1ab446888fb1c4a 0x56445248d18876)))) (q (q (q (w 0x2ea428788070aaa 0x15fc21d84b70a96 0x6b447b83e307d2 0x37c46648698958b) (w 0x269c47b8c851202 0x313a562cac5101a 0x159c4d38699081e 0x169c40689c908a2)) (q (w 0x173424289011be2 0x23cc0d988ed11ea 0x2b1e2da88fd0c6e 0x6cc47e8c6b1589) (w 0x1862562c63711e6 0x23e46ac8a391802 0x23dc6424ac991f6 0x23dc4da852e9597))) (q (q (w 0x23441ce452f9596 0x12445c088f10a5e 0x18dc47981b31392 0xe745638d58873b) (w 0x2b1c63988f891a3 0x1eb4037869511f6 0x205c58b880d0fb6 0x1e0c72887b711a2)) (q (w 0x2b14477849907c2 0x27245c088f1073a 0x6cc2d3856711ea 0x14bc224863711e6) (w 0xb54229439d91da 0x127c25088fd1042 0x57445248d191de 0x2b0c47d48a582b2))))))) (q (q (q (q (q (q (w 0x1141ca85490cc6 0x29ac52181510086 0xe560d98289102e 0x1b0c5f18ad31b55) (w 0x42408383950da2 0x27241448b950ab2 0x23b445188f50b4e 0xa2c31b88f30366)) (q (w 0x1ae44758885073a 0x23421cac529108a 0x3f82468c4911796 0x41c477808f0da2) (w 0x6340c580131db6 0x228c47a813d114a 0xe7429781ad11da 0x23c42948845110a))) (q (q (w 0x18dc47981b3072a 0x204436c85790f2a 0xaa450c80be914b 0x28416a8e9f04ca) (w 0x2e4441088fd00e6 0x1476d88ef036e 0x124442283e907c6 0x19c20dbc1b31392)) (q (w 0x99630382d5043a 0x2e44477843b1341 0x9960d9826511fa 0x23bc21d8c75090d) (w 0x6dc13288210942 0x272424888d1114a 0x14a41ca88f10afe 0x18dc47981ad0366)))) (q (q (q (w 0x1bc35c839d0a5e 0x6b60828c5c80df 0xf2a0dbcec312b1 0xfa4347426586b6) (w 0xe56217894a8553 0x38ca1cec6231471 0xac415d865b09a6 0x171c0f781eb03e2)) (q (w 0x14be15e89650b92 0x148c34f836910a5 0x269c290896d0bce 0x7ac0f78e35101a) (w 0xac46dd467183e2 0x34e40cf84c88d73 0x21160f881ef03d6 0x21141e783690991))) (q (q (w 0x1d5c33889650d72 0x1326290896d0d82 0x171404c8c290531 0x210c49846718b8e) (w 0x14bc4078a4d0ce2 0x34e42648a270716 0x7c40f585c70b8a 0x148c3dd44c983de)) (q (w 0x203451b833d0a5f 0x7ac2908d0111ee 0x34022e2c1ef03e2 0x7ac0f883531542) (w 0x14cc19241eb83de 0x7c626485c483df 0x642192c4c90a5d 0x24340a88a151672))))) (q (q (q (q (w 0x7ac4a0832503c6 0x13242bc874d03e2 0x7bc4b681eb14f2 0xc020f5c8930992) (w 0x1ae42ca41ef86a6 0xeac4b083bb12ca 0x13dc290896d121a 0x21140f586ad03d6)) (q (w 0x1944248859a83d7 0x253c2ae85c90b8e 0x25042bc879503d6 0x83401d41f18d5a) (w 0x7ac27585948603 0x7c44868dbb0562 0xc960f584ea83e3 0x154a264c11f12f9))) (q (q (w 0x1f4c72b44eb823e 0x22ec2dd862317b2 0xb1c0f5894f123e 0x253a297c1f112ca) (w 0x7c44b281eb1722 0x19141168be68aa7 0x14bc72b880318be 0x1f4c48f88bb0b76)) (q (w 0x259431185790f96 0x169c0f5894f03e2 0xc942a9893114ca 0x7ae4b081eb129e) (w 0x16020f8c4b117c9 0x32346fe43258a46 0x2922297c07d020a 0x281c04f85539f8a)))) (q (q (q (w 0x17164e88a328b77 0x7ac1da89e90a95 0x171e2488646876b 0x1e2a2e4c10514d9) (w 0x244a338c99d02a2 0x1740bc46b982e2 0x6f45f4405380a6 0x17cc258888e8f17)) (q (w 0x17ce44b88191132 0x1eee4158ef70b3d 0x1f92422cd8b16ed 0x5c2029c19300a6) (w 0xe2a429c8991f1a 0x1e746a448939a1e 0x27823cec4b1165a 0x22960f585130a3a))) (q (q (w 0x9233bc5b70ced 0x3d640be48bb89ea 0xa344c748d180da 0x7ac46d48f793ce) (w 0x24360f58c8491b7 0x15fe1f4857f1175 0x26d21f6c1eb07d9 0x7ac59a48bb83d6)) (q (w 0x24c60f58b2a923f 0x2cfa0b4c1eb02d1 0x7ac4f0494183d6 0x207e0f5881e929f) (w 0x32007c1eb001d 0x7ac004400d83d6 0x25860f58c668013 0x31b24b2c1eb18c5)))))) (q (q (q (q (q (w 0x7ac5d2496d83d6 0x263e0f58cea92fb 0x233a313c1eb0c4d 0x7ac54748cf83d6) (w 0x133e0f584ce936b 0x32d24e8c1eb15ed 0x7ac69849e183d6 0x28660f58de693d3)) (q (w 0x3a32519c1eb1665 0x7ac73e4a6583d6 0x2a860f58eea951f 0x152a562c1eb1c2d) (w 0x7ac48a454b83d6 0x2b1e0f58df2922b 0x3782565c1eb165d 0x7ac67d4ad383d6))) (q (q (w 0x13460f584d095d7 0x3502576c1eb1911 0x7ac73c4af383d6 0x14b60f5852c95ef) (w 0x3cf220bc1eb082d 0x7ac4f24b0583d6 0x2c260f58e0893cb 0x2fc2210c1eb0841)) (q (w 0x7ac6064b0b83d6 0x2c6e0f58de89623 0x1432348c1eb0d21 0x7ac6c7450d83d6) (w 0x20be0f5882e963f 0x16c231dc1eb0c75 0x7ac29545b183d6 0x4de0f581368a57)))) (q (q (q (w 0x125a05cc1eb0171 0x7ac017449783d6 0x13360f584cc805f 0xdda403c1eb100d) (w 0x7ac130437783d6 0x7ae0f58da484c3 0x3952595c2cd17ad 0x32f4566880309fa)) (q (w 0x3dec09344fd9c96 0xf32597c451024a 0x8240d74b339f5a 0x2cde19a8c5e966b) (w 0xf4c59fce4916d9 0xf5c6814b4187ae 0x19ec55c4b4387aa 0x2b0a5a6c3d507ae))) (q (q (w 0xf5c1e9838b049a 0x116c45d4b619206 0x11fa5b2ca4b0cae 0x2b0c3bb82451afa) (w 0xf5c1e983d11022 0x28045e7892896d7 0x3bfc24880b10c42 0x1ddc58b847f08f2)) (q (w 0xf4c1e88811102e 0x2dac15882d5104a 0x1ddc78f88888163 0xe2c1e983d11022) (w 0x2432058c9190162 0x2b6c34f4b6b9976 0x1794494835b1686 0x16d4058884310ca))))) (q (q (q (q (w 0x365448d4adb83c6 0x115c0d38bcb00fa 0x148c45d891d096e 0x2d0e1ff83d507a6) (w 0x30544d3869f1251 0xac416086f90c5e 0x3c34510882505c2 0x22ac03e80a51e32)) (q (w 0x2d842e6863907b2 0x240c5a1884906b2 0x21aa170c0b115b6 0x72409e81431a3e) (w 0x142c24884c516f2 0x115c246897d0a0e 0x247417089b5129e 0x42c338891b07fe))) (q (q (w 0x21240cf83d507a6 0x2c456d89031686 0xb8456384ba85c3 0x67c08586711236) (w 0xf541e98b431092 0x2c41ff8adb1206 0x192462a40b19112 0x3c7a170c3ab1916)) (q (w 0xf4c7f543d99ce2 0xf441ec450b87aa 0x2c449143d987a6 0x19263d7880e8163) (w 0xd6449485291091 0x21c430c467186b6 0x1dd43e085d108f2 0xf44406880f0f5a)))) (q (q (q (w 0x2c449083d707a6 0x6ec1e744799246 0xac436087570ce2 0x247426288250ca6) (w 0x17442f286510982 0x18841e8880d0f5a 0xf5c40787c10c32 0xf4c05889211246)) (q (w 0x142a058c4791232 0x240c27b891b0272 0x248a09cc88903c6 0x383c33541bb967e) (w 0xf5c1e981ba88f3 0x24a2058c0b1124a 0x26440c641bb8a42 0x166e2ab859a8a17))) (q (q (w 0x11e2329c8dd1661 0xf5609c83d507ae 0x203416f87ad13f9 0x1ac481447987aa) (w 0x200c62f838706a6 0xf5448e8889034e 0x20343d685d703ea 0xf441eb80b111da)) (q (w 0xab446a46719242 0x24a433882b10522 0x175c08f81f50076 0x29b439b87ad00fa) (w 0x69c1eb83d1101a 0x247405888ed1112 0x248423c81051242 0x2c447683d707a2))))))))) (q (q (q (q (q (q (q (q (w 0x41403e862687a3 0xf661ec891888f3 0x24a2338c91f1495 0x2d044928865169a) (w 0x4e42da83d11246 0x3b9a1ecc88907b2 0x91452e8a7b020a 0xf4c1ea8ac305be)) (q (w 0x23b444481a707ae 0x23541e8891d0162 0x3a040c740b187b2 0xf463ab86ff079e) (w 0x253a058c0b11245 0x6ea1e9c3ff0a32 0x2c60588139169a 0x4e6047814f0319))) (q (q (w 0x6ee05881071755 0x195a1eac5b503c5 0x26940c643d789a2 0xacc15b86d287b3) (w 0x209627283ec8df3 0x22c43b387431e09 0x236c0d1484980fa 0x21ae630819d10cb)) (q (w 0x34d207bc4e901ed 0x209451944e9898a 0x25543028908904b 0x23ca438c88f1056) (w 0x47461548899702 0x6ae0d58b269157 0x23f44bf8f951225 0x38f47c88acc91ab)))) (q (q (q (w 0x5c2476c5790e9a 0x1c92481c9371e5a 0xa640e68b3711ea 0x29343608c650132) (w 0x3e3448cc0b1101e 0x246e4818171057a 0x2c404b80910d85 0x126c0238e828123)) (q (w 0xa6c44c80978162 0x33c1868cf70122 0x3e4419e83391402 0x231447e89e712fe) (w 0x28dc481891b12c6 0x23b44078a4d101a 0xa6c023818c8123 0x33fc4298e831d32))) (q (q (w 0xcf4067830d19ee 0x28dc52686d9016a 0x203c40888ed1402 0x258c14589e7101a) (w 0x3e444bf88fd118a 0x16d427840b58162 0x189c04f80a30f26 0x29b40828b7f1ed6)) (q (w 0x3a0c18686ca9237 0xa44046833d0672 0xacc59282b71236 0x20344768a01146e) (w 0x25fc47e88c512c6 0x2d605880b51f22 0x1a6248dc1050c4d 0xb3c64145ed8bda))))) (q (q (q (q (w 0x7be0f78acc923b 0x1832490c3691ba5 0x1b6424c81391d06 0x2c440889c90b4e) (w 0x24966e48e5c9247 0x7d42eb83ef1b89 0x62a494c6b5124a 0x13624a7c33b14aa)) (q (w 0x123c243809f1282 0x136631289d8890f 0x1d6c0d38a8f12a9 0x14a47b546259132) (w 0x89c67e8e9c934b 0x1d5c32e840b1d92 0x244c4b188c50d82 0x27f605888791132))) (q (q (w 0x306a519c65d1599 0x102c5a286d9051e 0x21e448988991022 0x1fb252acedd0cba) (w 0x3c9c60d4a8f8516 0x1b641728269044e 0x2bbc5a28a330816 0x258c46288110e6e)) (q (w 0x197443c89131132 0x13dc205c0b11dba 0x5640b0813d018e 0x255409b88348cbb) (w 0x22647d0819b032e 0x89c656419790f2 0x1d5c36d83cd0796 0x28ce0398d2a8337)))) (q (q (q (w 0x3d0c1c58d5f1f4d 0x17342da80e31562 0xb7c27b832f0e3e 0x1c00585ef1226) (w 0x2b6e7c8887a958f 0x14a44aa879f10b1 0x23f41d58adb0a42 0x2b1c2bc874d09ee)) (q (w 0x166c2aa479f9226 0x25542e8843b081e 0x148413083ef121a 0x258c06385170b22) (w 0x1ebc2bc87950a6e 0x199c33584fb101e 0x25dc61589710b5e 0x1e7c40b87d905be))) (q (q (w 0x2c2f780eb0cba 0x3ae05884f7000e 0x1804349896d1999 0x289c1098f6f1f4e) (w 0x9862da800b01c6 0x3aa2cdc19f10b1 0x331c205479f8d5a 0x2b7c75a8a2a8817)) (q (w 0x2b1e058880f149a 0x258c46280c71132 0x13dc55882e512ee 0x7d469e8350964f) (w 0x2c55882df164e 0x2c9e1c58f431226 0x3d0c593868911f9 0x1a2648984f70716)))))) (q (q (q (q (q (w 0x1d6c0d3842112a9 0x28dc19f801b14da 0xd543658e75101a 0x258c4628f9106ae) (w 0x2c44898899065e 0x25dc12582e9142e 0x1d241c8838f1226 0xeac27b82e9020a)) (q (w 0x67c39e44219226 0x21643a4c3590216 0x13dc21080ed01e6 0x13bc07588991226) (w 0x27f44bb40eb8cba 0x306a3adccc70843 0x2a1436c82450fbe 0xcbc2da89a51022))) (q (q (w 0x216443c891305d2 0x3ac0cb8cc70eb6 0x13dc06380071132 0x31c20540eb8d12) (w 0x24a23efc4f70eb7 0x16bc1d58acd06a6 0x1ebc4bb89711226 0x23f43ef8261101e)) (q (w 0x1974277868901d6 0x18942cd40eb89ee 0x22643ef80eb04c3 0x16bc4bb40eb8d5a) (w 0xd4c4358c8a8b37 0x102c0768df901e6 0x1974063800b1a7a 0x15e43a684ef0f3e)))) (q (q (q (w 0x1a26356891309ee 0x226442c810b0845 0x3cc205442391fa 0x31c34484231f7e) (w 0x13dc35689130cba 0x2baa205c4ef0f3e 0x38844bb44238a62 0x108c2d84531926e)) (q (w 0x16ac25a89408847 0x124429844b595a6 0x1bec3ba86970b56 0x236c41a808913ae) (w 0x12d449b81e31c62 0x12d644c840b128e 0x251c38383c5126d 0x78c48988990816))) (q (q (w 0x12d40e088350326 0xeac1d8453186a6 0x23f40f189131c62 0x216444c840b0a62) (w 0xc0c6fc84b5037e 0x38c40dc83b08a63 0x23f41ac81e31226 0x64c0df88590a62)) (q (w 0x6e644c840b096a 0x108a1d8c40b0d5e 0xefc0bd4423837e 0x55c07981bf06e2) (w 0xdc668b8d44837f 0xdc40e08dff1069 0x2b4c1a981bf10b2 0x32443f68e01041e))))) (q (q (q (q (w 0xbfc3b6838b1a7a 0x6fe00580070762 0x244c71882e9129d 0x6fc2908ada841f) (w 0x3be439b41b98372 0x3b7420588990372 0x6fe44c83250372 0x16d41a18d511ed5)) (q (w 0x1db4700838b1e76 0x23f43ad8edd0816 0x10820dfc1b9037e 0x3e8442c80c703c6) (w 0x102c44c8ef90a46 0x251a0dcc1b9037e 0x22640d3840b1702 0x12ca0d3c1b912aa))) (q (q (w 0x3a0c3be813900fe 0x2c42ac860d0eba 0xd0e2948858837f 0x1b221b8c0b115a9) (w 0x2c400143b18162 0x108605886ce8007 0xf8225ac0b10da1 0x2c43b143e18162)) (q (w 0x15660588a628a63 0x1b0a2d8c0b10ec9 0x2c4363460d8162 0x1a260588cf88cbb) (w 0x34a234bc0b119e1 0x2c40fc46c38162 0x1b1e0588e5083f3 0x395a364c0b11c6d)))) (q (q (q (w 0x2c421c46cf8162 0x1b460588e988873 0x39d237dc0b11d05 0x2c42b447078162) (w 0x1d6e0588ec08ad3 0x1c923aec0b11da5 0x2c427f47258162 0x1d8e0588c2c89ff)) (q (w 0xb9a3b2c0b11d39 0x2c406442e78162 0x1dd60588ed08193 0x36aa24ac0b10929) (w 0x2c413d477d8162 0x1e7e0588fe084f7 0x112a3efc0b11ff1 0x2c43c8444b8162))) (q (q (w 0x24a60588fee8f23 0x33124ebc0b11675 0x2c41ed49fd8162 0x129e05884a687b7) (w 0x3c3a254c0b10951 0x2c41e44a638162 0xae605882b88793 0x1e4a058c0b1165d)) (q (w 0x13342954a85814e 0x14ae7278de2899b 0x202256ac8dd16fd 0x3c1c1e64b27842e) (w 0x1d5c52d818d165f 0x2cc640886c10db2 0x266e44b899b1065 0xffc1da850312f9))))))) (q (q (q (q (q (q (w 0x206415d8a04876b 0x3fa40d7497d8716 0x41441b4a05940e 0x296c4be8a05031e) (w 0x29c40886c10db2 0x1e427b800b00fa 0x248442743b5876a 0x243428e85a112b2)) (q (w 0x3cbc66a8908906f 0x1d5c41b4921911e 0x3af440886c1145e 0x274425b84e5100e) (w 0x1e43f1848b0922 0x1ab41da8441197e 0x20de66b8cc0876b 0x4f41da8b5b14a9))) (q (q (w 0x13cc3a888370716 0x22063a88880906f 0x244c43c876f1069 0xe2c592888116b6) (w 0xed403e809f014e 0x365a3b7c75109e6 0x367c301825b05ba 0xb72440ca7b0426)) (q (w 0x50c5a249499292 0x7d404281011346 0x91412d89491b2e 0x172c736408587de) (w 0x220404280611626 0x13dc2da84411a1a 0x1d4427983b51fbe 0x1552042c8370ede)))) (q (q (q (w 0x122c4f284e50a0e 0x20dc3b785078882 0x143c4034085810a 0x11040538d0d131a) (w 0xfe424345cb810a 0xfe6220880707c6 0x141fc851101c9 0x27c50940e589ee)) (q (w 0xc6c183448780fa 0x361c0e4834b02fa 0x14442da8843134a 0x27c026850302d2) (w 0x27643388a4b07f2 0x2140ae85cb01ca 0xed427b84410016 0x2c7c0ce404d8d5a))) (q (q (w 0x343a042c7e5035e 0x11044ec800500b6 0x200a072c04d014e 0x26344b680850ea2) (w 0xfac05382b10882 0x27646868c75009a 0x216053844101ca 0x26345658f9b02d1)) (q (w 0xc1e22080a70916 0x155c0c9878d1309 0x2ab440385550176 0x122c248898d09ca) (w 0x8c441d823300a2 0x1b043ab821d03d2 0x34346cb8db11a76 0x2140028d0f04b6))))) (q (q (q (q (w 0xfac07284f7060e 0x134053844113b2 0xf2c1648ef080a3 0xeac36087571006) (w 0x1b043ab810111aa 0x20ec02889e5140e 0x36c411881e91a76 0x2146cb81f5043a)) (q (w 0x13dc687825b060e 0x34341f7800501ca 0x11044ec83eb0916 0x2082028c04d014e) (w 0x23f447d88eb0dae 0x365c6d88d3a810b 0x96c13f806081cb 0x11042bb8f9a80c3))) (q (q (w 0x4040b4848a8203 0x26d42aa41018882 0x8c60808441144a 0x2094082878d1241) (w 0x404503855712da 0x1ab425b8491131a 0x40622082310916 0x23ec4888f9512f5)) (q (w 0x27440808f9a8467 0x141c22082310916 0x2c00285ba8203 0x15ec0d742318202) (w 0x16ac272816884ff 0x64c118827f0aaa 0x5a6080809f0882 0x7f4118c61d12dd)))) (q (q (q (w 0x12d43b88ac9086e 0x9fe0e6828d003e 0x9fc56f85d512dd 0x624536818d019a) (w 0x1eb440886d904c6 0x370440b8b17101a 0x23920c4c6c114b6 0x27c2438e0511ee)) (q (w 0x1794224818884ff 0x19641f783ed0c42 0x27442a58cbf0cae 0x296c6e082b104fe) (w 0x1ab42da89830d82 0x1429b846d09ca 0x1441c5804d007e 0x13dc0b4810100fa))) (q (q (w 0x3a4c13f41698882 0x1b0452d8dc10562 0x5a435685550ce2 0x1441c5804d0882) (w 0x217a080c10100fa 0x20c20b4c88f1d62 0x36fc41988e513aa 0x13dc40886d902d2)) (q (w 0x3af424583ef0922 0x110403c848f0fc6 0x1540ae813d009a 0x1e6028838b0202) (w 0x1b6c0ae813d0661 0x13408081630d82 0x27520b4c0510716 0x7f425a85e91f62)))))) (q (q (q (q (q (w 0x244c48788a704c6 0xde443b418988c2 0x5a408681891222 0x1b643d6818d0032) (w 0x13dc408880d0e6e 0x57409e803f08da 0x58c03c80510716 0x13da0b4c04d0202)) (q (w 0x221444b888708c2 0x9fe175833e84c7 0x244404981fd0312 0x1cec3fe8191121e) (w 0x64640687ad0d82 0x21dc15a83ad0571 0x3704460895f1222 0x43408781850312))) (q (q (w 0x296c36d87ad0322 0x65c27b86c1101a 0x1e413181690366 0xe2c026803f08da) (w 0x58c0ae813d00a2 0x40402a89d90202 0x4140c7404d8882 0xbac306855880a3)) (q (w 0x1b0a03cc33b15ae 0x10bc6eb861904da 0x16dc33a8c308203 0x61626d8d9482d3) (w 0x62615d808b052d 0x18b20c8c6491b5d 0xd9c365419785be 0x33cc4018c5f0772)))) (q (q (q (w 0x1faa131c5790e9a 0x47c4c742b58142 0xc1e6638a548573 0xcc61c780470721) (w 0x98644c82611db9 0xcce57783330e6d 0x13fa107c91b041d 0x168420880150ab6)) (q (w 0x28bc09381250b3a 0x253c02087390dd6 0x42c0d08b570676 0x540a780b08083) (w 0x62c510859d0b42 0x1bac36c8a2f024e 0x28fa00ac10b0342 0xbcc0a7855b0cc2))) (q (q (w 0x1b94395860d07c2 0x32c28080f10dc6 0x49c0928413002e 0x1d6a00bc30f0342) (w 0x6c2ad840f00f2 0x28842ce85a1029e 0x1bb437a87a10316 0xcf418780170dd2)) (q (w 0x1fc439c8afb0d3e 0x6840858041002a 0x5e30686ca802b 0x2d3a020c6231de9) (w 0x26fc4ff40798c46 0x7d44ea40b18aba 0x3c66a988fc8197 0x3f92092c35318bd))))) (q (q (q (q (w 0x14a441e41278236 0x6863ca8e648317 0x36e2fd80db1a75 0x992179cb9f0e65) (w 0x1e32187caf91446 0x1ddc249847b089a 0x2544fe43799022 0x1b6409c8a6d172a)) (q (w 0x16d461d43919022 0xfe616c8e38876b 0x103e0c680950851 0x10461588cff17d9) (w 0x1e82209c1070841 0xfcc23f44299252 0x1efc23e4441812a 0x24641c5444d9366))) (q (q (w 0x103a230c2b105aa 0x6fe39b818d037e 0x254088c65d0221 0x103e09c89ff133a) (w 0x6fa23ec55d0629 0x1b642498499093e 0x1b020dfc811179a 0xb3450344878e4a)) (q (w 0x13fe08a8a2c859b 0x21e2280c65d0ed1 0x4645cc45078abe 0x156e17486688a23) (w 0x145a2afc8a50c4d 0x118c05d457791ba 0x148c43240bb8186 0x286c4b640c389e6)))) (q (q (q (w 0xf9e1f3896c8b57 0x7ae0f58c610fca 0x154461045cb8e82 0x1f9445d8073017a) (w 0x281c63080370326 0x1ab438145518b96 0x15444c4817d01fa 0x64c45d8073018a)) (q (w 0x281c01b87e503d6 0x25420f5c5cb18c2 0xdf40c045519f1e 0x2407e80350a22) (w 0x14a408c8a1105b2 0x1cc0c98037018a 0x148c50387e51176 0x11ac140863486fb))) (q (q (w 0x30842bf837d088e 0x3140f58007000a 0x64c01b80bd0146 0x281c3f288bb00e6) (w 0x281a0f5c86b0a46 0xdf60d182818a46 0xdc6308519099d 0x2262267c1eb06fa)) (q (w 0x8dc58245119bea 0xe2a2bfc2ad055e 0x3f400482d1132e 0x1f9463081930276) (w 0x8dc004413b940e 0x2ec13e813b0642 0x12440c9802d080a 0x22ec2948119099e)))))))) (q (q (q (q (q (q (w 0x281c630851d09a2 0x3182004c1eb0186 0x3fb209dc0c318b2 0xc862f38b63078e) (w 0x98429486df0922 0x281c630851d09a2 0x1fa21e3c1eb0186 0x16b43e18e1f085e)) (q (w 0x1f401586110bbe 0x1c0c1e080bb03ce 0x5e43ee80fd0c46 0x133c248819302d6) (w 0x118c294841d0fca 0x134413089e50f9a 0x15440028a070a3a 0x1c0f5891f078e))) (q (q (w 0x30c63088bb0012 0x19ec13c8ab88057 0xf1c2a8802b09ee 0x1b7c004813b09b6) (w 0x318428e84d10a52 0x2606181eb140e 0x2374602402b83c6 0x1ab4190802b0aa2)) (q (w 0x46424880070012 0x134413085290dbe 0x30c5038c610a3a 0x2f342a1400983d6) (w 0x136c3ee842f1022 0xc842a884050a2e 0x46424886ad0b9e 0x134413085290dbe)))) (q (q (q (w 0x281c28e89e50f9a 0x22ec23181930012 0x30c63087e503d6 0x6cc2ad8b528057) (w 0x178409d821709b6 0x1a642a885e5080a 0x1f9c53c867b0642 0xac0e284f70af2)) (q (w 0x134423182610012 0x14a428e88bb0dbe 0x31843f28a07123e 0x140f584910186) (w 0xe8c1dd40098326 0x1940ae87dd02fa 0xae50387e50326 0x2ee27781590aa9))) (q (q (w 0x98401585290dbd 0x1c0c1e0828507ae 0x1e2c2be817d01fa 0x2ec2a9806502ba) (w 0x3184004819309ee 0x1f942d58a070fca 0x5f407e87028057 0x22ea05dc0650f16)) (q (w 0x59a08ccc61087e 0x3efc1f3817b0636 0x4642a980f309de 0x1f9463080090326) (w 0x5740ac85528233 0x243f2802b0232 0xac43285230057 0x67409b81ae8233))))) (q (q (q (q (w 0xf2015c02b0232 0x46605e80c10472 0x202a09dc3ab16bd 0x236c0ce41598756) (w 0x5ee0d48b5e82d7 0x117c2318e3f09e9 0x12443c4419d87d2 0xfbc3e6802b0b9e)) (q (w 0x6a606187dd0186 0x6760ce80e909e9 0x1f043ee85750791 0x18f43a687cb0ff2) (w 0x120c2e186870d0a 0x276c64d8579101e 0x14a436f835b138a 0x365a0f5c3ab18c2))) (q (q (w 0xe2c179821306ee 0x1b744d68151162a 0x1f742a9842f0c46 0x173c503800909e2) (w 0x15440f581b309b6 0x1b7c1d582610642 0x145c0ce8c610a52 0x13443f284910326)) (q (w 0x22ec224851d140e 0xac426a419d98c2 0xd6c1d18f7f1936 0x4ac0d9804f02f2) (w 0x674096811b022a 0x26543f2802b0326 0x14a436f81a90f9a 0x318445d8463123e)))) (q (q (q (w 0xa941c5404f8186 0x139c34586768257 0x281c25c88ba833b 0x6ba0d4c04f18c2) (w 0x6a426181a30846 0x2941c5404f809e 0x240cb87ec8353 0x173c4ca803b111e)) (q (w 0x1a42a981150056 0x14741f6804f06fa 0x205c52180090a4e 0x2b7a0cbc5230dbe) (w 0x7f43ee8f291e6a 0x1b0452d81970366 0x15444ca81930716 0x149c28e83ed00e6))) (q (q (w 0x148c3f2804f06fa 0xbf45598260832f 0xb340e2800f0652 0x16dc213803905aa) (w 0x2f406084170fba 0x154c0cb80a51342 0xac004819300d2 0xfb403986df0aa2)) (q (w 0x13c1be85270a3a 0x31820cbc5230fca 0x5ae1be819702d6 0x149c5608b3d0c49) (w 0x13c33d8a9b0c42 0x1b7c4ca87e510d6 0x30c2a885790ff2 0x71636985b0832f)))))) (q (q (q (q (w 0x32da0f5c1150d61 0x4f401d8cc31f1a 0x150c2a4888f0746 0x22ec3ee842f1cfe) (w 0x20445e680090326 0x136c50380650dbe 0x2654012804f080e 0x154c3e6802b0b9e)) (q (w 0x240b5886b03d6 0xe2a11cc19709e6 0xac41bb807d14b2 0x3f409480c5017a) (w 0x4b405e40c580ca 0x6cc06281791efe 0x154c03282390236 0x240c98a070aa2))) (q (q (w 0xac01284f3009e 0x5ac435819703d6 0xc2062c86b0a46 0x1b7a018c0c50a42) (w 0x9429480c582b2 0xfb44ca84590ce2 0xc428e802b15d6 0x13e462141298aae)) (q (w 0x2c5c2a385490c32 0x18844088817179a 0x1f74223842f08d6 0x4f4063800b0b9a) (w 0x3912096c7cd0b9e 0x38443bb8bcd0b32 0x2d7c0d9416b9022 0x109c0b5838b14ba)))) (q (w 0xfbc0968abd08d6 0x173c36f85170f9a 0x39c47083a3132a 0x148c294813d01d2) (w 0x4a403981790302 0xac0c9852707da 0xc428e8115009e 0x3a6279828101e6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,1105953),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,164713282907300581937537245383196120678425),(11,247603725516224686323537100806),(17,7261360160768999016160686343028808),(18,121510666289266),(19,1941675),(20,136903090692231),(21,14698364961),(23,8892371076209278574706),(24,15436562465),(25,9150517408498885935224),(26,55315034689386229911437448),(29,1035928528602734689),(32,34156102475772741764636704),(38,14698537099),(39,14027276321),(40,1288112508703596558),(41,8265132248550264102945),(48,61057284826165919385501835),(49,9150621008333282263137),(51,62870636653077122505597064),(52,936862535705043083),(53,1121499123901980838),(55,12214755382),(60,508965587872505898),(64,614074481362280256629311094918),(66,72542412185407472823353376),(72,74962256289203565623631904),(75,7890052946971171092316472484290583),(77,9150666050926625734753),(88,29319808793396580555415566),(89,9187564043223831101620),(90,614090802672497257324189319199),(92,74962293196215708481609896),(93,4462590679998852837931399955751051),(97,1843233),(98,9150593930104561688609),(100,435608955238972837932116600709331397296138),(101,752164366870962246),(109,9187564043223495475315),(113,8523413677836462268531),(114,72845123255674645127725195),(116,102264850243617),(117,1080984320984899696),(119,13651113095330338922551),(120,8855274924974552252467),(123,7859114700806605160595),(125,12212194965348715659298),(128,60149737269758787654810196241998233606),(136,16321753051493542756696070),(137,66528171925607),(140,515043508537341656271311437958),(146,12415533088),(147,1116993323035729950),(149,792727004046802990),(151,1121528810648805490),(153,15100739608),(155,123709756219537),(156,10551947481160811274251),(157,63225878470682),(159,1116995523670302840),(160,34156102444244794721402912),(163,114860719424477891580616733),(169,109412029908202684592807978),(172,66528171753531),(175,12766074691113890070554),(178,119857237680263),(179,66497783078335928956305556),(180,1022417732740636786),(183,11437526324480443850790),(184,62126165450784),(185,67707889606679159437525039),(189,8043483040905179914295),(193,1116994970223255607),(194,63774194625391914270318606),(196,1360130521329647633),(197,16710352920),(198,1288047087694594062),(199,1288047087694561294),(200,517972787999858726),(202,1116992773347549288),(205,8782565638935489725668479102959648),(206,1121522765348094066),(208,1855545175393820704),(209,10201727009),(210,3948040130970779901969),(211,16107331696),(212,113809185431598),(213,1441184320109912089),(214,130872971697813208642543630),(215,10470162465),(216,1040453024588890319),(217,12214255649),(218,102266795655222),(219,1117015867520909405),(220,131956496031856),(221,15089589791725851959306),(223,156546506101198065766588267816342144671770),(226,247613398103517349159771635746),(227,554660008236408864685138469000),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,74962256293718157952106630),(241,1532018),(242,99515601338502),(247,6751778579393078878234),(248,1657386792527863825),(249,194621209362531),(252,255045873156951779398740230154),(257,767611684168065468537604784168),(258,10847144912192706764806),(260,842269347316768798),(262,932347389729431687),(263,2676403880956371528608055507274922307856105503),(268,108203325485551235583762470),(269,1035923583082487942),(270,1035927981128999046),(271,9150620991290315456632),(273,1612345298024603689),(274,69823804902845401987997718),(276,7248511035),(280,13356478596660484194346),(281,11807033202148496982048),(286,4462672394016633341968360865579150),(287,9150666051479267647654),(288,61146921975065661993044060364001869858),(289,8892371075658583056529),(291,1414189110826254383),(297,10994520702001000833034),(298,52174349017582079009859655311515041832),(299,10994736881380184383498),(305,14315218391732326776864),(306,1441218405239021600),(313,8121114728),(317,279804675603033005058632851490),(319,11437499269896189689875),(321,1116994972370288697),(324,409860003831472142),(330,411078048925822023393198867443441444667426),(340,136355885195379),(341,72845455409661261185933454),(346,1085463728604979335),(348,113811735560327),(354,55010072661427373574668305),(368,6491148534273734228532374280716320),(371,136122750940485778154724214206602305159174),(375,11289668611578937106450),(376,8043708243432174264352),(377,1040432131384664214),(379,101167352160403),(380,8855446074959296151584),(384,69520872417657841049870433),(385,100617327632498),(386,819754100241612915),(387,1080966175620202543),(391,36574249064727902658232346),(394,66528171884636),(402,123698749366295),(408,1414163272303001611),(409,18136064266755552825303066),(411,1080943079164477470),(417,136905304703000),(430,11437526317883373985814),(431,2176968032515577339926),(437,614054529363309102598229131288),(440,264949393471234821048244518918),(443,810745251450986635),(444,436892599731879950),(445,1630365194696343594),(447,136351858475160),(448,30789479956497),(453,1425454),(454,71952335094390630085134960507564015639),(456,15121570896125348696441392511888572434),(458,9150566911256583331915),(462,517976086736068650),(470,11585073224685896048666),(472,1787947744971800582),(473,544998783004925981),(474,132506654941299),(477,544998784414605372),(482,113811735601266),(488,130872677081337733121826838),(489,127008694198414),(490,1859771),(491,1085497266796888209),(492,2066251526631850197006),(493,963203790936997240536834424849),(496,1805998431794724936),(498,8523413689381267292328),(501,8486434621845811880075),(502,14228750536),(506,1468216364308684806),(507,9150666024535728586782),(508,1085494517749325969),(509,1121523315976560841),(515,1035943376841785478),(516,136905372606671),(517,131956093378672),(519,47521746744197034613650580761506676754),(520,1000325373997896039789326901282),(521,122404993754203550075928582),(522,1085497268072366281),(524,8523413689381267243055),(525,1121528813870252208),(527,8855486617253091852491),(528,1823976541990764550),(529,123708950945945),(530,128103306305670),(532,106691393141493642909966353),(536,16926990841650492131688462),(539,12175256455500821782538),(540,555396320233986056471815510634630555992074),(544,12322888955435275247623),(549,2332742054721878788405404268511246),(550,827016489835519112375316299790),(551,4243165518150721036314),(553,1121528813870227632),(555,113813212414094),(558,8892172917275381571719),(560,72844496043841091992289311),(563,481935193209544730),(569,29319808766374983864942618),(570,9150670554527931392200),(572,127007484731407),(573,1504246261309063182),(574,544998784078979163),(575,1504245711217672206),(576,1121528813870080169),(578,9187564043226314096814),(579,30224916589484681816432654),(586,15053052125886106181711),(587,123705326968862),(589,355810211233259546),(590,65894058065251029718655002),(595,299611716231585561064742584337),(596,9774940824157369249809953751065154881345405730826),(602,1841990940500246534),(605,1085491219147604166),(606,132505044328590),(607,15100985398),(611,72845455400665603111321632),(612,837770147750010995),(614,1121528813467205789),(616,132505379938449),(619,1008923428546789520),(620,8523377660585321808010),(624,1522266157712302098),(625,14831853600),(627,14295916658),(628,132505043869831),(629,981898530502271091),(630,14698569842),(635,1794162),(638,297140067983796383705364447264),(639,1008890439305085024),(640,1472695771055865862),(642,508960090381312032),(643,1117024659453141020),(644,277331515939561726011110653986),(645,3579082699059637731342),(646,1085466478256726191),(648,113648177709826064484073502),(661,554663030772336848386302378015),(662,132506251927705),(663,157240565883023),(664,1824012830304206920),(668,1080980472493310064),(669,954879131560116373),(670,62126165319697),(674,63145347798261896322271409214503411743),(675,1558296054712582170),(676,1558295504352788506),(677,1085484072322023622),(678,119857237147681),(679,1085497266527494176),(681,1008886590141939745),(684,1747451636638908488),(687,127007485796494),(692,15052993577442286829597),(694,1116992767105695774),(698,199018853261347),(699,981893580485443699),(700,413),(703,833264898855452814),(704,1013393482733314071),(705,960749673774033640112840310822),(707,11806997156854105505824),(708,1585329197751205905),(709,63778184716348),(710,8265069139327850340378),(711,53330340937759),(712,111834788980404120722473010),(713,3959881760),(714,3959816224),(717,1080927140004552803),(718,193520556802080),(719,1585320401323032608),(720,193520556703776),(721,463901001343385614),(722,136354475909272),(723,6510313504),(728,1837523629186318408),(729,1040432681274695731),(730,1859699),(731,1884387),(732,131953543487632),(733,8265073670418691309601),(738,72543592795042589884809246),(739,1657439569421631536),(740,83015275634702),(743,123159932780577),(758,1693419988130259017),(759,98416425255046),(761,1080987065535758366),(762,13282160193960348811304),(763,36574286196934320937377824),(764,13282196226605859799080),(766,16175128777),(769,1121523315976364201),(770,62126366646289),(771,1121528812326477993),(772,109412029935226482185691215),(773,1080977165501472815),(774,1751918947952836614),(775,1117024664419123305),(787,127007485771918),(790,1414180314733232159),(791,136905372786864),(792,277331515939561726010775109666),(794,16108069036),(795,123707272880182),(797,9187564043223227007144),(801,1657386792527667271),(806,1711431637256331309),(809,981876537786687603),(814,1769933346462318598),(815,72846525428928117323718822),(820,63779392602162),(822,16443531378),(823,6369444173129812637842476311650351),(824,127008425763018),(825,97019654687312215718232095),(836,14942272545964605792262),(837,136905641074802),(838,136905640812658),(839,136355885252723),(840,72844680538322124993282214),(841,837765749099577482),(843,15089702383366206349318),(849,8892371099300633428145),(852,10201333784),(853,61057211016662830317445259),(855,14631256179),(856,1035941174060408946),(858,116010826260627),(860,8855274856800871374880),(862,7600878292668978028559),(863,62870046267196970477142156),(864,432),(865,17531121683048928624328710),(866,9150670554527931400392),(867,1824012831176761416),(868,411077715827796721407849408258558233034758),(869,14315123789751604543522),(870,2312442301262406305528384630046738),(871,1837523630058872904),(872,14942074387581001416719),(873,15089887040847405711394),(874,30790016974870),(876,3514655),(877,3547451),(879,136354475212833),(880,15099740184),(883,132505983885488),(885,3514649),(887,824254950284402785),(888,3318043),(889,9150670557827942441133),(890,3383583),(892,15089887040847741313058),(893,14351814606019314769930),(894,508965588275159088),(895,3547423),(896,14499591230488700059682),(898,14794739135668052885538),(899,14351832620417824284678),(900,3187043),(901,436899745416740896),(902,3186983),(905,3186987),(907,14905446625006609326090),(908,3350827),(909,2213825487468602114080),(910,2973999),(911,1035948324644380819),(912,9187564043226314039467),(914,1072086298937728802744458010638),(916,2271877479334687806636249575604240),(917,3186995),(920,3350835),(921,1040432681274695830),(922,79172421369905),(923,17594266632214),(925,3547447),(926,4243016880121228558358),(927,3383611),(929,788210208669253766),(930,16107020318),(932,517946396431867929),(933,1117015867520909344),(936,12483526717),(939,3547457),(940,2957639),(941,34456525915544701768908806),(942,1825612476385536330874805383479311),(943,3285329),(944,3318099),(945,1022662088029581465168818470943),(946,145657469609199642671983077534381105168402),(947,80273610948638),(950,1080966727188471920),(953,1661872248266997774),(954,247611886318976968973818789919),(955,3514703),(957,932341891634405515),(958,193132550029904561722414415878),(959,1035908187906162790),(960,3187027),(962,9150512881256066441231),(963,26391433527310),(965,66496713050082214595928203),(966,53332488618016),(967,123150671282206),(968,2434168959229534236064487764787234),(969,1080944184179867760),(971,131956428611680),(974,34156102444244242884984849),(975,15054128486197920129056),(977,1116972981198831736),(978,1945599024791339022),(980,123157516910649),(981,927827290380279867),(982,3449191),(983,3481959),(984,508960090381475872),(989,106393737249296278226206736),(990,8523350638987691802726),(991,8855419053355559501905),(992,3481963),(994,3991996744684384869592982791661288652735299618),(995,8486344547104082747565),(996,80273610948714),(998,123159127375905),(999,544997684231667760),(1000,936862531476611143),(1001,13577312604388663763017),(1003,8265082711149895884847),(1004,3416435),(1005,3449203),(1006,15033253921),(1007,3689560502618242146321),(1008,6862873374452841963543),(1009,1085491219147604110),(1010,15033663521),(1013,1085463728604979342),(1015,11878752288),(1017,1080977166776803358),(1018,11585257889863274291250),(1019,11807033199947459985440),(1021,229255422902332),(1024,1630427866859126826),(1025,4026925088),(1028,6863013045421294633075),(1029,66528171753532),(1030,420),(1031,424),(1032,428),(1033,1013423729370775712),(1035,416),(1038,267427390608980068933149515790),(1039,1121528813870358736),(1047,127008425853042),(1053,75264487744095128156168307),(1056,648584874647511056),(1057,127558852821199),(1058,8043302895823727894558),(1060,927821796849270799),(1065,9150666024529219026974),(1069,1080990362527227960),(1073,1657386792460812368),(1077,1245217),(1078,981868289771388985),(1080,1080987068354658400),(1081,8486430100651850752134),(1085,1117024656701653048),(1089,981868287690743863),(1092,1008906378196467744),(1097,8486322022506594091054),(1101,114855996346433979003273276),(1103,199017712181283),(1104,824241204979908742),(1108,837749804301860922),(1109,1040451924338860179),(1110,6863017558368448749683),(1112,927821796849270862),(1114,981864992377716826),(1116,127008761307302),(1117,1671321),(1119,544750442739634438176733528204),(1121,481935743771099215),(1123,3221479453),(1124,119856365101171),(1125,13872496542763148877873),(1127,98968060395688),(1128,507612241893141447603477659787),(1129,1040455772629557383),(1130,96723216235197071279128608),(1131,3357573164581626568726),(1132,1441218403963764753),(1133,15100780689),(1135,1711434386572542012),(1136,127007485812883),(1137,9187564043223428407410),(1139,131957033541800),(1140,842269349062525062),(1142,9150666024530091565088),(1151,7785363769252576936051),(1153,74962256181103973447884832),(1158,2040012),(1162,1013424829016227954),(1164,6714970653592272502815),(1166,9187564032779745616045),(1167,1810641),(1169,2028481148238765635681188743208983),(1170,6863017558367844589683),(1171,69521278336081311319507059),(1172,130869909533786226404089873),(1176,123708951330966),(1180,1117005965138223182),(1184,1843404),(1191,16926990841650492131721238),(1195,1121523862913581171),(1198,132506654736553),(1200,132506252443808),(1202,1085491220020101280),(1203,1035891693687554078),(1204,127007485902963),(1206,121510733349021),(1209,1121520564311597170),(1212,1040445325658185842),(1216,950359589014364275),(1219,569508639874179046496250413171),(1221,1040428282691068039),(1224,157786428899360),(1225,32439351377949),(1226,123157785034785),(1228,936862535503691847),(1229,5313139707777355350042),(1230,10551947470165694996502),(1231,1085468127255666827),(1232,932357836364963985),(1233,1080943079432912926),(1234,1080990919330226329),(1235,3449209),(1236,3088705),(1237,72846488431799449416040480),(1238,123159932805150),(1239,4543725271080200331882919317602444),(1240,8264979067335235330075),(1241,100954160811876113608917006),(1242,14161666190),(1243,3383599),(1244,8265123242996786757658),(1245,193520556703775),(1246,53332421509152),(1248,1121523314097250473),(1249,3088695),(1250,8121122872),(1251,127008761045127),(1252,6510215200),(1253,7600900817820719300686),(1254,7342826557262261427085032152719456),(1255,4169432579004030115872),(1256,132505379938511),(1257,1085463728873414795),(1258,517972787932479526),(1259,435578046205519662110949182453532078579718),(1261,8121024568),(1262,16710975512),(1263,113647919167146770964578360),(1264,14832722120),(1265,108864201736338),(1267,8855473083357954695207),(1268,810744701695393960),(1269,11142297321521979711530),(1270,1360149213027319846),(1271,1441214006924009504),(1272,1008889885521870872),(1273,8043483010116975058958),(1274,14206428078128464511811598),(1275,1585381974309830688),(1276,11806898094157930905656),(1277,455617246170844980279215652895),(1278,143617366974359995321851920390),(1279,10551947470165694996494),(1280,66524144861216),(1281,11142315338119512449038),(1283,15033565217),(1284,226505905537056),(1285,4464634540573118095392),(1286,1396182408629731366),(1287,1843224),(1290,175925820325936),(1291,517946396499173398),(1292,842273747646120104),(1294,936862535235256395),(1295,119852069642270),(1296,10551974489564368805902),(1299,1044962122311065775),(1300,2213825479221526577166),(1301,26391433527334),(1303,3514721),(1304,2892097),(1305,61964384938171274156474513),(1306,481935193277063182),(1307,3449143),(1308,517973337956999210),(1309,707150362641645626),(1310,3383643),(1312,6752310067930112245898),(1313,3416379),(1314,1292566082363932698),(1315,571983612963129055019895357466),(1316,1008886590141939808),(1317,127007553347786),(1318,3481903),(1319,2213825487468333629454),(1320,11437499272096421175334),(1321,2213861520664204410902),(1323,8486430078658799058986),(1324,463901001410535438),(1325,3547439),(1326,1040432131183337622),(1327,3416445),(1328,1117015865104793657),(1329,30226724577590380878692386),(1330,123709823328401),(1331,3383631),(1332,4169401053257620783118),(1333,3416411),(1334,17594266599438),(1335,2066251526631850164238),(1336,554663031657915667515135623200),(1337,7674777888649368436870),(1338,62129588273200),(1339,3221487645),(1340,8121114680),(1341,1040432130981970062),(1342,10551803340134145040406),(1343,10469851197),(1344,100957333674368742474727496),(1345,13208413754460270542886),(1346,72543186917134474973069424),(1347,69521277926230652866912298),(1348,63228831621150),(1349,66497856869814173953056908),(1350,1035951067315855456),(1351,8486326530504804843567),(1352,936862535705018507),(1353,1121523863920238773),(1354,8265123215508995563547),(1355,175934276067360),(1356,932347939015483531),(1358,1035930179346415643),(1359,75264524642039040540368928),(1360,8043591158639566749851),(1361,842274297670213779),(1362,16174882992),(1363,2434171436923296868801944423374882),(1364,3481969),(1365,123159933321309),(1367,29922832695026112912244742),(1368,3959832618),(1370,6509953053),(1371,1040445877024596103),(1372,63779392733266),(1373,6494024117452704669832),(1374,130300249006139),(1375,69519949760660094558060586),(1377,58830449360938),(1378,98967590625448),(1379,17780452830676257372643791779796344850),(1382,4026990624),(1383,7785513052),(1384,127008760782983),(1385,15101304989),(1386,8523377660582100615283),(1388,136347294523422),(1389,1117024661197971568),(1390,86446239720617418101612558),(1391,11142315338119445266446),(1392,1693419988063158328),(1393,136346555850807),(1394,2213825487468602064910),(1395,1441184319505956881),(1396,1666398390298755122),(1397,123709890822301),(1398,8154253602084701175944),(1399,32989308665882),(1400,265738769112760346),(1401,810744151738220686),(1402,1116994973847191595),(1403,6973711529761297465501),(1404,11585073225236054728730),(1406,13208332681418425950255),(1407,113808983597131),(1408,508965587066945553),(1409,1121528813870399654),(1411,62129588420650),(1412,1121523313359118505),(1413,136904298438801),(1414,13651113095330943262770),(1415,481918149437308975),(1416,6863013053119621095596),(1417,96218677321870),(1418,32644945066126123295170586),(1419,3416427),(1420,62126366777376),(1421,98967590600871),(1422,515045622238861879591110434838),(1424,113259361722383),(1425,1711429987989159996),(1426,131951059410991),(1427,69822329095781459772366963),(1428,6510018589),(1429,8707705472140105195665),(1430,1657386792460615728),(1431,792372901218956279758641651726),(1432,2176931999320511864846),(1433,11806997150253545947166),(1434,842269348054966302),(1435,247724370401951767),(1436,3288653839),(1438,9150670557827942711496),(1442,32989308600346),(1443,409860004838113311),(1444,136351858401432),(1445,544997681010171936),(1447,486447589735653418),(1448,96218408640561),(1449,1116994974383554617),(1450,100617260679225),(1452,6715263390866586460175),(1453,62126433886240),(1454,4169450593402606714912),(1455,517946946456313882),(1457,66528037625912),(1458,8892371089405028728985),(1459,53332421525578),(1460,175925618802717),(1461,136905372786895),(1462,1630365194696540234),(1464,132505110650929),(1465,113650834045464184061427737),(1466,12765628834200219279389),(1467,63779258589276),(1468,3579028655864109285398),(1471,127007687565462),(1472,6510305312),(1473,7674777888649368625296),(1475,13577312604388730871887),(1477,1085494518957400233),(1478,1585320400450560032),(1480,62128917176352),(1481,544997683828817952),(1482,409860003831472150),(1483,10551893420373096783894),(1486,486439341250707488),(1488,409845160357371918),(1489,481935193209561117),(1491,96768432914478),(1496,8486322025807343861928),(1497,8597218666330316988586),(1498,1085481321462112365),(1499,13208413754460270772294),(1500,100617193595030),(1501,891425033308082321392344514600),(1502,981898531509198990),(1503,1040455772629491847),(1504,11806925115755426414640),(1505,12765561280205473407007),(1506,74961665912330613857763511),(1507,7302553858654636807934968194465862),(1508,936862535504150543),(1509,1040451924406165709),(1510,3514715),(1511,1121528814205984976),(1513,12987016787981905428497),(1516,1012669108237898796818969673760),(1517,23879015370781403396653070),(1518,1040451374650351820),(1519,981899081869263046),(1520,132506722107596),(1523,1842027227269890082),(1525,3357573164581626568718),(1526,1040432681274703918),(1527,11806956639300933353504),(1530,74960263838165128617181336),(1531,936862535235281035),(1533,15200626076826045120544),(1535,1121528813869990059),(1537,12322785372643577421855),(1539,72845898136035275971076235),(1541,409868250168680467),(1544,792729753094414482),(1545,74962293182698311858643142),(1547,1666430276203339874),(1549,10551803340134145040398),(1551,544757697290793403921059741836),(1553,235851754463264),(1554,3579028655864109285390),(1555,2028471242300489109506482273075206),(1557,1040451924338589843),(1559,113652309244507547402813512),(1561,1121528813870252205),(1562,284755528844340787814806577166),(1564,1711431637659377756),(1565,132506655146185),(1566,1666456668710273139),(1567,136904701657289),(1568,1801502528748806162),(1570,127008761110663),(1571,175933739171872),(1573,1630361895557636173),(1574,1378133375638200343),(1576,13318999609771288756258),(1577,111838108835827811588194388),(1578,175925820260384),(1579,14020070494803673833564),(1581,9150666051479267508390),(1582,130872972157180921396854798),(1583,3758489632),(1584,15033630753),(1586,355810211233259542),(1588,1657386792259280913),(1589,14026547232),(1592,13651113095329265180691),(1595,123155772080189),(1598,175934277034016),(1600,247605539200129040543652315146),(1601,9187564032779745624237),(1603,1067467474789310662),(1605,175925820325920),(1609,1612416766616059942),(1610,66524480462880),(1612,132506990280785),(1614,9187564044322335940742),(1615,1666395090622799925),(1616,1085468127255675049),(1619,1657386792460615727),(1620,15089945614031377539106),(1621,13208413748962376736809),(1623,114363101986891),(1624,1612416773058781282),(1625,123617129618051872816644128),(1628,132506722107595),(1630,62129588371516),(1633,544756488992145071750031548561),(1635,1080966175620202523),(1637,886437913989574825051809439842),(1639,66499000698578620929720463),(1641,123313975794438577060413468),(1643,11878760480),(1644,1121528813870399686),(1645,136904768463029),(1647,931005871798895180185370263648),(1648,436899195593818144),(1650,136351656902713),(1651,65894168840374084862853258),(1652,1441214006319906845),(1654,277330306866190676790396420130),(1655,7637758287067730985106),(1657,175929981050912),(1658,1711543786435682336),(1659,14315123789751940145186),(1662,1441184319908610073),(1663,14905419600110645796898),(1666,981898531508961418),(1667,6899911046515867697290),(1668,1085463728873414798),(1669,1085463729074946190),(1670,932356186829086859),(1671,8486322025257252274310),(1672,896312544523829383),(1673,1040455770481967273),(1674,12322934001327489499150),(1677,2213861508018545573910),(1678,1040428282691272873),(1680,1657386792527921199),(1682,136904230830104),(1683,1116958686003912803),(1687,837768498281513018),(1689,8486484114704213336096),(1691,56826413423925238221193362),(1692,98967590600734),(1693,132506721845420),(1694,1080964526017429616),(1695,127008760971335),(1697,1657456611247390750),(1699,554640662471541211962236330016),(1700,12987016787981838319633),(1701,12322906976431257542726),(1703,100617260753031),(1707,56826413423925238221193367),(1708,1035927977571672118),(1709,842269348727054478),(1713,788210208870621214),(1714,127558852501670),(1715,96768768532615),(1716,1085466478122491934),(1719,932325396946477086),(1720,12987016787981905813536),(1721,13577348635934797389872),(1722,13577348635934797389871),(1723,1085466478122246174),(1724,12064621012759039246370),(1728,12765628834750780792858),(1731,16108036281),(1732,13355929156955920621615),(1733,119853277749278),(1734,1121523315976298665),(1737,9150670554526656102568),(1738,27506087995559712257204238),(1739,96768768655499),(1741,1085491219280551951),(1744,136905372336297),(1745,8855364996965891448886),(1747,927841582420713487),(1748,28723388447),(1751,13208386729564038815782),(1753,1035930176594927674),(1755,9150670554525783654568),(1756,132502963716201),(1758,75264635363083714307678375),(1759,10551749296938616569873),(1761,1121530463808970936),(1763,932341339932188702),(1765,1121523862846480534),(1766,100615447625752),(1772,132506722107533),(1774,7600851288121161212048),(1775,101167352135833),(1783,247606446115881703097323814922),(1784,1116992770998689846),(1787,6899906541816393212043),(1788,101167352135827),(1792,102816686727315),(1793,6936818046012461760659),(1795,1040432681274720431),(1797,8080516174183870578843),(1800,409871001766641678),(1802,369),(1804,981886983817388059),(1805,1085497266461343889),(1807,8265123242997524987979),(1809,193520556793888),(1810,837769589873303595),(1811,1008908577286864928),(1813,1008905284121591904),(1814,481918149437284378),(1816,8855419042361449373723),(1817,810742502202146832),(1818,1035926881885814886),(1821,72845344589573134576918664),(1822,1441214007192444960),(1825,94018513068170),(1826,1008919572671488015),(1829,63779258589244),(1830,8744693534779314937998),(1837,1040432681274515591),(1838,6863017558368784269427),(1839,8043618185727237677083),(1842,1585329197751590944),(1843,1657386792460754961),(1844,842269899086766219),(1847,932345739992227975),(1853,1085497267669303441),(1855,104576031409769848825667615),(1860,10884029392041627942946),(1861,130875075059018910893596686),(1863,355801964828901393),(1864,891425031574052344718489354278),(1865,16175046832),(1867,1711431636585504828),(1869,1085495068646301872),(1871,1121528812594897041),(1872,11585037196439035723823),(1873,1040432681274704047),(1875,837766299459616934),(1876,15201202598604196544537),(1878,1010267275345448851108805279782),(1879,487304290122605574901487157182466651111458),(1880,53331682918429),(1881,86441553765684210439553055),(1884,101167352037399),(1887,1116992773615460380),(1889,1117012562409168989),(1890,1085491219214500000),(1892,1441184320109928477),(1893,1441182120080048145),(1895,113260167282749),(1898,1121528813870096557),(1900,11878727712),(1901,986402131606364295),(1903,1121528812259319953),(1904,842269349196734606),(1905,539769060099315557196938428422),(1908,277331515939638287204440408098),(1910,517946396431958042),(1911,2914855805465093472273),(1913,828762946549137542),(1915,981863890114289680),(1916,8855419025868774957083),(1917,15089981642829000548386),(1918,1085494515534741673),(1921,25233924197),(1922,95662813470735),(1924,101167351930931),(1930,1657386792527716369),(1933,56826413324833400894414988),(1934,16949685320931284633034605010952142854),(1935,12322780866295170981919),(1936,130304208887976),(1937,936862535235518603),(1938,1022417731935420554),(1940,91277847448039477437923375),(1941,131955220652110),(1942,1117005969499996217),(1944,1080966168439021611),(1945,594245071879327059109264850984),(1947,132506721951920),(1948,119853881761885),(1949,1035930730914758803),(1951,108203104088588605979025455),(1952,11585672273262237646895),(1953,1080966172666880043),(1954,111833681617250121631350834),(1955,927843781712404495),(1956,100063678767134),(1957,277330306866150144393750110242),(1958,981884780834897952),(1959,8855419053356230197278),(1960,981883686357368922),(1961,32989040082969),(1962,1080949679992873053),(1965,1085481873164558512),(1968,124806851911818),(1973,1117024664487215311),(1975,1040455772025577647),(1977,8043600154838469697559),(1979,66497856833785376934101137),(1980,8892371094902654230704),(1983,981886983751221391),(1984,113259563843727),(1985,8265123183072328810526),(1986,8855446081557708406826),(1987,56825417187140971892138077),(1988,1040455771018895529),(1989,8265132240304329556001),(1990,136351656124446),(1992,1117024661197946937),(1993,15053083657681976754216),(1994,1441218405171912736),(1995,96723216136065094663987232),(1996,940900323176949429703350386746),(2002,842273747645841542),(2003,74962256293718160435437736),(2004,12415631392),(2006,131951059410974),(2007,6789108968389117878408),(2009,1008926168667389982),(2010,1414162721943052317),(2011,1080977167783157775),(2012,13208765039629923311714),(2013,109413689344166),(2014,10552181678238582693913),(2016,828762947891314822),(2017,279803768687194748272108511246),(2019,981897974974750798),(2022,981863889644167215),(2023,66498484090639526938230929),(2024,111230030769504917283151920),(2025,9150670557827942850768),(2027,932356183070220359),(2028,1504280895925338182),(2030,8855274878243026100282),(2033,960756330244685100811729256480),(2034,136349642858526),(2035,1116993324847669278),(2041,109416642148230388211515466),(2042,126454307012669),(2043,131956428636193),(2045,8855446063958139985952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a08ac9d30715 0x4b658a812985aa 0x3e2c0c08f7f0d7d 0x5ae50387e50326) (w 0x278433881590049 0xc4027816b0aae 0x1b7c01589950a4e 0x3a42a980650a52)) (q (w 0x148c50387e50012 0x5ae2ab88de82b3 0x297c0b580bb1985 0x281c3f28193102e) (w 0x1884158881c8177 0x942358cc30fba 0x3dfc3e6838b0176 0x1f42dd8059013a))) (q (q (w 0xac2e78995009e 0x1b7c28e852707da 0x3a42a980650a52 0x148c50387e50012) (w 0x18d204ec1590746 0x11ac2178621025a 0x1e2c02987dd027a 0x1f9403285cf004a)) (q (w 0x11aa096c7cd140e 0x281c3f2806500a6 0x14c0ba80ba80a7 0x4c413e812d157a) (w 0x2743de80bd0182 0x1b7c03281590746 0x281c4ca855307da 0x147429385290fca)))) (q (q (q (w 0x240c980e90a46 0xc42e6804f0056 0xc60f1802b90d6 0x13e07e83bd02ed) (w 0x1f3403e842f1c21 0x247c03488d107de 0x173c2c289e30fba 0x3fc69b86ad0236)) (q (w 0x56c12e817d02ee 0x1c41df8f1b0aa6 0xac004819303da 0x14e50387e518c2) (w 0x34dc08d8bb915d9 0x64c015804f02fa 0xb6471d409d8072 0x3fdc1dd87dc8177))) (q (q (w 0x14a445d86df0176 0x3401c80310326 0xe8c5038c6100a6 0x2c503809d0fca) (w 0x1f940ad804f001a 0x14c0c9802b18c2 0x124453a8ff68063 0x1f7405e82b105b2)) (q (w 0xe401880571576 0x64c0ad804f001a 0x281c3f28c610056 0x8dc576403180a6) (w 0x5e400780391f5e 0x154c0ab80f3009e 0xac00481930062 0x14c50387e518c2))))) (q (q (q (q (w 0x2403988ba8013 0x30c63087e5140e 0x2fc02a817e8013 0x14005803d0206) (w 0xc615e84868057 0x339a01cc9b50a2d 0x13e0028ab70806 0x14e117823b0bc1)) (q (w 0x1cda02ac0950d2d 0x744ea40578296 0x124561401b8036 0x2ad449e409d808e) (w 0xb3c1c540bb90de 0x30612c838a817b 0xe2a061c45d0715 0xeac7a940e99382))) (q (q (w 0x3fe1d3829481e7 0x632096ca3117dd 0xac420d4131813a 0x1e042ac41598922) (w 0x5d6685838a82d7 0x24f20cbc4210e21 0x38c7d341eb9362 0x1a7c4e18a5081c7)) (q (w 0x102c3c9422f8bca 0x3e345c98898846f 0xb3c3e34239913a 0x24cc5c889708477) (w 0x97625589c884b3 0x22344148605120d 0x9e667b826284c3 0xb8213ec42119fd)))) (q (q (q (w 0x205c52185790e9a 0xa6a14acb190503 0x1cca166c1cf039a 0xeac27e42cf8afe) (w 0xb864d6850485b3 0x206040830314b9 0x23ac47d82d911f9 0x80a17ec8f51146)) (q (w 0xacc0cd431b9d12 0xca66798cf68643 0xdf614d8f310531 0xb3a1e3cf0312d5) (w 0x151a167c21305e6 0x6aa1e4c78d08e2 0x1fac3c241ab86d2 0x1f416743e780fa))) (q (q (w 0x1b6439b818d020a 0x248c47544039022 0x15741e444059216 0xf2640886d9031a) (w 0x256420bcf9511e5 0xe945058204883b 0x33dc38785f50cfa 0x183432e87b90b62)) (q (w 0x116615b801f096a 0x242222ec3690d51 0x388c0f54405880a 0xf2420e840488bf) (w 0x227c22f87370806 0x28bc40b8b1714d6 0x101636087571022 0x10141c5845f0935)))))) (q (q (q (q (q (w 0x10160048811145e 0xd4c47886c70821 0x9942d38b8d19e6 0xeac51787570b1e) (w 0x252c40886c10b2a 0x24fc49e85cf120e 0x208a202c4051166 0xa0c53c441d91b6)) (q (w 0x1d447cc445f922e 0x205c52f845f0a5a 0x1e8a22fc405122e 0x47c08e8a2916a2) (w 0x84c52383e7020a 0x24041d58af888c7 0x12fc296858088e3 0xbb41b481108907))) (q (q (w 0x1fd40bd8acd03a2 0x23c5ca84830ea2 0x205c5218289012a 0x290c1c582cf08e2) (w 0x205c24d810500fa 0x117c0a88b950512 0x291a0bdc009080a 0x2fd4017445f820a)) (q (w 0x2543ad44838426 0x160453687370daa 0x317c158848311d6 0x33cc434852d0506) (w 0x1d5c40b8a6b16ea 0x204436c81390d82 0x2b72241c911122e 0xe2c04c87df083a)))) (q (q (q (w 0x204436c890b0906 0x5ec40b8b17113e 0xc6204483880a 0x360460584f90973) (w 0x133e119842f1cfe 0x1f404a838b059e 0x2e541448eb3020a 0x227c09c848302a2)) (q (w 0x29ac58b86d90eae 0x5ec40b88110d82 0x14b47b9417b8012 0xd6c36a848393f2) (w 0x1d5c48388f105d2 0x21b464544d58d82 0x241c2018e190a5a 0x3b12278c6c10eae))) (q (q (w 0x20a415884d30382 0x1f7c39289f309e7 0x22cc278838b0132 0x13c63608907127e) (w 0x67c27ac52d1099 0x13c426a419f8a9a 0x2a5c01744d5833e 0x1c942798adc89e3)) (q (w 0x24fc45980990fbe 0x13ce40886d90d82 0x23c41ad848306bd 0x1d5c279838b09e2) (w 0x252c0cf84d50d82 0x5ee202817b120e 0x16ca0cfcf811011 0x290c46b862d06a6))))) (q (q (q (q (w 0xc3a202c99d0dee 0x117c20244838756 0x75a202c1510756 0x365c4c582a70102) (w 0xbe16a8213005e 0xa22040c4791339 0x2e0a0ebcb9508f2 0x22e41ff8f79016e)) (q (w 0x242222fc4c107a6 0x6c44b244d59702 0x6c6260851908be 0x241449d8f9511dd) (w 0x245c5a98a7888bf 0x13ce202838a89e3 0x2044ff4519968e 0x54423887470db2))) (q (q (w 0x20c186875a8103 0x29b439b86d500fe 0x75445c4083959a 0x14647968acc8a4f) (w 0x150e0bd89050756 0x151e0538bbd14f5 0x22a22a6c20d1152 0x154626284e917ee)) (q (w 0xd340298b4905b5 0x29cc5c18f6102d2 0x6c42918f791e46 0x1e8471189090982) (w 0xe2c2a888231252 0x242c1ff89790a9a 0x15363578543114e 0x29746cb830303b1)))) (q (q (q (w 0xf441e781050562 0x76a181c2130eae 0x151e1068f6f0a8e 0x109c03e81851789) (w 0x292c24683e307d2 0x351a0c2c3ff17ba 0x2dfc0828b790fae 0x124426289d109ce)) (q (w 0xd320c2c151030a 0x2ac7b08b4902d2 0x3c9402980b705b6 0x148c4b08f791e46) (w 0xffc26083d30362 0x614029c82f12f2 0xffc4bc85470716 0x6162a686af0a86))) (q (q (w 0x27442a5845b0ca9 0x147445d82b10bca 0x269c42383cf0d3e 0x1e843cc80150eae) (w 0x229c4858e231652 0x250426384ba802b 0x2d4c00a89090982 0x2f0a00ac91711d6)) (q (w 0x2dfc53584ff0aba 0x36544ff84db0dee 0x169421e842700fa 0xffc5ee8a4b091a) (w 0x2dfc08288d68363 0x274445d84e719ca 0xf620d8c1b1096e 0x3de403e8ce50562))))))) (q (q (q (q (q (q (w 0x6c426083d30a46 0x1abc1ff801502a2 0x2f7a00ac1850a86 0x61626084bb098e) (w 0x12340fa807d15bd 0x84c4b441b18bc6 0x31544d4869885b7 0x195c32882b10bca)) (q (w 0x2dc434c434d8cf6 0x1ffc3ab89a718aa 0xd3431086bb100a 0x63a1a6c67b0756) (w 0x2b1c3688707003e 0xb9437f8cff19ee 0x1b042ca8e2d05da 0xe2c4a2824d161e))) (q (q (w 0xeac49f88b305b6 0x25e42a342db920e 0x24ac16d83d987fe 0x2b942748fcc87c7) (w 0x1234791807d116a 0x10a4414445b8716 0x116c24884c50b42 0xffc4bc8053127a)) (q (w 0x14e1c5893f1166 0xc8636083210b29 0xf8c1c5824d00a5 0x24ac1d582db128a) (w 0x14e00a890702f6 0x22e442181f5045d 0x8be1ad859282f7 0x241c4a5805311e2)))) (q (q (q (w 0xe2a00ac009002a 0xb6e24d80538806 0x24ac4a38b911279 0x13cc0a8849c87c7) (w 0x24dc7e385048853 0xbe421483e288b7 0x127c4de4429802a 0x24144848913093b)) (q (w 0x131e37d86ca8977 0x5444088bcd0791 0x24ec24188ee8793 0x10a425d81510792) (w 0xb1c1734483802a 0x43c1448a01011e 0xba4187894f074e 0x22dc4a6895912aa))) (q (q (w 0x120c49688f314c2 0x10a400a84bb02a2 0x38a187c01507c6 0xe441c586670b5a) (w 0xb6c0a5832f18ca 0x38c61e8a5c8723 0x4140c380310716 0xb6c33d8cf30722)) (q (w 0x1b0440b87570fb2 0x229c48289171226 0xb6a1c8c0151216 0x236c59043e382a2) (w 0x2fbc3d584030716 0x54436082890eae 0x541c883e3126e 0x150439b4391861e))))) (q (q (q (q (w 0x18f437d8a81062a 0x1b2c3b585f10c82 0x19ec1db8be70d36 0xb0c16387e70272) (w 0x15e456686d90eee 0x2d4c48988111402 0x229c482891711d6 0x2d7c31b44299216)) (q (w 0xe4421481510756 0xc3e2e68015061e 0x241c1c8c3ab17dd 0x10a63608757128e) (w 0x10a4241cf9511e1 0x241c4a586c10eae 0x2822187c015061e 0xa0c06444bb8962))) (q (q (w 0x29b403e855f108e 0x1b6437588a71216 0x32636087571022 0xc41c580a5059d) (w 0x53c0648105030e 0x12ec41188a71216 0x11e40c640c98af2 0x204436c80c90e6e)) (q (w 0x38a064c9131212 0x148c14144e78b6a 0x139c279c38b02e2 0x5448380c91226) (w 0x1f461240c9861e 0x11e623c8b9489cf 0x13fe06481d7061d 0xe4636087570721)))) (q (q (q (w 0x5406484ff128e 0x83c03e82888193 0x5447e89131f22 0x2422107c0c9061e) (w 0x13fe48b8b531726 0x83c064830f03ae 0x150e1ad8b928a3b 0x252c4a3893d11e2)) (q (w 0x147606480150a3a 0xf4a040c081122d 0x14f44118547814a 0x2d4c5a5854b8716) (w 0x1474107808111d6 0xf4a040c30f0192 0x204144820f80fa 0x251a040c51d061e))) (q (q (w 0x151c414454d8a7a 0xd6c5a5838b0a9a 0x2044a5894711e2 0x5418780c90a3a) (w 0x1d5c46a40818012 0x24dc71882db0d82 0xb3c1c540c9802a 0x24ec1f18916861f)) (q (w 0x1c24654826287c7 0x2db467981f30f4e 0x5444858911085e 0x1d5c2e682db113e) (w 0x146448241f38d82 0x205c1f18b1703e6 0x5421480810192 0x80c087819683e7)))))) (q (q (q (q (q (w 0xb1c60586cd0daa 0x9945a5842f0586 0x23ac5a989111402 0x1cec3ab890b122e) (w 0x227c36086ff0272 0x133a1f1c817162e 0xf8c0a88289012a 0x1bfc3ab8139113e)) (q (w 0x2c5c4088bcd0d82 0x120c4a543e3902e 0x7cc3608757120e 0x120c1f1845e8907) (w 0x3240f986c10eae 0x244a064c0810b9a 0x11e459841f38a32 0x13541ec838b057a))) (q (q (w 0x324040801503e6 0x4142488b1c87c7 0x1ccc6f78623165a 0xd4c1b183670786) (w 0x8342018303029e 0x1f2c488890b0516 0x1b043ab8bef0af2 0xf8c0f9891709e6)) (q (w 0x20600a80810192 0xc0e2df85c10c89 0xe2c15e820f1661 0x7cc04081510806) (w 0x10a4064801507c6 0x2c0904081802a 0x13c313855f09b2 0x152c27f404f814a)))) (q (q (q (w 0x23ac5a989131696 0x2040648015122e 0x7cc0eb80c883e7 0x7ce0548a8483af) (w 0x41441480a50c4d 0x2d2c1af853d0716 0x252c4a388f106b6 0x32404081d7120e)) (q (w 0xb3a00ac009002a 0x167a040c213033e 0x1e7a064c4930ad6 0x293a0cfc3610da6) (w 0xd941b0820519fe 0x1d54517879e83af 0x108438781d71916 0xeac08481bb0cba))) (q (q (w 0xb940cf836a83af 0x1d442b7880a841f 0x2a5c75142cf90d2 0xca42ca43e385aa) (w 0x24c49788af0e0e 0x3ba435d43298132 0xeac33d8cf31016 0xb3459782b70566)) (q (w 0x1b0452d87570652 0xf6a214c5790ff2 0x12844e444798df6 0x10a6214849a8907) (w 0x31c2249c4b50d9d 0x16c439b80d10cfa 0x1b2c36987070c1a 0x24c04683a70fb2))))) (q (q (q (q (w 0xd8c1b384a50956 0x27240188b5b102e 0xb1c18d44cf82e2 0xa6a26ac3a7074a) (w 0xb9a26cc205008e 0xb0c163808f012a 0x139a279c77514da 0xbac3ae44e78922)) (q (w 0x245c16789088a33 0xe2c4058f40859f 0x1b6c15883531d46 0x1d443608803159a) (w 0x244a2a3c5570a3b 0x152e48289090f62 0x3afc0a1880b08e1 0x1d443608acd0db6))) (q (q (w 0xb3e2a38557059e 0x3dbc1c5859d1ff5 0x16d42bc879507fa 0x35c462b895887fb) (w 0x1fe422f88d50466 0xff42bc874d0f2a 0x54167896d076a 0x3144ca42cf8aae)) (q (w 0x30ba062c557059e 0x173471386c70f6e 0x1f9c33d89091216 0x28bc5c689170af2) (w 0x18e448289091b52 0xed600f8110859f 0x2021fec51511fd 0x1bfc1f1818f020a)))) (q (q (q (w 0x109c23f87790eae 0xfbc1f383fd0aaa 0x118c7b78213027a 0x1e540cf8c8a87c7) (w 0x75c1da43e78e9a 0xe2c04c8c6515be 0xeac0a6814907c6 0x24ec4ac897b05b6)) (q (w 0x16d42e6896b119a 0xed63608a5b065e 0x17e53d805f0d25 0x110c16a83e907ad) (w 0x197c02f8059015a 0x1bbc09e83fd0aaa 0x16d462284031ede 0x7c0cb820487c7))) (q (q (w 0x52450182cd0442 0x2646328adf029a 0xcbc2e6842905b6 0x29b20cbc6c114b6) (w 0x1c1c5638429803e 0x2d1467b82ed0652 0xeac2ca8cf31562 0x24bc4578935049a)) (q (w 0x65e2bc874d032e 0x15542138fd900bd 0x4f41f783fd125a 0x100c7b7821307c6) (w 0x18e41da81970716 0x1ddc00a80c50b6a 0x3ed2062c2cf1022 0x245c480887d05d2)))))))) (q (q (q (q (q (q (q (w 0x92c2418728832f 0x2c3c558822706aa 0xba43ba83ab1916 0x233448b890112b2) (w 0x8cc22f863912d6 0xb3e06285790e9a 0x23d445183670e51 0x3e546458cf30c9a)) (q (w 0xf7c62942ed8cf6 0x11643c185c30b7a 0x7c0a681490006 0x2b7c24d82cd06f2) (w 0x120c176809918ca 0x1fe43ca874d171a 0x296c40687db0af2 0x13c420b85950d82))) (q (q (w 0x173422f8233059e 0x1d3431c80150a6e 0xa5a001c0c50af2 0x26415e81a1136e) (w 0x24ec4ac897f15ea 0x116456f40c58716 0x52415e896312ee 0x2cc41668379029a)) (q (w 0x26416d8c65171a 0x1e543608a5b0b9a 0x133c49b42978af2 0xa5e14b892f115e) (w 0x25344aa8e450061 0x31417c8297116e 0xc2da80e30716 0x24040c1897e818b)))) (q (q (q (w 0x9941638a62852f 0x23ac2a58b8d1402 0x229c48289091226 0x15e43ca874d1216) (w 0x1c1c24d8202859f 0x43c11086cb0e1a 0xd7c52883a7074a 0x3e440788a0104ca)) (q (w 0x24dc462896311fa 0x203451b85790e9a 0x16fc2e08b8681e3 0x17345c880f08407) (w 0xf3c17484d485db 0x3cb447789030b1e 0x1d34176892f115e 0x3c44068a370af2))) (q (q (w 0x135413242ed8b9a 0x2d2c50082e906bf 0x22dc4a688f314c2 0xa5c16780f105da) (w 0x15e4406874d146e 0xe2e68003018a 0x291c4c8810514f9 0x3161d581430ade)) (q (w 0x3c64af88c10925 0x1e8a001c0090005 0x1342da88d31156 0x30ac3d14297802a) (w 0xf9419f8bbf020a 0x210c45c85ff03ea 0xba451b8901009a 0x245c14b8901101a))))) (q (q (q (q (w 0x81214bc5b5002a 0x24c36886c90e22 0x22e445581d4859f 0x200a176c8d3009a) (w 0x2b1a167cb31059e 0xd9c1b182cf1e3a 0x16d417642cf849a 0xf7e00183b5802a)) (q (w 0x276c137867f19d9 0x27245008265138a 0x229c48488eb16a6 0xd6c0bd43e38b9a) (w 0x1d5c1ef83e300de 0x16d431c82970d82 0xc2da8f6b0006 0x22ec3f082248007))) (q (q (w 0xa0bdcbcb07fe 0xe00a84f70012 0x13b41768f6116fd 0x1c7456f4297809a) (w 0xea41998ec887bf 0xf8e2bc874d0286 0xe2c04c82bd0e49 0xbe017838a87cb)) (q (w 0x2312201c10f031d 0x1cda20bc1cd13da 0x12d202aca6d00aa 0x15602a810f021a) (w 0xe2c210810918c9 0xac41a98ea30822 0x217467e85951916 0x5340a4887d0a5a)))) (q (q (q (w 0x245c49d82db0286 0x15e43a6896b119a 0x155c2bd851c85b7 0x2dca208c0150006) (w 0x148c09989610b52 0x10442bc87e70e9a 0xc216dc00305b6 0x24ec4bf84118132)) (q (w 0xc2221c96b119a 0x242c45389131e8e 0x117e3838cf688b3 0x1d340c783290e6d) (w 0xca640886d90af2 0x2b7a231cb191f6d 0x25dc64582cf003e 0xb340a482bd12c6))) (q (q (w 0xca4231818d165e 0x38c1c5844308b2 0x1d3436c8a5b05b6 0x17342bc88110d82) (w 0x5427b85b5065e 0xa5c1da80e38012 0x1af2071c01501c6 0x3afc60d813707c6)) (q (w 0x2b3436c8b5319ca 0x38c00180151022 0x146448241378ea2 0x1b545368737114e) (w 0x16040b6c16d142e 0x4dc31b852d19ca 0x38c00180150a6e 0x1d441dd8196826f)))))) (q (q (q (q (q (w 0xd6c192816c832f 0x8cc0cb86370306 0x1b043a686db11aa 0x5429b81370af2) (w 0x5427b80e30006 0xc2c0678764826f 0x3ed453e88f51146 0x3afc113814307c6)) (q (w 0x1b643a88acd1006 0x5b636086db1022 0x16d448b8b5302f5 0x4dc00a86370982) (w 0x294a0bdc0e30006 0x1d442918ce50b02 0xc31b817b05d2 0x160439e419781c6))) (q (q (w 0x5ec0cb852d19ca 0xe07180030c6e 0x38e7c8835b0305 0x4dc2da80031ed5) (w 0xe004801509ee 0xea00aca8714ad 0xd4c5b141378572 0x132420389270d6a)) (q (w 0x1c1c49f86ca82f7 0x4941a7418382a2 0xfbc54181f51672 0x1f440687ad0072) (w 0x109c605877c8073 0xa2c682848f007e 0xfd20cbc07d08da 0x2d2c1af42cf9af2)))) (q (q (q (w 0x23e41748a0106b6 0x1d344b8895b117a 0xb6e4068a370af2 0x1aea194cb81120d) (w 0x544227435f8a12 0x18b21dac94b1d86 0x1cfc51e8a5f0a8a 0x110e1d5874d0e9e)) (q (w 0x44e4898113121d 0x129c259444f922e 0x98c18a878d0c52 0x1cac3af86c70f3e) (w 0x118e396872f0e62 0xbbc23fc32f09e1 0x17b433380d708c6 0x28bc3f387db19e6))) (q (q (w 0x15e440686390eae 0x1b0433d88111572 0x24444878db3089e 0x113e48588a7122e) (w 0x25ac326820f0ccd 0x18ac30d420f919a 0x1a0c1b544638496 0x23344b5820f033e)) (q (w 0x199c16f8df8841f 0x4241ed449386a6 0x1b2c39487650e0e 0x31c249868306d6) (w 0x25ac1458e6f0f46 0xac440687db119a 0x2b1a249c32f044e 0x5340a482e503f2))))) (q (q (q (q (w 0xe2c57a8e2d161e 0x12ce4bd88cd12d6 0x83c49d804d0925 0x89c40687db065e) (w 0x83e2ca83ab159a 0x53436584790e51 0x83c480847106aa 0x89c23184b30516)) (q (w 0x28bc3fc86db162e 0x16541da8acd0db2 0x15e42d786c1102e 0x23344ba897b1022) (w 0x113c1d5863912d6 0xd9c1af420f8006 0x2b343fc856b06c6 0xeac2bc85950b4e))) (q (q (w 0xc06180838a86bf 0x3a9a1afc8c106bd 0x5a1dac6ef0de6 0x2c3c0a6814903a2) (w 0xd7c1da838b1c5a 0x1aec31085c104e2 0x1fe4158836306ce 0x4c2bc8595159a)) (q (w 0xed61d586390076 0x23d445185ed0389 0xd8c1b3864d11f2 0x1fe42b5856706b6) (w 0x169c566835f0fce 0xed433d83ab0af2 0x113c31c820f0cf6 0x1f4c367420f8006)))) (q (q (q (w 0xed65ec862306bf 0x25d44bd897f1646 0x1fe43e5896b119a 0x17dc4bb44718af2) (w 0x25c42f68f3288f3 0x159c13884790776 0x33cc2d386bb0ad6 0x322c11384710cf6)) (q (w 0x1f9c3fc83ab0b2a 0x113c10785790e9a 0x13e40e2420f8006 0x17b432682271896) (w 0x2c5c566880b19e6 0x2ae43a687e70ff2 0x15e440b83ab0b2a 0x25344ac89510cf6))) (q (q (w 0x2a344a98909116e 0x186a0e2c003041e 0x21f2107c24b04e2 0x1fc0c6424b91b6) (w 0x42408389d70842 0x77c365872907b6 0x6441468a3887b7 0x3a6c70d85e50c42)) (q (w 0x236c418444f8562 0xd841ed44718a7a 0xeb41b543db844e 0x5b443e832f0286) (w 0xa2c1ed885d0a5a 0x1b6c58b820f0966 0x2b3411386d90e9a 0x15e42d786c1102e))))))) (q (q (q (q (q (q (w 0x25ec1d585951022 0x25ac4668975122e 0x50e31c81c50006 0x1cb435d862b0e09) (w 0xd9c29682ef0ea2 0x229c485828306b6 0x33cc33380d714f2 0x2ae43a687f90fb6)) (q (w 0x24446d98579101a 0x179434c416d8cf6 0x2b341b48a0e841f 0x7140a1816d0756) (w 0x190c2e841438006 0x312c34085b10bd2 0x16bc65e8e4b17b2 0x1f04113897b0c46))) (q (q (w 0x16545668aa90f5e 0x245c4bf83ab101e 0x5b64b588cd12ea 0x95658c8f0904a9) (w 0x12fc12a88c50c61 0xd4c11386c10db6 0x1704566836306b6 0x1aec138880b08aa)) (q (w 0x19ec1d585790ff2 0x3cca12ac59502da 0x16bc55c85ed09f2 0x4cc12a862312e2) (w 0xda435d845504e2 0x1f9c3fc822706c6 0x15e42ca8acd1016 0x5b408983ab0cf6)))) (q (q (q (w 0x44e0018143038a 0x1d920a1c1090825 0x1cdc57780cf05ca 0x7160fd8a0c82db) (w 0xd3a12ac9d10919 0x47c01d42718dde 0xb1c16182e68507 0xe2a173c775011e)) (q (w 0x2841c5420d841a 0xdae1d581ee8143 0x211a1d6c6d90319 0x258429685a91d52) (w 0xb2420e44798af2 0x11e471886231ae6 0x38645c081eb15a6 0x2444483890f122e))) (q (q (w 0x12e223cc5790f96 0x360460585490ac2 0x645e6808f085e 0x1cdc40886d9031a) (w 0x11d623a87e28927 0x245423a80391225 0x24145c089090a3e 0x634082807d0926)) (q (w 0x204436c84790e6e 0x245c48789071222 0xe60898003114e 0x9c4009827d0715) (w 0x46c29181eb0076 0xd4c1b18369109a 0x22cc49f8595159a 0x5440a681491296))))) (q (q (q (q (w 0xe41d581ef0756 0x12f423a40398006 0x1b3419d42718982 0x714365427d86ba) (w 0x9f408786fb0eb6 0x24220a5c14f0296 0x42c4238b810a46 0x9941dc814b0e6e)) (q (w 0x241c4758b5319e6 0x242c4538917121e 0x15e43a6880d146e 0x71608980390006) (w 0x9f672f81511f2d 0x643be840f11e1 0xccc0e880cf0086 0x2bbc5a2818d1c5a))) (q (q (w 0x48c13e82c50e6e 0x7141d58c8b19ca 0x1d3411988110db2 0x44c27b80390af2) (w 0x183467f82628073 0x1d34679808d0da2 0x170435d41138af2 0x2a409b41c58b86)) (q (w 0x2401c42638076 0x9f628d84d08073 0x2aac3a8870b02e5 0x2aac3a887fa82e7) (w 0xc8c5e081810e9e 0x1a3466d86a706a6 0x181c0b9838a8303 0x604059863b183e)))) (q (q (q (w 0x376440f8c330392 0x2f3c310841b0562 0x14a42fd8be107d2 0x69448840b38072) (w 0x31544118907120a 0x1e8422987570562 0x29c42fe89bb07da 0x1abc059849109ae)) (q (w 0x49435340b38072 0xfe4158863b0d1a 0x1abc2fd8c330836 0x2cc13e80b30072) (w 0xb3439240b38072 0x258c0df412594b6 0x1efc7188937118a 0xa2400c82e682e7))) (q (q (w 0x24f44aa88f309e6 0x242445b894d125a 0x80e70a82028303 0xeac2028f051869) (w 0x2fba1aec49f1226 0x24147e383ab0886 0x1efc1ae83f9926e 0x2fbc339838a86bb)) (q (w 0x24f44aa83ab080a 0xf3a207c909125a 0x218c4884443858e 0x16d451344758bca) (w 0x2aa41f2847508f3 0x15742cf87a10f36 0x242c45389071226 0x2c42028f0487cb)))))) (q (q (q (q (q (w 0x28bc4dd40b1928e 0x2c41d58bef0eaa 0xfe449540b187ca 0x2c6207835d0162) (w 0x1b6c48282e90c59 0x1efc0b986c1093e 0x4ec47e41739b46 0x241a09dce311226)) (q (w 0x2d7c037435d937a 0xd540c143e582a2 0x2b3416382c3021e 0x23c45af877509e6) (w 0x80c1d583e51166 0xeac1f2418386ba 0x4ec1ae81831256 0x2cc058818102e6))) (q (q (w 0x5ce7ee89048163 0x1efc0b983c908b5 0x60e1ab84428303 0x26f2101c0950805) (w 0xb644a241818302 0x24fc45980390d2a 0x2c40c08907128e 0xb644a941818166)) (q (w 0xb1e45b894d12aa 0x2cc05881811212 0xbda058c0390d2a 0x3a7c4f440b386de) (w 0x247471941818c0e 0xb540c042f78c0e 0x1d1a0c0c12f05ee 0xe4e1c982f79846)))) (q (q (q (w 0x67c1e4c5291099 0x5340a481f887cb 0x1244250818087f3 0x20a426881808807) (w 0x101608e86b08303 0x309409e81671c31 0x2bc04481c90206 0x4bc29484030302)) (q (w 0x22cc1f241678072 0x1a5c3cf4181927e 0x26dc0c68adf03fe 0x604645874d0dea) (w 0xadc159819b0f42 0xe2c04c824d15ca 0x9428d840502ce 0x24fc4598943065e))) (q (q (w 0x251448383ab1256 0x2e0401c80b10d5e 0x2e043df89c88163 0x2422058c0b102cf) (w 0x2c605881eb06d6 0x241c47880f30791 0x60605880391702 0x23c37d838d1915)) (q (w 0x1b045ca82890e9a 0x24f40f588f30af2 0x242445b894d125a 0x492058c0b10302) (w 0x300c3bc862f0562 0x2a4c58d8c330922 0x289c1c586031606 0x17ec2da85db07de))))) (q (q (q (q (w 0x289c1c58f470303 0x17ec482890b0b6a 0x1dca0cdc4f70072 0x289c7b7847507de) (w 0x329c39287d486d7 0x242c1b5838b057a 0x155c2aa436b914e 0x17941fe805b0082)) (q (w 0x3dbc53d805f0d26 0x3d1c1c58213144e 0x24442da836b00fa 0x66c0b98913120a) (w 0x10605884f70162 0x17044af83df1b11 0xe2c04c81810b7a 0x16d45818a2703ea))) (q (q (w 0x16e01c80410bf6 0x1c6c0c0c2b10c5d 0x7d41c5824d0337 0x16d449a8b03144e) (w 0x36a1b5c5fb0756 0xe3664582b106a6 0x10401c805b06d5 0xdae663850a80b7)) (q (w 0x25b46b887510259 0x1f402f412d8aae 0x5744b68a290aaa 0x365c08288790562) (w 0x1e4c40483ab018a 0x31610986010816 0x1f453d805f0479 0xff4062812d14d2)))) (q (q (q (w 0x84c2648f6f07de 0x17e01c86010b6a 0x3162ab896d06d5 0x4b66638f550a15) (w 0x102c11b8d3d164d 0xa140f6802a847b 0x139429c846b0c6a 0x57405f80590aaa)) (q (w 0x16002803d00ca 0x75a015c3fd0bc5 0x7d44fa8059820e 0x1420f85550056) (w 0xfc0ae852910b2 0x2c94062812d047a 0x3d0c1d58ae50562 0x173419788c512c6))) (q (q (w 0xe430085b50c06 0x16c02f838b0132 0x273a002c0b10082 0x17c1c58005093e) (w 0x16c02080b10bca 0x2e5c37a83e6800b 0x2b9402c82b70566 0x8f442c83ab007e)) (q (w 0xcbc46289631e86 0x3992015c0990b9a 0x273c2df81250f42 0x264015849f057a) (w 0x16d4513838b0a52 0x1040588039000a 0xe4449b400580b6 0x13dc020805b000a))))))))) (q (q (q (q (q (q (q (q (w 0x17940c840058162 0x365c12d81f51a76 0xb54454891113a6 0x6ec756402b8992) (w 0x14a4404884703ea 0xadc4888db3013a 0x126c6328725020a 0x208c015838b1e8e)) (q (w 0x18e434a871f0906 0x1eb436088a71216 0xae01c890f101a 0xf5a020ca9d0a15) (w 0x1dfc4e982d5004e 0xc9c29d40599062 0x1b42aa817d02f2 0x21d202dc43f02ba))) (q (q (w 0x16a020c0410ade 0x1641f680af0392 0x10202dc77f0a36 0x146c02d80590112) (w 0x8407840418072 0x372c2f285d50322 0x124424c8c07001a 0x81c21f89c90b4e)) (q (w 0x52440488a103ea 0x29b40c68105029a 0x1eb440886d90992 0xb540e34059901a) (w 0x89c0cf405b89a2 0x16bc2ca8c8b08c6 0x20cc416881b102a 0x21244cf803d00b6)))) (q (q (q (w 0x120c58b805900fa 0x15e43a68795102e 0x132429484e30082 0x146c1f6871f0056) (w 0xe405880050a4a 0x166522818c8083 0x44456f895f13ad 0x261c404801303ea)) (q (w 0x41415b82b3059a 0x1d3452d814d0292 0x1b0424d8c651662 0x1041c580990af2) (w 0x14015832f0e3e 0x5cc4e4402b8162 0x16e1b988ac8083 0xfc411583131e65))) (q (q (w 0x322c2b384630cca 0x16bc4ea81910b2a 0x1f6c2bc874d12ee 0x7d42d38b91101a) (w 0x414203880909b6 0x132438f837914da 0xb2c383872680bf 0x322c23181ef044e)) (q (w 0x25dc2d783ab0b2a 0x2e442bc874d118a 0xa2c02f80950906 0x10412c8817162e) (w 0x17e05880050056 0x258c42c810913ad 0x2cc415e82b70566 0x26424d8c65059a))))) (q (q (q (q (w 0x296c02f838b0a52 0xe42bc86c10e9a 0xf6a015c02b0082 0x165464585af08c6) (w 0xa2c29489351096 0x15e43a688af125e 0x18e440886d9120a 0x2b7c17283f88083)) (q (w 0xeac49a8b0f00bf 0x2414598818d0566 0x1b0452d88110db2 0x205c58b80410716) (w 0x22601c892f1266 0x2ac45a282e508bd 0x24c1d58595051e 0x24cc020838b0112))) (q (q (w 0x2c5c4578905125e 0xd2a020c039102e 0x19ac16f83871f52 0x634082840709b6) (w 0x1f6c40886d914da 0x5243be4089901a 0x6c1d5860503de 0xfc49a85af0112)) (q (w 0x24cc14584c91162 0x1c7c49b88af120a 0x77c2098736818b 0xd941d283a713ae) (w 0x2d6c4258093011a 0xe2c294803102e2 0x24bc0588039018a 0x24142bc874d115e)))) (q (q (q (w 0x140158041126e 0x11e2002c0b109ee 0x604572402b8bf6 0xe2c7228953049a) (w 0x242401c83ab0056 0x32a424a402b800a 0x1a0434188630c8a 0x1e5c51386bb0bca)) (q (w 0x253445b89530b6a 0x2aa43a78a5f125a 0x24241d58bef0ea6 0x106002802b12aa) (w 0x391415e8a0312a5 0x1d344db80410716 0xac4aa83ab17de 0x1652015c0051212))) (q (q (w 0xf6c6924041871a 0x253445b89090516 0x17c75040c58c72 0x118c062838b1c8a) (w 0x89c4a98a8d02da 0x22dc1d585951916 0x24242bc874d129a 0x1b6c52d88110db2)) (q (w 0xa9202fc9510d82 0xd4c12286791b7a 0x322c1ce86bb0562 0x1f43cb83ab0b2a) (w 0x13244a98a8d0112 0x17c4aa84110716 0x1d34496894d116e 0x2c5c48485790ff2)))))) (q (q (q (q (q (w 0x140158951102e 0x1605884f70072 0x120c41184610c5d 0x102015c039120a) (w 0xe4020c5790e9a 0x9a4401402b8056 0x10cc0fd8def1902 0xc2451c86190322)) (q (w 0x196469786210bca 0xb5430383d71d3e 0x17e268890b0516 0x319415b80970b05) (w 0x3d1c0fe85a31232 0x24446d9805f0716 0x241447584831046 0x18e434a88a7121e))) (q (q (w 0x17e28d880d0f5a 0x89c044c3550e51 0x165464585af08c6 0x20c4416881b1066) (w 0xa0204bc5790e9a 0x9a404440c592be 0x322c55881c5044e 0x3142ba83ab0b2a)) (q (w 0x25c16a83d70c42 0x1d3431c806f05d2 0x22614585790ff2 0x10e41d585671fc5) (w 0x2ac204bc96f12be 0x1bec04b80f1849a 0xb3403782e900aa 0x126c6328099029a)))) (q (q (q (w 0x14dc24180890716 0x1ddc2bc87f90e9a 0x17c3608a5b1022 0x149428d83ed0892) (w 0x1d24294884a80ab 0x17c02a88ef0113 0xe40158817162e 0x258a015c0050162)) (q (w 0x1562bc87750342 0x80c17386970319 0x1ba02fc8110db2 0xac17c4097800a) (w 0x9a40a48016820f 0x2d7c198835706aa 0x1541d58c8b1562 0x15e43a688c512c6))) (q (q (w 0x1b6410186c10db6 0x230202ac2e91022 0x4460e781d3160e 0x1560838b9100a9) (w 0x2412083c02b012e 0xe404b81070112 0x15602a806e8113 0xed204bcbd906bd)) (q (w 0x41e28285950306 0x24144578937052a 0x1bc02a8933125e 0x1562bc87cb0e9a) (w 0x224096c4f70161 0x14a44f88f72829b 0x5b60ed852682bb 0x5ce2e6851b0f79))))) (q (q (q (q (w 0x5b60268c2b02d9 0x140c4e88b650a69 0x3daa0bccaa516fe 0x321c5ef417d8b6a) (w 0x343a0e3c4c51c36 0x5aa0e9c48f1a22 0x13ec59184e10ad6 0xe747a2866b0712)) (q (w 0x1f6c3fc82e90b5e 0x54449f8149101a 0x15e43e586230fa6 0x5ae5c089428293) (w 0x57465581b70b4d 0x1bec2e183170d96 0x16bc13582510cce 0x1eb45af82e91dda))) (q (q (w 0x1cdc085880d0fb6 0x29b400e8a8282bb 0x20343d6810f0402 0x75e27b8e5e836f) (w 0x29626280a50555 0x7be17283af161d 0xfd20fdc40d07e9 0x8f6087810d0a02)) (q (w 0x24c17582e306e1 0x203451b8a6d067e 0x96e27b832884a3 0x11c13484210e2d) (w 0x43c0c385a314b2 0x12468a4047821a 0x244a024c08f031a 0x23e48388231a92)))) (q (q (q (w 0x223440c8d491131 0xa9615f879c8503 0x2c32155c7f31f05 0xafe499893b0cf6) (w 0xb2e4458b911131 0xa9648382a51045 0x5ca16ac9bd11e1 0x2b6407742e78a4a)) (q (w 0x3be44388951512 0x141a17cc4f71119 0x76c0f043138846 0x786103838a83b7) (w 0xe2a103c2110715 0x8541c540a98152 0x2ae14580aa8423 0xe2a10ac2a70715))) (q (q (w 0xb4c1c542a7855a 0xabe157838a855b 0xe2a12fc25f0715 0xa8c1c542138426) (w 0xa86150838a8547 0xe2a053c0a70715 0x82c1c5429f853e 0xb46168838a8417)) (q (w 0xe2a14ec29d0715 0xa2c10d42d39532 0xc9e4d0838a8437 0xe2a1afcb130715) (w 0x34741c5436b8e86 0xe1e6ad838a86f3 0xe2a1c4cd690715 0x353c1c5438d9822))))))) (q (q (q (q (q (q (w 0xed64f4838a875f 0xe2a1e4cd970715 0xa2c64e43d79b8e 0xf7e684838a87b7) (w 0xe2a1f2cd670715 0x289c1c543e794f6 0xfe6705838a87e3 0xe2a1fecee10715)) (q (w 0xa2c79d44039f4e 0x101e686838a880b 0xe2a205cca10715 0xa2c242440f933e) (w 0x107e6c6838a8827 0xe2a219c9c70715 0x2ecc1c544399482 0x110e683838a887f))) (q (q (w 0xe2a224caf30715 0x29741c5445b95ee 0x11863b6838a88bf 0xe2a23acbb10715) (w 0x2c441c544799dfa 0x1256703838a890b 0x3c8a24cc6910715 0x3b6c1c5428b8516)) (q (w 0x12ce734838a893f 0xe2a104c2090715 0x358c1c544b999de 0x1326286838a897b) (w 0xe2a267cd130715 0x87c1c543eb87d6 0x1346355838a843f 0xe2a09fc13f0715)))) (q (q (q (w 0x1bbc1c540338066 0x135e474838a89ab 0xe2a1bbc3770715 0x1dec1c5423b8476) (w 0x1396390838a89b7 0xe2a276cb2b0715 0xf441c544f1966a 0x396072838a87a3)) (q (w 0xe2a030c0610715 0xbcc1c542b5856a 0x296052838a85e7 0xe2a040c0810715) (w 0x16c1c541f383e6 0x5ee0bd838a80b7 0xe2a0cbc1970715 0x13c1c544fb9bba))) (q (q (w 0x74e0e9838a809f 0xe2a1ecc3d90715 0x24566426384c6 0xcbc4438f8d0756) (w 0xac4153438b8072 0x140e0fa82ae8a03 0x14262e185bd0ccd 0x142e1ac8529108d)) (q (w 0x223a286cb191131 0x145644c82e185c2 0x22644478e651115 0x146e155888e8a33) (w 0x2d1c4a3451d8162 0x143444345279632 0x29609480a48a1b 0xae484802b110d))))) (q (q (q (q (w 0xc6a11cc239111d 0xe9c1d28221039a 0x1cec5668c5f14a2 0x20343ed85090d82) (w 0x19bc50a41cd85d2 0xeac3ab873b0db6 0x2274117847e8443 0xc6e03e82e6845f)) (q (w 0xe9e4848089110d 0x1714447447f932a 0x14e62ae8a9e8a6b 0x211a194c3291211) (w 0x299229dc3590a66 0xe411c45458aae 0xb2c4474239865e 0x127e24f890c8597))) (q (q (w 0x91441181a91125 0x244c484839d1cce 0x1f2c197890f1222 0x1f222a3c49f0af2) (w 0x1dfc3c981cb020e 0x15e43e5874d1492 0x215404b884e820f 0x188c07985950452)) (q (w 0x1f2c3a680c50306 0x1f6c17485090af2 0x3ac2948111101a 0x151c1748509020e) (w 0x8e440687db093e 0x13e466940eb809a 0x8a402f866b0856 0x25544968a8d1fe6)))) (q (q (q (w 0x1541f188b70f2e 0x14dc40b8b17065e 0x20343ed82e90a12 0x11fc062847f0596) (w 0x6a457f405581d6 0x23c1ae805f96da 0x36cc48889131212 0x205c58b85790f2a)) (q (w 0x5240ae408f80aa 0x3ae0b58111065e 0x4ec075862d1279 0x1b0436d832f018a) (w 0x145404782e900aa 0x15428e8055011e 0xb6c4ba40558012 0x3ae1db8dee811f))) (q (q (w 0x200c1aa82c31901 0x2db402580eb159a 0x24444898183073a 0x1d34485890f1b66) (w 0x41e40b8b170af2 0x4ca09dc59b12e1 0xe456c414981e6 0x16bc290808e82bb)) (q (w 0xeac599408f865e 0x57429981488397 0x1f6c062808f0cce 0x41c1748055101a) (w 0x23e01c80ee80ab 0x294202ac00900a9 0x2c3c0fe8f290786 0x122448240ef85d2)))))) (q (q (q (q (q (w 0x109c23b849100fa 0x2db4653837d07de 0x244448981fd15fa 0x15e43e5890f1b66) (w 0x20343d686c114b6 0x41e02a8817162e 0x41c02a8b1912ed 0x3c617480f08293)) (q (w 0x41c07880090291 0x3ef4423405580aa 0x221c1d389a502e6 0x1b0437f80550b6a) (w 0xc7c641079212 0xe2e681cd065e 0x21640d485891029 0x30fc4d281730f52))) (q (q (w 0x8a629981328293 0x16d423f83fb020d 0x41e02a88870072 0x221c08385210071) (w 0xb0c19884c6820f 0x24b43c883ab09e6 0x1b6c0a688b712aa 0x1f6c17485090d82)) (q (w 0x15e43ca8519101a 0x5241ab835506b6 0x15e43ca85b5065e 0x17340e68359018a) (w 0x31602a81070006 0x3140e683590451 0x1542e681070006 0x73c20b40038012)))) (q (q (q (w 0x188c1dc824080ab 0x142414a8976818b 0x91c40687db05d2 0x1b0436d810705d2) (w 0x298a001c0090006 0x1a5427e85a704ba 0x242c453890909fe 0xb2420e8750820f)) (q (w 0x41c48b8a0104ca 0x24442bc874d0306 0x14ec29e4149865e 0x41c48988db1046) (w 0xcbc2bc874d0306 0x52434a84fd0ea2 0xc489890b114e 0x902083c8871222))) (q (q (w 0x15e41aa83b90f96 0x2d2c15e817116b6 0x128c30a847a8293 0x22e0c48f150116) (w 0x322a083c009020d 0xcbc2bc874d01c6 0x53600480e3820e 0x444553863f1391)) (q (w 0x1fe40e285950d2a 0xd541a183ab0af2 0xc0a683ab159a 0xc163810701e6) (w 0x240a68695020e 0xb62088c0e30a66 0x71442b8859107e 0x1fe408883ab01e6))))) (q (q (q (q (w 0x41c07186950af2 0x17e2001c0090006 0xacc4f540e398a2 0x56462f41078492) (w 0x60462f41119392 0x296c07789dc829b 0x3be1ac86c10e76 0x4c20acc039045d)) (q (w 0x1fe36086ff00fe 0x108437d82eb0da9 0x1b2c3dc8e910402 0xedc1dc8be703be) (w 0x1eb42bc874d0796 0x1fc2858131901a 0xac05288231d96 0x1d3431c832f110e))) (q (q (w 0xc0ac86950af2 0x36cc488890b114e 0x27dc32b402b921e 0x91451c86210d6e) (w 0x317c1588da108ea 0x15e43ca874d0796 0x9146d084748303 0x6262ca8ab10562)) (q (w 0xc197802b05d2 0xedc3e2402b82b2 0x15e43a683cb18be 0x3aba0e6c80d0f5a) (w 0x7341aa820186ae 0x36cc48781fd020e 0x18e4453890b1222 0x1eb43608a5b0006)))) (q (q (q (w 0x3bc1104229901a 0x8a407880ef92de 0x1b040ac86950056 0x1fc098402b8012) (w 0x13340e088231d96 0xc31c83cb0ea2 0x242c45385790e9a 0x14ec01c86951222)) (q (w 0x221c01c8db3121e 0x624047402b8056 0xac1748003065e 0x23e004880d0fb6) (w 0xac07880ef0465 0x1b042bc874d065e 0x96c015c009011e 0x3be05e8c82811f))) (q (q (w 0x208a047c08f1211 0x14b40e085810106 0xc1e58751099a 0xe42bc874d0056) (w 0x23c44380390a76 0xfbc6498cb88107 0x23e4e882550916 0x3c619780390ad9)) (q (w 0xac29484f71105 0x322c1d5833302a2 0x3c404185790e9a 0x2e0417c41598106) (w 0xac0ac888f0313 0xae01584f682b3 0x54401584f510dd 0xeac0798c8b0666)))))))) (q (q (q (q (q (q (w 0x15e43a6800307c6 0x14cc41e402b8106 0x564078802b01e6 0x2e044a2402b8106) (w 0x24015408392a6 0x134c0948ec48057 0x3ce29681ae81e3 0xe2c01581110005)) (q (w 0x208c2568a628223 0x4a44e485a71006 0xd4c1ab80db0562 0x229c48589090222) (w 0x446015838b0006 0x4420acc43b0915 0xe2c01580030082 0x53400140418012))) (q (q (w 0x142c088c38b0056 0x1fbc229414d8716 0x370c2fe868b07da 0xe2c0a6811106a6) (w 0x24020802b0006 0xd4c3368dc28083 0x10420985b50222 0xe2c197802b0006)) (q (w 0x14841c540038012 0xb8444340038006 0xc04447402b9132 0xe40018885113a) (w 0x446001806e8083 0x22120a6c17d0081 0x22141ec8003052e 0xc01c8041029a)))) (q (q (q (w 0x6be44488f0829b 0x6a41448261128d 0x88c04b422180fa 0x25e31185950a0a) (w 0x20343e587ad036a 0x23e447d8d590af2 0x228c47a88fd11e6 0x171a114c00311d6)) (q (w 0x6a45d3848b0562 0x399c12284271046 0x36cc311839d16da 0x2444489890f1212) (w 0x205c58b85790f96 0x122c6358870845f 0x534486843b064e 0x138c66742338d5e))) (q (q (w 0x2284110823989de 0x6344388105027a 0x1f40d480a714da 0x1b0437f80290466) (w 0x8860a68229045e 0x225c54480970b25 0x225443f8891111e 0x1eb411782211132)) (q (w 0x25e2bc880d0f96 0x25c0a6869505f9 0x1e7441142218006 0x1212114c2b106ee) (w 0x8a4483422f89b6 0x8a648889131212 0x8ce4a28e671051 0x31543a98aa919c2))))) (q (q (q (q (w 0x2bc430a8b9c848f 0x251c718855d08e6 0x91e29a824712ee 0x16c468d81bb0d51) (w 0xd4c1ba84510ac2 0x27ec5ae8b9d095e 0x1e5c0f5882b0756 0x255445b894d127a)) (q (w 0xddc29a8229048e 0xdac01f822f0562 0xa427b8973078a 0x8840a680970b6e) (w 0x91e1e288a88453 0x22d45248fc30021 0x29c0d4807d03e6 0x13dc29a8247078a))) (q (q (w 0xa411481a9014e 0x25e0a680970442 0x4440f9c21312d1 0x12c40424221812e) (w 0x21600188fd1042 0x23cc04281a905cd 0x216001814d012e 0x8840a6c4f707b1)) (q (w 0x2160048097010a 0x268a04bc003097d 0xeac65e8fe50a8a 0x221c44b88990b26) (w 0x21429080850072 0x7545aa8bea810b 0x22d41eb88a903b2 0x1f427b820d078a)))) (q (q (q (w 0x3eb46a14221814e 0x212114c8990bce 0xb9407d40858012 0x187c1c78629086e) (w 0x11d207dc4631472 0x5446d080fb048a 0xeac16282270562 0x6d436d8b1718aa)) (q (w 0x1b0440b807f0e9a 0x228c4758d590af2 0xc47c88fb11ea 0x75c16240fb8072) (w 0x11b4052882101f6 0xc47d88eb010a 0xe207dc003110a 0x214001888516d6))) (q (q (w 0x227413180fb81f6 0x13041a641b58072 0x227444381b5111e 0x24340dac0850072) (w 0x75c25b815883af 0x20220acc0850d5e 0x8341eb81d50b92 0x1f407d86af009a)) (q (w 0x3bc059800e83af 0x75c48683e9096e 0x2140da805b02b2 0xf141eb405b81f6) (w 0x16c01c804104e2 0x8ba020c0fb010a 0x214207800d017a 0x8841e2836a82b3)))))) (q (q (q (w 0x104014812f02b2 0x10607d808500b6 0x1040a680fb03e6 0x23f2020c00901f6) (w 0xc47581b31632 0xe4286405b8082 0x3ee0048041010b 0x20620a6c4910fa1)) (q (w 0x14b47f2838111b6 0x6ac37041598072 0x2274020815910be 0xe42bc874d110e) (w 0x221409b889c82b3 0x3ec0ac888f0006 0x2b9c40c41378072 0x1d3444381370146))) (w 0x564447803b0af2 0x221444e80fb0082 0x28e00480390006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1523767),(2,8265069188811980013599),(4,33),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,69521278336062067315662890),(11,247603725516224686323537100806),(13,517972787932028935),(17,7261360160768999016160686343028808),(18,121510666289266),(19,1941675),(20,136903090692231),(21,8855446081556365705246),(23,614091105789413929957291081774),(24,34155843964615892427595790),(25,9150517408498549981230),(26,55315034689386229911437448),(28,16644522015),(29,1035928528602734689),(32,13893058606),(35,2150190451166623591223145204506647),(36,827030388608137522873677111307),(38,14698537099),(39,69823509795514958935629870),(40,1288112508703596558),(41,8523219946076536823834),(42,166042362306595),(43,409845160357314579),(44,18136064199188913963876366),(45,131955288391862),(47,896331155703845123050869235758),(48,61057284817148273964965934),(49,9150621008333282263137),(51,62870636653077122505597064),(52,936862535705043083),(53,1121499123901980838),(55,12214755382),(60,508965587872505898),(63,3948044602131592912907),(64,571990564692568877030691463214),(65,123159932911648),(66,1117024661465849888),(68,67707446794710361238143007),(69,911224825362320089969479507985),(71,108207753141029769126404134),(72,74962256289203565623631904),(75,15101018294),(77,9150666050926625734753),(78,58830448975883),(80,79724190687278),(81,136354878578874),(82,1085481321864765486),(83,113809051181102),(84,113809051148334),(85,648596970684858415),(88,8265123243002826063903),(89,136901480063123),(90,614090802672497257324189319199),(92,74962293196215708481609896),(93,1008926173768138800),(94,132503030833198),(96,102815948431406),(97,8892172917275247042606),(98,61146921975065359761607173854265212962),(100,1585320400450592800),(101,752164366870962246),(109,9187564043223495475315),(113,2434166482744992814041768730624034),(114,72845123255674644926128174),(116,1121523314097201198),(117,30225396254376791973888010),(119,9187564032779745599534),(120,1085491215993020462),(121,1085491215523250209),(123,7859114700806605160595),(127,3367551376800415157656411500290138221190660130),(128,60149737269758787654810196241998233606),(131,11142315362309238022189),(136,12483739763),(137,2454419164255842100553733996929030),(138,1085460978416574510),(140,515043508537341656271311437958),(146,130869909538296972857040910),(147,1116993323035729950),(148,132503030603822),(149,792727004046802990),(150,8265069188807349501983),(151,1121528810648805490),(152,10962544725294303616868050512486034117740149858314),(153,15100739608),(156,10551947481160811274251),(157,1080990362124550243),(159,1116995521522630702),(160,34156102444244794721402912),(161,14942015839136175546378),(163,114860719424477891580616733),(164,34156139360230597164548128),(165,1900385024037485898950414461840225947151402556483904462875),(166,932323193627697223),(169,109412029908202684592807978),(172,9150670551779085074464),(174,136351925051507),(175,12766074691113890070554),(178,119857237680263),(179,1080983771161567264),(180,1022417732740636786),(181,1035947767908540448),(182,1040451924338589830),(183,11437526324480443850790),(184,62126165450784),(185,1121523314701435022),(186,1085462629361762350),(188,74962293187205209953534102),(189,313096003208785472704590351965197655924782),(190,1117024664487059571),(192,338961285112032583974941793194117469421600),(193,1441214006856851488),(194,596755109056619385512457076768),(196,62678672605214),(197,16710352920),(198,1288047087694594062),(199,1288047087694561294),(200,517972787999858726),(202,1116992773347549288),(203,296760621745591695352356175137253368127494),(205,616566985867417162180337123360),(206,1121522765348094066),(207,58488060295680909584238072413102014489),(208,1855545175393820704),(209,10201727009),(210,3948040130970779901969),(211,16107331696),(212,113809185431598),(213,1441218405171699737),(214,130872971697813208642543630),(215,1008926175512674336),(216,6125859696912937899834266526113839),(217,12214255649),(219,36574175471404191230189575),(220,131956496031856),(221,15089589791725851959306),(223,156546506101198065766588267816342144671770),(226,25502195772),(227,8892312542059513118865),(229,11806997150253478838302),(230,163354147403327258089368422175683916349472),(233,69520872489714884996612142),(234,91819019944070),(236,98416089710726),(237,9150666051473898553478),(239,14905419600110310195234),(240,100616656707630),(241,1532018),(242,99515601338502),(245,8265123232001669980187),(247,517972784979550255),(248,1657386792527863825),(252,255045873156951779398740230154),(253,1468231208118312966),(256,3991996744684384869592982976155753736374108194),(257,10551893424771143294983),(258,10847144912192706764806),(259,100616522227758),(260,842252847998574622),(261,127004935774254),(263,206723823378548),(264,127004801294382),(265,127005875298350),(266,96768433111086),(268,108203325485551235583762470),(269,1035920284480225327),(270,1035927981128999046),(271,9150620991289979502638),(273,1612345298024603689),(274,69823804902845401987997718),(276,13577884581333757124638),(280,13356478596660484194346),(281,13577785502141418053722),(283,1080984316354281584),(284,542280304800434412935956930592),(285,8892366574258851520558),(286,193140409412957761349448032266),(287,9150666051479267647654),(288,61146921975065661993044060364001869858),(289,8892371075658583056529),(293,1117016412377776156),(296,156547669236452464418905822690118446866454),(297,10994520702001000833034),(299,10994736881380184383498),(300,8855473096551423549472),(302,62128917127200),(303,102815813951534),(306,1441218405239021600),(312,9150670554529072275598),(313,8121114728),(316,117270269065073420851757088),(317,279804675603033005058632851490),(318,136905372606609),(319,11437499269896189689875),(320,106394327545106638072709150),(321,1035928529743585377),(325,936862535235231791),(334,97318256042030),(335,97318255845422),(336,97317987409966),(337,94019452526638),(338,4422025850816177266108562237939744),(339,96768164479022),(340,136355885195379),(341,72543814300120747335745566),(342,132503030800430),(343,93469629595694),(346,1085458779393286190),(348,113811735560327),(351,916150590958427589092915658802),(357,1080987069695918110),(358,166029410197518),(359,2028434100774579986650773856731142),(360,97318121644078),(361,932347939015188526),(362,8043600124601229033504),(371,136904701501582),(374,1040455773435060407),(375,11289668611578937106450),(376,8043708243432174264352),(377,1040432131384459310),(379,173179591680032),(385,202317723639856),(386,819754100241612915),(387,1080966175620202543),(391,1040432129304018990),(393,74962256266686115296993308),(394,66528171884636),(397,136904701501455),(400,282280554316432099319497441312),(402,123698749366295),(404,1008926175781142560),(411,1080943079164477470),(417,136905304703000),(431,93469830922286),(437,657603620183785518),(440,264949393471234821048244518918),(444,1040428282355720238),(445,1630365194696343594),(446,11142914386688873906190),(447,136351858475160),(448,30789479956497),(451,842264400186425390),(452,1085466478121435166),(454,792727003308638254),(456,1040432126820311072),(457,29319808703324588679102490),(458,9150566911256583331915),(462,517976086736068650),(470,1932061834408574990),(471,100617260425262),(472,1787947744971800582),(473,544998783004925981),(474,810744701494034478),(477,544998784414605372),(482,113811735601266),(483,25234964581),(484,96768164454446),(488,130872344544542949781004310),(489,127008694198414),(490,1859771),(493,9187564044321865908271),(495,1085460978416599086),(496,1805998431794724936),(498,96767157788718),(499,1040432130646196270),(501,8486434621845811585070),(504,1044962122311065646),(506,1468216364308684806),(507,9150666024535728586782),(508,8080516174183534911534),(509,1121523315976560841),(510,842268247806033966),(513,74962256293718160435380270),(514,1035930730914537519),(515,932356186828791854),(516,136905372606671),(517,1085468126920122414),(520,34155844108738227463258143),(521,9187564043226314096687),(522,1085497268072366281),(524,8523413689381267243055),(525,1121528813870252208),(527,1121523315976249390),(528,1823976541990764550),(529,123708950945945),(530,128103306305670),(532,175657979733983239),(536,16926990841650492131688462),(537,127008760717358),(540,6752310065730753216558),(543,8597218666330316947502),(544,12322888955435275247623),(545,6899911046514189877294),(548,810742502202130478),(549,2332742054721878788405404268511246),(550,827016489835519112375316299790),(551,4888617850064992232106215659151407),(555,113813212414094),(556,72543150073137538500132895),(557,6973711529760827613230),(558,83571004670009),(559,1040432131183132718),(560,1080966727187955758),(561,1630361895557357613),(563,481935193209544730),(568,69521536369801617593532447),(572,1085494515199189038),(574,544998784078979163),(576,1121528813870080169),(577,53331615809553),(579,30224916589484681816432654),(585,282282671080404618486969786394),(586,1040432681274720302),(587,123705326968862),(588,72844680538322124657705006),(589,355810211233259546),(590,508960090314367008),(595,299611716231585561064742584337),(596,9774940824157369249809953751065154881345405730826),(601,842269897073451054),(602,1841990940500246534),(604,7637758284318683316270),(605,1855545175393435665),(606,657605269786050590),(607,15100985398),(611,2028377149487147582856308617043978),(612,1085466478256726062),(615,1040455770146414638),(616,61057026490673648194641966),(618,824250549150687278),(619,842267148361449518),(620,50184320121860138040179832348880232454),(624,1522266157712302098),(626,9187564043226314006574),(627,7711383090885768241178),(628,132505043869831),(629,981898530502271091),(630,8707705471039519727662),(632,842258895312527390),(635,1794162),(637,7600851283172352196654),(638,297140067983796383705364447264),(640,91268994965550),(641,93468018196519),(643,1117024659453141020),(644,203417369485362),(646,1080966168304680990),(648,113648177709826064484073502),(653,8855446081557707882526),(659,8855418972538098941983),(661,554663030772336848386302378015),(662,132506251927705),(663,157240565883023),(664,1824012830304206920),(668,75264524642039040473260064),(670,62126165319697),(673,544997683828809760),(676,1558295504352788506),(679,1085497266527494176),(684,1747451636638908488),(692,15052993577442286829597),(699,981893580485443699),(700,413),(704,1013393482733314071),(707,11806997156854105505824),(709,63778184716348),(710,8265069139327850340378),(712,111834788980404120722473010),(713,3959881760),(714,3959816224),(718,193520556802080),(719,1585320401323032608),(721,463901001343385614),(723,6510313504),(728,1837523629186318408),(730,1859699),(732,131953543487632),(758,1693419988130259017),(759,98416425255046),(761,1080987065535758366),(772,109412029935226482185691215),(773,1080977165501472815),(775,1117024664419123305),(791,136905372786864),(792,277331515939561726010775109666),(795,123707272880182),(797,9187564043223227007144),(809,981876537786687603),(820,63779392602162),(836,14942272545964605792262),(839,136355885252723),(849,8892371099300633428145),(852,10201333784),(860,8855274856800871374880),(862,7600878292668978028559),(864,432),(865,17531121683048928624328710),(866,9150670554527931400392),(867,1824012831176761416),(868,411077715827796721407849408258558233034758),(869,14315123789751604543522),(871,1837523630058872904),(872,14942074387581001416719),(873,15089887040847405711394),(874,30790016974870),(876,3514655),(883,132505983885488),(888,3318043),(892,15089887040847741313058),(893,14351814606019314769930),(894,508965588275159088),(895,3547423),(896,14499591230488700059682),(899,14351832620417824284678),(902,3186983),(905,3186987),(908,3350827),(911,1035948324644380819),(914,1072086298937728802744458010638),(917,3186995),(922,79172421369905),(923,17594266632214),(925,3547447),(930,16107020318),(933,1117015867520909344),(936,12483526717),(939,3547457),(940,2957639),(944,3318099),(945,1022662088029581465168818470943),(947,80273610948638),(955,3514703),(959,1035908187906162790),(963,26391433527310),(966,53332488618016),(967,123150671282206),(969,1080944184179867760),(971,131956428611680),(974,34156102444244242884984849),(975,15054128486197920129056),(977,1116972981198831736),(978,1945599024791339022),(981,927827290380279867),(982,3449191),(983,3481959),(989,106393737249296278226206736),(991,8855419053355559501905),(992,3481963),(996,80273610948714),(999,544997684231667760),(1001,13577312604388663763017),(1005,3449203),(1007,3689560502618242146321),(1019,11807033199947459985440),(1024,1630427866859126826),(1025,4026925088),(1028,6863013045421294633075),(1029,66528171753532),(1030,420),(1031,424),(1032,428),(1033,1013423729370775712),(1035,416),(1053,75264487744095128156168307),(1056,648584874647511056),(1057,127558852821199),(1058,8043302895823727894558),(1060,927821796849270799),(1065,9150666024529219026974),(1069,1080990362527227960),(1081,8486430100651850752134),(1085,1117024656701653048),(1089,981868287690743863),(1097,8486322022506594091054),(1101,114855996346433979003273276),(1104,824241204979908742),(1108,837749804301860922),(1112,927821796849270862),(1114,981864992377716826),(1116,127008761307302),(1117,1671321),(1119,544750442739634438176733528204),(1121,481935743771099215),(1123,3221479453),(1124,119856365101171),(1125,13872496542763148877873),(1127,98968060395688),(1132,1441218403963764753),(1133,15100780689),(1135,1711434386572542012),(1136,127007485812883),(1137,9187564043223428407410),(1139,131957033541800),(1142,9150666024530091565088),(1153,74962256181103973447884832),(1158,2040012),(1164,6714970653592272502815),(1170,6863017558367844589683),(1171,69521278336081311319507059),(1172,130869909533786226404089873),(1176,123708951330966),(1180,1117005965138223182),(1184,1843404),(1195,1121523862913581171),(1198,132506654736553),(1202,1085491220020101280),(1203,1035891693687554078),(1206,121510733349021),(1212,1040445325658185842),(1216,950359589014364275),(1225,32439351377949),(1228,936862535503691847),(1229,5313139707777355350042),(1233,1080943079432912926),(1234,1080990919330226329),(1235,3449209),(1237,72846488431799449416040480),(1238,123159932805150),(1239,4543725271080200331882919317602444),(1241,100954160811876113608917006),(1242,14161666190),(1243,3383599),(1244,8265123242996786757658),(1246,53332421509152),(1252,6510215200),(1253,7600900817820719300686),(1254,7342826557262261427085032152719456),(1256,132505379938511),(1258,517972787932479526),(1263,113647919167146770964578360),(1264,14832722120),(1265,108864201736338),(1267,8855473083357954695207),(1269,11142297321521979711530),(1270,1360149213027319846),(1271,1441214006924009504),(1278,143617366974359995321851920390),(1280,66524144861216),(1283,15033565217),(1286,1396182408629731366),(1292,842273747646120104),(1294,936862535235256395),(1295,119852069642270),(1296,10551974489564368805902),(1301,26391433527334),(1303,3514721),(1305,61964384938171274156474513),(1306,481935193277063182),(1307,3449143),(1308,517973337956999210),(1309,707150362641645626),(1313,3416379),(1316,1008886590141939808),(1317,127007553347786),(1318,3481903),(1323,8486430078658799058986),(1324,463901001410535438),(1325,3547439),(1327,3416445),(1328,1117015865104793657),(1329,30226724577590380878692386),(1330,123709823328401),(1331,3383631),(1333,3416411),(1334,17594266599438),(1335,2066251526631850164238),(1338,62129588273200),(1339,3221487645),(1340,8121114680),(1343,10469851197),(1345,13208413754460270542886),(1348,63228831621150),(1349,66497856869814173953056908),(1350,1035951067315855456),(1351,8486326530504804843567),(1352,936862535705018507),(1353,1121523863920238773),(1354,8265123215508995563547),(1360,8043591158639566749851),(1361,842274297670213779),(1364,3481969),(1365,123159933321309),(1367,29922832695026112912244742),(1372,63779392733266),(1375,69519949760660094558060586),(1377,58830449360938),(1378,98967590625448),(1379,17780452830676257372643791779796344850),(1382,4026990624),(1383,7785513052),(1384,127008760782983),(1386,8523377660582100615283),(1388,136347294523422),(1389,1117024661197971568),(1390,86446239720617418101612558),(1392,1693419988063158328),(1393,136346555850807),(1394,2213825487468602064910),(1395,1441184319505956881),(1396,1666398390298755122),(1397,123709890822301),(1400,265738769112760346),(1406,13208332681418425950255),(1407,113808983597131),(1408,508965587066945553),(1409,1121528813870399654),(1412,1121523313359118505),(1413,136904298438801),(1419,3416427),(1420,62126366777376),(1421,98967590600871),(1424,113259361722383),(1425,1711429987989159996),(1426,131951059410991),(1432,2176931999320511864846),(1435,247724370401951767),(1436,3288653839),(1438,9150670557827942711496),(1443,409860004838113311),(1445,544997681010171936),(1447,486447589735653418),(1452,6715263390866586460175),(1453,62126433886240),(1457,66528037625912),(1459,53332421525578),(1460,175925618802717),(1461,136905372786895),(1462,1630365194696540234),(1467,63779258589276),(1471,127007687565462),(1472,6510305312),(1477,1085494518957400233),(1478,1585320400450560032),(1480,62128917176352),(1488,409845160357371918),(1489,481935193209561117),(1491,96768432914478),(1498,1085481321462112365),(1499,13208413754460270772294),(1501,891425033308082321392344514600),(1502,981898531509198990),(1507,7302553858654636807934968194465862),(1508,936862535504150543),(1510,3514715),(1513,12987016787981905428497),(1517,23879015370781403396653070),(1523,1842027227269890082),(1526,1040432681274703918),(1527,11806956639300933353504),(1533,15200626076826045120544),(1535,1121528813869990059),(1541,409868250168680467),(1545,74962293182698311858643142),(1547,1666430276203339874),(1555,2028471242300489109506482273075206),(1561,1121528813870252205),(1564,1711431637659377756),(1565,132506655146185),(1571,175933739171872),(1574,1378133375638200343),(1579,14020070494803673833564),(1581,9150666051479267508390),(1582,130872972157180921396854798),(1583,3758489632),(1586,355810211233259542),(1588,1657386792259280913),(1595,123155772080189),(1598,175934277034016),(1600,247605539200129040543652315146),(1601,9187564032779745624237),(1605,175925820325920),(1610,66524480462880),(1612,132506990280785),(1615,1666395090622799925),(1619,1657386792460615727),(1621,13208413748962376736809),(1623,114363101986891),(1624,1612416773058781282),(1625,123617129618051872816644128),(1628,132506722107595),(1630,62129588371516),(1635,1080966175620202523),(1637,886437913989574825051809439842),(1643,11878760480),(1644,1121528813870399686),(1645,136904768463029),(1647,931005871798895180185370263648),(1650,136351656902713),(1652,1441214006319906845),(1657,175929981050912),(1658,1711543786435682336),(1659,14315123789751940145186),(1663,14905419600110645796898),(1666,981898531508961418),(1680,1657386792527921199),(1682,136904230830104),(1683,1116958686003912803),(1689,8486484114704213336096),(1691,56826413423925238221193362),(1692,98967590600734),(1693,132506721845420),(1695,127008760971335),(1701,12322906976431257542726),(1707,56826413423925238221193367),(1708,1035927977571672118),(1714,127558852501670),(1719,932325396946477086),(1720,12987016787981905813536),(1722,13577348635934797389871),(1723,1085466478122246174),(1731,16108036281),(1733,119853277749278),(1737,9150670554526656102568),(1741,1085491219280551951),(1744,136905372336297),(1745,8855364996965891448886),(1747,927841582420713487),(1751,13208386729564038815782),(1753,1035930176594927674),(1755,9150670554525783654568),(1756,132502963716201),(1759,10551749296938616569873),(1761,1121530463808970936),(1766,100615447625752),(1775,101167352135833),(1784,1116992770998689846),(1787,6899906541816393212043),(1792,102816686727315),(1793,6936818046012461760659),(1800,409871001766641678),(1804,981886983817388059),(1805,1085497266461343889),(1807,8265123242997524987979),(1809,193520556793888),(1810,837769589873303595),(1813,1008905284121591904),(1814,481918149437284378),(1816,8855419042361449373723),(1818,1035926881885814886),(1821,72845344589573134576918664),(1822,1441214007192444960),(1825,94018513068170),(1830,8744693534779314937998),(1837,1040432681274515591),(1838,6863017558368784269427),(1839,8043618185727237677083),(1853,1085497267669303441),(1861,130875075059018910893596686),(1863,355801964828901393),(1864,891425031574052344718489354278),(1865,16175046832),(1867,1711431636585504828),(1869,1085495068646301872),(1872,11585037196439035723823),(1876,15201202598604196544537),(1878,1010267275345448851108805279782),(1879,487304290122605574901487157182466651111458),(1880,53331682918429),(1884,101167352037399),(1887,1116992773615460380),(1889,1117012562409168989),(1890,1085491219214500000),(1893,1441182120080048145),(1895,113260167282749),(1898,1121528813870096557),(1900,11878727712),(1903,1121528812259319953),(1905,539769060099315557196938428422),(1911,2914855805465093472273),(1913,828762946549137542),(1915,981863890114289680),(1916,8855419025868774957083),(1917,15089981642829000548386),(1935,12322780866295170981919),(1936,130304208887976),(1941,131955220652110),(1942,1117005969499996217),(1947,132506721951920),(1948,119853881761885),(1951,108203104088588605979025455),(1956,100063678767134),(1957,277330306866150144393750110242),(1958,981884780834897952),(1959,8855419053356230197278),(1960,981883686357368922),(1965,1085481873164558512),(1973,1117024664487215311),(1977,8043600154838469697559),(1979,66497856833785376934101137),(1980,8892371094902654230704),(1984,113259563843727),(1986,8855446081557708406826),(1987,56825417187140971892138077),(1988,1040455771018895529),(1990,136351656124446),(1993,15053083657681976754216),(2002,842273747645841542),(2004,12415631392),(2006,131951059410974),(2009,1008926168667389982),(2011,1080977167783157775),(2012,13208765039629923311714),(2013,109413689344166),(2016,828762947891314822),(2023,66498484090639526938230929),(2024,111230030769504917283151920),(2025,9150670557827942850768),(2027,932356183070220359),(2034,136349642858526),(2035,1116993324847669278),(2041,109416642148230388211515466),(2042,126454307012669),(2045,8855446063958139985952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c452d83a501fd 0x226415e86c116b6 0x934448887f0b9a 0x109c40040fb912e) (w 0x9341ff8a4b0362 0x272452d8b170922 0x221c44b86c1102e 0x3fe01c80a30082)) (q (w 0x3ec07f8159111d 0x221c00180a30082 0x386a051c0090072 0x1f7c41085950562) (w 0x23d44518a390c42 0xe4a07dc8f90366 0x13dc1d588f11cbe 0x38940d988eb01f6))) (q (q (w 0x3ee00188fb0082 0x23c207fc5b50825 0x3ec07f84f70a72 0xc0d988eb0082) (w 0x12fc47940fb8146 0x221402d800301f6 0x1484051405b8006 0x31c049837081f7)) (q (w 0x22a40188223073a 0x242c488890f1b66 0x2d6c188880d0f5a 0x15458c804102e2) (w 0x143402086c114b6 0x28c01482370082 0x14c207fc04d00b6 0x1f4c25281df0d02)))) (q (q (q (w 0x88c2ae8249159e 0x188c6538b5b0622 0x36cc35c8907073a 0x242c4888913121e) (w 0x296c3d6852700aa 0x1b044068ffb0f96 0x3fc01580410af2 0x13dc29383288057)) (q (w 0x104286802b0082 0x31618880c48057 0x5fa07fc04d046d 0xe8c055855700e6) (w 0x243400580df0b3a 0x38c456e81eb17de 0x4140b68ad516fe 0x1d340c6818f027a))) (q (q (w 0x1c8c4db86d9145e 0x5cc0fa807d06fa 0xa42da83fb1172 0x16c01580410146) (w 0xb9c04f88a880e7 0x242427b82a512f2 0x28c02d80291222 0x1ce02080730056)) (q (w 0xffc17384e70515 0x1cc58c80408157 0x13471880aa80e7 0x1e4a055c0a30082) (w 0x1cc4aa80ab034e 0xac051805b0052 0x2407d80410a1a 0x41409e82388057))))) (q (q (q (q (w 0x332c03e8a6d031a 0x22a43ef8823098a 0x242c48789091b66 0xac02d8029114e) (w 0x1eb440886d9009a 0x1ce02080a3101a 0xd4c76f821b1249 0x1f243ef8c8b1066)) (q (w 0x16c014895f1182 0x15e43a6804d0056 0x42055c0a30082 0xac45da401195ce) (w 0x1dfc00885951472 0x4612685790e9a 0x1f432b82b11661 0x16bc51c8ccb0c42))) (q (q (w 0x3ee126880d0f5a 0x38b436884290e0d 0xeac67f8ac719ee 0x22f44ad81ef0b2a) (w 0x102400880c701f6 0xa403980ab049a 0x104051802b00b6 0x2ed44144011809a)) (q (w 0x2d1c5738a390562 0x20c1268d330b2a 0xac2bc874d0652 0x28c5b580410022) (w 0x1e8471140118056 0x12dc03488231252 0x241c1e288a9121a 0xa4453890b1212)))) (q (q (q (w 0x28c008804109ee 0x2b92026c05b0056 0x320c41482b1010e 0x22d47a8824d00d2) (w 0x1ce25b83e9128a 0x20e3e480691335 0x1f41588f5b0915 0x20c126805915e2)) (q (w 0x26ba02cc3ab096e 0x1a40f385290782 0x386445a807300da 0xeac02c813d02a2) (w 0x1341e2890d096e 0x16c01484f7025e 0x4401580410146 0x13665c848a8023))) (q (q (w 0x28e431084090a9d 0x93444a80a30056 0x444438041112e 0xaec03e8ae480b3) (w 0x1a421e88190916 0xf1448689d10ece 0xbdc75082df033a 0x16427b83ab111a)) (q (w 0x16c0148897049a 0x221c051802b0082 0x28c5b58011111e 0x4605185210056) (w 0x42015c3ab0641 0x4b444240118012 0x221404488f28083 0xb2a02cc0110006)))))) (q (q (q (q (q (w 0x16602c8011000a 0x10600880030081 0x16402080110009 0x50427b89ac8083) (w 0x226444788970756 0x4402088871116 0x1a941f8404180b2 0x16e62e87a480b3)) (q (w 0x1a602080030c6d 0x6440fa871f1011 0x225444e85e7112e 0x4403480391132) (w 0x225444e806902f6 0x1ce01c88990022 0x37340d588db10bd 0x1f2c634881900e6))) (q (q (w 0x22642bc85e70e9a 0x225444e88871116 0x1a401c80110082 0x102034c0410a42) (w 0x3f942c940738a42 0x28e03484f68107 0x299442f81ab0265 0x221c008802511b6)) (q (w 0x31a440c86c10eae 0x226440785e71552 0x10401c889d1116 0x1cc05180690022) (w 0x22540398038804b 0x1a60428025804a 0x1ce0088459110d 0x2c840398b310395)))) (q (q (q (w 0x940208b0b164a 0x4403485790e9a 0xea4208885e80d3 0xaf45ad83030f56) (w 0x1a4183805500e6 0x444078aa9149a 0x125c40c4025804a 0x1ce1b4885880d3)) (q (w 0x221444c8391110d 0x21601280390006 0x1d4204bc0970081 0x3972051c0411616) (w 0xac42dc8c5f06a6 0x84c008808109f6 0x2c02055c025012e 0x241441189110592))) (q (q (w 0x2fbc05183ab0022 0x21404b85790e9a 0x2c2c05540a3804a 0x14c7188cc709ee) (w 0x21404b8041004a 0x3a2a012c0a31132 0x22647db83071616 0x21405180110d82)) (q (w 0xd3a012c041004a 0x92020c117040e 0x135415a40258012 0x2163638cfe80a7) (w 0x165467983ab11be 0x35dc71d88ba812f 0xec01b8117006a 0x2274012852d111e))))) (q (q (q (q (w 0xd60018039110a 0x1c407380dd02ed 0x2b1413b8439097a 0x85415383c906da) (w 0x227426a812917da 0xc01c88850486 0x2e3404b4037804a 0x15e4517874d0ff2)) (q (w 0x221c44e80371022 0x44445889110fe 0xe401a852d111e 0xc0154037804a) (w 0x93401c8891110e 0x221c01b8897005e 0xc01c8885006a 0x20c443402b804a))) (q (q (w 0x20a015c02b0072 0xe4443802b037a 0x128401c878e8057 0x222c012852d111e) (w 0xe401588190022 0xac7f28c8a8057 0xe444385790e9a 0x7640b484328057)) (q (w 0x2041c48f810792 0x46c179830f08be 0x221410980250022 0x14c01d402f8006) (w 0xd424b888e806b 0x15c42f685b0806b 0x22540ae83b30ae6 0xb04369880d134e)))) (q (q (q (w 0x22147f280351032 0xd8c40180250006 0x2b341b3889110fe 0xe444e88870752) (w 0x13dc0a3888c806b 0x29ac52f8035112e 0xe444388171486 0x4a47d48bec806b)) (q (w 0xc442802f004a 0x217c01a88870752 0x264a017c0390056 0x217c443802f1fca) (w 0x169a017c0390056 0x125c4478b8d0ad2 0xaec15988190da6 0x200c517836306ce))) (q (q (w 0x21fc44e8811159a 0x222c44383a91122 0x2b347f280110072 0x221c015885f0752) (w 0xae0048039005e 0x2c4479808909ed 0x160088003000a 0x1600285210055)) (q (w 0x322c2318223033d 0x224443f88971512 0x1ebc2bc87950e9a 0x205c58b8189101e) (w 0x2254008888b110e 0x140158529107a 0xbc290888e805f 0xfc2017c02b000a))))))) (q (q (q (q (q (q (w 0x942fd81110b6a 0x2c0c0fa819a806b 0xeac44b85b5049a 0xac0178025006a) (w 0x85201ac005110e 0x238c109838917fe 0x13dc29c888c806f 0x35dc20d84d3111e)) (q (w 0x9341d58eef1032 0xd444b88e3006e 0x1444288871116 0x940088003005e) (w 0x2922001c0090056 0xe1400140058076 0x960f180028023 0x2b82015c39d12e9))) (q (q (w 0x23ec4bd860f15c6 0x25fa017c5790fce 0x1e5c51c402b8056 0x1ab4001403592a2) (w 0x2f4c35b81f0806f 0x1e5439a88331006 0x254a01cc5790f96 0xbd40014035806a)) (q (w 0x1c617d800280a7 0xa040c3bd0005 0x584001408382c6 0x25e0ad80028113) (w 0xa051c39f0005 0xe8400140ab82ae 0x39e00882568163 0x94a07dc01105dd)))) (q (q (q (w 0x440aa41118022 0x4b61cc8002822f 0xa060c0c10005 0xe6c001412f84be) (w 0x4de17f80028267 0xa0a0c3970005 0x4451d4147877e 0x556551800282a3)) (q (w 0x1b0a0abc2d30005 0xe1c00141598022 0x5764f1800282b7 0xa0b0cd570005) (w 0x4462641639a6e 0x5b66b2800282d3 0x32020b9ca190005 0x380c001417b8022))) (q (q (w 0x66e1ea80028313 0xa0cecdf70005 0x4477141a787f2 0x6c61fe80028357) (w 0xa0d9c4050005 0x272c00141b59c02 0x75e22180028397 0xa0f1c4810005)) (q (w 0x118400141e788b6 0x7be584800283d7 0xa035c06b0005 0x12cc00141f38932) (w 0x8261048002841b 0x27f2110c3eb0005 0x30c00142278022 0x87e10f80028187))))) (q (q (q (q (w 0x12a209fc13f0005 0xcc001422f8022 0x8de26b80028067 0xa11cc23b0005) (w 0x13c4001423b89da 0xe7d280028487 0x11a080c0110201 0x440a540478022)) (q (w 0x4600880ea8297 0x19aa075c35f0891 0x43406780d11ab2 0x9361bd897a848f) (w 0xcda129c0a90571 0x1bfc03e80a1031a 0x311c09540a18d82 0x2862bc874d0142))) (q (q (w 0x4ae1b981e100d5 0x199212aca611599 0x25d212bcd591be2 0x143d1425b9a4e) (w 0x232432982a6800b 0x99447e425f800e 0x283447c42618776 0x3bdc62b42638432)) (q (w 0x250c311847c84ef 0x6a415381f50432 0xa263fc84bb04ee 0xa241588a01157d) (w 0x15e4017802b15b6 0xd401b880f0f5e 0x2b6a144c009048a 0xa2e01780150c46)))) (q (q (q (w 0xa2601b82450512 0xb7c0d4850304c5 0xe8c25d80b104ee 0x1cec3ab826115b6) (w 0x1ebc2bc87f90d82 0x24017821f101e 0x9dc33d8cde84ef 0x9de10f85790fce)) (q (w 0x2c416f81a1057d 0x15e41308adb0746 0x20343ed86c10eae 0x9dc004802f043e) (w 0xa2413b802f139a 0x68601b880f0f82 0x2aba13bc4011a09 0x4e46058183062e))) (q (q (w 0x25644798255036e 0x1b0437f875712a2 0xa566d182d48513 0x93449d839512f5) (w 0xa5e1228f84849b 0x34120d0c1a10049 0x5ac03e85af1f72 0x1ebc36086ff031a)) (q (w 0x2b6442242a5901e 0xad411082a4856b 0xad605181a0854b 0xdc01782a515b5) (w 0xad401981a1027a 0x23ba152c009004a 0xad647c88f102a6 0x25c44a38153126d)))))) (q (q (q (q (q (w 0xb0650088848573 0x9a4162c26b0799 0x43c021824702b2 0xa541458737031a) (w 0x1d5c37f87db0556 0x4f401b86c1101a 0x2401282a50342 0x317c59c8a828517)) (q (w 0x1f46828a6107de 0x203c37f87af031a 0x223c09e80370d82 0x684110895112b2) (w 0x686004828b12aa 0x337c16182890201 0x1f9c3e083cf0272 0x298460587570dfe))) (q (q (w 0x1b042bc880f036e 0x255447989531c3e 0x24b449e895112b2 0xa2c44781a10012) (w 0x3ac40d541a1806e 0x20a4066810f0962 0x1f40d4818d14da 0x914025842703a6)) (q (w 0x25142d7839d16da 0x1bfc47889471286 0x2e0440787c10d82 0x8f43d98bc68097) (w 0x6a465741ab8df6 0xa0454484910c32 0x22547d988970e8a 0x203c3e085790f2a)))) (q (q (q (w 0x12e01280370096 0x4420dbcc0b0201 0x1f4c13485590e26 0xe7431186fd0ace) (w 0x25140648d710092 0x24ac49f89471286 0x1f2c3ca86c10dfe 0x32640887770af2)) (q (w 0x8a134cf2b14ad 0xc5c340817b0bd6 0x12c0b3402384d6 0x2e44495404b806e) (w 0x12e004804a82cf 0x1f459185410319 0x109c21a81d30022 0x255401a8ff3048a))) (q (q (w 0x223c0128953129a 0x15e43fc86ff127a 0x25540c1880f0f82 0x23cc01b86c10eae) (w 0x4427e417b8096 0x302c0808a8d1f0a 0x24b470f81390406 0x1bfc3e0818302f6)) (q (w 0x254c360880f0eae 0x255447981a10d2a 0x24f445b894d111e 0x12e00480370096) (w 0x2f9c2f686cf0f19 0x99433d88d9094e 0x24fc4a188291402 0x1b043ab894b1166))))) (q (q (q (q (w 0x2b820bdc5790fce 0xac40d0cd3b0bca 0x15e43f3835b1402 0x2bfc56141d38472) (w 0x96c4bd8245137a 0x5ec0e9813f0066 0x10fc69d417b814a 0x5ec02542898472)) (q (w 0x9401b8f4d006e 0x604294888282f7 0x2e040c0c943128a 0x3d34025817b006e) (w 0x920bdc025006e 0x298450082b10342 0x1f9c479823912b2 0xd6469241a18af2))) (q (q (w 0x94546807f0262 0x1d5c76581a10d2a 0x22dc4a9882b0d82 0x23cc4478951129a) (w 0x12c052863902f6 0x29602580a5140e 0x16bc3cf8cab17cd 0x24fc4a1894504ca)) (q (w 0x23c4495894b1166 0x15e43ca86c10eae 0x402098c80f0f5e 0x230c101813909be) (w 0x3b0c49d897b04b6 0x1f0436086ff03a6 0x4420bdc131101e 0x1e7c2c5826b0e32)))) (q (q (q (w 0x23bc6f882b50272 0x4c40bd88f511f6 0x15e43ca86c10dfe 0x32ca088c80f0f82) (w 0x222c544879f1956 0x21fc4488895113a 0x1e540258111110a 0xdc40787af0af2)) (q (w 0x124a088c025014a 0x5640a983b70296 0x2804101813904de 0x302c37f873b0f82) (w 0x387c360880f14c2 0x24b44a9895904aa 0x25444a688b7127a 0xdc08888f3111e))) (q (q (w 0x6044784111814a 0x6da098cb81004a 0x2a3409c82031c3e 0x223c49e892d12a6) (w 0x1bfc3e0813111e6 0x44401286c1101e 0x24052804b006e 0x2961f780ca8097)) (q (w 0xc52031c25300c5 0x1cb41f085630c52 0x17b426e84df01f6 0x19ec6798ab90cce) (w 0x1f9c3608757065e 0x254440687db0af2 0x2a344a9893d129a 0xdc03189590012)))))))) (q (q (q (q (q (q (q (w 0x59c0f540638096 0xfbc14185768197 0x203c3d785af176e 0x96404d800703d6) (w 0x10bc02481b68223 0x1bfc088893b04b6 0x1f0440887770d82 0x26c00981eb101e)) (q (w 0x3ce46b840138196 0x1e541558013126a 0x4e00481eb0af2 0xebc12f82ad02e5) (w 0x30e01d80498186 0x32e04b80ab03c9 0x25ec0a98245043d 0x1f044ba894b1276))) (q (q (w 0xdc00980c3101e 0x3842009c0630096 0x4e4080809507e6 0x387c49680091816) (w 0x254449e8953151a 0x1bfc3e08013111e 0xdc03186c1101e 0x2941574013804a)) (q (w 0x6a42138245091e 0x16bc1198b6d073a 0x200a031c943128a 0x16c413d85eb17ce) (w 0x2d9c0fa84dd0baa 0xdbc21383ef00d6 0x12ac224848b091a 0x6a40d88491094a)))) (q (q (q (w 0x3ce401c878d19ea 0x4ac460896f12be 0x1ebc3fc86c10eae 0x1f2c40787c100c6) (w 0x65a01cc1eb0af2 0xfbc00d814510c2 0x6744ea8a6d0e6e 0x3bcc11b81f5020a)) (q (w 0xdbc059806b0696 0x6a40d8844902e6 0x256014812b015e 0x10d421684ab0045) (w 0x26f41ce8cbd1872 0x15e43fc855d16da 0x16bc40787c10f5e 0x17040f8882c8047))) (q (q (w 0x1f2c23680950046 0x203c3e080630af2 0xe40f585790f96 0x9ec1208c5e8047) (w 0x30e467a83b90d02 0x15744de8623197a 0xe401188bd12b6 0x1f2c3fc87c100c6)) (q (w 0x1b042bc880f0eae 0x6c2011c1eb0d2a 0x17c2cf40638352 0x225454482811b16) (w 0xe401187950f82 0x8e0f58579101e 0xe61f484b701dd 0x29c48684b71521))))) (q (q (q (q (w 0x134658848c80bf 0xa402f88b4814b 0x243401c8f50815f 0x2be09580af0166) (w 0x2ba061c5af0149 0x4c00480231702 0x42011c0370096 0xb2429e88030446)) (q (w 0x7ac01a880f0f5e 0x254c546807f129a 0x17c524401192a2 0xe471540358052) (w 0x4ac01a80b3121a 0x254c04a882b0022 0x8c4478951127a 0x12c00980370012))) (q (q (w 0xaac5c080c88023 0x11aa011c011006e 0x132c31980750dce 0x22d4059890d001e) (w 0x20a4094820d088e 0x124095892b0906 0x110408040359702 0x8a01cc42f0b5e)) (q (w 0x12c0098037006a 0x4e401c40138022 0x203c36c87770f82 0x387c49688111816) (w 0x223c4a8893d12a6 0xdc00880090026 0x3d242884011804a 0x2a42008bbc8027)))) (q (q (q (w 0x23e454189008047 0x22541ce8896806b 0x250c1ce89448097 0xd6c2388ff480bf) (w 0x203c3d780350432 0x7d42808a00806b 0x445de83ef006a 0x15e43a6802b04c2)) (q (w 0xd6122802f157e 0x63c5d083130b01 0xbc55f803500fa 0x6e402f88110db2) (w 0x6e402582450022 0xdc0088245046e 0x195a011c0370046 0x1304138829f004e))) (q (q (w 0x52011c0110046 0x9140dc802f0c46 0x8dc01b80110046 0x36dc11a82a6806b) (w 0x3dc34740759a76 0xd4c1d18071065a 0x200c5628e4301ea 0xac415687f7079e)) (q (w 0x15e43a6812f0182 0x3c40e1819480ff 0x1d42f2813f1f02 0xd403f80111a76) (w 0xd601180c1046e 0xae202fc05f128d 0x91401780150c46 0x223200ac80f0f82)))))) (q (q (q (q (q (w 0x225444b888b02a6 0x2a653b8ebe812b 0x1d343fb83cf0a5a 0xb40ae40af8af2) (w 0x2bc158807507ca 0x8c01a8007002a 0x5600880370182 0x1fdc1e784230151)) (q (w 0x98c0fa82150562 0xe8c05882df0b22 0x87c008802f04c2 0x1b0439d85790e9a) (w 0x20343ed880f0f5e 0x18244784023802a 0x8541588a0111f2 0x164415f826303ea))) (q (q (w 0x9841d180b105be 0x1f043ed8023005e 0x20343a6873b0f5e 0xdc2bc86c1101e) (w 0x1ba011c015043e 0xb614482b11402 0x5600a821f0046 0x1b52011c2c11139)) (q (w 0x225a01acce50b02 0x5401240759e9e 0x23ec55f88fc802b 0x2be19287368153) (w 0x52025c04b1131 0xe7441840b38146 0x23f2064c8351066 0x3be48088fb0776)))) (q (q (q (w 0x224a009c0131139 0xfda07ac22104ee 0x3d403e81a9031a 0xcc01688110db2) (w 0xdc0598015027a 0x4405784be805b 0x1f9c0098015027a 0x14b40b240138af2)) (q (w 0x1af41568581043a 0x1f41ef82af174e 0x4f40088737031a 0x28d2057c8110db2) (w 0x8bc0218fd30922 0x137426f862104da 0x2a242a4861908aa 0x223450f809502be))) (q (q (w 0x224444a88971116 0x2f343e08013015e 0xdc0168811101e 0x5409e80110166) (w 0x3cc0d14013804a 0x8a200ac19301e2 0xb644a889d0412 0x4429080090025)) (q (w 0x2be29080108027 0xed40ab81e11f81 0x2b3440183530562 0x94c1d18081028e) (w 0x26d407c80ec8167 0x4740f082a30706 0x442118439036a 0x4c1298237025e))))) (q (q (q (q (w 0x11741e740f18266 0x2c400181570562 0x2cc21180f10066 0x1d5c12980110b2e) (w 0x2b12059c0130d82 0x26d40f080ed0646 0x1cdc0828439036a 0x12c5d0814500fa)) (q (w 0x4bc099823700be 0xdc12982450182 0x4c01280b30a0e 0xda46ef86a88167) (w 0x2c41d18acd06a6 0x18421e893081e3 0x55c053834701d6 0x14c09b80030972))) (q (q (w 0x94c008859701e2 0x2bc05980330026 0xa8c13840618012 0x4bc00180110872) (w 0x3eea053c01304a6 0x2f40b982710542 0x29c20580b90cb2 0x130400980371826)) (q (w 0x18603080af0022 0x14f428388db0191 0x47c0eb835316d2 0x12c00481eb0022) (w 0x29e00986c10eae 0x2ce41c8b631061 0x236c53f80391fe9 0xd4c566853d0166)))) (q (q (q (w 0x29c11b80c7036a 0x1b643bb87c10272 0x12c1348811101e 0x7ac030801100be) (w 0x240978245006e 0xf4201cc0250026 0xd241a88353020a 0x29e10381d480bf)) (q (w 0x1aa4020811b124d 0x249a020c35306d2 0x854059c207068e 0x4dc0208c5f0562) (w 0x9410f800901e2 0x442cb80370072 0x44290801300c2 0x78414e8db68073))) (q (q (w 0x17c36040418182 0x17c024800280bf 0x4bc01b80950082 0x203c3e08015048a) (w 0x4c0088039004a 0xac46c9404180c2 0x7ca024c3a31006 0x12405881370166)) (q (w 0x184020840b006e 0x4401c8025002a 0x1cda01cc0af0026 0x204436c818d0032) (w 0x1061a9885a8033 0x268a024c0a30071 0x2e9c03e81a9031a 0x204436c88030562))))))) (q (q (q (q (q (q (w 0xd44297815a80bf 0xfbc5418ff480c3 0x75402e8097080e 0xcc009825303d6) (w 0x1040c440b383ea 0x17c1d180610166 0x204436c8039027a 0xcc009880f0f5e)) (q (w 0x3f92020c0090092 0x41408d8c5f0e6e 0x4c1c689270562 0x2e60248039027a) (w 0xe405c80e110e5 0xe403082070173 0xdc02088110db2 0x29c03040418026))) (q (q (w 0x66428380ab012e 0x1b6401c8041005a 0x4c2bc87cb1022 0x2cc004805e805b) (w 0x12401c813d0972 0xb409b880f0f5e 0x3ae439b40418026 0x29e56c896680bf)) (q (w 0x81c050835300bd 0xc041892680bf 0x4f439b810500be 0x10401c81370092) (w 0x4c01682df014e 0x2e9a016c0250012 0x41403e834b18fa 0x204436c8737031a)))) (q (q (q (w 0x612020c6c10eae 0x27541f780b91fce 0x10444a889d112e 0x18401b81f5040e) (w 0xe409e88110db2 0x1240168015004a 0xe32008c0110026 0x4402981370992)) (q (w 0xe40098049005a 0x20c3bf4011815e 0x3dac00840138112 0xe6012802d8b6a) (w 0x44020c433046d 0x12d43cf40498b6a 0x251c49b81390406 0x1b642a188c512c6))) (q (q (w 0x17e01b8811145e 0x25fc49d849d1295 0x1d414b829500be 0x31c01c8245006e) (w 0x1e4414405f8092 0x141a030c735104e 0x14f403088db16d2 0x1b043ab835b1402)) (q (w 0xdc03a84bf049a 0x1f04122805f0372 0x240248039101e 0x4fc5d34039804a) (w 0x2b34401835b0562 0x51c0408b1a8093 0x141c0cc824280bf 0x3bc62d804900be))))) (q (q (q (q (w 0x66c01283a3099e 0xe600880390162 0x26045bf40498266 0x148c5c88a6080c3) (w 0x2b6c19c8ce51e5a 0x1b0439d82df00de 0x16d40088c5b03ea 0x3e0203cc02d0072)) (q (w 0xde418282af05a2 0xb403c81e90416 0x2402480390022 0xa8c5de4039804a) (w 0x16d401b83ff1172 0xab44ae40498022 0xcb4154807a80f3 0x14b4575837f1516))) (q (q (w 0x6ba03dc0f911b6 0x1f9c4ef40a1992a 0x8dc060857900fe 0x19ec2da80110866) (w 0x26f2057c03906b6 0x23cc03fc07f1932 0x44219823711e2 0x1fc4a540b38b6a)) (q (w 0x1ec05980af12b2 0x30403c8ac5025e 0x9c20a812d006e 0x4421982370072) (w 0x2e8c43340278b6a 0x221447d88ef11e2 0x252c5d1887c80f7 0x1fe44e897b1276)))) (q (q (q (w 0x124013807b015e 0x1c40204027806e 0x440138079158a 0x242da80c10072) (w 0x4146728224804f 0x130425b81791176 0xffc3518f7900de 0xce00885b50066)) (q (w 0x236c00680ad055d 0x1060a3805f0102 0x2840208c9500f5 0x16d400884330746) (w 0x4fc66b8ba68083 0x11e41d180330082 0xe405880370022 0x17bc0bc4033804e))) (q (q (w 0x1a8c7bc81570982 0x3dda020c0110866 0x3740ba80ad1d26 0xc1446784c90016) (w 0x10c2005c01108f2 0x39403e815d020a 0x17e1ad8ed9174e 0x23c447981a51041)) (q (w 0x45402f88fb11de 0x14b401a84be80bf 0x20e40d28958806b 0x17c4bd894b1276) (w 0x227201ac115006a 0x79401a8f8d14f2 0xb7c00581ed00e2 0xdc02084330282)))))) (q (q (q (q (q (w 0x16d40198011004e 0x7d410a400b8072 0x280439d82b10672 0x1ec03f835b0d82) (w 0xb7c2da80410016 0xe40138033006e 0x28c005c0250012 0x2ac04b81da804f)) (q (w 0x231c28340338022 0x10cc5d382b10066 0x4f4008818d00fa 0x1b642da80270016) (w 0xcc42f40359022 0x223444584670866 0xdc0168035112e 0x2c09e80110b6a))) (q (q (w 0xce056836a805b 0x9c00888e10719 0x4401686a30016 0x10cc01940358b6a) (w 0x20c0d381290067 0x9c016800b0112 0xe601a85b50022 0x1ec020c35b14f1)) (q (w 0x2e9c1c6813f0156 0xe401a80270016 0x24ec233887c804f 0x1ec500897b1296) (w 0x2ac04b803280bf 0x9c158812900be 0xb42da80350072 0x24005813d0022)))) (q (q (q (w 0x5600a8a068017 0x2fb2005c00b0049 0x84c201823f1f12 0x9e008800b0336) (w 0x16d45c581730871 0x9c10980c1025e 0x26aa016c0110016 0x177456c864f0c96)) (q (w 0x4141a9819b14de 0x4a422f8495002a 0x7cc03e813f0562 0x84c01683e7042a) (w 0x94008800b004e 0x1a8406f832c8017 0x2b142ed80710a2e 0x4b406085b5083e))) (q (q (w 0x3b200ac0110016 0x1764353832b0a1e 0x107c5628071002a 0x304008800b0b6a) (w 0x16d435085da802b 0xcb4289800b0022 0x4b4038801501b2 0x442da841f158a)) (q (w 0x176a00ac00b0182 0x3b428780279b0e 0xb42898026805b 0x2b1403880150646) (w 0x30400885b5083e 0x26cc42540158016 0x1ddc14a8a211ee6 0x204414b8a6d0db2))))) (q (q (q (q (w 0x14a4473824500ea 0x178c15383ef00fa 0xdc02480150bba 0x2c2da841f046e) (w 0xa7c17340158022 0x9e008800b002a 0x77c0c383570675 0x157434488c30cc6)) (q (w 0x18ac101844d037e 0x10bc5618b4f1a96 0x258c4bb8937128e 0x1f2c14a8fd1118a) (w 0xa5c36c87770e76 0x2044360857900ea 0xdc29082b1048a 0x178c2f283ef004e))) (q (q (w 0xc2400a829d0bba 0x2c2da841f158a 0x4200ac0c10022 0x52013c5b50866) (w 0x5605180270012 0x9e56a89a50241 0xb601b80110336 0x51c058816100c1)) (q (w 0xce1ff80e9001e 0x225c446879d1031 0xd644c8fad111e 0x5400880330015) (w 0x31dc2954033805a 0x2aac2f285f30b4e 0x2c29085291086 0x3c03185b50022)))) (q (q (q (w 0x4401985b5099e 0xce0168037002a 0x13c4d185a70a55 0x14841ff85291556) (w 0xe8c04080110016 0xb401980710162 0x79a016c037002a 0xce0b183a319ae)) (q (w 0x5fc232823b0391 0x2434290807702ee 0x3740a3800b0a52 0xcc00781470162) (w 0x5400885b5099e 0xce54a89b8801f 0x3c555851b0b3a 0xdc0168811145e))) (q (q (w 0xb72007c00b0a42 0x17644f0821509a2 0x484036815d02fe 0x2c40ec8529121a) (w 0x4400586a70c02 0x1c418e831f0632 0x7b40f480810162 0xca007c015001e)) (q (w 0x1484555851b0b4e 0x2c01b802d001e 0xdc4708026801f 0x9e00780110b6a) (w 0x21242178d3f17b5 0x72c0ea87670f92 0x44055809702a2 0x206c120402d827a))))))))) (q (q (q (q (q (q (q (q (w 0x29fc1aa8e8f0c46 0x161c4018c5f1d9e 0x1f45d381b10562 0x204436c8267031a) (w 0x15e43e586c10eae 0x217c2b2815e8067 0x2f340198039911a 0xb4550807b1022)) (q (w 0x1a542e685b5099e 0xdc013813d0022 0xb60058015001e 0x26e43c68b810f7d) (w 0x32c09e85211556 0x3c0138037005a 0x66c568400f8016 0x3a013c211055e))) (q (q (w 0x4400a80270012 0x2f4317400f804a 0x5600881e30c76 0x9e18f83191b85) (w 0x281c55582f10b19 0x32c5b585210176 0x4a401380b1027a 0x7b466d8d3b0562)) (q (w 0x5b42728211002a 0x942fd85b5006e 0x3e008800b001e 0x1ac01285b500b1) (w 0x3c008800b0426 0x3e05a80908017 0x2a40488b4b0169 0x46017802b0096)))) (q (q (q (w 0x56122800b0012 0x9e53680470319 0x188c1b8822d1a41 0x24c063802f0022) (w 0xc44181872502c6 0x5c415e80550746 0x214c3e58a4d11da 0x2c2bc880f0d82)) (q (w 0x2c429800f002a 0x1c4c073400f8012 0xae062896e802b 0x1b2412280c702c5) (w 0x24c01581fd13d6 0xc0c39283a306aa 0x2d6c0b880550306 0x1f2c3a686c1057a))) (q (q (w 0xb64078a4d0af2 0x275403e814d1b4d 0xc46538b6d0526 0x23e46ac80a911f6) (w 0x2c5c01688a311ea 0xb62bc87cb102e 0x109c019cbc91115 0xfbc248846f0532)) (q (w 0x275465382bd16da 0x221444b81fd1512 0x1f2c526802d112a 0x205c2bc880f162e) (w 0xd5419c402d8d2a 0x8040e6404785c6 0x12609d8977020e 0x29343d78a37008e))))) (q (q (q (q (w 0x25c44f3880f101a 0xb4462896311fa 0x2400786950016 0x6442df8370801f) (w 0x9c123810f056e 0x204436c8a6d14b2 0x203451b80470fb6 0xa34092402d839e)) (q (w 0x1314246404b8526 0x1662948854809f 0x204436c82cd004d 0xcf2013c80f149a) (w 0x11c5008cf70df6 0x28dc796892f115e 0x17e0468099101a 0x1861ad87e70d39))) (q (q (w 0x108465585bf03bd 0x93c12485af1e7e 0x168c0138247021e 0x1ebc5268a6d059a) (w 0x7f40b787db101e 0x3ab2031c80d146e 0x43c115824f096a 0x29b452c85a3048e)) (q (w 0x7f42e9880d0fb6 0x1a6a036c80f0f5e 0x91c1ad81130b7e 0x20343ed85790fce) (w 0x74403180930cf6 0x28dc1ad833d0672 0x24ea038c1fd101a 0xfbc03e8099009e)))) (q (q (q (w 0x1f7c57e806d1072 0x25ac466825b12f6 0x203c3d7863900e2 0x18633d8060809f) (w 0x2c2bc804f12ea 0x1d679b80b080e3 0x6c3158045002d 0x5e2d18a391586)) (q (w 0x3a6c32c84910f1d 0xfcc52c888b0562 0xbac00b8371003a 0x2bf4333816f0bca) (w 0x2a240fe8f3f1956 0x225456c889d112e 0x1ebc038887f1122 0x20343ed8a37101e))) (q (q (w 0x1154613401d8016 0x89c186880b0d76 0x844ea404581ae 0x63404e804503fe) (w 0x1fe440886d914da 0x17b440687db0cce 0x202a022c5790fce 0x12d4479830d0d9e)) (q (w 0x2346d38271044e 0x35c022807d0126 0x37c447d86670bda 0x221412b8d591202) (w 0x7445188f511f2 0x15e440687e70fb6 0x174a038c00f0016 0x1de0fe8afd03f6)))))) (q (q (q (q (q (w 0x12446cd84c50f75 0x29b4085805880f3 0x24cc76f883080f7 0x1b203fc099010e) (w 0x293416680270b5e 0xfa44864027901e 0x7f440787af011e 0x5a036c00b00fa)) (q (w 0x34c185822306e2 0x6ac39b833d067e 0x16bc79f89d5081a 0x1b449a892f115e) (w 0x9c0498099011a 0x1ebc34a863903fa 0x2c4068a37101e 0x1092036c07b002f))) (q (q (w 0x58c05f8007026a 0xa1479082871c9a 0x131416b804d0cae 0x1fc49988311c6a) (w 0x1b403e8099010e 0x38a003c00b002e 0x29642d1822b0492 0x12446cd878e80db)) (q (w 0x2c40787af0186 0x1fe03e8895112e 0x1864310827d0cb5 0x2c844458d7708ee) (w 0x103464f806d00fe 0x2a2479f8afd0bca 0x21fc4488895112e 0x1ebc3e087db000e)))) (q (q (q (w 0x18e4005880f101a 0x1e00780710d2a 0x103411584b51f25 0x27540c882990042) (w 0x2d6426280c2801f 0x1ba038c07d1b4e 0x1b2a003c009000e 0x103411e4015802a)) (q (w 0x104411e825080ff 0x16fc12781cf0bd6 0x203c3d78f3f081a 0x17a040c1fd13aa) (w 0x2044bf8063016a 0x460fe802f0022 0x9ac040808d0029 0xd5c4f6802d0606))) (q (q (w 0xaf45ad89ef00aa 0x29342bc87cb0e9a 0x12200ac1fd101e 0x1a5400a88c512c6) (w 0x293418481fd0022 0xaa008c80f0f5e 0xaf45ad89ef06b6 0x1d3400888bd12e2)) (q (w 0x19aa008c5790f96 0xdc4175833f01a2 0xaf44f68a590036 0x2a240fe8f3f0bd6) (w 0x224444a8899112e 0x1ebc52683090022 0x20343ed8a37101e 0x124450e8ac28023))))) (q (q (q (q (w 0x2edc3e7829307de 0x1f440787af0432 0x109c4cc89d48057 0x329c5b6804b0922) (w 0xc403e8da70152 0x221447e8d5911f6 0x4445188f511f2 0x203c36087cb0f82)) (q (w 0x46003800b0af2 0x9fa016c1fd1455 0x7dc263402f821a 0xa645368249049e) (w 0x1264078a4d0f0e 0x215407e8a331219 0x200c1ac88750746 0x21c4188c5f14ee))) (q (q (w 0x22f4184800b0092 0xbc368404992b6 0x12467f807b0522 0x440038309003a) (w 0x22f4005880d146e 0x1264b7889512b6 0x1dc2d782c501cd 0xec425a87150ed6)) (q (w 0x7f401780930132 0x62a021c043039e 0x10c025cc5f06b2 0x15e43a6802d14b2) (w 0x203451b880f0f5e 0x4400e800b0092 0x2abc6dc85d2805b 0x24c04682b70566)))) (q (q (q (w 0xc240f6802f004e 0x28dc40787af0c72 0x9e15881fd101a 0x2a2415b82b31d5d) (w 0xb4013887f1122 0x1c184801d0d2a 0x203c3d780110c72 0x76005804903fa)) (q (w 0x93c124824703f1 0x29343c3829914da 0x9e40687db101e 0x221440787af00e1) (w 0xacc0fc402d91f6 0x18e41848695001e 0x112017c8f51146 0xbc48082571be2))) (q (q (w 0x6340138247013a 0x1b64184802d14da 0x1f6c4078a4d1022 0x23e447a88a3101a) (w 0x7447d8d59110a 0x24003800b0022 0x20b40898838800f 0x1b22008c0871036)) (q (w 0xaf40c18355066a 0x256c4b889ef1c7a 0x1fc2e9401d917a 0x1ebc462813b15fa) (w 0x2542013c1fd101e 0x13a4291801302d6 0x24cc00e883110aa 0x203c52685790e9a))))))) (q (q (q (q (q (q (w 0x2c6df80190936 0x1cdc08588110db2 0x5c0274013827a 0x4f439b82470026) (w 0x1c005880d0fb6 0x9c0238014802f 0x23400981fd002e 0x126c39b818d048e)) (q (w 0x204436c8007027a 0x2c40687db146e 0x199c17583708027 0x168c036867b1956) (w 0x103440687db193e 0x1ebc79f81fd13aa 0xdc2224015901e 0x8419e401780ba))) (q (q (w 0x28dc03680151e92 0x1f6c64f889110fe 0x7f44ea840d101a 0x5640787af1e7e) (w 0x5e2478457002d 0x187c147804b0045 0x1f400b888b08ee 0x2a243e08639002a)) (q (w 0x225c4ea83ef101e 0xca00ac89503fa 0x296421384770922 0x226415e8b6d194e) (w 0x7f44ea83ef002a 0x4c44a88971512 0x1f042bc87cb000e 0x175a009c00b101e)))) (q (q (q (w 0xa3c32384271fae 0x2a43118b6d0526 0x1eb42bc87cb11fa 0x356440b8b17101a) (w 0x5603e88fb11f2 0x1f400a84c50149 0x126c0c6882111de 0x356444288f91b7e)) (q (w 0x203437f87ad0026 0x2c003813d0d82 0x4e1738f6a800f 0x24ec02f82911401) (w 0x2cdc14c40158132 0xaf4030897e802f 0x6648185791232 0xd0a00ec0411139))) (q (q (w 0x29b40858017057a 0x8e00586c114b6 0x3edc4578f2b0291 0x1c2e680230132) (w 0x6400540238016 0x25b47e740198046 0x2da41d1887d037a 0x8e3608757159a)) (q (w 0xcd4013c3710535 0x8c45d402d86aa 0xedc67f86891296 0x217441c802d159a) (w 0x434166897b12d6 0x63409e810f0216 0xadc15d88110db2 0x1b0452d8a6d002e))))) (q (q (q (q (w 0x104c2bc80610016 0x542da8c3b0016 0x16d400380190826 0x1d140a440158016) (w 0x2c00385cd1132 0x7200bc01510fe 0x16d400380170826 0x106200ac0150016)) (q (w 0x16d445c8843046a 0x1bc00380150016 0x1b040d68c64800f 0x2f9c3cf40158132) (w 0x33cc37c879e802f 0xaf418184108033 0x5200ec5790f96 0x1f2c0624023857a))) (q (q (w 0x24d42bc817116b6 0x1a542e688af0c16 0x2c00380230016 0x2ddc34085b0805b) (w 0x12ac1118a6317ce 0x29d42d78bfb0f5a 0x15e4406817116b6 0x24bc457892d126a)) (q (w 0xb415e80231266 0x298a016c00b000e 0x2d6c12e8b7706ce 0x24ec49c893502e2) (w 0x8c49788af125a 0xb60058007005a 0xbe4aa89630f3d 0xdc3418e97128d)))) (q (q (q (w 0x20140178be70da6 0x255446289630f42 0xce00582b70566 0x251c22680210d11) (w 0xbc3ca8a67006e 0x6341db8be719fe 0x1d5c37f83cb031e 0x24dc46289630066)) (q (w 0xce00582b712aa 0x1e8437f8143031d 0x21641b0819f19fe 0x85c3c9803f0a52) (w 0xcc1a9806b036a 0x258c00582b3056e 0xce4aa8937118a 0xf3c5f383650685))) (q (q (w 0xbc3b1874d079a 0x2c01981250f42 0xbe49b88c512c6 0x28bc04e81bb0f3d) (w 0x2044536849b10b2 0x2c017813b0a52 0x255449b88c512c6 0x28bc00c402f92ee)) (q (w 0x1b0440884870eae 0x24dc4aa802f12fe 0xb44b188c51f6e 0x317200cc00b000e) (w 0x62016c6ff00a2 0x72c7c3402f8a42 0x19ec76788b116ee 0x212c0aa81c31cb6)))))) (q (q (q (q (q (w 0x209c1a983690746 0x24d43ef817116b6 0x8c49788af1276 0xbc00c800b000e) (w 0x24ec7958d748047 0x1f2c02a801d1266 0x8c360857914b6 0x21ea00ec00b005e)) (q (w 0x14844bf852300e6 0x2c2c01b8ef88047 0xce0228ab8805f 0x6600c801d0045) (w 0x8e290801d8596 0x1f2c7f2808b00d1 0x15e40b88a5b0eee 0x7401186c11022))) (q (q (w 0x6444c88971116 0xeb439140198016 0x2c840588299027a 0x18bc15882d704ea) (w 0x18ec4ab8ed50682 0x7bc66c81f51526 0x1c2da85fb1606 0x2b3200ec00b0032)) (q (w 0x2044517819f002e 0x256c4a88059002f 0xb3400a82b70566 0x8e04c86c114b6) (w 0x5e4a9801710ad 0xedc0e6809d03f1 0xacc06680170b5e 0x1b0452d82cd056e)))) (q (q (q (w 0x4241134041959a 0x257c2848851013a 0x20343ed85bd03ba 0x7d40074043819a) (w 0x16bc1a9809d00d6 0xcbc02180170082 0x126c63280cd0d2a 0xb3400a82b70566)) (q (w 0x14a404c86c114b6 0x9a00bc6390046 0xadc67b870d040a 0x10343ac83f48047) (w 0xa444ea8daf1d22 0x305a013c5af0126 0x7d40fc83510d06 0x414066809d001e))) (q (q (w 0xadc0138a6d031a 0x204436c85af0566 0x1f6c3d686c114b6 0x1ed45dd4027901a) (w 0xd4c111870100d6 0x200c62f83b9076e 0x10640687ad0d2a 0x24d42d78043804e)) (q (w 0x5c499892f115e 0x7429086950c72 0x5e00c80070016 0x33dc210870d09b1) (w 0x7616682b719fe 0x212022c0370e95 0x1a6c1e1880b038a 0x20445178b8d1e96))))) (q (q (q (q (w 0x33cc2bc87f90fce 0x11e33d86c10eae 0x3c7c14d86170ccd 0x1cac010801f01f6) (w 0x254c010ccf70046 0x33cc33d8047129a 0x173431c832f008a 0x1f6c3ab88110eee)) (q (w 0x319424d80cd101a 0x2643608a5b059a 0x6400b800b002a 0x39c14d4045800e) (w 0x1c4c000801f0093 0xacc0668cf7003a 0x15742b78116803b 0x20e45d0824a8097))) (q (q (w 0x72027c0171296 0x8200ec2cd12be 0x20343ed88110eee 0x2643608a5b059a) (w 0x16fc46581c48043 0x33cc33d801d0042 0x1fe406682bb009e 0x543ab8a5b0fce)) (q (w 0x1b042bc8c650936 0x2c04c85cd065e 0x560038045006e 0x44c06a80d315d1) (w 0x1f6c39b8a6d0126 0x184c18a401d901a 0x7c333804b0536 0x33401180fb0002)))) (q (q (q (w 0x1bc440687db030e 0x667b872b19fe 0x7e06780d10cd1 0x33fc00086d10319) (w 0x44a000c01d003e 0x11624380238126 0x33cc00e801f0002 0x1b043ab8a5b0dfe)) (q (w 0x1734197800b126a 0x24ec33d88af125e 0x60038015002e 0x18840e08ecf1135) (w 0x12e2698e7b1d8a 0x7c02582b10089 0x15e400e88270ff2 0x449680370fbe))) (q (q (w 0x24bc457893b0cf6 0x5c00c800b002a 0x13e431883148003 0x3ec57484e107ba) (w 0x33fc67b87610e56 0xb3439282b3056e 0x563ab8cf314b6 0x33dc0fc87130091)) (q (w 0x296c16687250566 0x1140a78014808b 0x1f6c40886d9031a 0x1b043ab8cf3101a) (w 0x2b3200ac01d003e 0xedc397866702d2 0x7fc0fc84210d06 0x1c9404e82b3001e)))))))) (q (q (q (q (w 0x25ac4bd897504b6 0x264166880d0fb6 0x126c06686c114b6 0x84392400f98ca) (w 0x264166895b12de 0x126c06686c114b6 0x16bc019402198ca 0x1b0452d82cd002a)) (q (w 0x7fc11340158cf6 0x257c2848daf013a 0x8400a85bf0b7a 0x334007867b19e6) (w 0x264632849b059a 0x1eb43608a5b0eae 0x8a007c80d0fb6 0x24e400a801d003e))) (q (q (w 0x24cc49788af1276 0x2c00b8001001e 0x6431c8007065e 0xb5c590805a8003) (w 0x30cc31784910562 0x2a4c4ab8d39068a 0x66c66c85dd07de 0x444585fb03de)) (q (w 0x3e00380190016 0x11c4018efb18bd 0x5e4088a2f0f3e 0x38441f7820f0bb5) (w 0x125c754883c8043 0x287c0108b211b36 0x223c01b85b5111a 0x2b642bc87e7002e)))) (q (q (w 0x18e42e6800f113a 0x222c448887f0032 0x112a007c00b0002 0x21fc01b888d0a7e) (w 0x5e44b888b1122 0xe42258b0b1359 0x2ae400b8037111a 0x20644088bcd112e)) (w 0x21fc54480410576 0x222c00788951122 0x1c00580190c72 0x178002)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,113257415442463),(1,100617327558790),(2,74961887327287846869483654),(3,12214755360),(4,33),(5,46),(6,98967590600843),(7,127007418376224),(8,614061782549192818160667058182),(9,1080990919330226318),(10,20106906190680974849141128961749934094),(11,9187406354009987219470),(12,131955220701216),(13,517972787932028935),(14,299616249813936449732603011094),(15,63779392118803),(18,114),(19,16717263178232614110388692897506745498898100650015),(20,136903090692231),(21,34396228847257105201616038217898123279),(22,130872971697813208642609166),(23,75264487721555684978057243),(24,34155843964615892427595790),(26,8855446081553547132958),(27,219),(29,1035928528602734689),(32,5050773111217367813646121737404448),(33,186340638003220383850061760646231734355761763715383327),(38,1085495067505451150),(41,12282405043),(42,166042362306595),(43,409845160357314579),(51,62870636653077122505597064),(53,136901547188390),(58,8892375576509901258906),(60,7140004933478492382812997981175823),(74,109416273159295822886944798),(77,9150666050926625734753),(83,1117019159143006238),(109,9187564043223495475315),(125,1378131176279400466),(127,1080984320984793200),(140,515043508537341656271311437958),(147,1116993323035729950),(157,1080990362124550243),(160,1548467),(184,62126165450784),(190,1117024664487059571),(197,16710352920),(198,1288047087694594062),(217,126456119320623),(218,12349530259),(227,8892312542059513118865),(269,1035920284480225327),(273,1612345298024603689),(275,16322417255883433553510406),(280,13356478596660484194346),(312,9150670554529072275598),(313,8121114728),(316,117270269065073420851757088),(358,166029410197518),(359,2028434100774579986650773856731142),(374,1040455773435060407),(397,136904701501455),(448,30789479956497),(483,25234964581),(489,127008694198414),(493,9187564044321865908271),(528,1823976541990764550),(551,4888617850064992232106215659151407),(629,981898530502271091),(643,1117024659453141020),(644,203417369485362),(700,413),(712,111834788980404120722473010),(730,1859699),(864,432),(866,9150670554527931400392),(876,3514655),(896,14499591230488700059682),(917,3186995),(923,17594266632214),(933,1117015867520909344),(939,3547457),(947,80273610948638),(969,1080944184179867760),(982,3449191),(1005,3449203),(1007,3689560502618242146321),(1030,420),(1032,428),(1033,1013423729370775712),(1035,416),(1053,75264487744095128156168307),(1056,648584874647511056),(1057,127558852821199),(1104,824241204979908742),(1119,544750442739634438176733528204),(1184,1843404),(1195,1121523862913581171),(1202,1085491220020101280),(1270,1360149213027319846),(1303,3514721),(1308,517973337956999210),(1325,3547439),(1334,17594266599438),(1348,63228831621150),(1350,1035951067315855456),(1351,8486326530504804843567),(1372,63779392733266),(1382,4026990624),(1409,1121528813870399654),(1419,3416427),(1438,9150670557827942711496),(1453,62126433886240),(1461,136905372786895),(1472,6510305312),(1545,74962293182698311858643142),(1583,3758489632),(1652,1441214006319906845),(1657,175929981050912),(1663,14905419600110645796898),(1680,1657386792527921199),(1719,932325396946477086),(1744,136905372336297),(1809,193520556793888),(1861,130875075059018910893596686),(1864,891425031574052344718489354278),(1913,828762946549137542),(1916,8855419025868774957083),(1973,1117024664487215311),(2035,1116993324847669278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2522541 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x28e41a986b31599 0x3a440fa828d00d6 0x1a5434187010f6a 0xadc159880d0f5a) (w 0xdc04a40218082 0x1040108017051e 0x225c5448817162e 0x224443f80190c72)) (q (w 0x3c44a800b000e 0x1cac13c40178002 0x29c55c80d701f6 0x2a243ab867b19e6) (w 0x225400b889d0d82 0x443f8891001e 0x6003832f0016 0x16fc2e08d2112c5))) (q (q (w 0x2e0407f8946801f 0xc4745802f12aa 0x204436c8029031a 0x3c3608a5b00aa) (w 0xc6c00585790f96 0x36c1a08074802f 0xa6c09e82b1048a 0x17ec52d818d005a)) (q (w 0x662da8b0303ea 0x1f404380790099 0x5c2fd80370032 0x28bc36c86c10016) (w 0x5e00380011022 0x1ac10d81e91075 0x66005817106a6 0x25dc4b8813b0085)))) (q (q (q (w 0x2c02a800f0032 0x296c014869508da 0x662bc87cb0d82 0x42442a802710ad) (w 0x2b341db8cff0842 0xfc035835306ea 0xb7c001821b0a12 0x3341588a8f1b42)) (q (w 0x634166802d020a 0x1b6434a800b14da 0x1f6c3608a5b1022 0x8c2001c639101a) (w 0xa3c32b85d50c42 0xd4c62f82b10522 0xf6c1f7842700d6 0x134246848b0bca))) (q (q (w 0xc03e808700f2 0x2c5c00b8019006e 0x203440b8a2f0f5a 0xa4236800b1022) (w 0x255a001c0070002 0x1ac1ed821b03d2 0xc0be8000802f 0xc415e802a8033)) (q (w 0x25544a98959151a 0x15e43e5800f12a2 0x19429181188043 0x15a011c4c30382) (w 0x20e44148841003e 0x33a428380230022 0x1f404983531de6 0x6cc3ab803102e2))))) (q (q (q (q (w 0x15e43e5800f0fbe 0x15404d80210a3e 0x1b0452d80370016 0x2a3c16f85908023) (w 0x8c77c8737020a 0x4441a8793013e 0x3c3ef80210a3e 0x1f6c2bc87cb0366)) (q (w 0x26c0058055101a 0x643608a5b006e 0x3e00380010006 0x4007803709d5) (w 0x388c4a5400f800e 0x2dc409401192b2 0xf4c4a08839038e 0x9cc46680110fbe))) (q (q (w 0xbb442185e5078e 0x28bc2da800b07fe 0x1c2bc87e71022 0x46000800f0006) (w 0x24c00f82270ccd 0x54679867b003a 0x22dc5468951129a 0x1401f874b0076)) (q (w 0x1f6c3608757065e 0x22fa002c1b3101a 0x14c0a0809f0206 0x148c09e8a8f1142) (w 0x11a40c689650a26 0x2cf403e83e908ca 0x9c428f86c51826 0xdc27580050982)))) (q (q (q (w 0x3c31c800b0366 0xc00888110db2 0x35ba001c0070002 0x148401a86a5036a) (w 0x3dac17688430026 0x400385b50006 0x22742f28272800b 0x16d40008b6b1086)) (q (w 0xb3a002c0050006 0xa642f482490036 0xaf42e985d713da 0x1ac093834e801f) (w 0x224443f800f03ea 0x2d6c188822306a6 0x2a24236889902e2 0x20343d686c114b6))) (q (q (w 0xc44b8005112a 0x3e00380010016 0x342628d6f00cd 0xdcc1b78819007a) (w 0x1d9c15882bb0246 0x104292818b002e 0x2254448887f0052 0x2062006c1b30c72)) (q (w 0x223c1c08c5f089e 0x223416f8b811fce 0x2a240068037014e 0x140078897112a) (w 0x2c00380010006 0x250012 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,(R u107 Z1790 107),Z2681⟩,⟨⟨Z304,(R Z3962 u79 79),Z304,Z304⟩,(R u82 Z1115 82),Z1985,(R u62 Z2971 62)⟩,⟨⟨(R Z507 u66 66),Z4048,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1274,(R u34 Z2137 34),Z3488⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,(R Z1445 u96 96),Z2368,Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u108 (R u98 Z1839 98) 108),Z2753⟩,⟨⟨Z332,Z3982,Z332,Z332⟩,Z1161,Z2020,(R u108 Z3111 108)⟩,⟨⟨(R Z559 u79 79),Z4091,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1325 82),(R u108 (R u107 Z2255 107) 108),Z3540⟩,⟨Z784,(R Z1494 u95 95),(R (R Z2460 u44 44) u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),Z1893,Z2878⟩,⟨⟨Z403,(R Z4007 u117 117),Z403,Z403⟩,(R u32 Z1196 32),Z2045,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,Z1369,Z2285,Z3591⟩,⟨Z818,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨Z244,Z3941,Z244,Z244⟩,(R Z1071 u117 117),(R u98 Z1943 98),Z2922⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R Z2086 u43 43),Z3385⟩,⟨⟨Z663,(R Z4144 u117 117),Z663,Z663⟩,(R u32 Z1406 32),(R u62 Z2335 62),Z3637⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,Z1799,Z2692⟩,⟨⟨Z309,(R Z3967 u79 79),Z309,Z309⟩,Z1126,(R Z2006 u111 111),Z2989⟩,⟨⟨Z517,Z4056,Z517,Z517⟩,Z1288,(R u108 (R u98 Z2157 98) 108),Z3495⟩,⟨(R Z745 u31 31),Z1455,(R Z2379 u126 126),Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),Z1854,(R u62 Z2761 62)⟩,⟨⟨Z345,Z3986,Z345,Z345⟩,(R Z1178 u119 119),Z2027,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,(R u82 Z1332 82),(R u108 (R u107 Z2259 107) 108),Z3546⟩,⟨Z788,(R u32 Z1503 32),(R u108 Z2479 108),Z3784⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3926,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1027,Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1202 32),Z2052,Z3321⟩,⟨⟨Z630,Z4130,Z630,Z630⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3596⟩,⟨(R (R Z828 u79 79) u96 96),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3823⟩⟩,⟨⟨⟨Z277,Z3945,Z277,Z277⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1248,(R u107 Z2094 107),Z3432⟩,⟨⟨(R Z668 u79 79),Z4148,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u32 Z1413 32),Z2342,Z3644⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2653,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z960,(R u34 Z1812 34),Z2699⟩,⟨⟨Z316,(R Z3973 u79 79),Z316,Z316⟩,Z1135,Z2011,(R Z3016 u126 126)⟩,⟨⟨(R Z536 u43 43),(R Z4060 u117 117),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u18 Z1299 18),(R u108 (R u107 Z2200 107) 108),Z3505⟩,⟨(R Z750 u31 31),(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3912,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1867,Z2776⟩,⟨⟨Z362,Z3994,Z362,Z362⟩,Z1182,Z2031,(R u62 Z3194 62)⟩,⟨⟨(R u108 Z606 108),Z4107,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1343,(R u108 Z2267 108),Z3561⟩,⟨Z792,(R u62 Z1509 62),Z2511,Z3792⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3932,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1043,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4017,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,Z2056,Z3327⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,(R (R Z1393 u95 95) u123 123),(R u125 Z2321 125),Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,(R u18 Z1089 18),Z1962,(R u125 Z2955 125)⟩,⟨⟨(R Z484 u2 2),Z4040,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1259,(R u107 Z2106 107),Z3447⟩,⟨⟨Z695,Z4154,Z695,Z695⟩,Z1428,(R u62 Z2348 62),Z3670⟩,⟨(R u82 Z914 82),Z1752,Z2664,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3897 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z320,(R Z3977 u79 79),Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2016,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4079,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1316 82),(R u108 (R u107 Z2250 107) 108),Z3525⟩,⟨(R u32 Z780 32),(R u125 Z1482 125),Z2450,Z3760⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,(R u82 Z1008 82),Z1877,Z2859⟩,⟨⟨Z398,Z4000,Z398,Z398⟩,Z1189,Z2041,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u108 Z611 108),Z4111,(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R Z1363 u31 31) u59 59),Z2277,Z3578⟩,⟨(R u32 Z796 32),(R u62 (R u32 Z1515 32) 62),(R (R Z2539 u97 97) u117 117),Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,Z2063,Z3337⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,(R u32 Z1400 32),Z2330,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1714 34),Z2630,Z3835⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3957,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1108 82),(R Z1979 u55 55),Z2965⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,Z1265,(R u34 Z2122 34),Z3463⟩,⟨⟨Z719,(R Z4159 u117 117),Z719,Z719⟩,Z1440,Z2357,Z3688⟩,⟨Z924,(R u107 Z1777 107),Z2673,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3878,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,Z1791,Z2682⟩,⟨⟨Z305,(R Z3963 u79 79),Z305,Z305⟩,(R u82 Z1119 82),Z1991,(R u62 Z2972 62)⟩,⟨⟨(R Z509 u66 66),Z4051,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1277,(R u108 (R u98 Z2145 98) 108),Z3489⟩,⟨Z725,(R Z1446 u96 96),Z2370,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u108 (R u98 Z1840 98) 108),(R u62 Z2755 62)⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,Z1167,Z2021,(R u108 Z3113 108)⟩,⟨⟨Z565,(R Z4093 u117 117),Z565,Z565⟩,(R u82 Z1328 82),(R u108 (R u107 Z2256 107) 108),Z3542⟩,⟨(R u32 Z785 32),Z1500,(R (R Z2461 u44 44) u64 64),Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3922,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1021,(R (R Z1901 u97 97) u117 117),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,(R Z4008 u117 117),Z404,Z404⟩,(R u32 Z1197 32),Z2046,Z3317⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,Z1370,(R Z2297 u61 61),Z3593⟩,⟨Z821,(R u32 Z1617 32),(R u34 (R u18 Z2561 18) 34),Z3808⟩⟩,⟨⟨⟨Z247,Z3942,Z247,Z247⟩,(R Z1072 u117 117),(R u98 Z1944 98),Z2932⟩,⟨⟨(R u65 Z446 65),(R Z4029 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,(R Z2088 u43 43),Z3412⟩,⟨⟨Z664,Z4145,Z664,Z664⟩,(R u32 Z1407 32),(R u62 Z2337 62),Z3639⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u34 Z1800 34),Z2693⟩,⟨⟨Z310,(R Z3969 u79 79),Z310,Z310⟩,Z1129,(R (R Z2008 u111 111) u119 119),Z2994⟩,⟨⟨Z518,Z4057,Z518,Z518⟩,(R u18 Z1290 18),(R u108 (R u98 Z2158 98) 108),Z3496⟩,⟨(R Z747 u31 31),Z1464,(R u63 Z2385 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z1855,(R u62 Z2762 62)⟩,⟨⟨(R Z347 u79 79),Z3989,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1179 u95 95) u119 119),Z2028,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u108 Z595 108),Z4104,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u82 Z1334 82),(R u108 Z2261 108),Z3553⟩,⟨(R u32 Z789 32),(R u62 (R u32 Z1504 32) 62),(R (R Z2485 u111 111) u128 128),Z3786⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3928,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1032,(R u34 Z1906 34),Z2898⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1205,Z2053,Z3323⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,(R (R Z1390 u95 95) u123 123),(R u125 Z2308 125),Z3613⟩,⟨Z830,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3826⟩⟩,⟨⟨⟨Z281,Z3947,Z281,Z281⟩,(R u18 Z1081 18),Z1955,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1251,Z2100,Z3437⟩,⟨⟨(R Z670 u79 79),Z4149,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1418,(R u62 Z2343 62),Z3651⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2654,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z961,(R u34 Z1815 34),Z2707⟩,⟨⟨Z317,(R Z3974 u79 79),Z317,Z317⟩,Z1141,Z2013,(R Z3017 u126 126)⟩,⟨⟨Z541,Z4061,Z541,Z541⟩,(R u18 Z1303 18),(R u108 (R u107 Z2205 107) 108),Z3517⟩,⟨Z777,(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3913 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1868,Z2795⟩,⟨⟨Z380,Z3997,Z380,Z380⟩,(R u32 Z1184 32),Z2034,(R u62 Z3195 62)⟩,⟨⟨(R u108 Z607 108),Z4108,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1344,(R u108 Z2268 108),Z3572⟩,⟨(R u32 Z793 32),(R u62 Z1510 62),Z2512,Z3793⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3933,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1044,(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4018,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,Z2057,Z3328⟩,⟨⟨Z637,(R Z4136 u117 117),Z637,Z637⟩,Z1394,(R u125 Z2322 125),Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨Z288,Z3953,Z288,Z288⟩,(R u18 Z1094 18),Z1965,(R u125 Z2957 125)⟩,⟨⟨Z486,Z4041,Z486,Z486⟩,Z1260,Z2109,Z3458⟩,⟨⟨Z699,Z4155,Z699,Z699⟩,Z1429,(R u62 Z2349 62),Z3680⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2665,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3898,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z323,(R Z3978 u79 79),Z323,Z323⟩,(R (R Z1155 u31 31) u55 55),Z2017,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4083,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1319 82),(R u108 (R u107 Z2252 107) 108),Z3536⟩,⟨Z781,(R u125 Z1491 125),(R (R Z2456 u44 44) u64 64),Z3761⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,(R u82 Z1009 82),Z1880,Z2871⟩,⟨⟨Z400,Z4002,Z400,Z400⟩,(R u32 Z1190 32),Z2042,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z612,Z4112,Z612,Z612⟩,(R (R Z1364 u31 31) u59 59),Z2280,Z3579⟩,⟨(R u32 Z797 32),(R u62 (R u32 Z1516 32) 62),Z2541,Z3801⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1229 u96 96),Z2064,Z3339⟩,⟨⟨Z652,Z4141,Z652,Z652⟩,(R u32 Z1401 32),Z2331,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3958,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),(R Z1982 u55 55),(R u62 Z2966 62)⟩,⟨⟨Z492,(R Z4045 u117 117),Z492,Z492⟩,Z1267,(R u34 Z2125 34),Z3464⟩,⟨⟨Z720,(R Z4160 u117 117),Z720,Z720⟩,(R Z1441 u96 96),Z2359,Z3689⟩,⟨Z926,Z1778,Z2678,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,(R u107 Z1792 107),Z2690⟩,⟨⟨Z307,(R Z3964 u79 79),Z307,Z307⟩,(R u82 Z1120 82),Z1997,(R u62 Z2977 62)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1285,(R u98 Z2148 98),Z3491⟩,⟨Z729,Z1447,(R Z2376 u126 126),Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3904,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),(R u98 Z1841 98),Z2756⟩,⟨⟨Z336,Z3984,Z336,Z336⟩,(R Z1176 u95 95),Z2025,(R u108 Z3117 108)⟩,⟨⟨(R Z588 u44 44),Z4095,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1329 82),(R u108 (R u107 Z2257 107) 108),Z3543⟩,⟨Z786,(R u32 Z1501 32),(R u108 Z2472 108),Z3773⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,(R (R Z1903 u97 97) u117 117),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,(R u32 Z1199 32),Z2047,Z3318⟩,⟨⟨Z622,(R Z4128 u117 117),Z622,Z622⟩,Z1375,(R Z2299 u61 61),Z3594⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 Z1618 32),(R u98 (R u82 Z2577 82) 98),Z3809⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,(R Z1074 u117 117),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,(R u107 Z2091 107),Z3417⟩,⟨⟨(R Z666 u79 79),Z4146,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u32 Z1411 32),(R u62 Z2339 62),Z3641⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2647,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,(R u34 Z1802 34),Z2696⟩,⟨⟨Z314,(R Z3971 u79 79),Z314,Z314⟩,Z1130,(R (R Z2009 u111 111) u119 119),Z2995⟩,⟨⟨Z524,Z4058,Z524,Z524⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3498⟩,⟨(R Z748 u31 31),(R Z1468 u31 31),(R u63 Z2390 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1860,(R u62 Z2767 62)⟩,⟨⟨(R Z348 u79 79),Z3991,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1180 u95 95) u119 119),Z2029,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u108 Z600 108),Z4105,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1337,(R u108 Z2262 108),Z3559⟩,⟨Z790,Z1506,Z2488,Z3787⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1038,(R u34 Z1910 34),Z2901⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1211,Z2054,Z3324⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,(R Z1391 u123 123),(R u125 Z2310 125),Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2594,Z3828⟩⟩,⟨⟨⟨Z282,Z3949,Z282,Z282⟩,(R u18 Z1083 18),Z1958,(R u125 Z2943 125)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1254,(R u107 Z2102 107),Z3439⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1423,Z2344,Z3661⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3895,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u98 Z1826 98),Z2710⟩,⟨⟨Z318,(R Z3975 u79 79),Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2014,Z3071⟩,⟨⟨(R u107 Z542 107),Z4062,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u18 Z1305 18),(R u107 Z2211 107),Z3521⟩,⟨Z778,(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3758⟩⟩,⟨⟨⟨Z139,Z3914,Z139,Z139⟩,(R u82 Z1000 82),Z1872,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z381,Z3998,Z381,Z381⟩,Z1186,Z2039,(R u62 Z3196 62)⟩,⟨⟨(R u108 Z609 108),(R Z4109 u117 117),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1349,(R u108 Z2275 108),Z3574⟩,⟨(R u32 Z794 32),(R u32 Z1512 32),Z2513,Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3934,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1046,(R u34 Z1922 34),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z424 1),Z4020,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1218,Z2058,Z3333⟩,⟨⟨Z643,Z4137,Z643,Z643⟩,(R u32 Z1395 32),(R Z2324 u111 111),Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨Z289,Z3955,Z289,Z289⟩,(R u82 Z1103 82),Z1969,Z2958⟩,⟨⟨Z488,Z4042,Z488,Z488⟩,Z1262,(R Z2115 u97 97),Z3460⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,Z1430,Z2351,Z3684⟩,⟨Z917,(R Z1768 u43 43),Z2670,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3899,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u108 (R u98 Z1836 98) 108),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z329,(R Z3979 u79 79),Z329,Z329⟩,Z1156,Z2018,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4085,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u82 Z1322 82),(R u108 (R u107 Z2253 107) 108),Z3538⟩,⟨Z782,(R u125 Z1492 125),(R (R Z2458 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3919 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z1882,Z2872⟩,⟨⟨Z401,Z4005,Z401,Z401⟩,(R u32 Z1191 32),Z2043,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,(R (R Z1366 u31 31) u59 59),Z2281,Z3582⟩,⟨Z814,Z1532,(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u98 Z1938 98),Z2912⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1234 u96 96),Z2070,Z3341⟩,⟨⟨Z653,Z4142,Z653,Z653⟩,Z1403,(R u62 Z2332 62),Z3633⟩,⟨(R u18 Z898 18),(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),Z3839⟩⟩,⟨⟨⟨Z300,Z3959,Z300,Z300⟩,(R u82 Z1113 82),(R Z1983 u55 55),Z2968⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,Z1271,(R u34 Z2134 34),Z3465⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,(R Z1442 u96 96),Z2362,Z3691⟩,⟨Z935,(R u107 Z1780 107),Z2679,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R Z1795 u97 97),Z2691⟩,⟨⟨Z308,(R Z3965 u79 79),Z308,Z308⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),(R u62 Z2978 62)⟩,⟨⟨Z513,Z4055,Z513,Z513⟩,Z1286,(R u108 (R u98 Z2154 98) 108),Z3493⟩,⟨Z735,Z1453,(R Z2378 u126 126),Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1852,Z2757⟩,⟨⟨Z342,Z3985,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),Z2026,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z590 u44 44),Z4097,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1331 82),(R u108 (R u107 Z2258 107) 108),Z3545⟩,⟨(R u32 Z787 32),(R u32 Z1502 32),(R u108 Z2474 108),Z3774⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3924,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,(R (R Z1904 u97 97) u117 117),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,(R u32 Z1200 32),Z2051,Z3319⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,Z1381,(R Z2300 u61 61),Z3595⟩,⟨(R (R Z826 u79 79) u96 96),(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨Z276,Z3944,Z276,Z276⟩,Z1076,(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1247,(R u107 Z2093 107),Z3424⟩,⟨⟨(R Z667 u79 79),Z4147,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u32 Z1412 32),(R u62 Z2341 62),Z3642⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2652,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u34 Z1811 34),Z2697⟩,⟨⟨Z315,(R Z3972 u79 79),Z315,Z315⟩,Z1132,(R (R Z2010 u111 111) u119 119),(R Z3012 u126 126)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,(R u18 Z1297 18),(R u108 (R u107 Z2198 107) 108),Z3500⟩,⟨(R Z749 u31 31),(R (R Z1469 u31 31) u61 61),(R u63 Z2392 63),Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1866,(R u62 Z2768 62)⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),Z2030,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u108 Z604 108),Z4106,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1341,(R u108 Z2266 108),Z3560⟩,⟨(R u32 Z791 32),(R u62 Z1507 62),Z2499,Z3789⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3931,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1039,(R u34 Z1911 34),Z2904⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1212,Z2055,Z3325⟩,⟨⟨Z633,Z4134,Z633,Z633⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2597,Z3829⟩⟩,⟨⟨⟨Z283,Z3951,Z283,Z283⟩,(R u18 Z1087 18),Z1959,Z2948⟩,⟨⟨Z478,Z4038,Z478,Z478⟩,Z1256,(R u107 Z2103 107),Z3445⟩,⟨⟨Z694,(R Z4153 u117 117),Z694,Z694⟩,Z1424,(R u62 Z2345 62),Z3665⟩,⟨(R u82 Z912 82),Z1746,Z2656,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u108 (R u98 Z1827 98) 108),Z2719⟩,⟨⟨Z319,(R (R Z3976 u79 79) u117 117),Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z2015,Z3086⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,(R u18 Z1306 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3524⟩,⟨Z779,(R u125 Z1480 125),Z2435,Z3759⟩⟩,⟨⟨⟨Z172,Z3915,Z172,Z172⟩,(R u82 Z1007 82),Z1874,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,(R u32 Z1187 32),Z2040,(R u62 Z3197 62)⟩,⟨⟨(R u108 Z610 108),Z4110,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1355,Z2276,Z3575⟩,⟨Z795,(R u62 (R u32 Z1513 32) 62),(R (R Z2537 u97 97) u117 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3935 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1048,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4022,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,Z2059,Z3335⟩,⟨⟨Z650,Z4138,Z650,Z650⟩,(R u32 Z1399 32),Z2329,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨Z293,(R Z3956 u117 117),Z293,Z293⟩,(R u82 Z1107 82),Z1971,(R Z2962 u123 123)⟩,⟨⟨Z489,Z4043,Z489,Z489⟩,Z1264,Z2117,Z3462⟩,⟨⟨Z718,(R Z4158 u117 117),Z718,Z718⟩,Z1436,Z2356,Z3686⟩,⟨Z922,(R Z1770 u43 43),Z2671,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z330,Z3981,Z330,Z330⟩,Z1158,Z2019,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z558 107),Z4088,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1323 82),(R u108 (R u107 Z2254 107) 108),Z3539⟩,⟨(R u32 Z783 32),(R u125 Z1493 125),(R Z2459 u64 64),Z3763⟩⟩,⟨⟨⟨Z194,Z3920,Z194,Z194⟩,(R u82 Z1011 82),Z1887,Z2875⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,Z1192,Z2044,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3589⟩,⟨Z816,Z1534,(R u34 (R u18 Z2557 18) 34),Z3805⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3940 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R u98 Z1942 98),Z2921⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2083,Z3382⟩,⟨⟨Z654,(R Z4143 u117 117),Z654,Z654⟩,Z1404,Z2333,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1726 34),(R Z2644 u123 123),Z3841⟩⟩,⟨⟨⟨Z302,(R Z3961 u79 79),Z302,Z302⟩,(R u82 Z1114 82),(R Z1984 u55 55),Z2969⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,Z1273,(R u34 Z2135 34),Z3467⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,(R Z1443 u96 96),Z2364,Z3692⟩,⟨Z936,(R u107 Z1789 107),Z2680,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
