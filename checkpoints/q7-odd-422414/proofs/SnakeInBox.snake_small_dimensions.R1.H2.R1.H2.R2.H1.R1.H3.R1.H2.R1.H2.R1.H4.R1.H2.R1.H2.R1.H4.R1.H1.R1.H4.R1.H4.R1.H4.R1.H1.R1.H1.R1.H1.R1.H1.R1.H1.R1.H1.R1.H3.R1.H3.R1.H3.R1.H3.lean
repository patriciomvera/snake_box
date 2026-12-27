import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2575826 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 811075) (lf 68726792478797) (lf 11678187566)) (node (lf 14161240211) (lf 5436432399) (lf 13872528070709319761976) (lf 1491056)) (node (lf 127005875364007) (lf 123709622395033) (lf 3359023) (lf 133056342933606)) (node (lf 133603213631667) (lf 123710025113761) (lf 3408231) (lf 133603213631667))) (node (node (lf 10268844169) (lf 843847) (lf 62129722695729) (lf 12215091228)) (node (lf 6107127819) (lf 62128917192777) (lf 16980484317) (lf 13087801408)) (node (lf 58827831894059) (lf 999920078253867162) (lf 3350935) (lf 58827831894059)) (node (lf 12349530278) (lf 827491) (lf 3408241) (lf 12349530278))) (node (node (lf 13624270987) (lf 15638143177) (lf 134706483716307) (lf 12885426211)) (node (lf 10537312397) (lf 5973385299) (lf 3187075) (lf 15436636262)) (node (lf 1433647) (lf 53332555702301) (lf 3359055) (lf 1433647)) (node (lf 1531963) (lf 1071984270166769830) (lf 3506553) (lf 1531963))) (node (node (lf 96216999387275) (lf 5436448843) (lf 112434528969722038816768052) (lf 11677769774)) (node (lf 864779649611399312) (lf 729171) (lf 3359007) (lf 138553095848026)) (node (lf 62126769446959) (lf 123709890863261) (lf 3473755) (lf 62126769446959)) (node (lf 16913006778) (lf 1630362445917470794) (lf 95667175669776) (lf 16913006778)))) (node (node (node (lf 1204363) (lf 1859779) (lf 110016382146554406048989228) (lf 1245251)) (node (lf 116558702747794) (lf 183623811153934) (lf 136905574121656) (lf 105565599039546)) (node (lf 1368201) (lf 1117012018828214424) (lf 3522863) (lf 136355146301546)) (node (lf 133053390700723) (lf 1013431976714698912) (lf 3178857) (lf 133053390700723))) (node (node (lf 1138699) (lf 5436416071) (lf 13577380161132188991568) (lf 13087506460)) (node (lf 120407060603027) (lf 123159329734800) (lf 1949918) (lf 126456722931776)) (node (lf 102816082649227) (lf 1810525) (lf 3506497) (lf 102816082649227)) (node (lf 171528109367348) (lf 1892455) (lf 3506545) (lf 171528109367348))) (node (node (lf 7453250302387237781643) (lf 7181393995) (lf 134156727894226) (lf 15435874339)) (node (lf 221199) (lf 7852499029) (lf 3293443) (lf 1597552)) (node (lf 1360113478899417102) (lf 123709890978005) (lf 3490127) (lf 1360113478899417102)) (node (lf 172627285327898) (lf 62129454243913) (lf 3391869) (lf 172627285327898))) (node (node (lf 95667176464518) (lf 5436448781) (lf 139104664576213) (lf 133052584837166)) (node (lf 417827) (lf 1777753) (lf 3522847) (lf 15033303136)) (node (lf 62125695672337) (lf 15034212570) (lf 3375457) (lf 62125695672337)) (node (lf 1441222253865271344) (lf 131407546245347) (lf 9664225296) (lf 1441222253865271344)))) (node (node (node (lf 11208302727) (lf 1679561) (lf 16913375466) (lf 15436284006)) (node (lf 972878685320454280) (lf 6510223437) (lf 68727329366109) (lf 123157785346106)) (node (lf 1908913) (lf 50033349713947) (lf 3178809) (lf 16912449648)) (node (lf 7852171315) (lf 63229100089443) (lf 3359083) (lf 7852171315))) (node (node (lf 5033287691) (lf 7047094345) (lf 13577380161131920359472) (lf 126454307012636)) (node (lf 120409073868947) (lf 7718215763) (lf 8658067521) (lf 136352327729216)) (node (lf 102266259726474) (lf 53332555816989) (lf 3227973) (lf 102266259726474)) (node (lf 136902151184567) (lf 1612345848116297766) (lf 3424627) (lf 136902151184567))) (node (node (lf 1171471) (lf 99740291233316286277107722) (lf 2007157) (lf 16912449571)) (node (lf 123705863938201) (lf 16443416787) (lf 3514795) (lf 16913031292)) (node (lf 792729753094504590) (lf 139103053766869) (lf 3342675) (lf 792729753094504590)) (node (lf 12550758555) (lf 13282196222757368004680) (lf 3408255) (lf 12550758555))) (node (node (lf 6493974569610265067656) (lf 14832738507) (lf 138555110105300) (lf 12886392896)) (node (lf 161631296610338) (lf 8120967257) (lf 3309861) (lf 15435874405)) (node (lf 106114751783057) (lf 1585337444088905816) (lf 3490145) (lf 106114751783057)) (node (lf 12953526449) (lf 1071986469458690218) (lf 9664503824) (lf 12953526449)))) (node (node (node (lf 13356032135) (lf 1630279) (lf 16040943791) (lf 16644243576)) (node (lf 3959660571) (lf 7584096337) (lf 1711438235534458972) (lf 12483166266)) (node (lf 1044936280432230536) (lf 1558295504352788506) (lf 3440955) (lf 1044936280432230536)) (node (lf 101167352135846) (lf 133606435250403) (lf 3178861) (lf 101167352135846))) (node (node (lf 9597722763) (lf 15638012103) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 1279072873654468628) (lf 133605361344659) (lf 8657969249) (lf 15033172035)) (node (lf 3288703019) (lf 68725718605853) (lf 3162443) (lf 3288703019)) (node (lf 12953526425) (lf 127008828350631) (lf 3252619) (lf 12953526425))) (node (node (lf 3154255887) (lf 981896882577490058) (lf 68727329415253) (lf 11677491246)) (node (lf 106113677861009) (lf 16443482325) (lf 3522833) (lf 128657491050586)) (node (lf 1071952929991475342) (lf 139103053766813) (lf 3490135) (lf 1071952929991475342)) (node (lf 16980123835) (lf 16712016073) (lf 3539327) (lf 16980123835))) (node (node (lf 7674638256168252833928) (lf 14027432077) (lf 66527500640313) (lf 15033876576)) (node (lf 15503581351) (lf 136904298930389) (lf 3309863) (lf 16643981413)) (node (lf 63225878454323) (lf 123710025212113) (lf 3260771) (lf 63225878454323)) (node (lf 1597507) (lf 1941613) (lf 136349106503696) (lf 1597507))))) (node (node (node (node (lf 1138823) (lf 1630403) (lf 68726792478765) (lf 1491096)) (node (lf 14161436819) (lf 5436399631) (lf 136905641238745) (lf 16241836146)) (node (lf 127005875298439) (lf 136904298930329) (lf 3408175) (lf 136354877866086)) (node (lf 133602945163411) (lf 1013431976714764496) (lf 3424615) (lf 133602945163411))) (node (node (lf 110511187435657) (lf 127007083520135) (lf 70926084186161) (lf 102265050841116)) (node (lf 6107389979) (lf 123709085556881) (lf 139104597410012) (lf 119859653066816)) (node (lf 58827831861259) (lf 999920078253801626) (lf 3375425) (lf 58827831861259)) (node (lf 12282380454) (lf 860261) (lf 3441009) (lf 12282380454))) (node (node (lf 11476885643) (lf 1663051) (lf 134706483716275) (lf 1597475)) (node (lf 121506572181645) (lf 6241820755) (lf 3195139) (lf 15704342595)) (node (lf 26941189349391) (lf 68725987057693) (lf 3408207) (lf 26941189349391)) (node (lf 32439015923739) (lf 1071983720075411622) (lf 3187075) (lf 32439015923739))) (node (node (lf 96216999387271) (lf 6241755211) (lf 112434676543674628493180980) (lf 126455514972206)) (node (lf 1008911880453062800) (lf 729159) (lf 3408159) (lf 15033213024)) (node (lf 62125695688721) (lf 139103322218653) (lf 3490139) (lf 62125695688721)) (node (lf 16912957596) (lf 1630362445917470762) (lf 12214992912) (lf 16912957596)))) (node (node (node (lf 1597579) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 14630977626)) (node (lf 828750302635262088) (lf 183623811121166) (lf 136905573990584) (lf 12482797626)) (node (lf 1908903) (lf 1794139) (lf 3162419) (lf 138554169589866)) (node (lf 133053122240658) (lf 1013431976446263456) (lf 3260777) (lf 133053122240658))) (node (node (lf 1006739467) (lf 5973286983) (lf 13577380161132188991536) (lf 119857237147676)) (node (lf 102814874558603) (lf 123159329702032) (lf 8658067577) (lf 128655746220096)) (node (lf 129205167055019) (lf 53332555817045) (lf 3522881) (lf 129205167055019)) (node (lf 171531867463732) (lf 57731273482311) (lf 3539313) (lf 171531867463732))) (node (node (lf 86321394720907) (lf 6107521035) (lf 134156727894194) (lf 15704342563)) (node (lf 19193348110) (lf 7852433429) (lf 3326211) (lf 16643981379)) (node (lf 1360113478899384334) (lf 123709890977997) (lf 3539279) (lf 1360113478899384334)) (node (lf 1414162721943142426) (lf 66527500755017) (lf 3416479) (lf 1414162721943142426))) (node (node (lf 95667109314694) (lf 7315628109) (lf 139104933028053) (lf 136351119769646)) (node (lf 811043) (lf 6510288981) (lf 3178789) (lf 133055940280416)) (node (lf 62126769446929) (lf 1843297) (lf 3408225) (lf 62126769446929)) (node (lf 175930450911288) (lf 130307900137643) (lf 13087408144) (lf 175930450911288)))) (node (node (node (lf 13355786375) (lf 1745097) (lf 15906717900) (lf 15704719466)) (node (lf 7969822190145161560200) (lf 7583965261) (lf 14020102025498824900700) (lf 12483076154)) (node (lf 1515657) (lf 1558296054712647754) (lf 3211577) (lf 136355683172466)) (node (lf 3825639445) (lf 106993846205060452603936802) (lf 3391851) (lf 3825639445))) (node (node (lf 2885902347) (lf 7047159881) (lf 1990771) (lf 128653330300956)) (node (lf 120409073868939) (lf 7718264915) (lf 8658034801) (lf 138551351017536)) (node (lf 128655344124075) (lf 68725718605909) (lf 3260741) (lf 128655344124075)) (node (lf 12416639129) (lf 1612345848116068390) (lf 3539315) (lf 12416639129))) (node (node (lf 1140973579) (lf 129207314784459) (lf 68727597867123) (lf 12215238702)) (node (lf 106113677893777) (lf 14832836821) (lf 3547567) (lf 123159932829786)) (node (lf 1071953480082866342) (lf 121510733455517) (lf 3359063) (lf 1071953480082866342)) (node (lf 102816351084699) (lf 13282196226605860028488) (lf 3441023) (lf 102816351084699))) (node (node (lf 7674566190327676371080) (lf 15906480331) (lf 2039929) (lf 1491011)) (node (lf 161635054706722) (lf 8120901705) (lf 3326245) (lf 15704342629)) (node (lf 12953460881) (lf 1585337444088905808) (lf 3514795) (lf 12953460881)) (node (lf 12953526433) (lf 1071986469458493610) (lf 126453501706256) (lf 12953526433)))) (node (node (node (lf 891803995215036551) (lf 598087) (lf 16040911023) (lf 16912679036)) (node (lf 6107144219) (lf 6510223377) (lf 139104664527069) (lf 136351925076026)) (node (lf 1400875) (lf 122610379350227) (lf 3473723) (lf 1400875)) (node (lf 101167352135846) (lf 128658297348290) (lf 3244397) (lf 101167352135846))) (node (node (lf 11476770955) (lf 14564335817) (lf 1666395641519816754) (lf 11677319203)) (node (lf 1279072873654468620) (lf 981901281160872082) (lf 8657969217) (lf 15033983072)) (node (lf 7315234859) (lf 68725987057749) (lf 3244363) (lf 7315234859)) (node (lf 16711688377) (lf 1071984270166999238) (lf 3375481) (lf 16711688377))) (node (node (lf 3154239499) (lf 1053954476615417994) (lf 68727329415221) (lf 13087653934)) (node (lf 123705863905425) (lf 14832803989) (lf 3244315) (lf 14630649946)) (node (lf 1450033) (lf 139103322218709) (lf 3359067) (lf 1450033)) (node (lf 16980074653) (lf 1925227) (lf 10201726992) (lf 16980074653))) (node (node (lf 10403094675) (lf 15906611405) (lf 13872528070710125199448) (lf 1491045)) (node (lf 12282290311) (lf 123709622493337) (lf 3162411) (lf 16912449637)) (node (lf 1378133375302656034) (lf 123710025212065) (lf 3309923) (lf 1378133375302656034)) (node (lf 581699) (lf 68727060930667) (lf 138548129792016) (lf 581699))))) (node (node (node (node (lf 1204359) (lf 1663171) (lf 68727060930637) (lf 12483493946)) (node (lf 86321931657363) (lf 5033746447) (lf 136905641238713) (lf 16644489336)) (node (lf 1450151) (lf 136903761928345) (lf 3457327) (lf 138553901154406)) (node (lf 133603213598867) (lf 8302034753247350751392) (lf 3457383) (lf 133603213598867))) (node (node (lf 13490069641) (lf 109964519030918) (lf 62129722499121) (lf 105563585773596)) (node (lf 10404369013426366930954) (lf 123709085524113) (lf 3129472) (lf 123158187999296)) (node (lf 90067113590792198824411146) (lf 990912328639266970) (lf 3408193) (lf 90067113590792198824411146)) (node (lf 1515577) (lf 893029) (lf 3457393) (lf 1515577))) (node (node (lf 13624369291) (lf 6107537483) (lf 134706483585203) (lf 14630469667)) (node (lf 14832345237) (lf 6241853525) (lf 3227907) (lf 15705071722)) (node (lf 26941189316623) (lf 68725718556701) (lf 3440975) (lf 26941189316623)) (node (lf 172627285393450) (lf 1908841) (lf 3219847) (lf 172627285393450))) (node (node (lf 79174434898054) (lf 7315497035) (lf 139104933028083) (lf 128654538260526)) (node (lf 319523) (lf 680007) (lf 3473695) (lf 126458870415456)) (node (lf 35737416605713) (lf 9298154428528259072156) (lf 3244381) (lf 35737416605713)) (node (lf 16913006748) (lf 1630362445917274154) (lf 102264245534736) (lf 16913006748)))) (node (node (node (lf 1597587) (lf 1679555) (lf 110016824881924623227781164) (lf 15033630816)) (node (lf 972865490711117960) (lf 183623408467982) (lf 136904768684216) (lf 13087752250)) (node (lf 1515697) (lf 51133398278219) (lf 3277107) (lf 16241279088)) (node (lf 133053390676114) (lf 1013430876934635680) (lf 3309929) (lf 133053390676114))) (node (node (lf 1812062219) (lf 7047028807) (lf 13577312604388730732592) (lf 123155772080156)) (node (lf 120407060603019) (lf 1728595) (lf 8658067569) (lf 12885819456)) (node (lf 129204361715851) (lf 53332555817037) (lf 3547567) (lf 129204361715851)) (node (lf 12953526455) (lf 57731273252903) (lf 3359091) (lf 12953526455))) (node (node (lf 112710479126669) (lf 7181262859) (lf 134156727763122) (lf 917539)) (node (lf 88521223381137) (lf 14564368595) (lf 3350935) (lf 16644595832)) (node (lf 1360112928808026126) (lf 139103322218715) (lf 3162451) (lf 1360112928808026126)) (node (lf 12550824107) (lf 66528037642313) (lf 3359103) (lf 12550824107))) (node (node (lf 10035389073414974177288) (lf 6241755149) (lf 136355885498580) (lf 138550143057966)) (node (lf 1315106070263595042) (lf 8120901717) (lf 3195173) (lf 136354475212896)) (node (lf 12953460911) (lf 53332555800657) (lf 3440993) (lf 12953460911)) (node (lf 175930450911280) (lf 129207851638955) (lf 119856431841296) (lf 175930450911280)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 16913375436) (lf 1245296)) (node (lf 1269787) (lf 6510223433) (lf 1711438235534524524) (lf 126456320278586)) (node (lf 1908921) (lf 1558296054712647706) (lf 3359035) (lf 138555109113976)) (node (lf 7852204085) (lf 106994141352965631956762658) (lf 3441003) (lf 7852204085))) (node (node (lf 5033385995) (lf 14027399367) (lf 64329148555347) (lf 10469900316)) (node (lf 837755303000948874) (lf 12470512453668838203458) (lf 8658034785) (lf 14630469699)) (node (lf 128654538793098) (lf 51133398294557) (lf 3293509) (lf 128654538793098)) (node (lf 16711622839) (lf 1612345298024710182) (lf 3309941) (lf 16711622839))) (node (node (lf 3154255887) (lf 129206375243915) (lf 66528306159701) (lf 102266258800686)) (node (lf 123705863938193) (lf 16443449557) (lf 3383707) (lf 14630559834)) (node (lf 1071953480082866318) (lf 139103053766861) (lf 3424599) (lf 1071953480082866318)) (node (lf 102816283967642) (lf 136904835915977) (lf 3473791) (lf 102816283967642))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 66528306077753) (lf 1597622)) (node (lf 12282355879) (lf 66526963769429) (lf 3162407) (lf 917605)) (node (lf 105564995960976) (lf 1585337444088873040) (lf 3539297) (lf 105564995960976)) (node (lf 12953460897) (lf 1062978719843958954) (lf 128652524994576) (lf 12953460897)))) (node (node (node (lf 17717329929) (lf 6912811079) (lf 131407344877742) (lf 10469269532)) (node (lf 50031738724379) (lf 7583965201) (lf 16980549869) (lf 138550948364346)) (node (lf 58827831877675) (lf 122610245066955) (lf 3506491) (lf 58827831877675)) (node (lf 12349530290) (lf 133056343859394) (lf 3285391) (lf 12349530290))) (node (node (lf 10403045515) (lf 15638077641) (lf 1666395641519685682) (lf 1490979)) (node (lf 10537361557) (lf 1089987672217763986) (lf 8657838145) (lf 1597541)) (node (lf 3288702989) (lf 53332555767837) (lf 3293515) (lf 3288702989)) (node (lf 136902151184537) (lf 1071984270166999206) (lf 3424633) (lf 136902151184537))) (node (node (lf 122891) (lf 1053962173196812426) (lf 68727597867093) (lf 119858445107246)) (node (lf 123708011454617) (lf 16443416725) (lf 3391773) (lf 133055537627226)) (node (lf 35737416622125) (lf 123709890928797) (lf 3391835) (lf 35737416622125)) (node (lf 16980123805) (lf 59930565173291) (lf 85771570872336) (lf 16980123805))) (node (node (lf 12013707411) (lf 15906480269) (lf 13872528070710125199416) (lf 15436529766)) (node (lf 15503646887) (lf 136903762026649) (lf 3244331) (lf 128658296356966)) (node (lf 1378164161628233762) (lf 123710025179345) (lf 3342691) (lf 1378164161628233762)) (node (lf 614467) (lf 62129722712141) (lf 10470227996) (lf 614467))))) (node (node (node (node (lf 1597575) (lf 1728707) (lf 68727060930605) (lf 12886147136)) (node (lf 117108525703317) (lf 183623811153990) (lf 136905574121688) (lf 16912924796)) (node (lf 1515687) (lf 1008925627771322520) (lf 3506479) (lf 15704391786)) (node (lf 102266796662930) (lf 1013431976714764448) (lf 3506535) (lf 102266796662930))) (node (node (lf 13490135177) (lf 1646665) (lf 70926084153393) (lf 10469531676)) (node (lf 102814874558611) (lf 114912656949392) (lf 1958111) (lf 12885729344)) (node (lf 90068884478223274941366282) (lf 999919527894007962) (lf 3473729) (lf 90068884478223274941366282)) (node (lf 66524816023605) (lf 958565) (lf 3482023) (lf 66524816023605))) (node (node (lf 13624500363) (lf 7181279307) (lf 133605898215603) (lf 15033172003)) (node (lf 8117288054694580748428) (lf 5973385237) (lf 3260675) (lf 917571)) (node (lf 1360113478899417126) (lf 105181121517887267174711324) (lf 3457359) (lf 1360113478899417126)) (node (lf 172627285393434) (lf 66528037642343) (lf 3375485) (lf 172627285393434))) (node (node (lf 95667176464522) (lf 6241787981) (lf 136905641320661) (lf 11677859886)) (node (lf 352291) (lf 188022394601542) (lf 3490079) (lf 128657893703776)) (node (lf 62126769446957) (lf 15101321435) (lf 3318163) (lf 62126769446957)) (node (lf 1581121) (lf 1630361895557480490) (lf 105562780467216) (lf 1581121)))) (node (node (node (lf 106662426919046) (lf 1745091) (lf 139104127639757) (lf 1245285)) (node (lf 972878685320454292) (lf 1712209) (lf 2072701) (lf 119859250413626)) (node (lf 1450121) (lf 51133398212635) (lf 3309875) (lf 16643981424)) (node (lf 3825639475) (lf 1859683) (lf 3342697) (lf 3825639475))) (node (node (lf 2885804043) (lf 5973352521) (lf 13577380161132188794928) (lf 10469810204)) (node (lf 120409073885339) (lf 6107603027) (lf 8658067553) (lf 133053792796736)) (node (lf 129205167022219) (lf 68725987057755) (lf 3178821) (lf 129205167022219)) (node (lf 106115288719513) (lf 1612345848116297798) (lf 3391859) (lf 106115288719513))) (node (node (lf 112160656171146) (lf 58829979607051) (lf 133605831098546) (lf 16643981347)) (node (lf 106113677893785) (lf 14832804051) (lf 3482023) (lf 16912449603)) (node (lf 96218744414351) (lf 123709890977949) (lf 3277139) (lf 96218744414351)) (node (lf 12550824091) (lf 13282160193960349040712) (lf 3383707) (lf 12550824091))) (node (node (lf 114908697043081) (lf 14027432139) (lf 138554908754132) (lf 12483739706)) (node (lf 1368103) (lf 6510288969) (lf 3227941) (lf 138553498501216)) (node (lf 11879702673) (lf 12987084341976316444752) (lf 3473761) (lf 11879702673)) (node (lf 1441222253865271344) (lf 1071986469458690250) (lf 123154966773776) (lf 1441222253865271344)))) (node (node (node (lf 13355835527) (lf 116561924391106) (lf 16040943847) (lf 16241590386)) (node (lf 1946378251) (lf 7583965257) (lf 1711438235534524508) (lf 128655343566906)) (node (lf 1908873) (lf 1558296054712582170) (lf 3391803) (lf 1908873)) (node (lf 101717107957927) (lf 106994141370980030466244642) (lf 3457387) (lf 101717107957927))) (node (node (lf 5033517067) (lf 14564270279) (lf 64329148424243) (lf 136349911810076)) (node (lf 1286173) (lf 133605361361107) (lf 8658034753) (lf 14631329882)) (node (lf 128655344099466) (lf 68725718605901) (lf 3342661) (lf 128655344099466)) (node (lf 136901614297241) (lf 131407277777123) (lf 3342709) (lf 136901614297241))) (node (node (lf 139279) (lf 129207314768011) (lf 66528306159669) (lf 105564793733166)) (node (lf 123708011454621) (lf 14564368533) (lf 3211529) (lf 126458467762266)) (node (lf 1071953480082833550) (lf 121510733389981) (lf 3473751) (lf 1071953480082833550)) (node (lf 12953542813) (lf 16712016103) (lf 3506559) (lf 12953542813))) (node (node (lf 7674638256168252850312) (lf 15906513101) (lf 66528305946681) (lf 14631223386)) (node (lf 11745419399) (lf 66526963769417) (lf 3211559) (lf 16241279077)) (node (lf 1466419) (lf 123710025212121) (lf 3162467) (lf 1466419)) (node (lf 106115221553312) (lf 1071985919098699946) (lf 9664593936) (lf 106115221553312)))) (node (node (node (lf 84122371432583) (lf 6912811079) (lf 62129722695761) (lf 95667980976156)) (node (lf 3959644171) (lf 62128917192781) (lf 16980549853) (lf 12885450816)) (node (lf 32438747488267) (lf 999920078253867210) (lf 3522875) (lf 32438747488267)) (node (lf 101167352135846) (lf 133056612294850) (lf 3375473) (lf 101167352135846))) (node (node (lf 11476787339) (lf 14027399305) (lf 1666395090623021106) (lf 12482723875)) (node (lf 14832378013) (lf 1744981) (lf 3162371) (lf 15435874371)) (node (lf 7315267629) (lf 68725987057741) (lf 3342667) (lf 7315267629)) (node (lf 16711622809) (lf 1044962122311188646) (lf 3449251) (lf 16711622809))) (node (node (lf 385039) (lf 1679437) (lf 68727597867061) (lf 123156980039726)) (node (lf 123708011454609) (lf 5973368903) (lf 3490077) (lf 136354072559706)) (node (lf 35737416622097) (lf 139103322218701) (lf 3440987) (lf 35737416622097)) (node (lf 12886425756) (lf 59930564976683) (lf 9663963152) (lf 12886425756))) (node (node (lf 12013756563) (lf 8707854109071898132620) (lf 13872528070710125068344) (lf 15704965226)) (node (lf 100617059360903) (lf 136904298930377) (lf 3309867) (lf 15435956326)) (node (lf 102816619585683) (lf 123710025179297) (lf 3359079) (lf 102816619585683)) (node (lf 680003) (lf 62129722712109) (lf 1245219) (lf 680003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e2f781630cbd 0x195a38cc3a50815 0x179a38dc16302d6 0x1c7638d85e102c2) (w 0x1bb438fc299050d 0x8041d747218e1e 0x3ac1d8472383f6 0x8ec10b472581ca)) (q (w 0x1ca60b585f88e4f 0x15fa395c71d0861 0x173c270472d8b9e 0x1bb2397c52309c3) (w 0x1842398c6e5078e 0x173c2914733878e 0x14ae269852a8e6b 0x168a39bc5bf0b79))) (q (q (w 0x28c34845a38b7e 0x1cee1cc83ba8e73 0x15b239ec5cf0a01 0x11ea2b6c5bd0b7e) (w 0x13842b445bd878e 0x13542e684a48e7f 0x1d0e2e785ba8e83 0x15a43a2c5cf0b99)) (q (w 0x1d261ba8747894a 0x16f41d7872d0b75 0x173c28a472d878e 0x1d2e26785848a2b) (w 0x41c0ce474d876a 0x16ea3a8c1a30e9f 0x1d4e25287458e8a 0x672280c7350a01)))) (q (q (q (w 0x9bc3934755834a 0x1d5e2e7859e8e4f 0x1d6625284310b9a 0x166a274c4d309d1) (w 0x82c20585310b72 0x1d6e09581588817 0x12923aec73d0b3d 0x139c268875f8bae)) (q (w 0x14142d384e48ec3 0xed407781a28ec7 0x81410483ee8ecb 0x1da605180ca8ecf) (w 0x1dae37f80fd0d01 0x5223b6c3c70e55 0xbc43a4476f8242 0x10c23b8c6910d36))) (q (q (w 0x167c0f7837508f2 0x3a3b9c5230ad2 0x170c2854775830a 0x142e076817d09d6) (w 0x1dde255845f0929 0x32a2bfc7570afd 0x148c0f547638ec6 0x1dee28a85228ef3)) (q (w 0x1df606780d10d49 0x1a8c352834d0d65 0xe2416687268eff 0xd9c1918321070e) (w 0x1e0e08083bc8f03 0x11323c2c3030919 0x75c34e478788ca 0x76c34447898d66))))) (q (q (q (q (w 0x15c23c4c78903ba 0x1e36294878b8ae6 0x17543c7c5a70a8d 0x15223c8c4a50516) (w 0x1e4e28385498ae6 0x7b42e485cb0a49 0x29c055800e8a4b 0x1e5e2e7855a8f2b)) (q (w 0x145a3ccc4d10a39 0x1e76271879b8b96 0x1bba3ccc7990ac5 0x1a84007479f8962) (w 0x1aee35d800e8f43 0x13cc10584cd0a6d 0x1e962e984a48f47 0x1e9e1af835b042d))) (q (q (w 0x2d2282c4cf0a09 0xc7a3d4c00b001a 0x71a3d5c205040e 0x1c9c18f47ad82ee) (w 0x1ebe1b3834d0712 0x154a3d8c5bf0aa9 0x9dc25147b38b9e 0x3a3dac21708da)) (q (w 0x134c28447b78cea 0x1ee63d885448a13 0x1a123ddc355042d 0x15a23dec67905e2) (w 0x172c2e447bf8f66 0x134626884e68f83 0x3b428985c509d9 0x1f16297820a8f87)))) (q (q (q (w 0x133607684cd09e5 0x64e10581930a6e 0x1232279c4650915 0x1e340f647c78216) (w 0x1f2609581528f1b 0x112a3e5c12b07e5 0xe641f847cd88ca 0x1f462e785408f9f)) (q (w 0x15723e9c28b0ad2 0x12ec35847d58b96 0x12ac37647d78966 0x12e437647d9895e) (w 0x12d435847db8966 0x12dc37647dd8d4a 0x1a123eec7dd097a 0x12323efc679096a))) (q (q (w 0x7dc18187e18222 0x2223f1c1af01ba 0xf02062c2db018a 0x17323f2c1010836) (w 0x1cd625281ed0e6a 0x6aa3f3c3c70765 0x3a0d5c6f90f86 0xe4437347c38cb6)) (q (w 0x18b404d86d28fd3 0x1fb609481548fd7 0x1fbe07a816d02ad 0x1fc634a80990c61) (w 0x139c3f9c5730bad 0x1ba425a870e89cf 0x5fc0ce47db8fb6 0x1fde26785a48feb)))))) (q (q (q (q (q (w 0x1b4a3fcc2f10cd5 0x1fee31686ef0672 0x16423fec2770829 0x4840e445918b9e) (w 0x20060af81ee8fff 0x1464401c5bf0b61 0xfc03845198876 0x173c2d6403b8076)) (q (w 0x7ac3bd81c68b5b 0x20162e184be8ef7 0x201e076800109d6 0x16ba404c45508fd) (w 0x4840a6480b8b96 0x16bc2e58580901b 0x203e16b80888b5f 0x14060a4850103d9))) (q (q (w 0x2408c1770331 0x10f225fc4c1097e 0x172c28144c188a6 0x48433548138a2e) (w 0x134c28f48158d36 0x205e1c783ee89a7 0x2066021804507ed 0xfda40dc3f90929)) (q (w 0x120240ec03f0082 0x1d5c2a0481f878e 0x169426785268eaf 0xd461a887ba899f) (w 0x165a3ddc0b10641 0x4140aa48218b4e 0x209623684a29047 0xaf22c9c5cb0b25)))) (q (q (q (w 0x16fc2ca482785a2 0x134c0e245958b62 0x1d763ae81488b63 0x20a61028207064d) (w 0x11fa2a6c5c30a99 0x170c29c482b88a2 0x199c0af85f68a73 0x20be0a08161105b)) (q (w 0x1262416c71d1059 0x1ecc2cf483187f6 0x20ce1fd842e8f67 0x85a41ac5bf0b05) (w 0x1d0c2a048378696 0x20e617f82168e87 0x20da41dc46f090d 0xe4435548378692))) (q (q (w 0xf14246483d8d52 0x121c08a848a907f 0x210e41083e49083 0x146e28d85050291) (w 0x135626a85c70931 0x82c00088050a5d 0x106c20c839a900b 0x211e24f8470908b)) (q (w 0x21260ec81d706c9 0xe1a425c1810345 0x122213ac38b04ea 0x6040ea484d878a) (w 0x1e8e3d180ec909f 0x21461c4823b070d 0xe2a429c2d50945 0x9410b4855847a))))) (q (q (q (q (w 0x12bc25e86b2804b 0x216611b822490af 0x112242dc5730b51 0xadc190885d85b2) (w 0x1f3e20b87ce90bf 0x218619382710641 0x138a431c181089d 0x1e7406548658b96)) (q (w 0x37c151838890cf 0x12943a2847e90d3 0xdc23a2c45308ff 0x1f542e8486b8e8e) (w 0x21be252831310db 0x21c6122824b1009 0x21ce11e82350781 0xc8418f804504b5))) (q (q (w 0x21de25881ea90eb 0x129243cc44508d9 0x70c21f487b8976 0x13542ad41c387ce) (w 0x21f61fd83e089ab 0x15723dfc7bf06e9 0xabc402486590ca 0xed2440c2e710ff)) (q (w 0x1754252488381e2 0x1614443c5a7110b 0x159c27c88830b0b 0x92c11080010992) (w 0xc0417d82169113 0x20e617c88389117 0x2236124809b062d 0x15862cb85a70ac1)))) (q (q (q (w 0xa6c065873f06e9 0x208c0ac459780ae 0x129427380ca9047 0x7ba447c05f09cf) (w 0x216c2b848918e3a 0x224e0c0844a90b7 0x22561e482a10851 0xf0a44bc29906e5)) (q (w 0x226e1dd88998216 0xa3444ec8870a8d 0x228614e8666913f 0x199a451c1bb0cad) (w 0x12e433348a58966 0x22a614c8428914f 0x1052455c12f109d 0x8541cc844908d2))) (q (q (w 0x22be14a8374915b 0x220a458c30b06d1 0x159c2bd84f9072e 0x160c00084c91107) (w 0x196425285d30b7e 0xf6c21986610c76 0xeba459c2210052 0x198a45ac57b072e)) (q (w 0x1802456c8ad1166 0x22ce233884105fa 0x3c4264856709f1 0x229c32f44f98002) (w 0x119c4208839114f 0x196c45688a50cd6 0x174425248ad842a 0x172445cc5cb116f))))))) (q (q (q (q (q (q (w 0x156245ec4951177 0xdc23f9c4a50fe6 0xd0c43548bf8ad6 0x194c0c187509183) (w 0x22b632d88ad001e 0x19b4461c1db0c3d 0x682462c32f0662 0x232607d88c78366)) (q (w 0x232e2e485cb0ba1 0x82a466c8bb0925 0x172c45f45378a6e 0x19b419784930b92) (w 0x180245fc45108d2 0x22b645686531192 0xeba467c0190779 0x23461e385858b0a))) (q (q (w 0xfa425448d38cce 0x15fc1d748d58892 0xf1c14c857f8852 0x23662b9855891af) (w 0x232e25288cb0931 0x105246dc12f0ee9 0x36c15348dd842a 0xe2a46fc383070e)) (q (w 0x2409848e181b6 0x134c2ec48e3830e 0xdba472c4a50396 0x4c242dc42910b6) (w 0xba424641d383a6 0x10a41b788e7878a 0x21ec32b81bb0532 0x1cfe39f80ca91d3)))) (q (q (q (w 0x2332475c1b50919 0x19b4256844908a2 0x175c43d88a291db 0x15c41e285730912) (w 0x2104174836f10b6 0x221c2d2487b8cce 0xf1c477c429110f 0x110c14c887b0cd6)) (q (w 0x198c33384ad11da 0x103c1fc866d065e 0x23b632d88ad042e 0x17242e5856b112d) (w 0x23b422684510926 0x199c25683f9065e 0x22b410b840f0cda 0xc0c30048ed8cb6))) (q (q (w 0x11c4479c38311e3 0x9dc476865f11aa 0x196c10b840f04f6 0x1d4c2de48d5915a) (w 0x195405188e491eb 0xfdc08d86530302 0x23c442048e582ee 0x23dc468866a91ef)) (q (w 0x12b4472838f0886 0x672468c6630cce 0x194c23888e5836a 0x129c11088d1089a) (w 0x9cc476865f11aa 0x85c331840f0cda 0x74a468c65b115a 0x113c1fb80438086))))) (q (q (q (q (w 0x174c41a83ae83a7 0x6dc24484a5078a 0x110c42083070ca6 0xe3c3318667095a) (w 0x23b61e2857e91ab 0x19ac46a88e50ca5 0x8840e9838f11ae 0xc9425383670cbe)) (q (w 0xfe4468865d063e 0x199c256827b04e6 0x85c331840f0cda 0x238a0e9c65b115a) (w 0xef400c80fd11b6 0xfdc23883d70776 0xe6420b8449089e 0x85c139840f03a6))) (q (q (w 0x21ea0e9c65b115a 0x21ee33384b9088a 0x17442b585a111d1 0x114424985c90b96) (w 0x21ec22545a18972 0xa642d084a907d2 0xfa633381d307f2 0xfa22d0c1b70c01)) (q (w 0xfa6207866d065e 0xb342e4c2d11081 0x74c32d83e9042e 0x12e414c88ee87d3) (w 0xfa433583c707f2 0xfa633186670cbe 0x88421487b305cd 0x1fe41e384b90532)))) (q (q (q (w 0x88417347b38cd6 0xa643df82e690f7 0x12341cb88ec8f7f 0x14d42b381bf0af6) (w 0xbbc17586010416 0x8843df82e9115b 0x198431d86590532 0xab41fc83db0866)) (q (w 0x97c333866303a6 0x85c207866d095e 0xfa432e865b056e 0x199c3d9865f03a6) (w 0x74c15683f90cbe 0x12b425243e98cc6 0x15642b985d78bae 0x19b41c182e905ce))) (q (q (w 0xab4207827b04ee 0x85c41c85c88ab3 0x172411085588b93 0x196c0e983e90cce) (w 0x1d4c24045598cc6 0xa742d1842c8ea7 0xb9c2f0871d0aaa 0xc2411080dd01b6)) (q (w 0xfe41c4838305d2 0x19ac1e381d3055a 0x168e13b827b042a 0x1c74468c0db0c01) (w 0x236e2cf842b11ab 0x82c2bb85c30a5d 0x199c2d183e88a5f 0x18022d1c6630ab2)))))) (q (q (q (q (q (w 0xb3c1c148df91be 0x168c32d8217059a 0x14ba1f4c1d307d2 0xb9c122839705e6) (w 0x150411082870afe 0x167c2d385cf0aae 0xfa414784290b4a 0x85c15f82b70cba)) (q (w 0x196433383c70b46 0x10cc32d86610c76 0x74c15683f907b6 0x198c2ac866b114a) (w 0xba445687f887d3 0x97c14c82210f7e 0x10cc330863b0cb2 0x74c15683f907b6))) (q (q (w 0x14be33384b90cc6 0xb3416888410f65 0xfe432d852f042e 0x199c33181d3055a) (w 0x15661e383ae8a5f 0x2104225866b071e 0x1254173845105d2 0x16fc2e385550b06)) (q (w 0x12942e685d30b9e 0x103c15d866d0106 0xab41fc865b042a 0x8841b3866703a6) (w 0x198c1f4852f0cbe 0x168e06d85e08aff 0x169614788a1071a 0x4340d047b38852)))) (q (q (q (w 0x15042d282869143 0x21c43d9859f0b9e 0x1fcc17382f30c02 0xb34167866b078e) (w 0x15fc10b85c9057e 0x196c330863b0cb2 0x199c0e982ad07f2 0x197c11083670cba)) (q (w 0xfa633183e90a5e 0x19ac336840f0b91 0x197c1f488a5095a 0x74c32d86670a5e) (w 0x14be3f982e687d3 0x15fe14680c90631 0x15742a385a590e2 0x17442ea85cb0b4e))) (q (q (w 0x1ece420866a8b93 0xf5c1de81070919 0x238e07e83bc915b 0xb3442048e987ae) (w 0x23b62078465042e 0xc8a2d0c5a10ca5 0x9cc13d83f70086 0x105c1cc82b7042e)) (q (w 0x23de20b84a88087 0x14c410548f987d2 0x23ee1eb83ba8a63 0x105c1cc8005044a) (w 0x23f446e82ba91fb 0x74c47683e90616 0x86447d48dd8cb6 0x105c1cc82ad0f7e))))) (q (q (q (q (w 0x22b23dfc1d307d2 0xd9c32f87bf05d2 0xe6447c88dd0cba 0x1efe33383e9082e) (w 0xeec1de80190449 0x72247cc3c511bb 0xf1421448fb8146 0x173c2cf88dd0532)) (q (w 0x196c3fc82e70aa6 0x199c0e982ad07f2 0x105c3df889b0432 0x145a47ec3e90732) (w 0x22e60e485179172 0x112c1fb81cd030d 0xaec10a82d104b2 0x45400180050342))) (q (q (w 0xc2c46e82250216 0x105c44d81d30cb6 0x112a47fc3e90732 0x85c021840f08e2) (w 0x23fc32e82b706ce 0x196c3df88fd0cbe 0x10e1f4839903a6 0x19b41f4c4ad0ccd)) (q (w 0x10c452866b11da 0x1802021c1d30cb6 0x6c40d041d381ba 0x23b63a3836e8f7f) (w 0x72a47ec4650945 0x6dc0d041cb8146 0x173c2b4837291ff 0xcbc480c4a50b9a)))) (q (q (q (w 0x197c3d388fc9207 0x196c25684b90cda 0x241e2288496920b 0xc7a484c2e91082) (w 0x1974485c2530696 0x82c4418534921b 0x160c1b782ef05d6 0x174c2e785bf0ad2)) (q (w 0x198431d86590b9a 0x22d2441c2990442 0x21fc26483c90ace 0x1c7c173824b0002) (w 0x173c2c385410aa6 0xdbc2b885690ae6 0x12922a0c2990442 0xf6c21985539106))) (q (q (w 0x10c333890504be 0x154a45ac32f0cc6 0x1974129831f0652 0x97c1ed8433116a) (w 0x199c482865b042e 0xc5a2a9c6630086 0xabc44088710142 0x17442e5855d05ce)) (q (w 0x24242e985bf0aaa 0x198431d8659052e 0x198c110866704be 0x22062e685cf0b8e) (w 0x5dc32a811b0395 0xe3c227886307ea 0x220414382431112 0x147c110863b0cb2)))))))) (q (q (q (q (q (q (q (w 0x169c2a385d90a5a 0x241433184a50baa 0x17820e5c0430cce 0xa741c4888181aa) (w 0x15c2f048b5851e 0xba41c182a31213 0xa2c143830d05ce 0xca419c861f116a)) (q (w 0x169c2aa85470396 0x12942e985d50b7e 0x8840218667120a 0x197c32982170cc6) (w 0x197c486865b0aa6 0x72e32d82170aa6 0xba432e85410cbd 0x2104194835106be))) (q (q (w 0xd46336846511fa 0x198431d86590396 0x97c33183db0866 0x199c482865b042e) (w 0x28c18b41cb8086 0x218c12186550aa7 0xa1a486c4a707de 0xe3c1d7841f1112)) (q (w 0x18ec32c8493121a 0x173c2e386530442 0x17442e5855d0b9a 0x151c2e985bf0b06) (w 0xe3220fc5d50b4e 0x2206147829d1102 0xa1c12188171111 0xca419c861f1102)))) (q (q (q (w 0x23c44208451083e 0x12942ea85a70a8e 0x18ec32c82211162 0x198c0218667120a) (w 0x239220fc1cb094e 0x2540e445d58302 0x14b4194851f064a 0x195425285d91106)) (q (w 0xfcc08d86530baa 0x19741b382530cbe 0x97c1ed8433083e 0x199c482865b042e) (w 0x72c25386630086 0x18ec32c890506a2 0x10c1ed84330cc2 0x196c10b825f0cc6))) (q (q (w 0x14d410541cb8cce 0xebc2b3821d06a3 0x1124076838f09e2 0x16f4228845d08be) (w 0x15c42b985c10b0e 0x12cc42d836f080e 0x112220fc299078e 0xebc228851f871e)) (q (w 0x16fc2dd85830b7a 0x12cc2e685d30b9e 0x11c42244571878e 0x12cc2b884a48b83) (w 0x102e09f840a8ae3 0x16122b6c56d08f5 0x14d42b3857b072e 0x15c417982ed0416))))) (q (q (q (q (w 0x198431d86590442 0x12cc12f83db0866 0x198c333866b078e 0x72e32d82170396) (w 0x21aa29ac3d3075d 0x19522b8c32f095e 0x1616051809b1186 0x151c2d384e50195)) (q (w 0x169e02b828b0a8f 0xc9a2b1c5730ac5 0x22cc0e545d58166 0x220e47a8666902f) (w 0x199c19784050a81 0x18ec32c87f9117e 0x205c1ed84330cc2 0x72c234866d0cc6))) (q (q (w 0x222646986628a83 0x16f2441c8830cc5 0x199c3a1c71f0e86 0xc7c12187f90442) (w 0x205c33585410cba 0x72c16c84510cc6 0x3742cf876c8a83 0x12942e686010b9e)) (q (w 0xa9a2e6c6670cc6 0xe0c10a88b191a2 0x237c32f48b3870e 0xb6416a82150a82) (w 0x101442d45418396 0x198c11088d290b7 0x11241c7866b117f 0x9622a0c541102e)))) (q (q (q (w 0x230e1f883ef008e 0x199a28bc517038d 0x216a469c6630ab2 0x107e1e3841f0532) (w 0x107c46b84910e59 0x168c1c2441f8442 0x128a1c2c28f053a 0x1cb623485a386b6)) (q (w 0x12ac25a866d0cbe 0x235e335888910b7 0x235a486c4a30cd9 0x11241c786630442) (w 0x235e02181cb102e 0x2222487c0570f21 0xd9c4618221071e 0x129c331866b0cb6))) (q (q (w 0xe3c12183ee9113 0x199c110841f0e86 0x198c330863b0cb2 0x222432f87f9094e) (w 0x235c22884690cda 0x854335885b0a82 0x72e40b80430396 0x107e33382991205)) (q (w 0x1506252886d0629 0x1d0e1c482d30715 0xa1a40bc7a70945 0x88438f485b8442) (w 0x22260e6813090db 0x222246bc3670951 0x113c20b83ef008e 0x10c0e587cf0732)))))) (q (q (q (q (q (w 0x157404d83148397 0x157625285d10b96 0x237a2e8c19d0ca5 0x72c10a82cd059e) (w 0x1d443294911894e 0x244415d89138106 0x125a488c1cb0cb6 0x156c2e789158b8e)) (q (w 0x187c04d855b862a 0x15c06545cf8cda 0x198c110890e922f 0xe0c15185e1051e) (w 0xba4297490f8696 0xadc10b8221121e 0x72c156865b1222 0x19aa297c4a70cc6))) (q (q (w 0x14bc482c9050966 0x230a297c0430cce 0x196c2978043088e 0x8cc1d744478396) (w 0x16fc2aa858305ce 0x88425285c90ba6 0xb44223844b071e 0x18ec32c8217057e)) (q (w 0x72c156865b0cc2 0xe72223c65d0cc6 0x1f4044439d8412 0xaee10382ba8aab) (w 0x962112c2030449 0x81c15e4259840a 0x96e102825a857b 0x1c9a12ec20504b9)))) (q (q (q (w 0x79c4164583840a 0x172610388268b7f 0x211a2e9c20310b1 0x39c093472785b2) (w 0x16f625985bc824f 0x118a1e7c3a3079d 0x12f41ba4463874e 0x9460fe8250904f)) (q (w 0xf4a1e8c3a307a1 0xe9c23043d38746 0x5f6074817c88c3 0x3c20bdc0e902f5) (w 0xe9420640f181ca 0x10261d28408881b 0x49215ac1ff0569 0x394079412581ce))) (q (q (w 0xe56075839481e7 0xe5a1c9c0eb0725 0x3a4285439781d6 0x6ae32781aa8a17) (w 0x21fa416c1fd10e1 0x12c439a484783fe 0x1dce25b877290b3 0x2264c4c90001)) (q (w 0x130c00044cb8996 0x131626280008987 0x3b2000c4c70001 0x13b407644c789d6) (w 0x13b627780ec89d7 0x82a076c4f101d9 0x1764252420b8a66 0x13762e584dc894b))))) (q (q (q (q (w 0x136226fc57309bd 0x170c2bb44d98a5a 0x13c62e184f489df 0x130a27ac5c309f5) (w 0x171427544c38b8a 0x13162dc84c489d7 0x14c2276c5b909d9 0x16742bc44fb8b72)) (q (w 0x14c62ce858a8a5b 0x82a000c59d0001 0x159c29e420b8b3a 0x13262b384c88a67) (w 0x132a1a8c56706a1 0x8041ca44cb8a42 0xe4e1008392872b 0xe521cbc201072d))) (q (q (w 0xe841c943958742 0xe5e1d083968727 0x21e2290c2090735 0x824007453d85a2) (w 0x15ce321800e8acf 0x3a2bbc1f9001d 0x1b2400745798d7a 0x1676366800e8b17)) (q (w 0x3a2dcc6c5001d 0x12cc3b645c38bd6 0x172e25789028b8b 0x122c2ecc1bd0c01) (w 0x12ac258866b0cae 0x19b415b82cd088e 0x72c10b82d1102e 0x19aa223c65b0086)))) (q (q (q (w 0xba41e2848711a6 0x1ec441a82e7075e 0xab4225838f0f4a 0xd422f5c6630396) (w 0xb9c321c2f305da 0x67e0cf86528d7b 0x22143ea878f0afd 0xfbc121857f916e)) (q (w 0xab402185eb0882 0xaec041865d0a5e 0x8840e58447042a 0x241433344418cc6) (w 0x235c0218441088f 0x20c15d44418a5e 0x17ae47b84408a5f 0xaec00282251131))) (q (q (w 0xd9c46e8259042a 0x105c1f780470bd6 0x72c22083990f9e 0x216a220c65b0086) (w 0x22143c785eb8492 0x216e3cd81c68edb 0x1802438c09d038d 0x92418c487981a2)) (q (w 0x14be297844a90ff 0x21ba44cc7d5116d 0xf2c3d1486f8492 0x22ee45d849691a7) (w 0xca424b48d78652 0x241604d861e9207 0x24040813503a9 0x24463a08522921f))))))) (q (q (q (q (q (q (w 0x7b248cc41d0951 0x221c217491b8a56 0x133e267842e910f 0x9d248ec8650195) (w 0x110448c491f83a6 0x248606e83089233 0x111a491c8a50cd5 0x216c271492584ee)) (q (w 0xb3c42e492782ee 0x112c168844e90bb 0x24ae46885e09253 0xa3c02b892d871a) (w 0x11242f5828d05aa 0x15fc44282ad0f1e 0x24be110824910ba 0xca41b0888d0c3d))) (q (q (w 0x1802498c3670cba 0x194c077866b11fe 0x8bc11883b308f6 0xa34228805d108e) (w 0x1e3c3a584490bd6 0x1d0444282ad0b76 0x24bc10b825f0afe 0x196c1cd863b0cc2)) (q (w 0x197433182210492 0x1104332891906ce 0x19b4255866a8463 0x71a47fc46908ce) (w 0x161432a83190f32 0x12dc336865703b2 0xab416687b30956 0x24a40bb88ff0892)))) (q (q (q (w 0x92432d839b042e 0x199448c83670cba 0x111a3ccc2310882 0x8c43cc844784f6) (w 0x24be2a3828c8f67 0x178430f80570136 0xe32499c0df01ae 0x195c499893591e2)) (q (w 0x19ac232866d0962 0x196c1cd8449114a 0x19941b3865d0492 0x198c48c82210882) (w 0x1ecc1188799124a 0x8c448982ba8463 0x24641b38799042a 0x1d7c2b1888c8463))) (q (q (w 0x1e6643e86668737 0x9243d9c8851042 0x199432e838f0cda 0x244e1a4835b10ba) (w 0xfe42d187990cd9 0xe3c442882107c2 0xb5445947998492 0x21d432e87991167)) (q (w 0x196c10b89130cca 0x1ecc33247998882 0x112448988b28f67 0x110432d82170f32) (w 0x86c13588048f33 0xf841f38313005e 0x20842b18289050e 0x1984442875f0f1e))))) (q (q (q (q (w 0x22ce124863b0cb2 0x132248cc4130b45 0xa2418c857b005a 0x22cc3c78563072a) (w 0x18ec32c88850ebe 0xea433284330492 0x244c1c1828f057e 0xab415b82cd0cba)) (q (w 0x8c432d82170f32 0x1c74217402d8882 0x244e38e81ec8f33 0xe3c14382191135) (w 0x24ce3af87b30a92 0xa2249bc21b1009 0x158443e49099212 0x217430f838f111a))) (q (q (w 0x1586124832906ba 0x24cc147829d1259 0x85c11886670ac2 0x197412484a70cb6) (w 0x1104332802d06ce 0x24b619c888c8ac3 0xc641f082ad0a3d 0x22dc3ea85930a3f)) (q (w 0x11a42d1858507f2 0x196c10b85610cda 0xb41b3865d0492 0x71a016c4410cca) (w 0xbec30045618146 0x196c10b802d0b47 0xfec26a888c805b 0x199c1b0861f0652)))) (q (q (q (w 0x187c06b871a89ab 0x1f542cf892d085e 0x15c14485430fa2 0xa8c2f0866707f6) (w 0x9d426a8383051e 0x1104332802d0492 0x1c6e440861e89ab 0xe6a44cc8991261)) (q (w 0xe3c47c49318672 0x167c43e842911f3 0xfec2a187d10b26 0xa8c06a838c8fa3) (w 0x1f4414480570bc2 0x2264498861f1102 0x129c01682310cb6 0x110433284d50492))) (q (q (w 0x40c0d044d58cce 0xa2402e84c88fa3 0xe541b088b50af6 0x1d7c3d9861f0a92) (w 0x10cc31d86591262 0x226633282490cce 0xe2245ac4cb0af9 0xd84151893181aa)) (q (w 0x133e26781ec9267 0xb411883a91131 0x24440f748998882 0xab410c857e9273) (w 0x1ecc1c785c11136 0x23c43328249091e 0x8541188899094e 0x135626a8441005a)))))) (q (q (q (q (q (w 0x1132433c8670391 0x15c1444899855a 0x17843af82490a92 0xe0c49dc28f0546) (w 0x199249ec35f0cca 0x148c0f6493b9276 0x25062df8734927f 0x3744a1c0db0cae)) (q (w 0x24f4184893b0712 0xb41af8441042a 0x10ba49dc4d50cda 0x9dc479493d853a) (w 0xd7c49d894591fa 0x24ee01684d50cda 0x15c14e85470511 0x1e5c2c8851e8a8f))) (q (q (w 0xfe424e81eb0a46 0xa3c15189088a3f 0x63c08e87a28b23 0xf340e381c90586) (w 0x11ec32a83170632 0x11440ec858508fe 0x1964330865b102e 0x19ac124825f0c76)) (q (w 0x16ec45b87d50f36 0xb426a866d0e82 0x194a484c4410cca 0xe3c44d85d31192) (w 0xc2448483f907c2 0x129c10a823105d2 0xb445b85930492 0x199c22086651276)))) (q (q (q (w 0x16441af81d3071a 0x1354336875f0a92 0xb422086650492 0x3b41ff83e09213) (w 0xb0c46e8351071e 0xc640d383c5079a 0x161423f847b062e 0x198432d881708a2)) (q (w 0x97c118863b0cb2 0x1f543358249094e 0x1d042dd88b70b26 0x24ec01684d50cda) (w 0x242432b84410cca 0x226c46485d2928f 0x251c1fc83e1071e 0x8c417483090ca6))) (q (q (w 0x164c12484a7042a 0xb449d8665116e 0xc622e9c6670882 0x1f544a3858505c2) (w 0x13543368667116e 0x251e22086650492 0xe3c46e83c511b5 0xe344a383f907c2)) (q (w 0x8c432d86670ba6 0x164c3a084a706be 0x1d7c2a48591116e 0x199412484d50cda) (w 0x2424016893b0882 0x23f413b89348b23 0x19b4016835f0b22 0x147c32b45d389aa))))) (q (q (q (q (w 0xdfc24581a503e6 0x119447e85850ba6 0xd7c49d82490b22 0x110433284d50cda) (w 0xfec46544d5805a 0x164633286670a3f 0x212a2e9c1770ea9 0x1d5605987c30206)) (q (w 0x194a3e1c59307c1 0x117424a47558eaa 0x5a41e684cd0a6e 0xfec3bb842f0852) (w 0x1d042cf88b70f82 0x1dde0c7850a82d3 0xba448f48db88fe 0x71c08e88da9213))) (q (q (w 0x19b440b84510392 0x22dc3cd890902d2 0x198432d87550caa 0x1994219863b0cb2) (w 0xd9c12f82310882 0x25401684d50cba 0x7a423c88da82d3 0x19b440b8451038e)) (q (w 0x10bc21883fb07fe 0x1d043cd85230b3e 0x1c743aa8655116e 0x198432d81690cae) (w 0x8c422086650866 0x2542f084d50cba 0x7a61fd888682d3 0xc8c33382b902d1)))) (q (q (q (w 0xa8c1378277063e 0x19741a58367051e 0x5a6335802d09aa 0xe0c1c482151241) (w 0xc22118c3670696 0xe0c1c482151286 0x5a411883670696 0x5a601684d50cba)) (q (w 0x8c60e988f104e9 0x8c223cc1050335 0xfec267423186ce 0xa8c33385bf099f) (w 0x23cc3368665051e 0xd2c1b382310cae 0xd9c1a58169128a 0xb422084d50cba))) (q (q (w 0x23fc2208918805b 0x196c10b83e90cda 0xb42238169805a 0xfa6452802c8463) (w 0x180418180dd0719 0x5a449284bb0cae 0xfa43358231005a 0x114c46b402d8cce)) (q (w 0xe3c1fc88c282d3 0x200c2e384390926 0x8c618a855f0f2e 0x150a1f4c2b30ab9) (w 0xfec2f582490f86 0x196c46186650722 0xca41f444418cba 0xd2432e835d0c3e))))))))) (q (q (q (q (q (q (q (q (w 0xb4334865b042e 0x135648881ea888f 0x156a2a1c8650629 0x10dc18a455d813a) (w 0x22ea21bc49710e2 0xb4334855f88a6 0xe7420a88c28bd7 0x86435e47558cb6)) (q (w 0xe3c1c9889b0af6 0x1d7c40588d90872 0x129c3aa83a9116e 0xcdc30f8879070e) (w 0x19b422985eb0672 0x19ac22386590cc2 0x19a415983db0616 0xacc2a045eb805a))) (q (q (w 0x20b417982e68a83 0x236426880cb050a 0x22dc3ea83190ebe 0x18ec33085850d7b) (w 0x1af23aac2b3057e 0x21e43cbc61f0136 0x85c3aa85ea8f87 0xb4334866b0cb6)) (q (w 0xce429284968bd7 0x206c461452588a6 0xc2c32d8439071e 0x235429247558cda) (w 0x226c33145258cae 0x15fc1c882191037 0xacc438c2491166 0xe1c1c684a7051e)))) (q (q (q (w 0x19a42238217057e 0x196c016839f0cca 0xacc3e145eb8bd6 0xafc31d86610bd6) (w 0x19a4335865b042e 0xfe421445eb805a 0x5dc0ce47c38946 0x196c2d18216910f)) (q (w 0x110433145eb8bd6 0x229610d882c8883 0x163a459c3510b19 0x23e423d48d58996) (w 0x3443cb48db8872 0x139a3cbc63b0cc2 0x22d41c948f38136 0x23fe47b866291f3))) (q (q (w 0x237e223836711bd 0x206e10c82211035 0x17ae2f588df0cb9 0x220a46fc761122d) (w 0x17aa484c45311ee 0x168e32d82170b46 0x245a292c5250c3d 0x178430f85eb8132)) (q (w 0x157248fc0df01ae 0xe3c40d455d8672 0x101c20287a29243 0x7dc0ad8430924b) (w 0x16ec24081a508ea 0x11d62dd847b0b3e 0x10e422881bb0915 0x230c3d2838f1006))))) (q (q (q (q (w 0x1e4249ac65b0ffa 0x129c49a493b8442 0xd9c32e82b3071a 0x111c1c3802d0cd2) (w 0x196c10b85a305f2 0x122c0d281ea926b 0x171c401875508a2 0xacc3a087a50a46)) (q (w 0x24d44a1c657091e 0xd9c32e84a7091e 0x111c1c3802d0cd2 0x196c10b85a305f2) (w 0xf141fc88ee926b 0x11ac24384a30cce 0xe3414789350cda 0x85c2d182f9088e))) (q (q (w 0xfec21449358cb6 0x19941cf8870928b 0xa3c32e82b3126a 0xe1c1c684a706ce) (w 0x111c15f802d0cd2 0x196c10b85a305f2 0xbe4153838290e3 0x21c249ac65b042e)) (q (w 0xbe422383831162 0x22c62d1865b042e 0x250a4a3c46b1081 0x22c4253866d03a6) (w 0x85c2d182f9128e 0x19a432e88710cb6 0x24b430f4943805a 0x24d43af80d50ac6)))) (q (q (q (w 0x24d643885a3088e 0x11ac4a4c4130945 0x168c22389350cda 0x111e332865b042e) (w 0x35433382930e55 0x12fc30f83c50f8a 0x198c050809b11ba 0x88410d81d30632)) (q (w 0x1d7c2bf859f0ac6 0x111c25382b30e82 0x250c332839f0492 0xafc31d86590cc2) (w 0x1974438865b042e 0x22c2223c02d0cd2 0x10da223c44706ce 0xeba21bc339013a))) (q (q (w 0x114c2ad472b8442 0x1e9c30f866d0136 0x111c32d832906c2 0x156e01686690566) (w 0x21c604d83390629 0x22c622884531219 0x152421c89210515 0x22c43d2875f1006)) (q (w 0xa8c13b85e100ae 0xacc2ad838d051e 0x19ac2238275094e 0x1d422adc02d0cd2) (w 0xce42e748b18106 0x173e30f848f08a6 0x1af43ea83350629 0x187c35ec09b116e)))))) (q (q (q (q (q (w 0x1984159890d90f2 0xb4334866b0c76 0x12522adc65d0ab6 0x24d6332892187f6) (w 0x199c45b87c11212 0xb4334845305d2 0x200c39b88da9213 0xacc32d88830f4a)) (q (w 0x114c1748909094e 0x220e335802d0cd2 0x129c3d8881b05cd 0x9dc1cf83890f4a) (w 0xd7c016865b081e 0xb433482b3088e 0xd7c0168215104a 0x1974441866d088e))) (q (q (w 0xdd240dc55b05d2 0x5dc2e848838f16 0x11fc2e8c43d034a 0x23b614c88ec91b7) (w 0x195a1e7c3cf08f5 0xab4189490983d6 0x252e07e88c69287 0x197a429c2d310a5)) (q (w 0x20924a6c2e910d6 0xacc21c485390a6 0x25462298496929f 0x1cea2cdc59b0811) (w 0xe642e0473b882e 0x25561cc83ee92a7 0x56c39a4957882e 0x12040ca846292b3)))) (q (q (q (w 0x98c143446388f6 0xc4265448184ce 0xb9a4adc28b050e 0x256c2a8495d856a) (w 0x96a15ac2e7056a 0x86c15a455184e6 0x89c105495f852a 0x2574156854f0396)) (q (w 0x19a432c866105ce 0x85c15b81ca8417 0x101c24a454f8cb6 0xe4c21d818f01da) (w 0x11ec1e683510af6 0x1cdc40184530e8a 0x258645b87c10f4a 0x19a410582190e75))) (q (q (w 0x196433083db12c2 0x198c3d287b10c76 0x258e14c874892c3 0x15941a349658cce) (w 0x1fe44b2434789f6 0xa1c01882508acb 0xa641ba47f98516 0x10c4135840a92cf)) (q (w 0x25a61e3840b8852 0x25ae135826307c1 0x72a4b6c2530a9d 0xc924b7c9530426) (w 0x10524b8c0b304ae 0x255402189738422 0x8e41de4975882e 0x17440242398786))))) (q (q (q (q (w 0x255413888c292ef 0x62c0ea42718732 0xc8c04082bc9187 0xd2c129890b12f3) (w 0x1e62485c367042a 0x2584152891f080a 0x222c1c28383070e 0xd9c185865b0c02)) (q (w 0x22143fb84a509d2 0x114c23d83c50b7a 0x168c33387a50e6e 0xac433585650cbe) (w 0x200c229847f0ba2 0x125239bc66b0f4a 0xe4c2bd8643080a 0xa1c11082df0872))) (q (q (w 0x19841748601070a 0x1cdc1c2c4530cb2 0x1d7c40187c10a92 0x90c33387a5116e) (w 0xd9c1ed866b063e 0x19aa39bc5650cbe 0xc04300416982d2 0x236a4bdc38312c3)) (q (w 0x200c3e08549070a 0x199c3d288b70ebe 0xaf404083230486 0x84c0b48737055a) (w 0x197c1b3890b0b46 0x19b433484530aca 0x206a0b4c3db0cd6 0x21442b2865f10f2)))) (q (q (q (w 0xe162b2865f10f2 0x22dc3ea882d0631 0x89c05182310666 0xe14253881b0422) (w 0x21e431d86610cb6 0x19b4229855d0c3e 0x159432f865d0566 0x114c0b488d70cd6)) (q (w 0x5a6335866d0cd2 0x19a422989210ccd 0x199445b87c10cd6 0x5a632a866d02d2) (w 0x195c0f688d10b7d 0x21442b2865f123e 0xb4252852b09d2 0x8c62b2865f06ce))) (q (q (w 0x15ec1cb88f7117d 0x125c202845d06a2 0xf6c45b87c10932 0x8c419486670b22) (w 0x19ac32c866106ce 0x89c21986550cda 0x159432f8169005a 0x91412588468463)) (q (w 0xc5c2aec315070b 0x1cde15685c08b47 0x25d44b782431285 0xc4c122864291af) (w 0x15ec2e082ad05ce 0x22fc110838f072e 0x19841ed88d70cc6 0x84c219866b0cb2))))))) (q (q (q (q (q (q (w 0x159432f8169005a 0x1e943d882310cba 0x19b42c888b70faa 0x96400482ba91b7) (w 0xe5c45f897512de 0x844219866b07b6 0xccc1a8857b0426 0x236c19b86590cc2)) (q (w 0x89c118865d0cda 0x159432f8169005a 0xc641c7873691b7 0x1994051824910fa) (w 0x22dc3ea859311b6 0x84c118865d0cce 0x197c32a8169005a 0x156a0b4c66d0aca))) (q (q (w 0x8c61b3881b06fe 0x197c33588790b9d 0x125a2e7c2b30aca 0x20b4189447788ee) (w 0x114c48589348e6f 0x111c335866d0cd2 0x19742e7881a91b7 0x19b42b2865f11b6)) (q (w 0x19a433388b70f82 0x1f04481897a8b9f 0x206e3368453116e 0x21d415e8083121d) (w 0x21442e684a9082e 0x240c10982110cb6 0x1f0440d828f054a 0x19b43348453116e)))) (q (q (q (w 0x74c43c85248b9b 0x14962b2865f0cd6 0x200c17485d10e89 0x21422e8c4530f4a) (w 0x173432e85251206 0x5a42b2865f0b9e 0x114c33388b70f82 0x1496335866d0cd2)) (q (w 0x195c06d871d10b1 0xfec15287988b9b 0x15944b0865e8b9f 0x206e48986568f33) (w 0x1e641c182a503a6 0x199c252852b10a2 0x159432f8525005a 0x82c14982b48f33))) (q (q (w 0x164420b86630442 0xba445d845d0952 0x19ac31d86590716 0x15243d287b10cda) (w 0x149421986670ebe 0x197c3cc830b0652 0x994321420b8aca 0xa1c21484750af6)) (q (w 0x22fc11083c7072e 0x16441ed873b0cc6 0xa9411e82351036 0x1964330820b051e) (w 0x14ac3a0866d0cd6 0x1fdc3af8549094a 0xb42198667110a 0x197c3cc83290a4a))))) (q (q (q (q (w 0x234440d420b8aca 0x197c105847583a6 0x199c252852b0aca 0x16464b0802c8417) (w 0x199240dc5650cbe 0x10bc46b88d187f6 0xa942e2871d0cc6 0x19ac40d838b051e)) (q (w 0x1fdc45b87d50cda 0x197c0168667110a 0x1cec33148d78aca 0x5a40eb88d691b7) (w 0x84c3cc83650652 0x197c292802d0422 0x21e4105865d0aca 0x8443cc820b06ca))) (q (q (w 0x197c292802d0426 0x1cec468420b8aca 0x171438e8663085e 0xa3c152823d046a) (w 0x11744924365805a 0x117e24c849708be 0xe34332828f0b9d 0x114c15989610eaa)) (q (w 0x1e9440186670cda 0x22143fb88b70f82 0x206c1c645258422 0x19ac292866906ca) (w 0x199c44287f70cda 0xd9c32e8231094e 0xd962b2865f0416 0x19841b2832908bd)))) (q (q (q (w 0x19b4335863b0cb2 0x89c33388b70f82 0x159432f820b0462 0x1ff41dd844086cb) (w 0xe34147823d046a 0xacc21c85d1071e 0x200c333866d08a6 0x1106108865d0f4a)) (q (w 0x92411088db0cc9 0x178402b82890516 0xa3c152823d046a 0x19a44b0838d08bf) (w 0x1d7c2a4866b0882 0xd9c32e8231094e 0x21242b2865f0416 0x8441b3816906ca))) (q (q (w 0x197c10582310426 0x129429584750aca 0x5a62b2865f0cce 0x10a2105c41507dd) (w 0x11061498365880a 0x209223ac2430645 0xe242238277042a 0xfa432e452590a2)) (q (w 0xca41b1834d0c3e 0x159432f81690a4a 0x25e418f43e98cd2 0x20942e2c2730a4b) (w 0x245a2e7c21502d2 0xcd42f0809b0a86 0x3443cb80db0c3e 0x85433583090566)))))) (q (q (q (q (q (w 0x156c2b2865f088e 0x197c22385cf0cba 0xcd61f486690aca 0x1fdc21781d30e39) (w 0xa3c152855b910a 0xfe41f483830cce 0x159432f8169104a 0xc8a1f4c3350426)) (q (w 0x2404085cf84b6 0xfa2040c875057a 0xcd42b2865f12c2 0x198415986bc866b) (w 0x187c32e866b0c76 0x5a419a8363069a 0xcd633485650cbe 0x198c0fb810710e5))) (q (q (w 0x10bc1e3815b0e3a 0xfe414782a50852 0x84c3358825071a 0xd8c482831487d3) (w 0x1fdc4b083e90652 0x199c3af88850ac6 0xacc0b48231094e 0x197c19a83670cba)) (q (w 0xacc48686690aca 0x19a419a83670cba 0x197c335863b0cc2 0x166438c42318aca) (w 0xe5c14384ef048a 0x123c33588bf0442 0x198c118843302d2 0xf1c2148431027e)))) (q (q (q (w 0xe6c332873b0cc6 0xe2c147823d046a 0xd8c30f83290cd6 0xb4428834d0cba) (w 0x5a42b2865f0462 0x199c44287f70f1e 0x197c118802d12c2 0x6040cd43358aca)) (q (w 0xe161c283168737 0xd8c30f809b0b45 0x117c01643e98652 0x197c2c8823088bf) (w 0xfa41c645918aca 0x1f543c7845f0b22 0x18ec33088b7110a 0x8c4016822702d2))) (q (q (w 0x197c19a83670cba 0x74c32b43358aca 0xe0c152894107d3 0xd9c19a8231005a) (w 0xb44b085650cbe 0x16462b2865f0462 0x197404d89171255 0x187c3af84d10b22)) (q (w 0x159432f833510f2 0x1af404d8384866b 0x18ec33088b70faa 0x187c19482270cd6) (w 0xcd41a6865d06c6 0x159432f8231005a 0xd0c1b9416982d2 0xd5c1a982168463))))) (q (q (q (q (w 0x13b427e8126866b 0x1fe429c87c486a7 0xbbc110826306af 0xe16162829910da) (w 0xcfc27ec8b307a1 0xdcc1ba82330676 0x1d7c3fb878b0852 0x6340d14565910a)) (q (w 0x1746174848a8b23 0x199a335c1a503dd 0x25da35ec3730532 0xa3415882950522) (w 0x1d5611082e7050e 0xe4c3fc82df0871 0x12443e284ef0a72 0x209c1b982eb05de))) (q (q (w 0x200c3c7878b080a 0x1e94442875f0aca 0x168424645398532 0xf461e884408f2f) (w 0xdbe19d82eb06dd 0x12fc2c683d10f89 0x1c7c02e821b0992 0x196433082430512)) (q (w 0xa641d484730c76 0xfbc1fc856487a3 0x159623986590cc2 0xdcc24882e10871) (w 0x1e2c3d2880306ea 0x22143fb84290ebe 0xf142ec848c8f33 0xf442b2838f0f32)))) (q (q (q (w 0x1e3c3fb878b06de 0x14e4442875f0cae 0x196433086670532 0x19b41ed865f08e6) (w 0x19a420b81690752 0xeec11b88dc87a3 0x14e6295866a846f 0x159618282fd042d)) (q (w 0x25922ecc1bb0911 0x197c1e8866b85d2 0x1e660de81f687a3 0x1d5414682eb12ed) (w 0x1d5614882950442 0xd4265853f04a1 0xa443aa82810196 0xf6c31d86590cc2))) (q (q (w 0x1fe419f83728eab 0xa2c02e84c50a76 0xf6c31d86590eaa 0x1e3c268878b0442) (w 0x1e94442875f0f62 0x197c33483d10cc6 0xb6441d43d18cda 0x206e1ea883a8eab)) (q (w 0x1232424c0990391 0x102c1e288b3837e 0xdd416282ef0c02 0x123c32c866106e6) (w 0x22143af87f70f16 0x5a4333829907b6 0x23461748962917f 0x123245fc66b117d)))))))) (q (q (q (q (q (q (q (w 0x22fc32f48d7837a 0x2a419043d187a2 0xebc1e287968153 0x1e9441a81690442) (w 0x242245fc6630722 0xf5c24681a5037a 0x256a481c60102d2 0x148c481490585c6)) (q (w 0x19a445f89038e82 0x20421e8c3d10cca 0x120c3e148bf834a 0x19ac1e847c3878a) (w 0x10a433343d18cbe 0x105c1ce466b878a 0x84c11e883a921b 0x19741b388f6921f))) (q (q (w 0x90c292491387a2 0x88422382870426 0x152448fc3671216 0xa3c48986630ebe) (w 0xf4432e83670706 0x16ac27489169227 0xc8c1e280950852 0xa8c137883b0bc2)) (q (w 0xa3c4878447042a 0x19941fd81690706 0xd9c333866d1226 0x1262489c3d10cba) (w 0x37c32b8859084a 0x1d042e3829d0bc2 0x174265853e8bc3 0x24ae110828b0ff2)))) (q (q (q (w 0xf1433384410bc2 0x1964487883b0716 0xca433683670c76 0x1d7c2a487410b3e) (w 0xd2c223881b0cc6 0xf4432e89130692 0x19aa49ac3db02d2 0xe2c33385e107f6)) (q (w 0xd9c332890f1076 0x1d042cf83290cda 0x244c1a4834b088e 0x24d40b483d10cba) (w 0x152448f88fe8697 0xd341c1828f0ebe 0xf4432e83670696 0x23fe13785248cd7))) (q (q (w 0xd2c1a68383042a 0x243e1e8865d06ce 0x244e3d288030871 0x243c22382130101) (w 0x196c1a5834d0cd6 0x23c432e83d106ce 0x19b2040c3d102d2 0x2041a5c65f083e)) (q (w 0x107e0bf81a287a3 0x114421c838f1159 0x243e26a86568cd7 0x247e24681a50376) (w 0xc3c27a81270391 0x1c6438f85990496 0xf142058429043a 0x7b40d28167091a))))) (q (q (q (q (w 0xcb432c866103d6 0x77432b82990656 0x187c33388c50caa 0x123c32f83db0662) (w 0x167c29183d102d2 0x1e6c3af85490e82 0x240c3318081116e 0x197c3a085690d7a)) (q (w 0x84c10a844687a3 0xd4410d895a8817 0x13e227ac57b0afa 0x8841d982870496) (w 0x124421c84f50726 0xce430f88810852 0x196433083290666 0x124622082b30c76))) (q (q (w 0x9dc21485e10719 0x1d042cf83f904f6 0x198414b873689eb 0x201a27cc2b30c76) (w 0x195c27c843102ce 0x116422d848b0376 0xfbc1c7843908a2 0xd431d86590cc2)) (q (w 0xacc1898243062a 0x206c22384f5082e 0x20d440184910ac6 0x167c3af85490f4a) (w 0x102c41d83c50e82 0xf440b4866d0cce 0x13d6334808107b6 0x10a422c82971059)))) (q (q (q (w 0x173430044f98926 0x1736147838b03a6 0x129c2e680c90515 0x88427c83f907de) (w 0x90c27a8663073a 0x200c24883150626 0x171c2a48563106a 0x1d043af87a50b3e)) (q (w 0x198441d8667078a 0x102c0b483db0c76 0x19a4159866d07a2 0x19ac25144918102) (w 0x196c22387a7081e 0x19ac2434447882e 0x1e94401844707aa 0x12440b483d1082e))) (q (q (w 0xf4604086690566 0x121421e8177033d 0xacc42080ef08a2 0x200c3cb83c50766) (w 0x198c11087a5106a 0x5a4334808107a2 0xf464488656833f 0x132a223c3d702d1)) (q (w 0x231429b86550246 0x1964330832d0656 0x492248c3e70c76 0xcc26484ff0146) (w 0x87409d8491062e 0xe441d783e707c2 0x20d42c984470cc6 0x1d7c3d288b70ac6)))))) (q (q (q (q (q (w 0x924334863b0cb2 0x197c040819f0cca 0x6c4484421d878a 0x5a2223c1a50ca6) (w 0x1c6a10ec21d123e 0x124a248c3290672 0x10a4248886f086a 0x1d043d9859f0b8e)) (q (w 0x87404082490cd2 0x67c332866707f6 0x102c0b4883b078a 0xc6210ec66d043a) (w 0x92433482b30b0a 0x874040819f0cca 0x2344040c75f0ac6 0x21ea0cfc65f0cce))) (q (q (w 0x1d7c46c821d8566 0xba42b8865e886b 0x5a4478819e8923 0x200c3d240818102) (w 0xe6420b8236833f 0x25b44ba44938cb6 0xae422744f587aa 0x1f0c44185a889f3)) (q (w 0x161617486670532 0x14cc33382990ff1 0x1d2c1d783970af6 0x88417385570f1e) (w 0x97c12989570cc6 0x72c021854f055a 0x10e32e843307b6 0x199c299c2991289)))) (q (q (q (w 0x10c33287410b3e 0xba432f83c50482 0xad2021c0810922 0x23b42a488d90676) (w 0xad614c82210ebe 0xab40e583050c01 0x8843f982e905ce 0x2040b484930cc6)) (q (w 0x257c27e40438086 0xad4476836f067e 0x167c2b482990a66 0x1d7c46c85490e82) (w 0x124402186650cce 0x18ec32c86610cda 0x5a4040843308e6 0x1222021c2e90cbe))) (q (q (w 0x253419485850b42 0x20402184650cbe 0x111c245404382d2 0x19b4483804302d2) (w 0x72e3a085c70a46 0xc1610c822111b5 0x13d433183850569 0x196433085330cca)) (q (w 0x19b432f84330c76 0x1d7c2a487410b3e 0xd2c32e81690396 0x247c33383c50102) (w 0x21020e5c1690086 0x10c0e582b588ca 0x1122021c1690102 0xebc1c781cb8a5e))))) (q (q (q (q (w 0xd2e3d288350442 0x1d0429188771145 0xbfc24581a50cda 0x5a40408043005a) (w 0xdbc22888ba86df 0x35c1e8436f8cda 0xe161c18387054a 0x21e41c6889d08bd)) (q (w 0x187c194816905fe 0x204021802d0672 0xf461b7866d0cba 0xe141ab83450c3d) (w 0x156c291854904d6 0x196433087410ebe 0xe1c185866d044e 0x12340d282a5051e))) (q (q (w 0xe0c11e830507b6 0xca433383d106ce 0x20401682ff06de 0x156a182c1690086) (w 0xa94182866507f6 0xd9c1c18387051e 0xdbc194866707a2 0x20401682ff0cda)) (q (w 0x243a182c1690086 0xe2c24581a503a6 0xbfc2328487047a 0x10c0b48081005a) (w 0xd9c1a541d3860a 0xf5433183c50816 0xbfc1828465090e 0x5a40408043005a)))) (q (q (q (w 0x8f4243402d83a6 0x32c04b84ca8087 0x5a619a83228103 0x74e10b840f1049) (w 0x1122182c1670999 0x6140ea434588ce 0xdbe286817a8697 0xdd21c2c3510b69)) (q (w 0xae405443d185e2 0x102e2b683748153 0x104a223c3d71165 0x122222fc4a304ee) (w 0xb9a248c3d7036a 0xf1c21844938566 0x74e3d381d289eb 0x123227ec49d0911))) (q (q (w 0x26c2a3452f8376 0xe2417f87a68a9f 0x103c25145578716 0x15b611085a68ab7) (w 0xb445388f11245 0x26c48e888c8b0b 0x197c25d83e88b43 0x7da1f4c02d0972)) (q (w 0x195c1f481bb0222 0x1614297802d0976 0xfa601684bb0cae 0x161624582d908dd) (w 0xb449183e90ccd 0xfa616a846e805b 0x90c43645a98912 0x173641f84308b6b))))))) (q (q (w 0x226a2f0c09d0629 0x76c31046018732 0x187e19783310d0e 0x4f413482c70325) (w 0x75209ec0bb0172 0xe641fb41938256 0x18ee08d8154858f 0xdca32dc249062d)) (q (w 0xf34492465d8536 0x198e04f84ca8cc3 0x125a332c1a703d5 0x131a335c1eb032a) (w 0x284264466d82ba 0xd841ae82168d7b 0x1c6e0ae80ec8e33 0x39bc29b0bc5))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832650),(18,954875284208885897),(22,1425454),(29,6494024117452704669832),(33,1121530462131069129),(64,15090724718074006839310),(84,8966117539901095518355),(98,14832279698),(118,1819509228529090594),(120,19730382887),(121,19730841639),(146,10994520702001000833034),(147,10994736874783114616842),(158,3166841946426044148032764345832170247262806042),(180,67103463572353292891824282),(189,168229171789875),(190,168232929886259),(201,1058448728716075162),(207,3039360),(213,1116958682111180844),(225,7505387856700126030729720984199195),(229,1099011914909565140),(233,626472622208501127404930531522),(244,4722929494952654798896),(261,9298230999068712730826),(270,1540294301392265304),(274,13423403142),(280,12987084357369814712349),(283,8781695141208057913538),(284,1071983720075436198),(296,12175328519691929477130),(300,119860459298954),(301,128656552321162),(302,128657491845258),(312,601710798886883559748635672770),(314,1013431976446238880),(346,139104933011672),(349,119860996235410),(350,133055135768722),(355,8966189605742276329642),(386,123616834470152191827386402),(410,995415927595483293),(418,1121529913046376658),(419,2515266406971510306941989988876316),(421,1094477525197996179),(424,14942313105852063088706),(425,262473513392659557448776171530),(427,55497419007053436558229601451265015874),(434,111225898334040836526440525),(439,219906218295347),(450,13761721485134651785282),(457,194620672491619),(458,194621209362531),(459,194621209395299),(461,1094477526137757862),(462,16242229475),(487,7627077366491404415415201427030088),(488,1585337445699559504),(489,1621361844068098120),(500,138554908754137),(516,13429734148749316948012),(517,38690090862208709191991376),(518,13429788193594314162220),(527,102816619479187),(538,576523981134979160),(539,7708172398800220013494626989596701),(544,13577380167729594302541),(547,136904701575321),(559,1139544861848600785),(560,13724918087124272185396),(561,7627107077052457967525339046019156),(570,999920078253408331),(571,114852675792889121291837497),(572,101167352135857),(575,576527280542253112),(576,183624683593798),(584,136905574113463),(585,1540294300586934342),(594,3539072),(607,213859441065994),(608,13651153631026661179442),(609,216058464321546),(610,218257487577098),(611,1747451634491162658),(612,222655534088202),(613,224854557343754),(614,1842027226665943074),(615,38690238422652148112695344),(616,3514655),(617,3547451),(618,8590467128),(620,3547409),(622,3416349),(623,3514653),(624,3383583),(627,8590147598),(628,3547423),(629,1769969632628015138),(630,1787984031137497122),(631,3187043),(632,3186983),(633,1139547611231617208),(634,111225898316026437949849648),(636,1094498968963268755),(637,14647165200672710262850),(638,1139547610829095096),(640,4722659243236857823246),(642,3481903),(644,3547439),(645,513465336591704108),(650,3383611),(651,70372704010266),(652,1418697662014439474),(653,1418660274055233550),(655,576529479364337756),(656,15705358563),(658,8929224051753676865738),(661,3547457),(662,3285347),(663,136904768684225),(664,3285353),(665,111225898334040836727963745),(666,7302553858654636807934968194465862),(667,15052993570294320398402),(668,1950160352067461168),(670,136355885244595),(672,576523980396781594),(673,1292583676697788442),(675,62127373238289),(676,3514703),(678,3187027),(679,508956790638223377),(680,130307833028746),(681,1558296054712582203),(682,116560246309013),(683,76473745582605978566148256),(684,13208413754460270772294),(685,1139544861915709645),(686,856684733725584294324727988250),(687,576529479901274204),(688,172629432950834),(689,3514715),(690,1121515617918664857),(691,124804368777350),(694,56630217752593),(696,68725987041368),(697,80273610948643),(699,80273610948675),(700,80273610948709),(703,576510785586020422),(705,119311240405195),(706,9298280542512569057464),(709,80273610948720),(712,1089973376687325330),(713,3416427),(714,3039595),(715,576514084523163665),(717,14610325769466728251436),(718,1116972981198831736),(720,481935743770664974),(721,104575773159861363851673626),(722,57495885390120745179905880672369655842),(723,43985162944529),(724,9298280542513307263160),(726,3383667),(727,3039591),(728,238048227246122),(730,1504313883556110433),(732,1053922586415644778),(734,13872496542763753201752),(735,95667175825457),(736,9298276039463033012434),(737,657604719695413264),(738,73148756843296081651073229),(740,134706416476306),(741,68725987041360),(742,911199132516133065542171492400),(743,70730351792736861997449354),(744,136905573728345),(745,12281389107),(746,8191340772507713495179),(747,28723617905),(748,136905574121665),(752,12765561280206010277917),(757,157234122432529),(768,1094505567107211462),(783,842273192386732123),(797,1071953480082636843),(801,14942407690241203339330),(813,1558304301117038618),(814,1585337444088905745),(816,20771641885508748347590385332159676450),(817,1842008535437951003),(818,1441222257623441461),(821,114859759356126423664828469),(822,117269494144196338226946082),(861,1008886590141939808),(862,1824007881293578267),(907,8264925050529462878257),(908,1013431425616593053),(909,122105197422654854925770786),(910,864786795631353905),(911,1504264404458881094),(912,12323542057098924343366),(913,196819561537603),(914,196819561537571),(915,16645005533),(916,9150233644884560453681),(917,196819561537634),(918,1139544312227045589),(919,2629919),(920,9150621011627119288416),(921,1035911485300023401),(922,8590467120),(923,100065222598737),(924,1008908577555570715),(925,1094503917638443206),(926,3383599),(927,23689641998),(928,3383424),(929,1013431976244936864),(930,4722929499351238246456),(931,2891904),(932,70375254458448),(933,3481959),(934,1914086473058533414),(935,12282380455),(936,1499314),(937,576527279736946744),(938,76171514217785310546993368),(939,3023183),(940,576522881690370096),(941,8781708627814261244046),(942,1661854653933240334),(943,3506304),(944,2351232),(945,20334198798),(946,13208693013371295645766),(947,130857723322563),(948,157236270161934),(949,11208097894),(950,576519583088468048),(951,11142315338119512449038),(952,9150593969139640565818),(953,124523824041332732282282032),(954,8965991420966902775942),(955,513465336927248428),(956,226507985788984),(957,4722659249284775821338),(958,725165861937872960),(959,8154325639884241059904),(960,8302025745496863408282),(961,8781695141208057634991),(962,1121523865665077401),(963,1139547611231568050),(964,86319984803898),(965,3514721),(966,194072392769584),(967,3481935),(968,70374113460238),(969,2744623),(970,873801142584434822),(972,1121502421899804825),(973,3416379),(974,2580767),(975,1135030260057505857),(976,864771402066083904),(977,247613398103517356856889933858),(978,3440768),(979,1139534415615557826),(980,107214867234971),(981,122060556427459),(982,172635338530842),(983,626465670036407043956284080288),(984,3449175),(986,626472622208433566263493066946),(987,100065357152390),(988,2810191),(989,8191345281055680061587),(990,136354475720793),(991,136902151168166),(992,3416445),(994,14315123807345938333762),(995,136903694680231),(996,8781708627814328426662),(997,8781713157803979792559),(998,1139547611231699122),(999,1094504467595583658),(1000,127005942538375),(1001,194069171585038),(1002,3416411),(1003,136352327802993),(1004,136354475286653),(1005,16644833409),(1006,136354475802753),(1007,136354475720833),(1008,136903694680241),(1009,1121520015226888345),(1010,1044962120432017583),(1011,13208413754460270542886),(1012,8634085096041432768608),(1013,1008926173768187931),(1014,8781492448984833310859),(1015,1071962826468614286),(1016,1035930179346415643),(1018,102816686727315),(1019,3481969),(1020,100957481266341228285886534),(1021,9298167939323382202461),(1022,16913375441),(1023,1414189110826229786),(1024,11806492703664302841873),(1025,3449203),(1026,30226244885683271100547082),(1027,3689646080907572166666),(1028,113643749955256794804297784),(1029,3416435),(1030,11142315338119445266446),(1031,119307481817234),(1032,101167352037427),(1033,2580783),(1034,9150422825756194070571),(1035,9335151509363584729282),(1036,1071985919098314891),(1038,1071985919098216587),(1039,113643749955255696299327544),(1040,3481963),(1041,130853629149326),(1042,9335169527061367455956),(1043,1585320401054597185),(1044,122060489121946),(1045,13873054995715153657912),(1046,3689758688492523159586),(1047,79169199677487),(1048,14020102025498623565916),(1049,111225898334040836727767088),(1050,3449191),(1051,1013431426891710658),(1052,1121520016837673154),(1054,8634112159971199967296),(1056,16712106200),(1057,1914089222441615402),(1058,131406874820783),(1059,30226503171627699851771914),(1060,172627285327901),(1061,133603213631654),(1062,136905573728361),(1063,1094477526070542490),(1064,1013431976714641568),(1065,9335169527061367455961),(1066,8597196170325097259168),(1067,138551351058529),(1068,8389140528),(1069,229252134223898),(1070,133605831188693),(1071,8966135555399117086874),(1072,999919527894032538),(1073,1094498968359362743),(1074,2842911),(1075,32438411804686),(1076,8302034753246612430993),(1077,70375254491224),(1078,1504264404861722698),(1079,576519582350270546),(1080,1558314196654506013),(1081,1071983718934585510),(1082,70730351792736862400512194),(1083,175930249584696),(1085,188023401283666),(1086,13356005721448725102666),(1087,1558304301049856026),(1090,3473536),(1091,12349530163),(1092,98417969029258),(1093,1013429226861772953),(1095,8590319642),(1097,1099011914909311159),(1098,111225898279994892151955529),(1099,1585337445162688604),(1100,134156727500883),(1101,130857387704518),(1102,2744448),(1103,70373710807054),(1104,12282372262),(1106,3689758688492523151394),(1108,13577380161132188991585),(1109,8966176068551893532811),(1110,1121527164602958040),(1111,1585337444088873033),(1112,14161469587),(1114,195167743393802),(1115,3408000),(1116,70372703944730),(1118,70377133736044),(1119,100616454479923),(1120,576529478290440221),(1121,8929066404872709161106),(1123,12282282137),(1124,12282175623),(1125,70377133670492),(1126,576529479565672540),(1127,8781695141208057766023),(1129,20106703344301110340738612848971055138),(1130,198466278277130),(1131,1121523865061171353),(1132,3514711),(1134,8781695141208057774274),(1135,8590147601),(1136,8302034751047790174353),(1137,1071984270166999223),(1138,16711606450),(1139,136901546549337),(1140,1121527164602958007),(1141,136904768684215),(1143,576522881959002192),(1145,70374851321870),(1146,4722911482203815600216),(1147,15772475614),(1148,3911169165218671771658),(1149,172629432950826),(1150,1139547611231781084),(1151,73148203431966120884183245),(1152,70375254491216),(1154,15090940903503591653410),(1157,1090000317541212365),(1158,133056947904739),(1160,2629760),(1161,576524531696156754),(1162,1855553423610380380),(1163,19193348113),(1164,9335151508264073208012),(1165,238052857880624),(1168,14020102025498824941675),(1170,2535581007852255610590876081225762),(1171,157791931555866),(1172,133605831123122),(1173,826975986577288458441941598242),(1174,1558314197728321565),(1175,40686628061198),(1176,8302034753246813462673),(1177,1013431975707648145),(1179,30226244885682721344733194),(1180,70373106712624),(1181,70375657046030),(1182,13577380161132188532753),(1183,226507985788976),(1187,139104932790485),(1188,1139544861848600780),(1189,15503646873),(1191,1666395641519816795),(1192,14020102025499160502364),(1193,76171477315286115515269330),(1194,8966189606292300816586),(1195,1094504467595583690),(1196,11879317569),(1197,15090940898555118239778),(1198,103375628089504463544025158),(1201,70376328274008),(1203,1585337445162688600),(1204,33615965075103633936962293803352315611877976113218),(1205,1630361895557636173),(1208,8670960626972128403595),(1209,16913375433),(1211,30226244885683271100547087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575826,get4 s2575826 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575826 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3616a82cd0891 0xb323cbc06302ad 0x9241f347b38732 0xfc413982588f87) (w 0xe1423147f387ee 0x118e0dc81f6870b 0x12f43af481b82e6 0x20fe20a89549077)) (q (w 0x1ecc11b8241042d 0x54a11bc399082e 0x26c06547b381f2 0x2206077814a90f3) (w 0x10e2243c755090d 0x142444045af8b5e 0x20cc090875c8eab 0x85c16983208ebb))) (q (q (w 0x22360c3844e9107 0x230a201c4030929 0x218444148918252 0x133e0b584ce9107) (w 0x712451c1010341 0x4c41fb48139026 0x41c0c6819c914f 0x58c2f248b38b22)) (q (w 0x231628481469177 0x53224fc49f08dd 0x5c1e148139026 0x202c21f48d1802a) (w 0x23b60af81ec91b7 0x175415e82cf0645 0x204607788108bab 0x14242698147038a)))) (q (q (q (w 0x240e16782bc91e3 0xfda449c4651125 0x169a483c3f104e6 0x8841454909853a) (w 0x247614e8430921f 0x247e06381f703c9 0x259a491c29d0bdd 0x26431a49358972)) (q (w 0x12ec38849418d32 0x251614c82889287 0x253637f82210519 0x22a24aac4e90195) (w 0x10541f848a98972 0x16c4252495f920e 0x49426484fe8b63 0x258607f81a2824b))) (q (q (w 0x2596225892908e1 0xf0a4b3c2390449 0x884354496d8732 0x25d61cc83bc92df) (w 0x25e6086810702a5 0x25ee193886104b5 0x12a24bec2f110f5 0xcc431c497f8832)) (q (w 0x9241434981865e 0x261612482889307 0xf024c3c4190fe5 0xd0c3704989882e) (w 0x19f24c0c9810c56 0x9e4027498b8722 0x261a13cc07100ee 0x10643ad49878256))))) (q (q (q (q (w 0x263609583f68eb7 0x1fea44cc4511131 0x4ac4bc47fb9302 0x263e0dd81f69303) (w 0x5423cbc0f70f2d 0x3de0b780f700c6 0x264615182a5042d 0x1f1a4c9c10b0911)) (q (w 0x26564c9846f05aa 0xaaa4cbc4ad0929 0x4da154c2a90422 0x25e409bc157007e) (w 0x10aa155c10d020e 0xd9c43a442b878e 0x11602280b490eb 0xeba4ccc0af0641))) (q (q (w 0xfec47745af8b5e 0x4841f148ef895a 0x89400282ba9337 0x1bbc25a8714933b) (w 0x1e7c35247d98fb2 0x1d34442479f90ae 0x6c4246474d8722 0x1864178860c90af)) (q (w 0x26860d681f6933f 0xa9a4d1c2210765 0x1c2a4d2c213042a 0xfc0a949a78492) (w 0x42c0ab403f82ae 0x3e429049a98222 0x26b620d84a89357 0x1f42aa81d7030d)))) (q (q (q (w 0x26c614c8680935f 0x1e024d9c0990c41 0x16c26549b5869e 0x8241cf49b78a6e) (w 0x21161048844873f 0x1f2a24fc2d9093d 0x36440d47cb8832 0x20ce25688329373)) (q (w 0x20c24a8c4ab12a1 0x106c3d94831895a 0x199625586648f67 0x14ca44bc4b9112d) (w 0x12ec26745338972 0x4960738124899f 0x1d1247ac4b311e9 0xe9449247458956))) (q (q (w 0x19861d18660924b 0x234a335c4b10cd5 0x12d420548d38746 0x220e41488828817) (w 0x22f23b8c7db0ee1 0xc03449bb8956 0x11c12c406780ce 0x2252034c3ef07e2)) (q (w 0x12b422048958972 0x20fe20b883e8883 0x9c2448c0091121 0x105c3004271882e) (w 0x1d76256875c8c03 0x19524b4c4b312d1 0x3fc2c84655911e 0xc00280b48b23)))))) (q (q (q (q (q (w 0x26f619c8950816b 0x1cec1cc88cf0449 0xec61c883b08e77 0x1772467c29b0bf5) (w 0x4dc0a949bf8536 0x270e11087049383 0x144e27585130351 0x271638283c70e29)) (q (w 0xfc41f780470261 0x271e27b80f08263 0x179a4e4c1050341 0xf1c38949cb853a) (w 0xf1c38449cd8e02 0x259c1e149cf8dfa 0x27461b389ac92cf 0xc8a4e9c0f50335))) (q (q (w 0x6044b249d586ce 0x1c44229870c93af 0xff61fe880493b3 0x11f24edc26f04b5) (w 0x834105447d878e 0xc8a4eec209040a 0x3f41ce49df815e 0xfcc48683f493c3)) (q (w 0x24360c0819c87eb 0x8ee11e823b0919 0x54a11ec18108dd 0x106440e49e38fc2) (w 0x13ac4e349e58eb6 0x279e080819a89d7 0x20ca4f4c0fd0341 0x12ac2af48338b3e)))) (q (q (q (w 0xc5444c84968abf 0x1d042b185c71133 0x16a442b49eb8ebe 0x27b60b687b290af) (w 0x27b24f7c2210769 0xbcc23d49ed8256 0x27c625589250cc2 0x6e44f9c0dd03ed)) (q (w 0x67e0cf843c93eb 0x6cc4fbc0f50341 0x27ee3b0876893f3 0x26431549fd80ae) (w 0x2806065876913ff 0xe444cd85950875 0x280e23284888b2b 0x1b4a502c3910dad))) (q (q (w 0x28c4ff4a078492 0x19bc090867e93ff 0x282e25a89009413 0x19fa506c4b50e91) (w 0x146c0e44a0f930a 0x5243c982888a37 0x231646284a48f27 0x17ba508c4ad1109)) (q (w 0xa32476c6a511da 0x28561108a1380be 0x7b200dc2190035 0x9f420a4a1782c2) (w 0x14be1eb852e9433 0x102202dc05b0991 0x11442e8440984d6 0x1bf22e8c49706e2))))) (q (q (q (q (w 0xa2c14482210492 0x20bc38e86ac9437 0x287e3b7867e943b 0x288625d84b70e1d) (w 0x17024cdc3fb1335 0x288e1048207041e 0x2896256829d03d1 0xd42513c0550195)) (q (w 0xa7c1b243518676 0x16de18285b686cb 0x28a619f833b0a6d 0x11860ca85b708c1) (w 0x22ba2dbc25707ed 0xcfc1a848af85ee 0xeec11a88dc86a3 0x28b604382bc9457))) (q (q (w 0x1eea517c9a90779 0x4b40aa4a318572 0xf0c46882249467 0x1843f648d18472) (w 0x28d641083e28fdb 0x28de17a82f71249 0x1d042e3847710d5 0x22bc2668a2908ef)) (q (w 0x1d042b4866503d6 0x1d0423b87789473 0x1d042918a3888ef 0x28e604f84be8ef3) (w 0x166a51dc3030915 0x28d450844ed89da 0xd744c8459b87f6 0x24cc445838b070e)))) (q (q (q (w 0x28d60b5891c86bb 0x28f622789290575 0x22663e087d51131 0x1eca31dc0510c75) (w 0xd0c4804137826e 0xb2c1178804947f 0xdcc24b82690056 0x2ec05c80cb06e2)) (q (w 0x137c268878b0b8e 0xd0c0e3851d0a2a 0x1cd2015c4af0132 0x138448b40b9897a) (w 0x2ee0b581ed0a46 0x222a134c4bd09a9 0xd9c19042cb84ee 0x145608d88b889bf))) (q (q (w 0x11ac520c9910719 0xbec4c8446b8606 0x11f2521c3870712 0x58442c447d8966) (w 0x16c609085b0948b 0xe241c583611071 0x29262778392948f 0x3b41c984570875)) (q (w 0x36403b44578af6 0x17661eb85d89497 0xc62526c083030d 0x17c0a64a4f8062) (w 0x214a529c50914a3 0xd341c483870596 0x28ee0de8a3a8597 0xefe4c4839f077d))))))) (q (q (q (q (q (q (w 0x226619780a31131 0x226252ac39912cd 0x6823d6c0a30f5a 0x148c39e88819102) (w 0x1ddc0e2489983da 0x166e1c8859a94af 0x296625e805f1131 0x1dca52dc391087d)) (q (w 0x45447147738e82 0x1d042918a1691c7 0x22dc2c983e694bb 0x24c2530c39114bf) (w 0x17c3b44931869e 0x1c6a532c4e114c7 0x1344531405b80b6 0x48405181c90a3a))) (q (q (w 0x299e41c83868a3b 0x290a534c2a50f4d 0x48428d4a4381b6 0x29ae14d87488a37) (w 0x29aa536c16b0e69 0x29be3de8a6b8f3e 0xa6c3c6c78d06e9 0x57c39a4a7182be)) (q (w 0x29d64fb802d14e7 0x29bc53582f10d62 0x42c0d04a6b8f3e 0x29e614c85f694ef) (w 0x17e4178874706ea 0x29ae3cf8a6b14f7 0x29ac0d98a6f0bc5 0x29be06681e494d7)))) (q (q (q (w 0x225c3874a6b94d6 0x32c04b84c894fb 0x131426d80a494ff 0x136e04a888e814b) (w 0x86c45782950fa5 0x8843a687088fa7 0x2a0e4fb802c9503 0x6cc3a0852311da)) (q (w 0x1cbe39780ca91db 0x29ac3cf88ed0cf1 0x1cdc1ba48ed94de 0x178c0b5868094d7) (w 0x2a163a0852303da 0x15a427187c10ba1 0x134441d45d189c2 0x1d042b48a6a950f))) (q (q (w 0x5140ab802c94d7 0x2a260ad805101de 0x2a163cf80cd1509 0x6dc545ca770911) (w 0x2a3e53b848c951b 0x6dc0c08a8d07d2 0x2a1447681b7033a 0x2a460b08680950b)) (q (w 0x16b621e85ad1229 0x122a48aca8503c9 0x24543384a858aca 0x2a3422885ac9527) (w 0x5dc0c086af0566 0x6dc0ce45ad8d66 0x1acc19785ac952b 0x23bc35645ad952a))))) (q (q (q (q (w 0xf143d089710d56 0x172414d848d1192 0x16b43518a8d07d2 0x6040db87f50d66) (w 0x2a4c476879f152a 0xfa653789150bce 0x1e7c53a45ad8cf2 0x23b40db83e90d4a)) (q (w 0x29bc1f485ef0b5a 0x188439b823087d3 0x8c634387410ad2 0x282a2d6c1cd02a5) (w 0x1a1434387370686 0xbc42fc45c98c42 0xf4232ec65d06e2 0xf423d0c637137e))) (q (q (w 0x1e841a18715119e 0x19763a383d18cba 0x8c606c80cf0461 0x8c43a3c4af0d0d) (w 0x19763ec865c8463 0xdcc3d0c29b14f1 0x125c2288a8a91db 0x23b42b587c1035e)) (q (w 0x24122b5c4af01b2 0xbbc514875f0a92 0x18743178627095e 0xd0c4df87490686) (w 0x36406784af0ad6 0x1f06171828a8ad7 0x23b63af87490a92 0x23b4482c4b90e21)))) (q (q (q (w 0x15ac2fd88cf00ae 0x15ae1f4823101b2 0x14402a87ef0059 0x245615988708fdf) (w 0x364067856b0cb9 0x5b42d6456b87d2 0x15ac33c45ad81ea 0x52c0b186e892e3)) (q (w 0x22140d0850501de 0x16b62d6865f0fde 0x16b432fc4ad0dd1 0x6742d6c1af0dde) (w 0x15ac2f78971035e 0xf021f4c3e901b2 0x17c016456b87ae 0xfa405f80e28fdf))) (q (q (w 0xb6411e40bf94de 0x19740d78a8a81c7 0xfa406780d901c6 0x6bc0ce80bf0462) (w 0x2002071c0bf0462 0x19e211ec7410a46 0x19e216cc5ef0b5a 0x36416c81f3033a)) (q (w 0xc1a05fc0e3017e 0x122c24482d30482 0x5bc07a815681c7 0xb4e45081568483) (w 0xb0c1a343e981ea 0x200623281ca8b5b 0x25c62b182e10629 0x21e41608261136d)))))) (q (q (q (q (q (w 0x8bc2748315062e 0x2404252886b0faa 0xc5604d8331116e 0x1d7a4dbc0550bf1) (w 0x1a024b8c86b12e2 0x19c4505c02d14ba 0x29d6207856494df 0x1ab253cc2e91081)) (q (w 0x2a4e25e8a8d8972 0x1a9454bc4bb0dd1 0x29be5378a999526 0x14da543ca870195) (w 0x13a4148833d0102 0x2a6e252874910d6 0xfac2a84a9d8fa6 0x12745454047808e))) (q (q (w 0x95c1f94551836e 0x10c447383749517 0x149c29487f70f16 0x149e0b0829903da) (w 0xe44040858f0a69 0x13a441a82950442 0x12943d288ed0dfe 0x11cc383839f11d2)) (q (w 0x1c3436386f50c9a 0x239e2538a8a8b1f 0x734464858b0b1e 0x18d402f819d0302) (w 0x23a60db87f5094e 0x6dc0ed85510a4e 0xa644764551805a 0xa643564a8b8d5a)))) (q (q (q (w 0x154402f8a8a953f 0x58444c4551805a 0x1544352805f0dd2 0xb41b48a6f036e) (w 0x154654c84a7017e 0x1bd43638a9b0c69 0x2a043814a8b8c9a 0xa643c647138e26)) (q (w 0xbc43e98a8b02c2 0x3a389c05f0e26 0xfdc3c6c20504ae 0x232407e839d0e26) (w 0x1fd425381a101de 0x24340ce8713839a 0x129c05f81db005a 0x18941788a9c9503))) (q (q (w 0x190434f805f0d62 0x1f740168a810d4e 0x129c05f855103b6 0x1b9a540ca6f06d2) (w 0xe74110874d0b6e 0x6844f480ef0dca 0x7343a6c6eb094e 0x674545c6bb0302)) (q (w 0x1fd454088c9153b 0xda42a887dd14de 0xa2a2a8ca6f0366 0x26c36d4a6f80be) (w 0x12fc2cc4a818c6a 0x1d8e3b181489543 0x1b6c32686f50629 0x14da18ac6350d8e))))) (q (q (q (q (w 0x223a19ec341067a 0x1d540d04aa38136 0x25c605189708eab 0x2a9602f873711d9) (w 0x12f433c4aa78cf2 0x2a1a553c02d154e 0x19bc310805f0132 0x2a9c33c80cd005a)) (q (w 0x1644764aa78aa2 0x2a9c3384aa98536 0x1d563aa84a4954f 0x14da555c29b11d9) (w 0xa442658a9b05d6 0x19544768097052a 0x17c349868b0c7e 0xa5419e4097805a))) (q (q (w 0x1e2c040882706e2 0x25c311465589a2 0x2a6e0bb8516812f 0x16fc556c05f0ea9) (w 0x16fe553802d036e 0x2a1a557c1b71559 0x2abc0b0805f1282 0x154401685bf019a)) (q (w 0x57c3aa45bf954e 0x2642734a878bde 0x334557c62d09cf 0xb402f8a871563) (w 0x16fc3488aa7036e 0x48445c45bf8aa2 0x29fe2748a7e950f 0x15d2538ca710bc9)))) (q (q (q (w 0x133419e837114fe 0x5740f581a70e36 0x188c32a852903da 0x17c3e98a71019a) (w 0x18fc345869305e2 0x28e433647d38d36 0x135427481a70196 0x17c42fc8a71894a)) (q (w 0x1cd40af85e90bbe 0xb42df87d300be 0x63c0e34a7f8aa2 0x1e6c29181eb0356) (w 0x26406584e309c2 0x18745384aa78c6e 0x32c04c86270c5e 0x11ea559c4a509d2))) (q (q (w 0x2a9a55ac3a70746 0x1cd40ae805f1566 0xb43e98a7f019a 0x17ba2dfc5bf0aa2) (w 0x17c39a815f1562 0x154401685bf0d22 0x16fc25e8a968b7f 0x1a9455585e68b7f)) (q (w 0x33427386248fa7 0x1a24016805f0fa6 0x682273c5510b7e 0x2a34352455193c2) (w 0x682273c5bf09ce 0x12f444c45bf834a 0xeea3e9c05502be 0x17321ddc2090406)))))))) (q (q (q (q (q (q (q (w 0xc5a2e6c2e906da 0x22dc48087d504c2 0xb5c2aa4899865a 0x67416bc0910116) (w 0x1e8447649e1803e 0x32c01980a494ff 0x14040f6852309c2 0x70425e8a91154f)) (q (w 0x2a9a548c6730c7a 0x17c5484aa7897a 0xda401680b70616 0x1f4c29385f69523) (w 0x1f4e01681b7097a 0xcd448f8a2d0649 0x1c403c80410476 0x56c2c5800b0096))) (q (q (w 0x76c25e852714b2 0x23240ce81810fea 0x1f4c01081b7015e 0x57c53d4335805a) (w 0x12f40d98755097a 0x2a4419a802d00be 0x23b23e9c36909ce 0x23b60258079051e)) (q (w 0x15e43bc491f8b3a 0x23b425e85770ae6 0x56c02f84bd123e 0x29640b0871102ba) (w 0x840d988c90fea 0xcd43e981db005a 0xcd61b484e71522 0xb5a2b9c4bd1415)))) (q (q (q (w 0x460ce81a10022 0xec08885a911d5 0x163a16bc1b70042 0x23a424e848b14ea) (w 0x149c2c5800b0c6a 0x440ce818103ca 0x139c25381b70fea 0xda4016805f097a)) (q (w 0x1c4a293c573066a 0xb40ce8181097a 0x14a632a85288af3 0xda429381b30af1) (w 0x19ba19ac573066a 0x13406345278146 0x163e0858a028af3 0x6dc0ce81a1031a))) (q (q (w 0x684084808a8b53 0x6822d4c5a9010a 0x6dc2d446558212 0x139c2b981e10b53) (w 0x15ce19a81df066a 0x2e402f84bd14e1 0x19ec31e86730d0a 0x1c22389c02d0cde)) (q (w 0x14a40f64779902a 0x12f402f82f1154e 0x14a631f868b0d26 0x1a6c29481610d31) (w 0x58438745298616 0xa323e9c0b9005a 0x39c53881fb03fa 0x67455a8177038a))))) (q (q (q (q (w 0x152426985bb034a 0x20ec252874109aa 0x2e402f82f1097a 0x1c4c1b485290fa6) (w 0xcd601683350ae6 0x14a607380e50299 0x1d522b9c18f0355 0x17c25285398a72)) (q (w 0x7ec0fe892e8e27 0x23a619a8678902b 0x60435d82d70e99 0x1fd40ed819d1192) (w 0x278454e42d7836e 0x1fd453985ef05ae 0xda454b802d036e 0xcd437684e711d2))) (q (q (w 0x19b427880f285af 0x19940a68a1509e3 0x2943778033006a 0x191c37180b703b6) (w 0x17c18581c10d72 0x44545474d805a 0x1d340d987f5033a 0x142433c80cb0e26)) (q (w 0x129426885490a56 0x139c1b4805f0ebe 0xcd416b84b7005a 0xb5e25d8a5c8023) (w 0x19ac24a85b10811 0x16642638195031e 0x171c0f580cb1472 0x29140ae84d10a56)))) (q (q (q (w 0x1c4c3af84a50e82 0x191c371879f0dde 0x1c4a204c05f0d72 0x1b8c3ee86ed14e2) (w 0x166602f86b90c8e 0x10242cc85a903bd 0xcd400886910cf2 0x532008c4e7005a)) (q (w 0x4842d883359022 0x712204c4a50a12 0x41c1de4335866a 0x22a273c4a7022a) (w 0x129c46845998042 0x1c4e25387f28b53 0x13223a6c2210ab1 0xa543a4479f805e))) (q (q (w 0x1b1c3d147dd85de 0x1b623d1c64d0dea 0x2a123f9c70b065e 0x4c2408c49d081e) (w 0x293422548e9894e 0x1954048444b8892 0x1e2431246558366 0x90c19483248f13)) (q (w 0x247e008867091db 0x93414a88d507a5 0x88450a890f075e 0x22143a5878f0722) (w 0x235602f865687a7 0xa54158c2b11009 0x243c173824d048e 0x1e3c11082f1142a)))))) (q (q (q (q (q (w 0x24be3d287b1110a 0x2a7c14549e180be 0x17c11088850f1e 0x4435286a90cae) (w 0x4600886a5151a 0xa64505c2f11419 0x444f4891e945b 0x293614c8a0c8023)) (q (w 0x4648f81b30021 0x93e050824f0631 0x1d2248fc1d90d21 0x235c3d08a5985d2) (w 0x7dc52ec11102e6 0x29ce02f8a7e94e3 0x445388a7581b2 0x1a4c4974a71805a))) (q (q (w 0x39434b86950d16 0x17c0a58a1f0d0a 0x142434181f702b6 0xbc4535492f894a) (w 0x76449780d90d0a 0x19e4016801114e2 0x29ae25c8680925f 0x1a12497c679125e)) (q (w 0x19ec31e867313c2 0x19e4341867f0cfa 0x440dc892e94e3 0x266c02f83d2925f) (w 0x19cc33f86870722 0x22dc2c9866f0c7a 0x19f4538868308e6 0x122417e846e87a7)))) (q (q (q (w 0xe4439542fd91ae 0x19f43d288350cfe 0x11be17e83c50d06 0x18842298343092d) (w 0x171c23786850d0e 0x24bc1e981d70e82 0x6e4341802d0022 0x19e21e9c6790022)) (q (w 0xf4e49783d30e8e 0x1cda237c0990195 0x4c145828f1496 0xf0c4b385a90432) (w 0x5240a6815b01de 0x19fc337812100be 0x129444285090f1e 0xe7c0168011094e))) (q (q (w 0x76400843c387a6 0xef23a3c3c30e57 0x56c0a580ef0222 0xb402f8463094e) (w 0x142425380bf0022 0xe7c1e18747094a 0xef6535867907a6 0x19e21e1c4af1209)) (q (w 0x9242a743bd877a 0x153e232844a87a7 0x1a5c319805f08dd 0xbc439b8a0c8e8f) (w 0x20ac22547378d0a 0x1a140fb82f1034a 0x25c02f8a1f02b6 0x1d042dd8521005a))))) (q (q (q (q (w 0x77453a84a50a12 0xb41de85210a9e 0x14842a787df0022 0x2964279454f877a) (w 0x3643d08737037a 0x6f41eb8a028fbf 0x7dc0b987369057 0x153c3ef882b0372)) (q (w 0x1f6a39bc011077a 0x26443347df9056 0x153c3ef87369057 0x440ec83bd0022) (w 0x18dc04c87fe8a9f 0x29743cc47378d36 0xb5404947df8022 0x3a46bc47105ba))) (q (q (w 0x9fc02482170446 0x3044d7844d063a 0x21c04280bd018a 0x112c29083c10116) (w 0xaa403388d7094e 0x5cc0878111020a 0xda451181330822 0x118c0f8801108c6)) (q (w 0x29344a040bd8022 0xbc404b81211172 0x1e6c27487470e6e 0xf0c01688b7094a) (w 0xf0c3ef83bd017a 0x48438340bd8a9e 0xf0437e40c18d32 0x10c41ef83c5075a)))) (q (q (q (w 0xa2c10c80c1085e 0x52c0a480ef0512 0x22142cf85090f1e 0x3162538741094a) (w 0x8c405e413380be 0x297205ec54f0022 0x1722111c4630786 0x88c23181d702e6)) (q (w 0x2fc008854f017a 0x2f6253854f017a 0x33c316805f1055 0x1f6c06242238242) (w 0x17bc4918a0300b2 0x1ba40dc81730222 0x1a44111846302b6 0x1643ae40c58dce))) (q (q (w 0x206c118c5ef1246 0x314377846302b6 0x4434882230dd2 0x2f437383bd005a) (w 0x17bc38b8a24818b 0x440ec86ef1036 0x31405e86e70dd2 0x440ec80c4817b)) (q (w 0x129c06280bd017e 0xbc404c8596817b 0x1a5c38485f50c66 0x88e4e481f6818b) (w 0x12d406242a9835e 0x102404b40c58e12 0x173444b4097805a 0x13842cb87f70ad2))))))) (q (q (q (q (q (q (w 0x12e40b1809909ca 0x17d43198747018a 0x25a18ec6970e0e 0x17c18e8011035e) (w 0x77401682a901b2 0x25e05e8011035e 0x1a64060894110cd 0x77402f80970972)) (q (w 0x174204bc02d0022 0x18cc3a380c50686 0x26e400840c58e16 0x7dc0ad81328553) (w 0xf0c0d7802d019e 0x48419a41338f42 0x139428284e30f36 0xcd60908812863b))) (q (q (w 0x3bc19a88bb0d31 0x17c0ce81a102ee 0x1a744198698877b 0x3bc0a583350e7a) (w 0xef40ce81a102ee 0xf0c062805f0f42 0x4405e81af0266 0x25e01680970552)) (q (w 0x129c05fc0bf03ed 0x1cac04b40c5835e 0xe6c17e865c8267 0x75c4dc8111020a) (w 0x25c09980c5035e 0x18b204bc011017a 0xc74062c0cf0bd6 0x7dc06c85ef00be)))) (q (q (q (w 0x1e6c4244133835e 0x1dbc0ee85030c5a 0x17bc11880590dde 0x484099815b1372) (w 0x1ba437380110d22 0x4ce04b802d017a 0x4425381d9017d 0x41416c819a817f)) (q (w 0x6bc4dc84a703b2 0x25c09980bf0022 0x25e00880bd035e 0x280205ec81b0021) (w 0x29ac53940bf8ec2 0x2f633c802d017a 0x4401680d91549 0x2f633c8a6b017a))) (q (q (w 0x1772099c343112d 0x25040b185e50132 0xaa606782228463 0x22a437a42d9835e) (w 0x94429d84fb074a 0x8c440a828904c6 0x13ea17ec7a100be 0x94417e853b0746)) (q (w 0xa2414582630456 0x8c43d0805f102a 0x1f6c1b98375058a 0xfdc1f982091022) (w 0x46c1448243006e 0x152c2d58505029a 0x32c4aa873f09ca 0x17c1ed84a70462))))) (q (q (q (q (w 0x243c3f840378f42 0x141c26885490196 0x3bc07e80370296 0xc2c02f87a10342) (w 0x249c0ce403783c6 0x17bc31680c50132 0x6bc0fb80370d22 0xb41b482d91372)) (q (w 0x27240088097017a 0xde00880bd035e 0x4bc4738a190091 0x7644ee800f0166) (w 0x1fd41b4878d094e 0x19c01b88c9035e 0x4404b80bd1372 0xde11086fe8023))) (q (q (w 0x12634c8a630db5 0x18da033c7fb10d5 0xd0c31a40978686 0x25c38a40bd8e22) (w 0x32c02a85da812f 0x17f40998614818b 0x5cc069898e8267 0x34e06981f685b3)) (q (w 0x60417ec9950341 0x219432d431d833a 0xb241c243bd8196 0x5cc06981e2870b) (w 0x1a7405186e081a7 0xdd414c80bc87bf 0xfde0d88856817b 0x102638887450e19)))) (q (q (q (w 0x1d1205ec0bd06e1 0x10243874411834a 0xa7c15083848813 0x283443588f50b76) (w 0x1a3a1c2c3c70e82 0x1e6227dc6230136 0x176a2a7c0d902e6 0x78c15480d31552)) (q (w 0x223a069c1dd035a 0x181406985fd0132 0xaa608281f681a7 0x34c0d781a114ea) (w 0x16ae0d8890c81a7 0x1d042b481d70265 0x2f2099c0d30c36 0x243205ec7410ad2))) (q (q (w 0x17260698133035e 0x1c3a17ec1af05f9 0xbf404b89010532 0x4cc06981d70b92) (w 0x4ce02a8754812f 0x34c0eb82f10179 0x25e06981d9012e 0x287205ec45311e9)) (q (w 0x105c16340d38282 0xbf620d8782858f 0xfa22e4c4bb1469 0x105c39d43e9894e) (w 0xd9625683648b9b 0x13b2215c4b30855 0x3341ae44ed874a 0x17460da8a8e86bb)))))) (q (q (q (q (q (w 0x5a232ec1b513d1 0xd9c16541699052 0x1cae25a88ae8597 0x7a2234c4691231) (w 0x12bc3d641e9895a 0x1cee14d890e8e6f 0xaf416782150b9d 0x50420e42bd92f6)) (q (w 0x173e0b989a0859f 0x1cf62188757121d 0x17bc38b80551101 0x6bc06c873f8282) (w 0x25c44285050c1a 0x186a3a3c0970dd2 0x248430d475588a6 0x171c3aa86150c26))) (q (q (w 0x23dc30847578e82 0x1d5c3aa861511ea 0x18123aac6190c2e 0x25404c817703aa) (w 0x524062843d0236 0x1414274880305c2 0x58c44284a50f4a 0x18542ed845300aa)) (q (w 0x1d542fe86170c36 0x35c06f80dd0c32 0x25c306443d8e8e 0x60404c86908e8f) (w 0x1d7c268819d0196 0x1df42f7862d00aa 0x79c3a381af01b2 0x6720d7c43d012e)))) (q (q (q (w 0x264302818103e6 0x1d7c2fe84d1018a 0x6bc06b80df01ba 0x26448f41af887a) (w 0x32c306877d0c5a 0x17c3af84d103ce 0x7640d7443d812e 0x17f404c86048eab)) (q (w 0x3163af84d1018a 0x35c06f80dd0eaa 0x1ba20d7c1af087a 0x221428281b10e7e) (w 0x364306443d812e 0x25c0d7843d0e7f 0x6c453b8856887b 0x35c06281d9035e))) (q (q (w 0x10f406f81af0fc6 0x37c06b80c48eab 0x10f43f187550b56 0x81c22440c5835e) (w 0xe2c3a18308835f 0x1d4c3a289c4887b 0x1d0e15689988b57 0x160e1c485830a49)) (q (w 0x243a3aac1ad13d1 0x1c0c4db8757853a 0x7c4556475d8bf2 0x31606289a102b6) (w 0xb23c1c34d0711 0x314541478d82da 0x106c01640c5835a 0x10643e447ad8952))))) (q (q (q (q (w 0x5fc00747c981ea 0x204617886908fbf 0x2732000c00106dd 0xb21b7c7530b56) (w 0x5b40fb45ab92fe 0x204e20c83f08ea7 0x102240ac2f111e9 0xbc4377436f86de)) (q (w 0x206e02b85fa8813 0x37c4a089170bed 0x20ce49289969057 0x71a424c0951369) (w 0x1543b148578132 0x219e04c890890cb 0x18e222dc45b02f5 0x196a440c69d08de))) (q (q (w 0x6b44fb48af8ac6 0x235e1c8874c9177 0x239e38782f10dd1 0x17e2408c8110d35) (w 0x3bc1d8490580ae 0x20ae06b882a9233 0x1aba48fc0611465 0x1aa435686b3017a)) (q (w 0x22ac2908964817b 0x1d3c42548ab8302 0x95c20e474f8302 0x24964b186149243) (w 0x14dc42c86650609 0x1d043fb852306ca 0x17fc30486071422 0x186c30a87330c1e)))) (q (q (q (w 0x31449282f505ee 0x1fd4083841e86cb 0xc8c49084a8883f 0x18d436d83290156) (w 0x1c44460857110d6 0x1cce20f89630b16 0x21ac1a8871b0e69 0x1b6c3a189128feb)) (q (w 0x15c41c883290c6a 0x1bfc383886b1182 0x1c444ec870d12fe 0x1cce178873312c6) (w 0x19a3a1ca23001d 0x22ac1b580ab0166 0x1ccc20f82f10e86 0x114c212849480cf))) (q (q (w 0x1c06382870110b2 0xb2429b83050e69 0xf1c391872511ea 0xa7c1508ab50e02) (w 0x16ec2e38835034e 0x1e941b78a0d10d6 0xa7e06280bd0e82 0x1254469813f0e69)) (q (w 0x69c19f833b08f6 0xdbc2af85bb0b8e 0x1bfc363864d0e82 0x2f4388870d13b2) (w 0x2f6178829f018a 0x30412b80ad02d1 0x1fd452b858b044e 0x18d436d815d0152))))))))) (q (q (q (q (q (q (q (q (w 0x216433281eb0652 0x10cc43588c10ae2 0x148c37a86c70c9a 0x1a6425284d30e82) (w 0x12c03a40ad805a 0x162c3d080cd00c2 0x18d436d815b0152 0x15c442c8329051e)) (q (w 0x2b44358a0d1182 0x3144b186ad0e22 0xbc405e806706ca 0x1d6178896280cf) (w 0x1c1a054c1db0629 0x19342ea825713c2 0x1c3400486f50d8e 0x19c016874f0152))) (q (q (w 0x162a033c0750dfe 0x19e03a8067083e 0xb405580b30629 0x2c405383148153) (w 0xb403380a90b16 0x5843b9406780ea 0x1d7c26880488153 0xc8c1218a148093)) (q (w 0x1d7c2a4886b0652 0x136c1b5804911ce 0x1d437f8067005a 0x106409685b68093) (w 0x2b61ac832080cf 0x1ab407a85bf04d1 0x6944e940bd818a 0x1d405e8048825b)))) (q (q (q (w 0x1d63cf80ec8093 0x1ac205ec2d70e1d 0x5a602480c50fa6 0x17e403080f502a1) (w 0x1ac439a815b02d6 0x4a4024870f018a 0x4b40f5429f82d2 0x31435887410a46)) (q (w 0x12414f859d02fe 0x20b4436412d82d2 0xcac3af85490fba 0x1b7c3a08569112e) (w 0x1c3c38186f90c9e 0x16d419141698092 0x15240b488970652 0x1c0c3a0875f0ad2))) (q (q (w 0x18da0b4c0490e1e 0x60c27c429f86b2 0xd9620c891e862b 0x145a1b7c1670ae5) (w 0x145a26dc2690ba6 0x1a6c05c826906de 0x124358870f025a 0x1260b48095018a)) (q (w 0x2e607480eb087d 0x57c11e81a50265 0x4b61598a5a81d3 0x54a099c1230391) (w 0x22c4459415f81ea 0x8f61598a4e82d3 0x16b21b7c1390a15 0x1fc3a844f983fe))))) (q (q (q (q (w 0x15ce1c887c28ae3 0x55a2d6c79b0e6d 0x103c40b45b7821a 0x4a40ea45bf8422) (w 0x171610a85c48ba7 0x54a2eac8e313d1 0x5ac49e470182b6 0x19fc3ff866e8e47)) (q (w 0x178c2e486808e67 0x1d0e36482168e6f 0x824103800d1119 0x1e7e044808c8ee7) (w 0x1c423e9c20111f1 0x17723eec4b30956 0x12b438747f580ae 0x12b428f47ff8956))) (q (q (w 0x205e54d89ea8a3f 0x205a446ca650a45 0xa941c54817813a 0x12b425886ac9157) (w 0x16b62d684e29163 0x1f860dd87e1131d 0xb2469c16b10b1 0x1f7438a48e38832)) (q (w 0x23e60b6898e8fbb 0x1d4a48fc2990db5 0x33e06787538372 0x2382490c24910f9) (w 0x288435648e1854a 0x56c31d47d78fae 0x69c263463b8392 0x1c242598706924b)))) (q (q (q (w 0x1b7c25986da924f 0x22ae06f88aa925f 0x24f638184b30dfd 0x2556259829d0bf1) (w 0x1f722ecc5d90a41 0x12b446647dd8ffe 0x12c09a47ff87f6 0x4d605385668097)) (q (w 0x15ae20d80f90ad5 0x1aca055c0ab0269 0x3a09ac8b11286 0xf1c39b48b18252) (w 0xf0c32f86ee9287 0x18942d086aa8cbf 0x1a0448485e28b43 0x6940bb877a92cb))) (q (q (w 0x1dee08088a30346 0x129c07a89790341 0x265e25c870c92cf 0x6ba0aac1550059) (w 0xc0c30141af8412 0x266e3d488289333 0x268650d890f0dad 0x270c11088710c61)) (q (w 0x15c3ab48718566 0x26de4e183ae935f 0x1e4e12481210f25 0x7ac0d288a30059) (w 0x1cbc0f649cd942e 0xb0c402472f8132 0x1064095882293b3 0x12de25b84d49047)))))) (q (q (q (q (q (w 0x36c4f0c88b0719 0x243c3dc821c93d7 0x179c04d8908843b 0xe343be80db0c4a) (w 0x1aac20783ef04de 0x85c15985af0722 0xf64357839d0f4e 0x251c2288465078a)) (q (w 0x1ab409a86a912de 0x6fc2238841091a 0xdac25386070606 0x2a641b386a30d42) (w 0x1df610c8a6e8b5f 0x1e223dcc8d90925 0x1f5a3c4c0a30136 0xacc18c45af8b5e))) (q (q (w 0x181c0db86709433 0x287618186149437 0x12ec3eb86810ba2 0x21022d7ca990b5e) (w 0xe443844a1f86fa 0x28ce02b85f69443 0x36c01181b70121 0x245c30a86810bee)) (q (w 0x36c151838c946b 0x18542fb87a70e86 0x28d63648917146a 0xb2206caa10819) (w 0x12ec3574a4b8296 0x1a8410b4a4d8e1a 0x1892527c7430976 0x1b6a52cc6350976)))) (q (q (q (w 0x181a52dc6a30976 0x103252ec6150976 0x1bfa206c123023a 0x1482532c6a90976) (w 0xc0c52e43b7876e 0xe1a535ca990fae 0x2992538c36301aa 0x15c10e8a65888e)) (q (w 0x13cc52686ad053a 0x19c45358607036e 0x1e9a10ec7d7026a 0x8742f38a4311c2) (w 0x29ac09a85af0c0e 0x297210ec6a11532 0x2a6435087a711c2 0x29362d7813514d6))) (q (q (w 0x1f5c1c189471321 0x29ac54c86a1149a 0x25ba526c5af026a 0x26c48480e1088e) (w 0x179c35687d7016e 0x16bc5358387149a 0x34452e4a739532 0x16bc1c38a7314b2)) (q (w 0x150a539ca9914d6 0x26c484887905be 0x29cc194836314b2 0x87452685e700ae) (w 0x8763568a99026a 0x1f5c5278a1b0475 0x8743bf838304de 0x2a6409a848f1526))))) (q (q (q (q (w 0x13cc2928a6b0b5e 0x19c452181b7134a 0x296c35087d70c0e 0x2a4c10e877f0706) (w 0x16bc54c8135091e 0x884532421d94d6 0x3442fb8a810b4e 0x12ec36487d71486)) (q (w 0xe1c1c1828f043a 0x297454c85af14d6 0x8ec47f82a68a4b 0x2a642d78383037e) (w 0x4d4535884108ca 0x1b244c88a5d0fae 0x29ac1c1821d0976 0x251c2928a990b5e))) (q (q (w 0x14963eb8a6b026a 0x28d427187d50b45 0x19343eb8a6b1502 0x89c1ad83290dea) (w 0x87425d86c90f4e 0x14941b1834d14b6 0x237209ac1351532 0x84048421d8776)) (q (w 0x1a22a1c1bf0a4b 0x27da2d1c3ef04de 0x5c3ad45af836a 0xee61dc8235044a) (w 0x9c41ad849b0395 0x205a138c39906ce 0x16a451747d78672 0x156c41c4817894e)))) (q (q (q (w 0x29422adc48b06ee 0x93c40248dd81de 0x86c3ea83370666 0x9242bf88b710de) (w 0xe9c1d08912849f 0x39c07583e691ff 0x23fc0fd824e9213 0x164c48482b30afe)) (q (w 0x17f2127c249116e 0x4d439a48ff81ba 0x18c00f80769213 0x210e4218884928f) (w 0x1d7a2bcc3610af1 0xb6c0444a1b826a 0xb6e00b82248113 0x22f61fd84ad1179))) (q (q (w 0x62a2b2c56509e5 0xc044704a2f8106 0x28d652187a711c3 0x4d2526c1350e81) (w 0x9244214a4f83b2 0x294609a84d49087 0x21fa39bc7370ce1 0x21fe33b867f0566)) (q (w 0x17ac3104a598d06 0x17ae06f80d70bc6 0x154c16080311009 0x32c2b188990bc2) (w 0x8bc04c875f09a2 0x1aa2160c90110d6 0x47440345538ab2 0x134406581c9005e))))))) (q (q (q (q (q (q (w 0x178645b879b0ebe 0x201e17582ef0a6d 0x1a14259881f0cf9 0xa5c1498536903f) (w 0x28fe2578a3e94b7 0x7b40f581651249 0x28ce06f8a3282cb 0x5c40fb811300ed)) (q (w 0x15c02f85f70cce 0xa3c09a8a3300a2 0x28ce18086148227 0x28cc3d38a1d0fb9) (w 0x129c1c583890d92 0xc5a50ec6e9051e 0xca41a686db1502 0x29760ee81349467))) (q (q (w 0x138c3ea855d1465 0x1b6c54082270196 0x1934194834d0f4e 0x297408986c90dea) (w 0x11e434042278fba 0x241c0e985bf0886 0x1d8c0ec811b0182 0x1d4c0dc815b0cce)) (q (w 0x222c1808a8113ea 0xe241c6836705f6 0x1f7452e8615044e 0xa3c08981350d92) (w 0x89e18187e08227 0x287409a81130c2a 0x11419041138dd2 0x37430a4045863e)))) (q (q (q (w 0x44e09a86e90226 0xc7e253841b0091 0x1ab223cc1ad0341 0x27dc0d288bb14a2) (w 0x199e12786da8abb 0x19da50ec135116d 0x28c34c4a338926 0x5840a34a5d8db6)) (q (w 0x69452885e6828f 0x1b0a532c8bb13ee 0x29ae0fe820107c2 0x13a484c1e71211) (w 0x1dc03c80398072 0x29ce0688850809f 0x29d61b180d10711 0x1843d9839d130d))) (q (q (w 0x186411812b02de 0x29ee17d830103a5 0x168a4c6c4191319 0x1b9253fc4a70ffa) (w 0x132c40347e98fd2 0x24cc06a8a66950b 0x5843594a678e32 0x9541fa4a8b8e22)) (q (w 0x1e8449186e884ab 0x4be097895e87eb 0x2652546c1b50341 0x65e0c08a8d032e) (w 0x57e253816d02bd 0x57c00887470059 0x57e0ec87d9039a 0x57a3a3c12b1025))))) (q (q (q (q (w 0x6b40ce81d9032e 0x112418d81ca82bf 0x25cc183419790ba 0x23ac24483f708ce) (w 0x22ec00881a10216 0x15419a43078362 0x25c37386910bde 0xfdc221865f11d2)) (q (w 0x5dc077810b0912 0x22ec01688e50342 0xb6418381b102be 0x16ca02ac15f03c6) (w 0x4842d8842311e2 0x1b9c2ca87e90876 0x1a4437486e50dd6 0xc1e0af88bb005a))) (q (q (w 0x1c1c0e283910a31 0x265c34c86ff0182 0x5dc18380970972 0x197445d802d11ca) (w 0x1544474815f0362 0x264c2c78451093a 0x57c45d80550f7e 0x2abc34840558362)) (q (w 0x44306415f80be 0xc6e54d819c860f 0x1862183c8bb060d 0xc1c04b84b50022) (w 0x15602a88bb005a 0xa2a183c32f12e1 0x15c2f14335853a 0x108e0db878487ef)))) (q (q (q (w 0x110e06f817103ed 0x1466114822d0851 0x31a2a8c0df0b9d 0x15443ed4595812a) (w 0x16c623785fc8aa3 0x16ce0a5850709a2 0x21922d8c5b10c09 0x6c44ca45cf8132)) (q (w 0x6600c884a8dd7 0x218a00ac0151095 0x1e160078567040e 0x1aa4357812d0d45) (w 0xbc41b847bf8d56 0x3ec0d981988fb3 0x217607d8a8c9027 0x160a407c80f0121))) (q (q (w 0x112216ac38705aa 0x105c4ba458388ca 0x15462a8813490cb 0x285a234c21508d1) (w 0xd9c3c148e98976 0x15e606a85788f07 0x1712478c4b50091 0xeec515427b84f6)) (q (w 0xd4e07383528b8b 0x23024b9c30314f5 0x3342a144af895e 0x12ee25d89cc819b) (w 0xac22a1c1ff13b1 0x39c20642b183fe 0x11de25e8476881b 0x12f60f3813503d9)))))) (q (q (q (q (q (w 0x16fa460c47311e1 0x12c446545bf841a 0x232e25c89628963 0x1482235c0db08d5) (w 0x2cc2e948f187ae 0x1f6c02a80c48ba7 0x374255861a80ab 0x3141a687dc8957)) (q (w 0x3124b1c05506ce 0x25d602a83670fba 0x8c442d499383b2 0x16c430285b309c6) (w 0x3bc07a802d00be 0x3740ce81a102ee 0x37c4c980d7035a 0x2554089423180aa))) (q (q (w 0x18dc04c869a8b63 0x17da2d9c9410966 0x66a42dc5f90966 0x6b425182a90a7a) (w 0xa9c4d282770f5e 0x1e0c1c388510aa2 0xd9c4ba87ab018a 0x316118896300aa)) (q (w 0x26c118c0d711fd 0x21e4118455191be 0x182c2a885da8463 0x15406f80dd018a) (w 0x37425586188aa3 0x1852255c55100aa 0x1ebe02a80dd0966 0x7cc34d88870ac1)))) (q (q (q (w 0x138c3cd84ab03b2 0x15406b863710f2 0x12ae3d780c50dbe 0x15425587610461) (w 0x15406e80c50c16 0x15c42d8550818b 0x15602a80df018a 0x154062c1ad0445)) (q (w 0x1b6c3ab86d680ab 0x8c643c81ad8bda 0x12ae31b84b30c69 0x10bc21683ad1279) (w 0xfcc163814b07f2 0x90c08d87f70a0a 0x151c2d3876309ca 0x10b60b1829d0196))) (q (q (w 0x151e34c84b30d35 0x1543f1829d0bb5 0x6c44e4455181be 0x109c0a5476180aa) (w 0x3bc07a83b3005a 0x1514284883508f2 0x8842a8890f0a96 0xb438b814a884f)) (q (w 0x142423c80ef01ea 0x12e4491890f0a96 0x88c25c84270e7e 0xb2111c0550362) (w 0x1d54308442781ea 0x1f8c3aa86e48a8b 0x88c25c80550a8a 0x11e402f84268a8b))))) (q (q (q (q (w 0xb22a2c5450aa3 0x1e842b647179176 0x185406c89410bee 0x1ba405b87550dfe) (w 0x243c37f456d8a8a 0x1cfe272878f0eaa 0x15b41b5882b0226 0x15460ec85450aa2)) (q (w 0x20ac0d0874f0dd5 0x15c39f80550362 0xf0c06f81130bee 0x3142a285510cbe) (w 0x1540d882a88227 0x3f411186308553 0x44c06b85dd00ae 0x18b2111c2a901be))) (q (q (w 0x12e4111865f03ba 0x77432f42238226 0xaa4111863501ae 0x23fa089c4790226) (w 0x1540d8831b0132 0x1814062811301ae 0x6c418e80550fc6 0x220c05f40c580aa)) (q (w 0x674459816900fe 0xbfc1bf805f0c0a 0x42c07a88eb005a 0x7dc0ec84790b1e) (w 0x7743f181130362 0x3163b08055018a 0x44c016809702bd 0x22ec0ec80c503ba)))) (q (q (q (w 0x57e44e875681af 0x1ba42f786e500ae 0x1c5a062c0c50226 0x25e0628113012e) (w 0x14ca062c89d1341 0x1d3c4ca4113878a 0x1540d881a101ae 0x5a416c81e282d3)) (q (w 0x1d5406b8055012e 0x261c40e882280ab 0x35e2d68768812f 0x9fa0b4c41500d1) (w 0x13ec06541b184ba 0x41445041e39402 0x1400480648447 0xaa604d862084bb))) (q (q (w 0xb0216cc9a70dc1 0x69404842c18662 0xcc61f4802c863b 0xf0e37688cb0e1d) (w 0x19dc337851d0cfd 0x5bc2538796882b 0x179c4fe868888f3 0xe6a299c1350d46)) (q (w 0x151607a87c9021a 0x15c0ab816f0bc5 0x26ac09b455180a2 0x4de0b684a70a42) (w 0xc9e1918903064d 0x1a622b6c0270121 0x119c10b458f8532 0xb9c110867c8b5b)))))))) (q (q (q (q (q (q (q (w 0xdd414a8a288dd7 0x4fc263471786e2 0x1cfe0f684990cd6 0x714019813906a5) (w 0x8bc09e4755838e 0x8be05789b4827b 0x1ec04581d112f1 0x299a03dc4a70042)) (q (w 0x6c23b0ca47054a 0x1ffa0d8c2a3009a 0xf1c39e476388a2 0x222c2b687a68e7b) (w 0x19fa2b6c35f0372 0x1a0431085e307a6 0x1aa427a86b087a7 0x287227ac1350d5a))) (q (q (w 0xa7427a479780aa 0x19da27ac6ad0bce 0xd9c1bb837b0caa 0xd7c1b180388f5f) (w 0xe408680788073 0x1da01cc37b06f2 0xdec1bc8039021a 0xe61bb837b0122)) (q (w 0x1a34362898d02e9 0x170c02b872f077a 0x2c00682050d42 0x56c09a8209000e) (w 0xc7449c40778136 0x56c09a837706f6 0x9c6138896e82eb 0x16842a085a70d5e)))) (q (q (q (w 0x179c3568057053a 0x1dc04d813502ea 0xca43d7803906c6 0x1894526893e80ef) (w 0x56c1b1813500ee 0x1e3c1388a6e80ef 0x1504272829d0d5e 0x168404d88790d5a)) (q (w 0xca435086250bce 0xb402f8363026a 0x4d441781ee82eb 0x5d4488802d034a) (w 0x41c0ab4175826a 0x1dc048817504e3 0x1ebc1bb837b094e 0x9743cf40778072))) (q (q (w 0xdec1bb803900ee 0x1e9a01cc36306b6 0xe203bc3630c52 0x1e3c3ab41758042) (w 0xeec27286c10e86 0x170c08b891700ae 0x129c003800b001a 0x1dc04d835f06b6)) (q (w 0xe43d781750f4e 0x13ea013c039004e 0xdec2b6403993fe 0x6e40474077804e) (w 0xd8c03b800d0112 0x9e013837706f6 0x13a03bc0550c05 0x1da012c173004a))))) (q (q (q (q (w 0x9c305404f804e 0x7340f1408986ce 0x3d402881a302a6 0x23e11184a707d2) (w 0x54e02f88790bf9 0x180c0478175805a 0x13c09a875f09a2 0x2241b38363004e)) (q (w 0x2fc31d81ec804f 0x13e25284d30a56 0x22636b874d0dbd 0x129c028805f02a9) (w 0x88e4c889ea82ab 0x1d7c26889170bc5 0x249c2d88792863b 0xe418e892f0a8e))) (q (q (w 0x23d42f9435b80be 0x1a021bbc5f70bf2 0xd6c4328377085a 0x17c301809105d2) (w 0x43c08881f5005a 0x7c40b68173020a 0xd6e01c805502b6 0x4c41bbc0f9102d)) (q (w 0x180a1bcc4a70732 0x11941ad837b93ea 0xd9c253836b08a2 0xb21adc1df00aa) (w 0xd9c1cc8137082a 0x180a09bc0550896 0x8844b243bd9116 0x4dc301867d1372)))) (q (q (q (w 0xd9c1ad80550072 0x1541bd413783be 0x25cc33f435b83be 0x19bc28d80910cea) (w 0xb402f807701ba 0x56c0b6810d021e 0xe40ef805506b6 0xb2087c13706ce)) (q (w 0x19c402f85e70482 0xe4c489413780a2 0x298c02883308483 0x134430586030ed2) (w 0x77409a83670ebe 0x43a198c605021e 0xb6c1e0435b83ba 0x1e42908111020a))) (q (q (w 0x9dc13e81cb00e6 0x12742098211042a 0x43c0688367094e 0x2a6a16dc3310042) (w 0x1adc346844f0146 0x9fa1f4c209040e 0x1340d880730082 0x1cb41f482231322)) (q (w 0x344013836705b6 0x841ad8135021e 0x47c42341b18662 0x22434a86f10c92) (w 0x285437581490436 0x142441a828d129a 0x12943d2854911b2 0x1ac1c788c90ebe)))))) (q (q (q (q (q (w 0xba4028802d0262 0x90c020815b02de 0x9fc03c838d00e6 0x103c02682a306f2) (w 0x9c1b384a704be 0xd6c09a810f01a2 0x232020c3310042 0x88c445806b810e)) (q (w 0x9c01081b10082 0xfa4087833101a2 0x1061b3835b026a 0x148c2cf81ed09e9) (w 0x1ce06981350e82 0x134434a87690dad 0x15c09a875f02be 0x56412e8a3c823f))) (q (q (w 0x5dc2ac80ef071e 0x145c41a83b30236 0x1e9411083c71172 0x17cc2fc85ed0146) (w 0x4c609a811f0bca 0x1a6436d89fd0bed 0x1cc01681310363 0x4d40d84131826a)) (q (w 0x9fe09a89fa8363 0x19da16dc94b0cdd 0x15c16d827f1296 0x9fc4a585e284ff) (w 0xcc41b384a70262 0x242020c04106b6 0x1ac0e98873020e 0x9c4b9838d094e)))) (q (q (q (w 0x41e087833101a2 0x8fc01089a503a5 0x17e41e385f28263 0x26440d88429023e) (w 0xe742d183f900d6 0xe341478131020e 0x34401384a712e6 0x22143fb810f0662)) (q (w 0x1041ad813506ce 0x1c4c0518514820f 0x82400586b70d1a 0xd9c1ad8135020e) (w 0x8342098824820f 0x1d4452c411f841e 0x1fc03e80c68263 0x149c33b407d831a))) (q (q (w 0x1f43a8813100ff 0x11b4412894904fa 0x43c19880d1004e 0xd6c1b38a1d0faa) (w 0x31203ec041020e 0xaac273802d00be 0xa3c15380210126 0x85417d8087071a)) (q (w 0x41c1cf807d0426 0xcc40688027094e 0x1041ad8135021e 0x1274420404186ce) (w 0x168c223839c80fb 0x26a401640c7894e 0x2684028805f020f 0xa3c0df8447091a))))) (q (q (q (q (w 0x1d7c2a48303071a 0xd9c253807d018e 0xc0c1c6835b026a 0xcc406880270082) (w 0x10418182b5021e 0x17242f940418662 0x1f6110896f006e 0x1fdc33a846b0e6d)) (q (w 0xf1408588850342 0x21040ec848d026a 0x31e0138041037e 0xa3c13b84290e85) (w 0x144083410f87f2 0x42c0d08602820f 0x180a0d8c115031b 0x6c60d881d391d6))) (q (q (w 0x6d430140c7818e 0x156c478420f8606 0x119440081af1406 0x63427e423f86ce) (w 0x19213bc20f0606 0x1842b58255002e 0x19609580f902b2 0x1d7c26881530c15)) (q (w 0x20e41cf8065005a 0x63417f83bb043a 0x54c36d40658606 0xfc401687bf05ae) (w 0x6840bb81cd01ea 0x202c268860311ca 0x1941ce8a1d0ebe 0x4d4253827703b6)))) (q (q (q (w 0x8fc181804103b2 0x31c1b382f9041e 0x157419a8a6480cb 0x5c2b3803d1186) (w 0x1d7c1df85490432 0x3e43d981350222 0xe74028825d13da 0x4ac03080971046)) (q (w 0x2a8c351403d894e 0x1040ed88e90c4a 0xd9c09a87410a46 0xd9c020803d005a) (w 0x4d4069891a812f 0x23cc31a40c78d5a 0x36c1c6899100d6 0x18544b980c70042))) (q (q (w 0x25c36d86c900be 0xf40168135094a 0x7641b38041004e 0x281436c403d8082) (w 0x25e36e806b8112 0x235c01683770dad 0x1a8c36f86d905ae 0xb20a9c39f0dba)) (q (w 0xb5c310815993a6 0x4c40d28a810136 0x1e243a0852303d6 0x54c36d41318262) (w 0x1f5409a813082a7 0x76c0a9848f143a 0x4d43d288350082 0x4c61b38065007a))))))) (q (q (q (q (q (q (w 0x8403c810d0115 0x252c039802c80f3 0x1d7c26883d3011e 0x155403c8073826a) (w 0x84410a827d0612 0xdf41bf88530826 0x9c02081db02a6 0xf409a87a5106a)) (q (w 0x1e6098836700ca 0x1ed423682111291 0x1cc0a9408b934a 0x38409a87a5106a) (w 0xd9c013808b071a 0xb40b7815480e7 0x180c4b381748117 0x1d7c26880db011f))) (q (q (w 0x134404740e1826a 0x23e0ed81350ebe 0xb7404780210119 0xe344c882a31292) (w 0x73403c807301c2 0x20d40ed81530262 0xd9c02081350f4a 0x9c032803d023e)) (q (w 0x1eda01ec04103b2 0x81c005800d10c6 0x4da032c209000e 0x1d7c2688879122e) (w 0x123c35187890c4a 0x892039c135094e 0x4541e040798032 0x752047c0fd0736)))) (q (q (q (w 0x3c3ba814f00f6 0x36c3f6847904f2 0x5ac47485e3005a 0x129c0f686810c06) (w 0x76409a81db007a 0x1ee02081050212 0x19dc070c2a90195 0x1d3c488807a81fb)) (q (w 0xf40ec8135041a 0x17c07e41098082 0x47e4748680821b 0x47c29184e10219) (w 0x154426880fc8263 0x4c401680fd8ebe 0x4d43a784a70212 0xf40ed836703b2))) (q (q (w 0x3e407e41098082 0x18c207ec367094e 0x4de31a863711ea 0xd9c0ed810900e5) (w 0x19da084c04103b2 0x1b6c16b802d0a8a 0x38627080e0829f 0x148c0f6807b0e01)) (q (w 0x4ac411805101c2 0x6bc2538131005a 0x424209874f029e 0xd9c0ec8135093a) (w 0x386020803d03b6 0x21e411180fd0359 0x1884301802d0aa2 0x694486811f00f6))))) (q (q (q (q (w 0x13442a4852b03d6 0x1cb409a875f094a 0x38425380650212 0x1040ed802703b2) (w 0x1ca013c367007a 0x1040ec81db06ce 0x93c3834027804e 0x2a2c0b0870d0db6)) (q (w 0x6dc3e8403d826a 0xdcc09e83708083 0x148c2b481ed03d6 0x19627184e109ba) (w 0x18dc34d8099009d 0x1543588135094e 0x1ac409a84da809f 0x13c1b386ed00aa))) (q (q (w 0x1a1431b869b0132 0x18dc34d846f0fde 0x209c177833c809f 0x224c0ef407386e6) (w 0x3864c5867e80f7 0x3f609a896f113d 0x20da084c41712d9 0x92407e413191c2)) (q (w 0x38a07ec6a30d56 0x11942b284f31072 0xacc051831881c7 0x29841fd8704827b) (w 0x253c37b414f87ca 0x54e1d383a10daa 0x16420bac1150341 0x27c424a418d800a)))) (q (q (q (w 0x76e0138a34835f 0x115a0efc1a71065 0xfec2038661031e 0x11ec1e68351092a) (w 0x189c30e862f11ea 0x171c2dd833b08a6 0x12cc3d288030e82 0x189402a862083db)) (q (w 0x7b417b81df041b 0x189c30e87410b8e 0x77e19d84530966 0x77c17887450c6d) (w 0x18da0efc62d0c6e 0x77e0ef81ed8abe 0x3742ee8a6d0c49 0x14da107c4b301b6))) (q (q (w 0x226c438421d866e 0xfbc121857f0432 0x18ac1598913071e 0x1d7c2b184a706ce) (w 0x1982111c6370966 0x242c0d3862b0666 0xba4445874508f6 0x18cc1fc8223070e)) (q (w 0x187431488bd092a 0xca4219848f0c4e 0x12cc3a085c70b76 0x114c0ef81ed041e) (w 0x77e2fe820d0c6e 0x20b42bd84590481 0x7b612582490992 0x39c07587c30c95)))))) (q (q (q (w 0x109451b840a841b 0x56c0aa420f8842 0x21ba0f4c1e9130a 0x257a111c333055e) (w 0x1a0a11fc12b0832 0x6e42cc424180aa 0xd9c008425581b2 0xe1c434883884bb)) (q (w 0x1abc16b866884ef 0x11d44a242418482 0x904386427d8652 0x9fe14c8a3e8483) (w 0x185c34189f90481 0x232c14c87c08483 0xaae08d81508553 0xc1445e819509a9))) (w 0x3fc08088c0832b 0x55f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2435231455098773454858),(8,123160269013145),(10,1094477526070321287),(12,1094484123408851079),(13,747675612596985927),(18,524949448326766583789131104401),(19,16980386015),(21,309515236545801054768156917789),(22,1425454),(27,15435956295),(28,119859250954267),(29,6494024117452704669832),(30,623994928445976460386544001071),(31,1071953480082833547),(32,1121523313090437255),(33,1121530462131069129),(34,67103500542408130997485714),(35,15906463915),(36,74961887318280646809354337),(37,8633859946850014077069),(39,10552654625477481431160),(42,1581239),(45,247607957531410640065261748239),(48,8929282597447173267601),(50,47688650744830452056938236147407233050),(51,1058470171944280203),(52,8781713157805590659276),(53,886440030163260558101455970394),(57,8276094666766854454060031758835741),(58,30225580694794831793504271),(59,1581208),(60,1094484673970004151),(61,76473745663672969808240796),(62,13577839571727305998407),(63,119859251167259),(64,15090724718074006839310),(68,108208011476517639720550490),(69,1004396185123143695),(71,8966189603541038358711),(75,886440030458426484283300257882),(82,27203266172774358056132618),(84,38690090848694060878143535),(85,1022419930287661190),(86,9335052420824926757018),(90,102265051635847),(92,203417369329699),(93,576522879072682001),(94,136347495440431),(95,981870489264152590),(96,1053944574902657067),(98,8634112174265723387918),(99,1950164201432285231),(102,1121515065008398481),(103,106114617417881),(105,105562780344367),(107,8965680623108684734478),(112,1053968768856645731),(113,76473745663670221834567864),(116,824229104915439633),(118,1819509228529090594),(120,19730382887),(121,19730841639),(123,96218677125255),(126,8634112174270018224142),(131,130857520447503),(132,1094503917571063974),(134,1288149352410480687),(135,111229920116114855790903400),(137,13577853045690468229217),(143,175934074789935),(146,2435231451799768883210),(147,10994736874783114616842),(150,13651108587333000847410),(151,9298230999068712591499),(152,68010268703107545310634129),(153,1414189110826057739),(154,1572993),(155,9150620974243925131292),(158,1558308699096301627),(163,11142342363015744405542),(167,7342856267819662037427588050796586),(169,203425893269605),(170,122607359049743),(172,101167352135726),(175,576522881622745102),(178,960738189273935737060197679121),(180,9298230999068712845516),(186,15637864614),(189,168229171789875),(190,168232929886259),(198,1089973376687399047),(201,1058448728716075162),(202,8295822478326691569802760092524578),(203,1099011914909606109),(207,576524531696025650),(213,1116958682111180844),(214,12323460989008707534862),(215,517291674032086306361877238482668764954658),(216,16711876760),(225,7505387856700126030729720984199195),(229,1099011914909565140),(233,136904768684184),(237,1139534413803233425),(239,9150287690829002579996),(241,1288149352678916110),(244,827011350129533536353362075728),(246,174245343383684307018221404443945992732706),(261,9298230999068712730826),(262,199027308847139),(263,20771641892937597656682713504979230754),(270,1010196854678500961020067512386),(273,576529478961553493),(274,13423403142),(275,1121520015226699929),(279,8302021228152870928541),(280,100955858511379468678045710),(283,8966176092743431454914),(284,1071983720075436198),(285,136903225057464),(286,12765664862993681342475),(287,1135036313881764015),(288,1982578),(295,576529479498555483),(296,12175328519691929477130),(298,106113140949137),(300,119860459298954),(301,128656552321162),(302,122610244763801),(308,6510092344),(312,1071958427952341134),(314,1013431976446238880),(315,616562149832817967101484728465),(316,53198639723788536736989320),(317,1090001416851513549),(318,827011049705990156308127129614),(319,68727060832285),(335,9335169515515353694236),(340,183626025934862),(341,792729752825872427),(343,8191178623677325320289),(344,34760307036575886028849162),(346,139104933011672),(349,119860996235410),(350,73148646162831085275332746),(352,316942876781625930257130602525),(355,1094503917571096746),(357,626472622208456088108913655961),(358,133605831155925),(359,131407344877615),(361,1071957328373530766),(362,74055635688959689088524448),(363,7583834159),(364,1135035763588563019),(382,1044962122311065775),(386,123616834470152191827386402),(387,576529478290464827),(394,1094498968963309715),(397,828762945340530714),(398,100065222852634),(399,74962219184029190067322977),(403,8929224051202779725970),(410,1504264402646474766),(414,123314123386407213708361757),(418,1121529913046376658),(419,2515266406971510306941989988876316),(421,1094477525197996179),(424,122408351372412926619615298),(425,32040223802814887383883786),(427,55497419007053436558229601451265015874),(430,8302034738949739716753),(434,1058442681200550027),(439,4206308037359240093739),(445,123708011626672),(450,21270163250965454835942612282781663298),(457,194620672491619),(458,194621209362531),(459,194621209395299),(462,16242229475),(463,16242262243),(472,13208386729564038815782),(475,131407344902371),(476,71032915320553545561235631),(478,1013429226861772982),(479,1089998668676251814),(481,136354475212888),(487,7627077366491404415415201427030088),(488,106394770402078996147732577),(489,1053942378832986203),(495,1135026965348057115),(506,15033565265),(507,12214992911),(510,2292182188483658372653995285299210),(513,14020102025498824892461),(516,1135030259722166361),(518,307042983687595652806556999723),(520,833234658661392472),(527,12550856851),(529,1121523865665069209),(531,12282290222),(533,13577348635934797389872),(538,576523981134979160),(539,7708172398800220013494626989596701),(542,74961702850853658038632600),(544,1657393389933232205),(545,1013416031379906705),(547,136904701575321),(557,11289970387392815120435),(559,1139544861848600785),(560,19940793260981850140194676532354359330),(561,106114684551321),(564,1139544312092827861),(567,157234122432526),(571,563016480385105985),(572,122607291736199),(574,13872496542763753201720),(575,576527280542253112),(576,183624683593798),(579,9298280542513307295960),(584,136905574113463),(585,1540294300586934342),(591,16443654365),(594,3539072),(597,136349911883804),(599,68725987016733),(600,68726725247041),(603,8120705080),(605,1441278886633414721),(606,21475369008),(607,213859441065994),(608,13651153631026661179442),(609,216058464321546),(610,218257487577098),(611,1747451634491162658),(612,222655534088202),(613,224854557343754),(614,1842027226665943074),(615,4612194984014522097681),(616,3514655),(617,3547451),(620,3547409),(623,1013430877135978650),(628,3547423),(629,3689583027214254137378),(630,33853944816841031007174690),(631,3187043),(632,252569993558018885512843288610),(636,307039356319764441215623823388),(640,4722659243236857823246),(642,3481903),(644,3547439),(645,513465336591704108),(649,3689637076457633447970),(651,70372704010266),(652,13577380161132188737607),(654,58829979476015),(655,68727060914268),(656,15705358563),(658,972878685320454289),(660,166029410197518),(661,3547457),(662,3285347),(663,136904701575361),(664,3285353),(665,981890284366463040),(666,7302553858654636807934968194465862),(667,15052993570294320398402),(668,130872972058111075510771726),(670,136355885244595),(672,576523980396781594),(673,30226576958603994689978378),(675,136351925149754),(676,3514703),(678,3187027),(679,136902150922385),(681,886434588447054839993682411584),(683,76473745582605978566148256),(684,13208413754460270772294),(686,12282355824),(687,68727597850716),(688,172629432950834),(689,3514715),(693,136904701427887),(694,76472860120860647828488345),(696,12282192019),(697,13355960682153648021546),(699,80273610948675),(700,8301958157414907936913),(703,576510785586020422),(705,1139547611231699154),(706,9298280542512569057464),(709,80273610948720),(711,102261091606586),(713,3416427),(714,8117288054694178029595),(715,576514084523163665),(717,4612203994514123972650),(718,1116972981198831736),(721,8781713157805590659281),(722,57495885390120745179905880672369655842),(724,1040455773703159951),(725,15772401710),(726,9187582064220417097922),(727,16711606447),(728,1116971881082912849),(729,1116994972639305755),(730,1504313883556110433),(731,1071958427885158542),(732,1053922586415644778),(734,13872496542763753201752),(735,1139544861915750605),(736,9298276039463033012434),(738,1071984270166999249),(740,1657386792259166225),(741,68725987041360),(742,1094503917638443208),(743,2176931999321182937105),(744,16711876791),(745,986391134678147211),(746,130857387704503),(747,28723617905),(748,1121530463339176129),(752,316944992512378126460998926362),(757,10552551026193109098555),(768,133606435250374),(783,842273192386732123),(801,14942407690241203339330),(810,118759538032793),(813,1558304301117038618),(814,16711999671),(815,16913268865),(817,1842008535437951003),(818,1441220608355999797),(819,8043356945616863101035),(821,14020966716625669070901),(822,117269494144196338226946082),(861,1008886590141939808),(862,1824007881293578267),(885,1540357528612438098),(905,8670987650769452613770),(907,1010265462251925879490217705538),(908,1013431425616593053),(909,122105197422654854925770786),(910,864786795631353905),(911,1504264404458881094),(912,12323542057098924343366),(913,13577380161132188672017),(914,196819561537571),(915,16645005533),(916,9150233644884560453681),(917,193522167455817),(920,9150621011627119288416),(921,11585609222869198692378),(922,8590467120),(924,1008908577555570715),(925,1504258906900275214),(926,38690090848697359412887566),(927,7870515857365493512158595632341026),(928,3383424),(929,116561924391024),(930,563016481593032760),(931,1062978719843836079),(932,70375254458448),(933,3481959),(935,16308986039),(936,1499314),(937,106114617442457),(938,777458384895053156020363075630),(940,576522881690370096),(941,1058448728514674830),(942,100954456558789183211970607),(943,3506304),(944,75263934305749616066535569),(945,1103450635766685788),(946,13208693013371295645766),(947,130857723322563),(949,11208097894),(950,576519583088468048),(951,11142315338119512449038),(952,1117015865373098042),(953,133603750527158),(954,8965991420966902775942),(955,513465336927248428),(956,9150639005139001606187),(957,69822218379276120431747098),(958,183631797157935),(959,8154325639884241059904),(960,8302025745496863408282),(961,1139534415481405600),(962,8965959893568273334406),(963,1139547611231568050),(965,3514721),(966,12953460782),(967,3481935),(968,70374113460238),(970,873801142584434822),(971,3408055),(972,1121502421899804825),(973,3416379),(974,2580767),(976,9664471121),(977,4132449016665912803372),(978,3440768),(979,1139534415615557826),(980,107214867234971),(981,122060556427459),(982,15503966254),(984,3449175),(987,100065357152390),(988,1932107468168167494),(989,8191345281055680061587),(990,136354475720793),(991,916148777717380262760439873586),(993,1630361895557619754),(994,14315123807345938333762),(995,136903694680231),(997,1062978718233223343),(998,1139547611231699122),(999,1094504467595583658),(1001,477437642238345226),(1003,8965694149300729634845),(1004,1585337445699559516),(1005,16644833409),(1006,16913465473),(1007,7158178974346951868550),(1008,136903694753952),(1010,1044962120432017583),(1011,13208413754460270542886),(1012,8634112177563386011744),(1013,1008926173768187931),(1014,8781492448984833335435),(1015,1425423),(1016,1035930179346415643),(1017,9298212975316300472413),(1018,85771570872335),(1019,3481969),(1020,100957481266341228285886534),(1021,1135030266030686301),(1022,16913375441),(1024,9335174031210079535316),(1025,3449203),(1026,30226244885683271100547082),(1027,15052993577442018426946),(1028,113643749955256794804297784),(1030,11142315338119445266446),(1031,55616491363022193602740360),(1032,1117015865373171770),(1033,100617260572807),(1034,544999334170386529),(1035,1040455773703233702),(1036,1071985919098314891),(1037,138548129792015),(1039,113648177664763679797346360),(1040,3481963),(1042,9335169527061367455956),(1043,1585320401054597185),(1044,122060489121946),(1046,3689758688492523159586),(1048,1711436585461702748),(1050,3449191),(1051,1013431426891710658),(1052,1121520016837673154),(1053,28723388481),(1054,8634112159971199967296),(1055,9298253517067185127626),(1056,16712106200),(1057,576520133112717354),(1058,16040878255),(1059,30226503171627699851771914),(1060,8302021228151058964507),(1061,133603213631654),(1062,136905573728361),(1063,1094477526070542490),(1064,1013431976714641568),(1065,9335169527061367455961),(1066,8597196170325097259168),(1067,172627285393437),(1068,8389140528),(1069,136349106577424),(1070,16711606407),(1071,8966135555399117086874),(1072,999919527894032538),(1073,1094498968359362743),(1074,1094503917638443174),(1075,508945244759498769),(1077,70375254491224),(1078,1504264404861722698),(1082,70730462473201304657821890),(1083,175930249584696),(1085,188023401283666),(1086,13356005721448725102666),(1087,12766200861178796597274),(1088,10552672619533012271118),(1089,8191340776356541169818),(1090,3473536),(1092,98417969029258),(1093,1013429226861772953),(1094,176477723648047),(1095,8590319642),(1096,8929066404873044705419),(1098,13577312604388663763017),(1099,193521630584924),(1100,576514084724908058),(1101,130857387704518),(1102,2744448),(1103,70373710807054),(1105,127005942538415),(1106,3689758688492523151394),(1107,71939757254709658328088714),(1108,1657386792527921249),(1109,8302034751047320739985),(1110,1121527164602958040),(1111,1932103070188789786),(1112,7158178969948368552070),(1114,195167743393802),(1115,3408000),(1116,70372703944730),(1118,68727262290027),(1119,100616454479923),(1120,8486502173637977514081),(1121,8929066404872709161106),(1122,576487143736950822),(1123,12282282137),(1125,7584096344),(1126,576529479565672540),(1127,1134986279256858705),(1128,1071983720075149455),(1129,68727060570129),(1130,105564793733135),(1131,13208413755560453562471),(1132,3514711),(1133,1878064273109434418),(1134,166037463359530),(1135,8590147601),(1137,16040943662),(1139,136354475147353),(1142,986403777450582091),(1143,563012083009781840),(1144,136904903041251),(1146,544999334170386520),(1147,15772475614),(1148,136902151102624),(1149,172629432950826),(1150,1139547611231781084),(1152,70375254491216),(1154,136349106503695),(1155,1071985919098724522),(1156,532528),(1157,1090000317541212365),(1159,183625354706958),(1161,576524531696156754),(1162,1558314198265192477),(1163,19193348113),(1164,13208620921142909927527),(1165,238052857880624),(1166,13577380161131920097297),(1167,119853277724753),(1168,13356005721448725102683),(1170,117270269065080568348508194),(1172,133605831123122),(1173,826975986577288458441941598242),(1174,1558314197728321565),(1175,136354072633434),(1176,8302034752697057648785),(1177,1013431975707648145),(1178,193521630584920),(1179,30226244885682721344733194),(1181,70375657046030),(1182,136354877939814),(1184,102265051283483),(1185,111227890667973588728733761),(1186,1504264404458881038),(1187,62870636662092568835793031),(1188,1139544861848600780),(1189,15503646873),(1190,1504328726895738894),(1192,1711436585998639196),(1193,76171477315286115515269330),(1195,1094504467595583690),(1196,11879317569),(1197,15090940898555118239778),(1198,103375628089504463544025158),(1200,100617260753031),(1204,4103505916690493054526937070523963172245274690),(1205,1630361895557636173),(1207,126456722677824),(1208,576514084792131643),(1209,76473487373226592777552025),(1211,30226244885683271100547087),(1213,8634076146023963771018),(1214,1540297599927197778),(1215,15772401839),(1216,1071985916481314991),(1217,1504261105521393734),(1218,1504261105521393678),(1219,8670987648018593210506),(1220,1058473471284658342),(1222,1058470170803527855),(1223,136902151110816),(1224,1013426478418247825),(1228,136904298930358),(1229,999919526887243932),(1230,981901281160921287),(1231,136354475475033),(1232,12323479010009252757518),(1233,196819561537574),(1234,14295900304),(1238,15503966383),(1239,183626025984017),(1240,12214607953),(1241,100066027593755),(1242,8302021228151058964634),(1243,108208159050418551746519138),(1244,12953264273),(1245,68727597858924),(1246,14020088512500852285469),(1247,702640713217220636),(1248,8781704123664945242278),(1249,138553901154375),(1250,9298276032309361516649),(1251,26307051559),(1253,864770300876300352),(1255,9150639029324163661929),(1256,127008694296751),(1258,1013430877135913114),(1259,9298276039463032807607),(1261,128656887865482),(1262,138554438934723),(1263,8191345281055143190685),(1264,68010194857576208979460249),(1265,75264413894068438199255206),(1266,8670987630975357599883),(1267,1040432681274720431),(1268,15503655095),(1271,196819494387750),(1272,62476251402708055010567875212901515298),(1273,1013416031379914905),(1275,12349530287),(1276,12282355865),(1277,70374851567630),(1279,119857236893723),(1281,1139547611231748280),(1283,1008926170479853643),(1284,1053944579600277547),(1285,8120967248),(1286,66526963761232),(1287,12323478983612450865166),(1288,28455182449),(1289,183623408468015),(1292,1558308699096301594),(1293,3506368),(1294,3408064),(1295,1121530462735163601),(1296,9150638968851158327395),(1297,138555110088899),(1298,563012083009323025),(1299,157233317101585),(1300,123315045737123898500644930),(1302,8121098337),(1303,133055068422323),(1304,8966117539901095764115),(1305,12618554831199376441414),(1308,1751936542890541083),(1309,1121530462734917785),(1310,1094498968896159890),(1311,68725986951197),(1312,68010194893609404044935313),(1313,8302034753245873905809),(1314,68727060570159),(1316,213862125977699),(1317,1360182748199043086),(1319,16980074625),(1320,12885434424),(1321,238047421874214),(1322,8966189605742276034694),(1323,94904883147789598147837994),(1325,15053052125886106181698),(1326,119859250593819),(1327,576519582752784426),(1329,157236270161967),(1332,9335065932723253690513),(1333,199027308986435),(1335,183623811121199),(1336,9335065933273478963345),(1337,8302034753246343700633),(1338,9335065933272942092441),(1339,15637872823),(1340,16712106073),(1342,1585403416330117212),(1343,9298217483321827082449),(1344,119857237327899),(1345,12349530158),(1346,30226724559578181727961098),(1347,576519580135317530),(1348,130845172359183),(1349,1135012667535532079),(1354,136901480038553),(1359,105559626489920),(1370,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575826 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41608881051311 0x29ca16dc1e714a1 0x6cc45142dd86c6 0x15432b860705ef) (w 0xc2620d85d485f3 0x70a198c41714a9 0xd6415683230486 0x58c51241c3815a)) (q (w 0xd6e22988bc8667 0xe1a1b8c89d1305 0x424120437786c6 0xcac19687c48213) (w 0xdfe1fc84b086f3 0x26321cdc0270951 0x19e2102c209040a 0xdd21d0c6810972))) (q (q (w 0x4842e743bb896a 0x18842f1867f0cde 0x15433f43e5805a 0x154256868687d3) (w 0x4d402a8681026a 0x1b4425686c887df 0x103e52783ee8817 0x15434084b30d09)) (q (w 0x103c5044413826a 0x284a207c13500aa 0x216a20ac1fb03fa 0xd7c01244258b9e) (w 0x9609a89910712 0x4e08c80130449 0x46650188f10b05 0x216c0e2879d144d)))) (q (q (q (w 0x4640e2c5470b66 0x5dc20780df03e6 0x61c041818903ba 0x7ce09a805503b2) (w 0x7cc4c780250389 0x61c0c4800d08d2 0x1541f781d903ba 0x960bb840f026a)) (q (w 0x46425584250a8d 0x61c0c4808302e6 0x103c02a81d903ba 0x9409a81f102b6) (w 0x5ce03b81348233 0x1f7409a87e10606 0x4d401281f50232 0x9401383ee804b))) (q (q (w 0x4661a684de804b 0x20c23285d90b05 0x197c0ec81870312 0x9409a80550fb6) (w 0x7162278240804b 0x1da0f8c0550cdd 0xd343d541f381ba 0x7641f241f5804e)) (q (w 0x15434085e302c6 0x1a021afc141026a 0x16b42c243e582c6 0x129c245838704ea) (w 0x6f4181848d10aa 0x102c32f817301ba 0x102e25381350fba 0xede3e683b71405))))) (q (q (q (q (w 0x109609a80550741 0x3bc0ad8013077d 0x722009c14d0292 0x19bc09a80551366) (w 0xbfc00985030f36 0x1540dd852f076e 0x7740ec8025081e 0x4e21281350816)) (q (w 0x960a483e50bc5 0x4e0a080130839 0x4e00983d7059d 0x24bc1a681f50f01) (w 0x5263ed8095013a 0x4e02f80130825 0x37c2ab8a6904ed 0x2dc1af414d804e))) (q (q (w 0x19d41d08621029a 0x72609a81dd00aa 0x724009839b0fb5 0x12cc364401387de) (w 0x13a451341c98d9a 0x77409b854b0292 0x764228890f0a8e 0x269410b82e90b7e)) (q (w 0x15b41c48851070e 0x216c02c802701ba 0x1f740ed81350b62 0xdac00981c902e6) (w 0x1f7401388f7127a 0x9c47b40138026 0x374113801280b3 0x902009c13502e6)))) (q (q (q (w 0x4c1d041378f0e 0xf9a009c13500aa 0x1092091c123049a 0xb402a816d06f6) (w 0x1a12009c1350026 0xa4c4234135909e 0x1ca43874149852e 0x1cd40ad815100c6)) (q (w 0x4c02a86b101fe 0x18e00281350316 0x18c2ce817f0d09 0xf8409d812482e7) (w 0x1c241c882490f86 0x221441080f513ca 0x5040e086cb0dbe 0x9044488029073a))) (q (q (w 0x4c0b981350e06 0xc7c4ac803e8053 0x1ac408c80f50dda 0x21f201fc01300aa) (w 0x1c54387883111da 0x208421f82ad007e 0x1d0444288030b8e 0x19c38483910f4a)) (q (w 0x18c0b988910052 0xe74120870302ee 0xa60ea8013026a 0x90201fc01311bd) (w 0xd6c35640638696 0x1ab2033c6b30d56 0x65a09ac0130e6a 0xa3c1c683290ec6)))))) (q (q (q (q (q (w 0x210c1c7811b03d2 0x20843c783fb1242 0x24a0b9c013110a 0x79208ac117022a) (w 0x4c4474197804e 0x7a60b887988393 0xc72066c3030199 0x45c04842278026)) (q (w 0x6fc1be848d0702 0xa4e00987588123 0xdf450f848503a5 0xf4c33b41d38122) (w 0xc7e01381e0852f 0x180a1a5c8f90059 0x1d7a048c0550122 0x199c388435f8026))) (q (q (w 0x29fa1cdc0130e0e 0x93c48986ab071e 0x9c35986a30566 0xdf40e9848b08a2) (w 0xe8600983670482 0x55c02885a91341 0x168c0858367094e 0x56c0b083f9005a)) (q (w 0xa3c25382930852 0xdf40e9848d078a 0x15243a0859f0742 0xe8600983670ebe) (w 0x9c1d08a7f0735 0xe721d0c3670482 0x74c24683a107ae 0xdf41c087e106fa)))) (q (q (q (w 0xa2c53781068743 0x1d7c2cf854900fa 0xf1414784a70e82 0x74c24683d70122) (w 0x16e203ec01306fa 0x34368876711de 0x26443a180070016 0x8ec14784a70546)) (q (w 0xe84233848d078a 0x1ff41be81d30916 0x19f203ec07d004e 0xfdc50789af0732) (w 0x152433b86810bc6 0x72c02a828f0ebe 0x9c03e831f08e2 0xb2048c01306ce))) (q (q (w 0x7dc0b681050efa 0x1d7c2a48381051e 0x2441ce839f063e 0x6e430140918026) (w 0x24618f809100aa 0x41633b83f7141d 0x129c3fe80910b46 0x154013875f0a92)) (q (w 0x4c1b3828f063e 0x148c51c81648123 0x1b5435a86450e82 0x4c01f80a30dbe) (w 0x1952083c0550a66 0x176c0b6c38106fa 0x41e1b3807d020e 0xa2c0e9c8a50511))))) (q (q (q (q (w 0x17943af80570a92 0x41c34786930c7e 0x24415f8367051e 0x1fc18e40918026) (w 0x2441b381078026 0x7de0b982408123 0x4c1c0837d049e 0xc76009893a8547)) (q (w 0x9021d0c0130f21 0xb940f683b78c02 0xa2c14482190436 0x19cc343875f0a92) (w 0xc7433e863d0cf6 0x9c14785e300ae 0x152408241ed8026 0xa3c1b381ed0ebe))) (q (q (w 0x7b61b386770026 0x7b218ec1df0c69 0x154303416d82da 0xf041dc839e87a7) (w 0x129c425817505fa 0x2460f681010122 0x1d7c2a4890f0c21 0x15c0b6828f0122)) (q (w 0x4c07440918026 0x3a4048802c81d3 0x176c0b681ed07a6 0x22d41cb409182da) (w 0x1740aa811b1086 0x3a6009820101d6 0x9c1b38a7f0189 0x1c1a0b6c013051e)))) (q (q (q (w 0x10bc53f86ff0eda 0xa3c1b380e902b6 0x9c0b687410b3e 0x5cc37f40e98026) (w 0xa3c013876d0e0a 0x5d6009838106fa 0x3a20f6c9cf0e0d 0x7b4074c5a307f2)) (q (w 0x129c1e285c502ea 0xbf6219807d06ce 0x10cc1b384a701d1 0x20d454483b281d3) (w 0x1bf43d282930442 0x5d407480c50e0e 0xbf41478367094e 0x17c1d040c58026))) (q (q (w 0x42c10c8817005a 0x129c06285c51136 0x29fc36c40c5851e 0xa3c1e280e991de) (w 0xd9c36d80270dc2 0x1b5c1e380e882eb 0x1b8436d81750b8a 0xd9c25380c50dbe)) (q (w 0x31603e828f004e 0x3a6013836714fd 0xbf60f689a30df9 0x53e0098249029d) (w 0x7b417e8a890525 0x129c0b68097029e 0x1e9441a807d051e 0x3a41cd88851042))))))) (q (q (q (q (q (q (w 0x4c1b380270482 0x9e440b804a812f 0x5c08880710076 0x226c08b810b044a) (w 0x129c08d80970b8a 0x3a404882a50702 0x4440aa828a802f 0x129c2e2889b0432)) (q (w 0xf744e7403b851e 0x5540ad842f0526 0x5c01d816d012e 0x167c2a480e90736) (w 0x31412087410ebe 0x1f4147802706ce 0x114c48940178026 0x19fa01dc0130566))) (q (q (w 0x1b642b086970e9e 0xec120892902ee 0x1c2438586c51322 0x5c048807d0db2) (w 0x9c1b384a509a6 0x46c045404b8026 0xa3c4c287c300be 0x221441080170122)) (q (w 0x12e00980e90096 0x1b6c0ba85c50111 0x129c3d288350096 0x4c00b807d06ce) (w 0x233200bc013113a 0x14fc3fc848104ca 0xa1c14580310996 0x12e009875f0a92)))) (q (q (q (w 0xb7c3a2818f035d 0x114c489843b0096 0x200c04483990482 0x1e942dd85c7106a) (w 0x191437086db0e82 0xafc1c786df0d6a 0x24400b82091322 0xd9c013828f00fa)) (q (w 0xc62038c01307b6 0x1262044c0a10496 0x132c29b8337080a 0x1bc4416828900ba) (w 0x9041cc86ff0c92 0x1d7c01d85c70a92 0x8840fd838f0e82 0xc4a045c0130436))) (q (q (w 0x22441684cb043a 0x904159875f0ac6 0x1be432787030732 0x7ec110821b0116) (w 0x23ec34d408b8026 0x154c356409780fa 0x1a642ac8694818b 0x9041cc88fb01d3)) (q (w 0x20d426980970076 0x1f2c1c787a5094a 0xb43fe83f30236 0x22c143824314de) (w 0x8244c882bf00e2 0xa3c03e8091002e 0xee00984a7004e 0x10fc0bb81b313cd))))) (q (q (q (q (w 0x5c1cc8241071e 0xb44528a6e8117 0xf7c50c86870116 0x2441048991057e) (w 0x194437d8367051e 0xe6412082b3004e 0x74c537408b802e 0x184045409780be)) (q (w 0xb440183990c36 0xec37d8651012e 0x1d7c2a487a50ac6 0x264415f807106ce) (w 0xa3c04880170412 0x1c12030c013004e 0x1c4403089c5136e 0x1e9441a838f0076))) (q (q (w 0x1f400b875f0a92 0x23a01dc013004e 0x24415284a700f2 0x18600b8521073e) (w 0x1c601d82a30cfd 0xb43f289610449 0x184c0438097022a 0x284428b878f02ee)) (q (w 0x192c37986970146 0x65c0b98013057e 0xdf4038805500c2 0x8244c882a50702) (w 0x14841cf828f0122 0x2012030c0170076 0xf341f0824d048e 0x221447783fb1042)))) (q (q (q (w 0x1b5435a86450db2 0xafc1c780610dbe 0x24400b82091322 0xec1b3828f00fa) (w 0x10044bb40618026 0x208410d83e10512 0x22141b882490a92 0x193437a87070ebe)) (q (w 0xe3c03086db0d8e 0x5c1048991057e 0xec1b3828f0122 0x1741fe40618026) (w 0x208410d898507c2 0x1d7c44283710a92 0x1b84388870b05b2 0x18437d86510d9e))) (q (q (w 0x264415f838f0076 0xa3c04880170412 0x5e0098367004e 0x90201dc7cf0481) (w 0x113412040618892 0x1e61cc824080e3 0xe7a03ec7750481 0x4c0f7408b8866)) (q (w 0x246219818a811f 0x90204bc01306e9 0x4c23d410b88ca 0x45e15b8240822b) (w 0x9020a7c2b90481 0x4c217416d888a 0x5d6009842882e7 0xdca0c5c0130929)))))) (q (q (q (q (q (w 0x4c24b41af8026 0x6060c082408367 0x9020c4c4330311 0x61412041d388ce) (w 0x60e0c18240830b 0x10c20f5c01303d5 0x10cc1ce41ed8026 0x86e009880883df)) (q (w 0x90210ec01310d5 0x217c120424b90c6 0x9e62e0824084cb 0x902151c0130b2d) (w 0x212c12042a591fa 0xae62348240856f 0x209215fc9530481 0x4c2bf42d98866))) (q (q (w 0xbf6009874085bf 0xf3a18cc01308fd 0x4c25243378026 0xdd600987a486e7) (w 0x22121bec013116d 0x4c21b43818026 0xe764ab82408733 0x242a0e5c1cb0481)) (q (w 0x4c21a439f8866 0xece21988528743 0x1402166c2cd0481 0x4c3a443b98026) (w 0xf3641f82408783 0x121a1e7c4331121 0x10cc24f43d38866 0xf96009891287bb)))) (q (q (q (w 0x9021f7c0131239 0x275c12043f38f9a 0x10062e6824087fb 0x902202c0131201) (w 0x280c120440b9446 0x104e0098516881f 0xb2a212c013113d 0x28f412042cb8866)) (q (w 0xb1e16382408853 0x2312216ca310481 0x4c4b8442f8026 0x10d60098ab48863) (w 0x22e221bc0131131 0x4c1e8443b8026 0xe16009838487a3 0x12205fc013017d))) (q (q (w 0xc5412040498026 0x9ee219827a862b 0x902222c0130ef5 0x4c3eb44498ee6) (w 0x4c48d444b8482 0x113e0098540889b 0x9021dfc433077d 0x10cc15e4457909e)) (q (w 0x11960098538857b 0x902233c8010481 0x4c2f044698b06 0x11b6432824088d7) (w 0x93a0b2c01302c9 0x4c52f424f8026 0xb0600982c088eb 0x1f6223dc0130ed9))))) (q (q (q (q (w 0x4c183447f8026 0x121621987be860f 0x146218dc0130635 0x1e1412044878026) (w 0x12563a782408917 0xb5224bc4331185 0x10cc4b942d58866 0x67e009819e8933)) (q (w 0x2ea0afc01302bd 0x5412040bb8026 0x100e0098402802b 0x90200cc0190481) (w 0x10cc1934345868a 0xad615a8240864f 0xf224fc0130e79 0x4c391403d8866))) (q (q (w 0x12ae00989fa894b 0x1ca256c0130e2d 0x4c03240738026 0x12c6009873e80cb) (w 0x43a06bc0d70481 0x38c120410f8026 0x12ce0098a8681c7 0x2a211bc2370481)) (q (w 0x10cc0a940a98026 0x636219818c82a7 0x902219c433145d 0x4c111407b80f6) (w 0x65600981948447 0xdc2120c3310481 0x4c44e43318026 0xdc638e8a4a8027)))) (q (q (q (w 0x1a8a098c1311485 0x171a25ac6a90ae6 0x114425cc1b305fa 0xce4457835e89ab) (w 0xec61e383b089b7 0x137634088cb0cf1 0x138631082e9095d 0x139617489350d01)) (q (w 0x1394273c2fd0ad1 0x12961fc84a489cb 0x1e9c2f183b30d02 0x19d4181830103b6) (w 0x139433c82fd0b3e 0x126443f43018c06 0x764337809d0c06 0xd7c2b183010ce2))) (q (q (w 0x19e431086750cee 0x266433c409d89ca 0x9ec1de430189ca 0xd3433a83010766) (w 0x139433c8027013a 0xba42578678813b 0x2744cc86870c42 0x19fc1ad868084f7)) (q (w 0x254419c8677073e 0x188433a86031116 0x9ec34282fd0b8e 0x1a1a13dc09d0d0e) (w 0x19e204ec09d09c2 0xcd204ec09d04f6 0x24cc34085e307ee 0x23642a48a3306ce)))))))) (q (q (q (q (q (q (q (w 0x14442018a4884f7 0xf940bc81a90a26 0x9ec17282210982 0x19ec0f381d70cde) (w 0x200c2e3835f0c7a 0x1d1422982fd06ea 0x19d4445809d05d2 0x28e409983928353)) (q (w 0xcda099c4ef097e 0x4cc2c484c7080e 0xd6c19b41338316 0x143429685310726) (w 0xf941d5813302f6 0x19ec172822d0982 0x200c2e386730c7a 0x4541b984d306ea))) (q (q (w 0x69c22982fd0b76 0x1a02099c2e90e8a 0x28cc1cf867f117a 0x222c0d486710266) (w 0x114c1af88d90cea 0x1a12099c60305d2 0x19da099c1331332 0xfdc1478549130a)) (q (w 0x29d41af82cb0cfe 0xc0c068849903b6 0x4cc34380270c06 0x32a04ec09d0cea) (w 0xde425f80a1047a 0x1344506821d0452 0x1372099c35f0ac6 0x19ba0bdc2e9013a)))) (q (q (q (w 0x222a0d4c6210896 0x30c52041e78af2 0x1bc4f04087810e 0x8e0118719009a) (w 0x232037c4e906e5 0x136026888b010e 0x24a043c2ad00c1 0x1edc042802103ce)) (q (w 0x19d43f689470f2a 0x5bc00b84a701aa 0x142c09c843a811b 0x19bc42c85610146) (w 0x199416d81a5011a 0xdcc26986850cf6 0x1a1c17e85230c06 0x2361b38677004e))) (q (q (w 0x180c04687530ce1 0x1c6c226408d81aa 0x13244dc86710cca 0x23432981c90142) (w 0xbf41b985230c06 0x19dc339863d0cf6 0x1a14013868706ce 0x24e2c9837c811b)) (q (w 0x180a061c4470c05 0x82a046c08d019a 0x3361e983d503de 0x90c066855f0d09) (w 0x1c641b085630626 0xe3433f835f0652 0x23404e824f0566 0x5c1b386870cee))))) (q (q (q (q (w 0x35433a84a7004e 0x2341ae8602811b 0x26bc2f1408d8cea 0x175c2a48681011a) (w 0x336343867d0d02 0xe1c0f3c0d10c05 0x33401383630417 0x64400040cd813a)) (q (w 0x15ec1c98439087e 0xa2405083110d7a 0xfdc48b84ab130a 0x1344339863d0bc6) (w 0xdd4401835f0a92 0x1a0404685e3053a 0x33606683a90cee 0x2741b3834f0415))) (q (q (w 0x90c4ea40cd819a 0x21240834191869e 0x2342f18675007e 0x8641db410783ce) (w 0x57c19a81050cfa 0x1a041fb85e3053a 0x8bc04683810f1e 0x79c06681070cea)) (q (w 0x416159819e811b 0x1aa20cfc09b0391 0xdc419a83ad077e 0xa4c2848549078a) (w 0x195c069837306be 0x178a0f3c5e7053a 0x234098862110ce 0x12041ab420b8cea)))) (q (q (q (w 0xbbc1af84050a92 0x19cc33d83c105d6 0x1a041ed82990616 0xd9c1058680845b) (w 0x180c337822d0cf2 0x61e0a781868417 0x86411083b70cf9 0x86419a420b8416)) (q (w 0x19e03386b08433 0x5d2116c7470059 0x69418d422f851e 0x9ee0d282da847b) (w 0xa4e3d4834f0f55 0x24c2180c1f503b5 0x102438a431186ce 0x1a9450586b08627))) (q (q (w 0xcd60d2819a8637 0x118219bc0550cf1 0x147c16d89090592 0xba415a4357917a) (w 0x141c2a48a1286e3 0x1a7a1cfc1fd03f6 0x1dbc34581d905ae 0x24c43e439f873e)) (q (w 0x8040fe839f0d9e 0xd7c2a484148127 0xeae3938070873f 0xeb61b382df0d69) (w 0xb7a1cfc39f0cb1 0xef60ff81fd03f6 0x7f40fd80130e3d 0x5dc04a8412877f)))))) (q (q (q (q (q (w 0x92c0e283210d16 0xf4e339807906ce 0x6410b8253114d 0x15dc08181090472) (w 0x1e418a841703f2 0x20644ea40198ce6 0xf4c08b801904ae 0xe72084c079082e)) (q (w 0x1b3c00c825706fe 0x424194834d0692 0x6633980550d3e 0x1a7c0b0805f0125) (w 0x1b0c32c867300aa 0xd9c4d686c70032 0x17a40ed86088033 0x21f43678287053a))) (q (q (w 0x161c2c085490b26 0x7e40fe81fb0ab2 0x29aa049c6c70402 0x1b3c1a682a507f2) (w 0x1b0c10081fd10fa 0x164c3cb86728213 0x1b0c04986cb0212 0x25fc00c86bf0d8e)) (q (w 0x1ae200cc39f06ce 0x663638019077e 0x6600c83bd0d69 0x7fc10088db06f9) (w 0x20d43b240198032 0x1afc00c837502ee 0x7ec38f86c68033 0x4e35c801303fa)))) (q (q (q (w 0xe7a049c16108c9 0x7f40fd83ad135a 0x7ec00c801303fe 0xe0a009c6730402) (w 0xafa00cc0270936 0x2415d8019115a 0x85c11a82590396 0x241c11b82c70076)) (q (w 0xedc1018079082e 0x96400182248033 0xedc20b8907058e 0x6603c80190426) (w 0x18415f84830801 0x1641db8079133a 0x1e420b88ac8077 0x267415f403b8076))) (q (q (w 0x1a4108803b8076 0x1641db8079082e 0x18410a806880c3 0xf32030c079082e) (w 0x1841f58059042a 0xec1db40698032 0xf3201dc06900b2 0x1841f580590422)) (q (w 0x78200cc03b0032 0x284065403b892a 0x3ec15b405980ba 0x29c055842880c3) (w 0x1860308181015e 0xe32034c9170be5 0xdac1b440a1869e 0x182c53b8422814f))))) (q (q (q (q (w 0x2ae05386d30cee 0x2ae05581b50ced 0x2602057c3d708d9 0xf6438c4109894e) (w 0x65c181848d071a 0x7dc36241b5837e 0x82436486d102d2 0x3441c681b506c2)) (q (w 0x123408889f3032e 0xda401380170606 0x5e05584a7037e 0x5c013803b0c05) (w 0x119a00bc01700ee 0x1f1c4f1403b859a 0x2ae25381090256 0x42617e8523023d))) (q (q (w 0xf2c1d7822b0229 0x127442688a88223 0xbb42d2411f87f2 0x4ae00982b305e6) (w 0x39407589ef0c91 0x1a04089848c81d7 0x1fdc33f8687037e 0x82a089c2b50702)) (q (w 0x4405381130156 0xfa053c2e906d6 0x1a4431685ef0132 0x1bc027403f86ce) (w 0x13c505803e809f 0x2ae11e82da809f 0x2642f180550bce 0x13c4df829b0bca)))) (q (q (q (w 0xd0c3fa404f807e 0x2a541fb41139036 0x17c4015846f02ee 0xa6c46785e50bbe) (w 0x25a015c013137e 0x1874065809f150a 0xd0c19f862f0c46 0xac0d781131102)) (q (w 0xdcc274804f007e 0x135c00e402b8026 0x9b404f806d0986 0x17741a38057122e) (w 0xc2c31786230c3a 0x123c1b984d909d2 0xbac17781af0056 0x76009803f012e))) (q (q (w 0x1742ef85f11509 0x4c04c846f122e 0x201c02b80808057 0xac34985e50c7e) (w 0x6bc00e83410026 0xdcc274803f012e 0x76273803f0f42 0x17f402b846f0c09)) (q (w 0x742ed806f003a 0xae06c81e8803b 0x11ba01fc0990155 0x13440ad811b02aa) (w 0x2641af89090876 0xde41158330809f 0x1c1202bc01306da 0x1b5c1b48027049e))))))) (q (q (q (q (q (q (w 0x4c49b406d8dfa 0x29bc2a48a1a8103 0x13440a1846e812f 0x1a641af81350876) (w 0x1d423741138c6a 0x4d426881790272 0x19341af84130876 0x4c31a86990dea)) (q (w 0x4d62b8868080eb 0x7aa098c3670261 0x55629584d314ae 0x53c0c184d500e1) (w 0x239c10e41698e22 0x5a409b834d0dd2 0x60c09a83210652 0x1c1a0b4c14f0d02))) (q (q (w 0xc9412183ed07ce 0x171c41081b30652 0x46c1c782fd0702 0x71403181370e22) (w 0x1f40388451026a 0x53c00680050012 0xfb423a8706836b 0x6d439383250486)) (q (w 0x18c038838f0236 0x34002807d038a 0x18e0a781350012 0xd9c374847f0e1d) (w 0x15ac01641b58652 0xf9c10880c1044a 0xca4192824304b6 0x1409b87110972)))) (q (q (q (w 0xe3c03181350012 0xe04410807108a2 0x53c0e285210e0e 0x103424784708397) (w 0xf9c1f0821504be 0x2084004824304b6 0xc92004c0130702 0x1c1c0e58009036a)) (q (w 0xe3c0318699026a 0x71417e856900e2 0x1a02004c169029e 0x239c18c81a50332) (w 0xd440d940638e1e 0x12c14a85350b1a 0x18c23981370e22 0x1bfc01b83b501de))) (q (q (w 0x1d2c00483db00f2 0x114417e83810b8e 0x19340e28071071e 0x1ba40a7830b0dea) (w 0x26009816906ce 0x2600481830d01 0x1a0430a89f904b9 0x18e02a81e08097)) (q (w 0x215c31a80ad03c1 0x5dc09a837d0f36 0x1c602a86990106 0x12c03881890011) (w 0x240bf86808013 0x12e4a080748013 0x1414406805b085d 0x1c1a02dc0130702))))) (q (q (q (q (w 0x8c02640718722 0x6dc25b870e8047 0x1540ce86ad034a 0x2634086150012) (w 0x2364143830d10f5 0x1bfc01b835f0a92 0x15405586ac809b 0x107c34c800914ba)) (q (w 0x1e60d281ea80eb 0x1d434041358a46 0x74c4c882a680eb 0x28ec1c582750476) (w 0x4de06e8303037a 0x13120b4c0130c85 0x4c264417f8026 0x62600984ca8307))) (q (q (w 0xd1a0ccc01312d1 0x4c3e241b38026 0x6f60098536836b 0x130a0e5c013097d) (w 0x4c4ad41d38026 0x7a6009892a83c3 0x4920fbc0130cc5 0x4c4f841258026)) (q (w 0x7ee0098a2883f3 0xcf20fec0131471 0x4c05241ff8026 0x8060098384814b) (w 0x201a101c01308d5 0x4c52d42118026 0x85600982c08427 0x1ca10bc0130959)))) (q (q (q (w 0x4c03240738026 0x83e009820e80cb 0xde2000c0130001 0x4c09942258026) (w 0x18603084568027 0x29d2099c02714e1 0x9c4284235804e 0x8e601382dc846f)) (q (w 0x17aa0fac1f50595 0x15403d423b80aa 0x8f604c843a80f7 0x19c434384cf0bc5) (w 0x2462129c6810cfe 0x95e24681a1078a 0x120417782eb0365 0xe043c78405104e))) (q (q (w 0x186a12cc2fd0ad2 0xc4c465425b8022 0x96c4fc861a84bb 0x49212dc68706ce) (w 0x9243e183e10276 0x92624082108277 0x18a12fc1390eed 0x26bc2f34063804e)) (q (w 0x12ea136c6a90d5a 0x72213ac2fd0a46 0x5dc08242bb8146 0x1ac40d182b708a6) (w 0x1acc35186070082 0x18c1b3802700aa 0x93c3e940418206 0x114c044843f0c9e)))))) (q (q (q (q (q (w 0xdd408285631006 0x10fa15fc2b306be 0x143c1c9843908b6 0x17fc0c481830afa) (w 0x158c159824f0112 0x2261ba880306be 0x4d617e81350341 0xdca020c0410206)) (q (w 0x184077811b14a6 0x18c02a82b7032e 0xc44481a280c3 0x1c4c08d88dd0282) (w 0xdcc28481ef0006 0x40e020836700c2 0x694242803d011d 0x3ec3a881a102ee))) (q (q (w 0x148c01380550206 0x1041ba880305fa 0x184a01ec36700c2 0x68c4fc8177025a) (w 0xb42ae806b01fe 0xe043a5806d007a 0x10424a83751006 0x186031885d06ce)) (q (w 0x261c3ad81ef0029 0xf401680ff00c2 0xc1b380630082 0xf620c84a9002b) (w 0x1060f588bf038d 0x21a030c9410225 0x18e2de887b08a2 0x3c4036c1d309ed)))) (q (q (q (w 0x5c41388442810f 0xca40e584b0811f 0xd9c149882881f7 0x1eac1ac899a8207) (w 0x4b611084248227 0x10120d1c2e90781 0x1524148828904c6 0x28c34441c786be)) (q (w 0x72c11242638d46 0xc3c143822b044b 0xce40ef422b80b2 0x18e20efc4730abe) (w 0x114c0c54271863a 0xa4e26681bc8513 0x5fe0bf853b04a1 0xce019803508e9))) (q (q (w 0x6c2128c2e303c1 0x17420d8c99f05d2 0x408242c185d2 0x15405586068003) (w 0x182c0518603058f 0xb2e0d883670c0a 0x114c02c86650001 0x1864305861b0c0e)) (q (w 0x134401380550bfe 0x70417e852306be 0x180c0d883670596 0x6c605182c68003) (w 0x125430182c10001 0x104a000c6030596 0x5dc0c086050146 0xb0630181a5033a))))) (q (q (q (q (w 0x10440ce8177057d 0x186c30c80010742 0x67416082da833b 0x182c1b480270c06) (w 0x69425b419d8c0e 0x44658614857f 0x6741b382c18c1a 0x4c3dc407780ee)) (q (w 0x26bc30840139076 0xd120cec5db0c2a 0x2340cb42c7822e 0x25742a681b4832f) (w 0x1e3c240833b052a 0xe0410e83c10f62 0xd409642cb86ea 0x21ec158805d0196))) (q (q (w 0x1ec43c78481052a 0xe0410e83c109d2 0xa56110837306ea 0x186c30181b10111) (w 0x182c00083a1004e 0x1dc00b82c106ce 0x252c000c2c106ce 0x137203bc7bd002f)) (q (w 0x1de03b8089802e 0x403b82e9088d 0x6c639c86d280ef 0x59203bc0770111) (w 0x15d429580898396 0xa6c15183bb013e 0x59631e867b0bc6 0x3d607a88c70001)))) (q (q (q (w 0x7a214dc0010022 0x225c14c82210902 0xbc4473870303d3 0x152407588cb0547) (w 0xac61ba883506be 0xa8c37f86f50529 0xd7c2a480eb0562 0x1cea151c375106a)) (q (w 0xac633e85e307ee 0xf42160c1b713ed 0x18f414a42cd89ce 0x232c37f42dd8cf6) (w 0x20d40758294861b 0x92444b430f86ea 0xa64171824984a2 0x15a4473864f0df2))) (q (q (w 0xbc41af854905fa 0x193400986da863b 0xe8c0da40138d5a 0x9341c883af0396) (w 0x88443681e90902 0x1a04126c0eb112e 0x15a417582ef0cfa 0xc2c1af854905fa)) (q (w 0xa6c1ba883506d2 0xb74186432580ee 0xa6c03b832505bb 0x79a03bc29b0cf2) (w 0x31c22685e70432 0x52c077835f0a92 0xdcc284802d01a6 0x297404982628297))))))))) (q (q (q (q (q (q (q (q (w 0x277409787de8127 0x72402f87510126 0x3d40168373094e 0xd9c013801703de) (w 0x3f200ac077002a 0x3d4016805f05ae 0x9c00a80170736 0x43200ac07706ce)) (q (w 0x93c33b4017811a 0xd9c00b40938cfe 0x24e0498686802f 0x23433b89150c41) (w 0xd7c2b180270d0e 0x1dc00a80f586ce 0x3f60468620802b 0x2086c7bd09b9))) (q (q (w 0x3743a940cf819e 0x1bc00b40dd8002 0x1be4dc8000802f 0x1be037801d06d1) (w 0x3d200bc0170059 0x5603b801500aa 0x80203bc5b71145 0x80434240f585e2)) (q (w 0xf02097c67d0cf6 0x9044e041e787ea 0x129c07c816f08f2 0x5be0008011002a) (w 0x19bc3de81650d09 0x2a7c18d41658ce2 0x417b80108433 0x9040b286788483)))) (q (q (q (w 0xfd4129416582de 0x19740df83d7081e 0x3e40b78165015e 0x2be0008011002a) (w 0x3e625e816b0bc5 0xda414d80150415 0x1cac14884f882cb 0xf0410e86eb0596)) (q (w 0x1ef43428221009e 0x19f4338867b0cde 0x541af88d90f16 0xa6c05783690616) (w 0xb2a027c29b0cf2 0x11a412d82e50cf6 0x405386eb055a 0x2364290830b002a))) (q (q (w 0xda40b2829b06be 0xa6c33c804f015e 0x2be00a8494809f 0x8420b2c04f021a) (w 0x6fe2a4816f84a2 0x137210ec1c70782 0x2bc00a8001014e 0x2bc33c8165009e)) (q (w 0x1be037804f809e 0x440b880d908c5 0x764166804f0002 0x400880cf00de) (w 0x1be0278337009e 0x96c19b8a3f0c41 0xac00e83f503b2 0x400880cf00de))))) (q (q (q (q (w 0x6027805506d2 0xe5c03181690af5 0x1a8a008c441071e 0xc7c000401d94c6) (w 0x540d486768057 0x9c01580550d0e 0x154046800106ce 0x65a00ac02b0002)) (q (w 0x5600a8001015e 0x15400b80dd0001 0x1be2000c001002a 0x40403b4015886a) (w 0x188410a8676802f 0x9e33d863d0cde 0xae2028281062d 0x5a013c0270cf1))) (q (q (w 0xd7c26880cb00a2 0xac1978686802f 0x13e1af84d10196 0x180a037c00112fd) (w 0x29e1fb807783b6 0x1792057c0a30889 0xc1c33c40cf83b6 0x59620d801681bb)) (q (w 0x13442a4802d0456 0x232c1af80a9080a 0x1a6c34886990532 0x2a634786930c7e) (w 0x5960e481650059 0x1b7c36d8a2d0da5 0x106c051801682e3 0x5c400bc2bb005a)))) (q (q (q (w 0x28b434040a98152 0x19e405481978d0a 0x9d434c40a98152 0x85634081a9802e) (w 0x29c06681df0d0d 0x1a1410a84ab0cea 0x2a605481a90cde 0xdcc29584bb0db5)) (q (w 0x2a605486770353 0x19c20efc1db0d0d 0x2a410ac26302ca 0x29740b286808153) (w 0x5f40c1850e8483 0x93e00088f682fb 0x101427485490455 0x5941b9835f1196))) (q (q (w 0x1a4c31f86910532 0x1a120b8c171002e 0x5c433c82991416 0x9d412041718482) (w 0x1a1c33a80a684a7 0x6242be83951242 0x83433784ab0cfe 0x164c1b984e900b2)) (q (w 0x94c33b425b943a 0x5c400c825304b6 0x85405483a90482 0xa4419f81ae8153) (w 0x49c0c184fe82e3 0x60e037802c824f 0x24920d7c0010951 0x54294826903fa)))))) (q (q (q (q (q (w 0xdcc0ae85bb0a12 0x17c0e4890905fa 0x69c336421585e2 0x72448482db03fa) (w 0xd4c02e846e8483 0xca44a8877e84a7 0x29f212dc36b0616 0x1b4079427588fe)) (q (w 0x3ce108821680db 0x1de402f81610771 0x1ba2140c02d0e1e 0xe94454429b85ae) (w 0x1b440642cb8746 0x59402f806d813e 0x142432083a905f2 0xbd410b42cd86e6))) (q (q (w 0x85e0b8872b037a 0x69c48484f100b5 0x26b4140405b8242 0x1dc2090c001049e) (w 0xa0634886990532 0xb2172c0011359 0xa0409082e5042a 0x856172802c8243)) (q (w 0x48609086e905ae 0x39607281470c99 0x44e00081130815 0x48609082190d49) (w 0x25a0a3c2d70d31 0xba41c1828f05c6 0x19b204bc0010242 0x32c25e852903fa)))) (q (q (q (w 0x12dc0d3805f0433 0x148c1a68097002a 0xd7c26882fd0b76 0x51c05e83730a12) (w 0x4840458309005a 0x21da04bc24f0152 0x2a2c37a870700b6 0x17c25e852902c2)) (q (w 0xb405e8147012e 0xdcc29185090612 0x93c04583a905fa 0x1a2416686aa80b7) (w 0x55202dc24f00b6 0x5840ae86f50182 0xb9401681471212 0x16e02d824f06e6))) (q (q (w 0xdcc0b2850900d9 0x1a2435582f900be 0x93c1d4805b0c82 0xb5422f878280b7) (w 0x11ba036c001069a 0x16c337409787ee 0x18f40c782028153 0x188404c88570cf6)) (q (w 0x3061b984d305b6 0x93c33f80a9011a 0x16c338805b0242 0x26414f832280b7) (w 0x18b2054c001012a 0x404a80990386 0xb40c680488243 0x2f600080bd0d0a))))) (q (q (q (q (w 0x54c17888cb0025 0x16c05e83751006 0x2f6110812a8027 0x1bb437282b310f6) (w 0x4c36986470dc6 0xd7c2b188d90a92 0x1b54263401380b6 0x7a2095c0a303fa)) (q (w 0x15a438787030c9e 0x1bb41af854905fa 0xa8a0aac30b07b6 0x63602d82fd0ad2) (w 0x225c39582f50331 0x66616582991196 0x4c18583db0319 0x70e064812c831b))) (q (q (w 0x7f619181e98486 0x25404c862d06b2 0x3bc02082818002 0x148c37282210fce) (w 0xdd441a869105fa 0x55433c837309a6 0x16c0c686e90026 0xa7e18e83c282ab)) (q (w 0x1bd437f88e7061d 0x2dc22a81b28547 0xa8418680150b7a 0x282c17880b504ce) (w 0xa7c15182bd04ea 0x123c0248003000a 0x55417e85bb0ad2 0x4009830b00b6)))) (q (q (q (w 0xec40918086816b 0x1c942c9867f01c2 0x19f41ba8835078e 0x42433786850d02) (w 0x16c0aa8a1d016a 0xf9c0ad82aa810f 0xa0c142802d03da 0x14417e859f05ae)) (q (w 0xec439880cb01de 0x1b9437481210ab2 0x1fa437386910dda 0x200c2c98013010e) (w 0xdd450e84d1106a 0x4e02d815506be 0xd7c2b180a3009d 0xb140d381f8809f))) (q (q (w 0xbf42af82db0b76 0x1bbc22988f51376 0x191c37686e50dd2 0x21e009805b031a) (w 0x7ea05ac25d0e21 0x20c40ca83fb112a 0x193c38187090e1e 0xbf42e3859f0df2)) (q (w 0x1c1c325820e81c3 0x1e8c1c881108243 0x4fc090835b0dfe 0x11dc0c5833f0676) (w 0x216407084530cca 0x16ec2e38835016a 0x16c17e83750a46 0xa4a05ac0870026))))))) (q (q (q (q (q (q (w 0x444201896b0586 0x20d42c9855f0cca 0xf9429185bb0b8e 0x114c17e8375143a) (w 0x1b8c37686e50dde 0x2d43f486e70c8e 0x4e02d8013010e 0x21e08e813f07c5)) (q (w 0x2d600082d70b55 0x5ac2fc81db0c31 0x1c3c38a86cd1212 0x76c2ee40e18026) (w 0x18140b580ce823b 0x1a64067c68d1212 0x3441bb41218026 0x436086310932))) (q (q (w 0x1344129823c8247 0xfe4117415586be 0x4cc06a83b30712 0x176c0aa85fd06c6) (w 0xf1c0b5816102ce 0x167c30a860f0c22 0x4ce00081a705fa 0x18d4314816b0239)) (q (w 0x4e40178126823b 0x8f423780e70286 0x1ada017c35f09a2 0x7d417484990742) (w 0x4741b180d1070e 0x2424099802f0246 0x16c07083db05b6 0x48e00081210026)))) (q (q (q (w 0x1b5c0ed80a300d1 0x13422740698d82 0x13aa026ca5d0db6 0xe441d8808702c2) (w 0x185430785ff0c22 0xec437840878c26 0x544025820301de 0x39c08d8051005a)) (q (w 0x8f4237802f0966 0xd7c268811d0132 0xb6c0d38375106a 0xeca093c90902b6) (w 0xbec02683c7021e 0xe1c147806905d2 0x34411c823500da 0x69c043812706c6))) (q (q (w 0x48409182db1212 0xbf42cf80e10026 0xdd441a835f09a2 0x402d8a1d0b26) (w 0x17ec1ae8270809b 0x24240b5802f0c36 0x1b4434e801307b6 0x1a6000804d0e22)) (q (w 0xb5c0d3816709d5 0x1c2c1d882db1212 0x1bec328871100d2 0xdd441a804d0e0a) (w 0x1652026c0e100b6 0x19ac01184130652 0x18640d5808502f2 0x35401e83650b3a))))) (q (q (q (q (w 0xf6c01782710d0a 0x291401686cd091e 0x171c29188d30bf2 0x59c16d815b05fa) (w 0x8e387869b10b2 0x6f41e48487075d 0x22f40ca896b08b2 0x1c241fd83910a3e)) (q (w 0x1fdc3a588210046 0x1c0c3878a1110b2 0x452011c6f90c9e 0x192421080ed02d2) (w 0xbe09f83a50dfe 0x7e201ec64d09d9 0xf1c2de8725058a 0x20d42dd802f007a))) (q (q (w 0x9ac16d81a706ea 0x171c0c5813f0abe 0x2164011845305fa 0x44416187a2805f) (w 0xfec37f839107ca 0x62c135813f005e 0x16ec2e38835034e 0xdd442c82db0abe)) (q (w 0x4c011845305fa 0x80a009c04d00b6 0x1a92011c41302f2 0x1aa435886ad0332) (w 0x16c17e859f0ad2 0x25ba017c01307b6 0x55a01ec01300b6 0x1440a2802d0832)))) (q (q (q (w 0x56c1af84d10196 0xc444e5404d81de 0x13413180990c4a 0x5d4147803d0fce) (w 0x1ab41e386890856 0xbf42cf86a90d62 0xbc02d8375106a 0xb4416c403d8026)) (q (w 0x98c08c834d0946 0x106446a404d812a 0x32c21d811b07e2 0xbc01e83f9009a) (w 0x1344359868903de 0xbe02d801306be 0xf641e896f0189 0x1ac41ba8835005e))) (q (q (w 0x85a017c05b0026 0x2054356404d8312 0xbc229805b0d52 0x144a034c0130d62) (w 0x101c15684c102f2 0x98c12d828909be 0x1a243538641012a 0xdd440182fd0b8e)) (q (w 0x36c292406d8d4a 0x1b430389170bce 0xba40d280690d4a 0x1aa435688f508fa) (w 0x16ec358802f08a6 0x4c1af84d105fa 0x33c52e401380b6 0x8ac44b402f8d22)))))) (q (q (q (q (q (w 0x1a4c52e82010532 0x1a3c34a869b0c7e 0x152426882fd0ad2 0xbc02d801306be) (w 0x3d436d402f87be 0x28c36f86d70daa 0x264411b843c80d3 0x41b181db01aa)) (q (w 0x1b42e485ec80db 0x1b6c1e380b50572 0xbf42cf80690362 0x28c36f86d70d6e) (w 0x16c1ef8039005e 0x2044100402f8026 0x1a634d869306d6 0x1a4042c0cf0d21))) (q (q (w 0x16c34e86950d32 0x15242da40698026 0x26bc2fc408786be 0x1c3c04386ed00da) (w 0x2b408b835f0a92 0x1c0c38a80a90c6e 0x404c80951052 0x464056862c810f)) (q (w 0xabc0d040a98002 0x4bc34040c58002 0x69c10c802d018a 0x6cc1648319034a) (w 0xc8415682e70452 0x5419482670192 0xc2c1788a0b08fe 0x16ec2b485230132)))) (q (q (q (w 0xd7c46c84d105fa 0x1a404383730a12 0x16c009802f012a 0xfbc2ee40158002) (w 0x17f41e381db023a 0x26431686350fe2 0x1b92067c2fd0b3e 0x3440ce40e18502)) (q (w 0x33c07089b500da 0x45c2a4882900b6 0x25404c80a90026 0x21c00a800106be) (w 0x16c009802f00d2 0xdac1898200802b 0x1b638886fb0e0a 0x1b4377834f03f9))) (q (q (w 0x21c00a87050c72 0x16c01780690132 0x5600080950026 0x260a017c2731291) (w 0x664157801f0036 0x1a6c46082990c0a 0x179404280010d2a 0x1a740a38917005a)) (q (w 0x152417e859f0ad2 0xd7c26880cb00a2 0x54337868f0d32 0x914108401b80b6) (w 0x1c840c486ed0786 0x2414110805d03b6 0x1b7c366864f0df2 0xd7c25585490c32))))) (q (q (q (q (w 0x16c38a86df0e06 0x76c2f9401f8036 0x222034c6e50c22 0x7240c1405380a6) (w 0x2160e485aa80db 0x1f9a043c2bf0189 0x1a2044c22101e2 0x13dc2ae80890d82)) (q (w 0x3ac48b805d03a6 0x32c1ba883500b6 0x21c016835f09a2 0x5400f81c9005a) (w 0x19d405386788113 0x65c1af84d10196 0x102044c0150112 0x1c144e187e701de))) (q (q (w 0xbf4291801b0e22 0xdcc2698375106a 0x5400f805b0112 0x21b200dc0890d0e) (w 0x1bb41e18211048e 0x186402e83010312 0x1c0c384870f120a 0x6f200fc6f90c9e)) (q (w 0xa1c2fa85f1048e 0xbb41c1828f1322 0x88443d82e905e6 0x245c02e80690312) (w 0x10600080cb01d6 0x1f9a043c0870fdd 0x17411081d3138e 0x1ba402f86e50c8e)))) (q (q (q (w 0x18c49985f68113 0xab41708875008a 0x148448b804100d2 0x22400082b9069a) (w 0x148418a801f010e 0x152417e85bb00da 0x32c1ba883511b2 0x7e089835f09a2)) (q (w 0x3d430d81310ddd 0x1c4438286fb1036 0x1c541af84d10196 0x4c02d8113003e) (w 0x150a00fc01b002a 0x11fc375805d0e56 0x1ef4505847f04ce 0x14c2f183010cf2))) (q (q (w 0x15a4301867b0c7a 0xd7c26880cb11b2 0x5417e85230d0a 0x1a1c02d801b003e) (w 0x97c16d4015803e 0x28c42c843b0826 0x4c37c869b0dbe 0x51c2d5401b802a)) (q (w 0x3a41e38010803f 0x1a4c34a822114ba 0x236417e85bb0b3e 0x461ba883506be) (w 0x1b54120817d0ea9 0x44051809f10b2 0x20d400983db01d6 0x19941b984d306ea)))))))) (q (q (q (q (q (q (w 0x6c02d82fd0a46 0x1a62008c06d002a 0x16411181890426 0x1a5c31f869308f6) (w 0xd7c26886950d1e 0x4ac0b38a5c8037 0x148c332864510b2 0x28c36f80a305fa)) (q (w 0x5402d801b0156 0x23406e401b8022 0x19fc33780c10cee 0x4600a80110036) (w 0x90c01a80fb0645 0xbf42e385230386 0x4400a8001012a 0x16c34a863f0d26))) (q (q (w 0x117418282128037 0xf1c4dd842b11de 0x1b434b869907f6 0x148c2cf86650036) (w 0x18fc349801505fa 0x6e02d86950d36 0xa34130803502fd 0x8840648041921e)) (q (w 0x1c0c327835f0a92 0x842022c30b07b6 0x15a40b8887b0312 0x1be41af88d905fa) (w 0xab437687030c9e 0x114290826504f2 0x4247809f012a 0xd3c0f489d4808b)))) (q (q (q (w 0x2543818637008a 0xe940c540458132 0x9045414053874e 0x6941ba883501d6) (w 0xbf42e3805305b6 0x44009805b008a 0x142a022c0150036 0x171c0c7813900a6)) (q (w 0xbf416d84130876 0x4c00d804510b2 0x18e3428045802a 0xab40fd822905cd) (w 0x282c19483210312 0x23433c87bd08fe 0x27c31080630c7a 0x23642b480950132))) (q (q (w 0xbf42e3805306be 0x5400880450036 0x69c1b740118002 0x4434284130876) (w 0xbf416d85c700a6 0x54022801b10b2 0x19406540118026 0x44131806c802b)) (q (w 0xd7c2b1802a8037 0x1cac112402b8956 0x1a9c320802b00ba 0xbf42b486a30956) (w 0x4434482630d62 0xca452186068057 0x98c35085330cb6 0xd7c2b186a30d56))))) (q (q (q (q (w 0x6c01586a50002 0x134359401b8022 0x2b4156897c8057 0x27c312802b0002) (w 0x1a9c32080950132 0xbf42b486a90d12 0x1ab2022c35f11b2 0xac353848f01ea)) (q (w 0x190402280cb00ba 0x6c35486b10d4e 0x134417e85690026 0x4e02d801106be) (w 0x2640e181910c49 0x4c42f3402b812a 0x1a84303802b122e 0xd7c26886a90d12))) (q (q (w 0x4400d80130d4a 0x2f41d0401180b6 0x4e1af85630a92 0x40404588d105a5) (w 0x6e000841b12fe 0xd7c2688a63028d 0xb400d89b08057 0x19e200dc91f0056)) (q (w 0x6e00d81b102ca 0x15241e082e314dd 0x43d6829b06be 0x2234016401b8036) (w 0x1b4c37480af0976 0x172c34e402b8d22 0x1360858490808b 0x19e44d881a30569)))) (q (q (q (w 0x17c06b404d809a 0xa6438880af005a 0x11202dc91f0b1e 0xac02d81a9002e) (w 0x5e008801b009a 0x19dc026804f0cdd 0x19e400b80110036 0x400f4017802e)) (q (w 0x6c15d81828037 0x15c02c81ca803f 0xd7c1e0840509a2 0x1a4c31f858f0d2e) (w 0x62410884928057 0x10dc19580310102 0x28c218813d0956 0xd7c2b188d90036))) (q (q (w 0xacc1ba88030172 0xc3410f84928037 0xc40c481bd0422 0x4f425584370656) (w 0x6c01580a30862 0x158c40181530172 0xacc1af837511b2 0xbbc126401b802e)) (q (w 0x15a41628549106a 0xf04202835f06ea 0x1b5c48f86db05fa 0x232a00dc0170036) (w 0x194414c835f037e 0xcb418387110df6 0xec15a40318862 0x7c290802b0062)))))) (q (q (q (q (q (w 0x7e00d8011002e 0x7fa015c0b50db5 0x9642a482ef03c2 0xd7c465840506ae) (w 0x1b6c01586d90442 0x1b5c32286d5123e 0x44239801b003e 0x6c4042401b802e)) (q (w 0x52200fc0010036 0x4b423d82df00ba 0x1b9c50386e90442 0x191c37186d3003e) (w 0x5e00b801b0dca 0xd644a080150c69 0x5637a864d0652 0x1c440b881f701e5))) (q (q (w 0x4200dc64d0dea 0x324055401f8cba 0xc610882948057 0xee1af85490551) (w 0xec0fb86f50061 0xd7c26881c70196 0x2dc1488258808b 0x88437a804b0062)) (q (w 0xb2c03982588097 0x167c2b4804b0532 0xc2025c22105fa 0x624025817100a6) (w 0x171c2b4804500ba 0x16bc016404585fa 0x88412488ca8097 0x1a4c34a86990b1e)))) (q (q (q (w 0xd7c2a482fd0ad2 0x1361ba883501d6 0x6c12180150645 0xec065894d012a) (w 0x152426882fd0ad2 0x134015800106be 0x183200ac017003e 0x1ba416b802d0582)) (q (w 0x30a00ac011002a 0x6e00a801102f6 0x19bc33e863d0089 0x5400b830b0036) (w 0x26c40b8816e8037 0x19ec31e868709ba 0xd7c2a482fd0ad2 0xd5403c80e2803f))) (q (q (w 0xa9403c811e808b 0x15bc29587f7008a 0xad417489350aea 0x5c2248681003e) (w 0x5e008801b002a 0x116234818707e5 0xe1c34388ab0f4d 0x8ec4de804d87ee)) (q (w 0x19dc337862103c6 0x1a14066809d0cea 0xbf41af85c709a2 0x1eb2027c00100aa) (w 0x19dc337867f0a3a 0x15402780198032 0x22ac41b404f8002 0x14e00080df070e))))) (q (q (w 0x23431080990391 0x274401680578cde 0x1a1a027c055009e 0x134c1fb8399029a) (w 0xdcc05f85c70ac6 0x19dc33a82fd06be 0x19bc02a80cd0c42 0x15400c804f00aa)) (w 0x198002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(4,14698045552),(8,16644571322),(9,4464630036426419560482),(10,1008911882131005505),(11,1008911882130300993),(12,1040455223612022970),(13,8265006138412633956417),(14,10552519500438042009647),(15,138553498976353),(17,4243233077092866605082),(18,11142653154820742266894),(19,1008926175782158492),(20,74961887160650264221007992),(21,100609676501007),(22,1425454),(23,9335151509913944686795),(24,123314676815754872727633954),(25,58830448975883),(27,15435956295),(28,119859250954267),(29,7584096270),(30,108207494967669282738954304),(31,100609676501021),(32,826975986577288452941564567566),(33,1121530462131069129),(34,76473745587107927449583730),(35,15906463915),(36,9150621010532305518689),(37,16711606318),(38,4564091871488221019415555869736975),(41,8302021240247968866449),(42,1581239),(43,123707541864495),(44,19193880587),(48,864793393506418735),(51,9298276034512948191296),(53,886440030163260558101455970394),(54,1925146),(55,1925295),(56,1053905542240329827),(58,1204336),(59,1139534413803470993),(61,9335174021861344510066),(62,7158178972145177116786),(63,119859251167259),(70,15100985501),(71,8781663595116522250382),(72,100067571810419),(73,1135035763589038195),(75,1288129558650249245),(78,123709622239347),(80,8302021240248908120221),(82,3320675160739683721226),(93,62126769258513),(95,119857236893710),(99,1950164201432285231),(102,123707273224307),(105,105562780344367),(114,1360122824748253219),(117,24026857507),(122,37481165033591828967620705),(123,96218677125255),(124,1441251945981288513),(126,15100985372),(129,123709756563642),(130,63779392675890),(131,123707541864605),(132,12214345775),(133,139104933027954),(134,16644833462),(140,1139534415481421978),(146,261234070108069898),(152,1013430325701976209),(154,12282282049),(155,75263934305749618281095282),(157,109411734719758509309018122),(163,102258943934511),(165,864786795631370254),(167,120410684416114),(170,32040223834343383444586525),(172,101167352135726),(175,62129319321614),(182,134704335839346),(185,1657386792527724592),(189,14564114547),(192,102816619585650),(193,1925166),(194,102816350888050),(196,27447803914),(201,1058448728716075162),(204,911230258961503497657531555937),(207,6107291677),(213,1116958682111180844),(214,12323460989008707534862),(215,238),(218,1747451636638908488),(226,124258908258418),(227,6510190606),(228,385050),(229,26105626634),(237,1139534413803233425),(239,8301908631562835075196),(243,123154966782040),(245,21475369016),(247,15436898419),(248,12953534522),(249,15101075617),(253,15053106169082507141192),(258,129205704024239),(261,1058466321439047794),(262,199027308847139),(266,1892398),(269,13872496542212319518776),(270,15827756828537215270926),(275,12214992922),(277,55501069840784209811181177627587395611),(278,1062978719843835950),(280,100955858511379468678045710),(285,1288153201439416379),(286,3959767069),(287,1135036313881764015),(293,1017928977057505394),(294,487342842237492710776476143883121045700680),(295,1925351),(296,1842155872009715746),(298,106113140949137),(299,886440331730425490280893210727),(308,6510092344),(310,1504328732265021504),(312,1135043456009134108),(315,616562149832817967101484728465),(317,1515585),(318,827011049705990156308127129614),(319,68727060832285),(331,1053962171787214992),(338,1139547610761887858),(344,1504328731593932897),(346,139104932790386),(347,102816619479154),(350,70730351788197524349730931),(355,1121520566727778418),(357,202317723639905),(359,131407344877615),(363,7583834159),(365,532536),(366,1035927977571655768),(380,127005874454574),(382,413),(390,126450683093080),(394,1017933924591100018),(403,8191340768106445422707),(409,563012083009314833),(410,100617260679225),(411,15033966688),(421,136902150979630),(427,309521281802300121994276380706),(429,563016481593237611),(431,428),(440,139104931954777),(441,432),(442,420),(445,123708011626672),(448,424),(460,940939013525403965817992208413),(469,1117014217717071986),(473,9335169523761758806131),(480,6510280784),(487,6899902034917157068915),(494,16443482227),(500,15705055338),(505,1139547610090455154),(506,15033565265),(507,12214992911),(510,9298276030114566692978),(514,6510313552),(521,3959832602),(531,12282290222),(534,8191345281054136230002),(537,116010692010099),(545,1013416031379906705),(555,842273747041992818),(562,15975704562301630013454),(564,1139547610090717298),(567,157234122432526),(578,916146359718113023418067058738),(581,6899906522572792053874),(586,12550856818),(587,6899902032168378056819),(591,4464621029225822289934),(594,1657454962584068113),(602,896338109720888330699430953002),(611,1747451634491162658),(616,3514655),(617,3547451),(621,563008783400542234),(623,1013430877135978650),(628,3547423),(642,3481903),(644,3547439),(656,15705358563),(661,3547457),(670,136355885244595),(676,3514703),(679,136902150922385),(686,12282355824),(687,68727597850716),(689,3514715),(697,13355960682153648021546),(709,80273610948720),(717,4612203994514123972650),(745,986391134678147211),(783,842273192386732123),(814,16711999671),(861,1008886590141939808),(885,1540357528612438098),(917,193522167455817),(921,11585609222869198692378),(933,3481959),(942,100954456558789183211970607),(944,75263934305749616066535569),(949,11208097894),(965,3514721),(966,12953460782),(967,3481935),(973,3416379),(989,8191345281055680061587),(1007,7158178974346951868550),(1012,8634112177563386011744),(1013,1008926173768187931),(1017,9298212975316300472413),(1019,3481969),(1021,1135030266030686301),(1025,3449203),(1031,55616491363022193602740360),(1033,100617260572807),(1036,1071985919098314891),(1039,113648177664763679797346360),(1040,3481963),(1050,3449191),(1051,1013431426891710658),(1052,1121520016837673154),(1056,16712106200),(1058,16040878255),(1072,999919527894032538),(1089,8191340776356541169818),(1099,193521630584924),(1112,7158178969948368552070),(1125,7584096344),(1131,13208413755560453562471),(1132,3514711),(1137,16040943662),(1143,563012083009781840),(1156,532528),(1159,183625354706958),(1163,19193348113),(1174,1558314197728321565),(1184,102265051283483),(1185,111227890667973588728733761),(1186,1504264404458881038),(1190,1504328726895738894),(1200,100617260753031),(1207,126456722677824),(1213,8634076146023963771018),(1219,8670987648018593210506),(1224,1013426478418247825),(1231,136354475475033),(1238,15503966383),(1239,183626025984017),(1240,12214607953),(1244,12953264273),(1256,127008694296751),(1258,1013430877135913114),(1261,128656887865482),(1263,8191345281055143190685),(1268,15503655095),(1279,119857236893723),(1296,9150638968851158327395),(1298,563012083009323025),(1340,16712106073),(1344,119857237327899),(1359,105559626489920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575826 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e6c04c820b0e65 0x188402f846f09c6 0x274401681070cde 0x89a027c01900aa) (w 0x19bc31080530132 0x13c066809d0cea 0x26c200cc0550032 0x8741af404f80aa)) (q (w 0x13c4d6802d00be 0x6433c867b0c7a 0x20da00cc00100aa 0x4029827705fe) (w 0x16e0ee8620809f 0x7e02a801f0cf1 0x11607a80450d09 0x16e02a809900b5))) (q (q (w 0x15431e867b0045 0x7c247805b008a 0x19f419b83e90a42 0x154340867b0032) (w 0x9c0ee801e808b 0x7e0378055008a 0x1fc02f827d112d 0x724000802d012a)) (q (w 0xbf41af85690a92 0x19e402a8681005a 0xc200fc055003e 0x7c0f840278312) (w 0x32c01a8944803f 0x14c04b403180ba 0x40c04e80cd0c42 0x1160f8801f00aa)))) (q (q (q (w 0x2fc1cc823b0099 0x27406686770c42 0x158c26980450cea 0xd7c1b985c709a2) (w 0x7c400f805505fa 0x1fc03640458002 0x11602a80450416 0x13602a808d003d)) (q (w 0x11bc028808f07ed 0x13440f8804d0c42 0x14600f805506be 0xb402a8057003d) (w 0x69440f405180a2 0x14c027844305d2 0x188411d846f07ee 0x1344026866f0d02))) (q (q (w 0x7c17e85bb06be 0x114028841d00aa 0x1dc34340198032 0x19dc310805509b6) (w 0x11400f80550cfe 0xa5c00c804d0072 0x13400c804500aa 0x7e02a82268033)) (q (w 0x6602a86750031 0xe2a01cc3711195 0x41c140458002 0x13e0008860809b) (w 0x220a028c0010f75 0x44bd40578002 0x176000842c80b7 0x277a024c0010091))))) (q (q (q (q (w 0x415e40638002 0x1a6000832680cb 0x4da036c0010ec1 0x3fc01640018002) (w 0x1ce094802c80df 0xb203cc8450059 0x3dc0164081879e 0x21e4c3802c810b)) (q (w 0xb2044c9610059 0x1574016408b8326 0x25e2e9802c811f 0xb204ec23f0059) (w 0x81401640298052 0xb6458802c813f 0x42051c1410295 0x35403640a78032))) (q (q (w 0x1c240cc86fc80db 0x167c2b486e70e0e 0x1c437f40a985fa 0x1c140af85fa80e3) (w 0x11618180448157 0x18e201cc0390d59 0x18cc31a862f06ae 0x4e40c78154815b)) (q (w 0x8f4484841305b6 0x6c33c40af8132 0x19e200dc0190ce2 0x5e00c8671002e) (w 0x1a9401dc05f0075 0x60c00c80b58d5a 0x2de00c8017002a 0x4430381b704ad)))) (q (q (q (w 0x1aa41ba883505d2 0x1aac1e0801905f2 0x1a9401d8019153e 0x2dc00d80190d5a) (w 0x6e00c801b002a 0x7ea01cc0190071 0x23bc2a4823304a2 0x19041af88cb080a)) (q (w 0x2a7c35586ad0d4e 0x2dc00a86b30d4a 0x1a9401c80170032 0x5c00c8011002a) (w 0x26401140158036 0x19ec0468621015e 0x64338866f0c7a 0x9b40988606802f))) (q (q (w 0x184200dc0190d42 0x5a011c6c10262 0x5e05380150096 0x89c01cc1310c05) (w 0x23431080990077 0x2b204cc1030cde 0x3ac302807b007e 0x264081806d0262)) (q (w 0x1e3c00d874b08e6 0xad201fc0150702 0xd5c2fd85db0606 0x26bc23985f10bea) (w 0xfc07583810f1e 0xe043c7874b0036 0x6bc0c18079002a 0x17ca03dc017014e)))))) (q (q (q (q (q (w 0x8c1a682a5094a 0xe041ab87f70e0a 0x11cc37886490d52 0x66a011c0190022) (w 0x8c37e406f80de 0x5400b807b0306 0xc0c06880a08047 0x245c30a828f1282)) (q (w 0x1e3c27485f70516 0xac1c08373007e 0x6bc0c18079006e 0x1a0435686990022) (w 0x5c00a80190046 0x2bc26d81de8023 0x188405d85e30c06 0x1a04046867700fe))) (q (q (w 0x19c4337867b0cea 0x12c00880150032 0xb5c3384011814e 0x5200bc6810032) (w 0x34c484401b8036 0x5400c806d0047 0xb5c030402b8022 0xe043c7801b0056)) (q (w 0x6e0088019014e 0x7600c801d0d11 0x8e00880190045 0x8c03689ff0391) (w 0x134400e8147002a 0x4400d80a706be 0x1a8416b86c8802b 0x460088019002a)))) (q (q (q (w 0x4200ac017042a 0x4605380150cba 0x4200ac0db0089 0x128402840178382) (w 0x6600880910106 0x4200dc1d90021 0x166c343401d83ae 0x204219805a8047)) (q (w 0x1882015c01103aa 0xfe343868104fe 0x42022c07d0021 0x2c400840618166) (w 0x1f60e7801080f7 0x4203fc1d50021 0x1cc00840838302 0x2460c2801080e7))) (q (q (w 0x4204cc1cd0021 0x92c00840a183a2 0x2b615b8010814f 0x42057c61f0021) (w 0x204008405180a2 0x2c600b81248103 0x42043c0870021 0x5c052405d80ba)) (q (w 0x2ce1fe8010814b 0x42031c0630021 0x22c00840b788ae 0x2e611680108117) (w 0x4204bc0970021 0x125400840bb8916 0x2fe24b8010817b 0x4204ec09d0021))))) (q (q (q (q (w 0x27c00840298052 0xb60168010813f 0x4ea008c7df0021 0xbac1264017802e) (w 0x15a416e867d05de 0xe043a5878f05fa 0x5cc4848a9e8183 0xbf42cf83ff0272)) (q (w 0xc2c06040b18162 0x712060c6790d02 0xb60168045029e 0x1a0434383570cfd) (w 0x116338863d0cf6 0x236415683710dd5 0x1484086835f08d2 0xfa061c0c10306))) (q (q (w 0x19e42398045003a 0x3040c180c3021a 0x140398064807f 0x222022c0a10092) (w 0x11602480450106 0x28637388d70dc9 0x2ea060c3810e96 0x30404183150112)) (q (w 0x60c29080450dda 0x116039803f011e 0x204c042899f03cd 0x1f403240858092) (w 0x1240018005010a 0xc05086ec8007 0xe04783810e96 0x1aea024c0890091)))) (q (q (q (w 0xc5404b80490112 0x148402280030106 0xfc0258183007e 0xfe51087028007) (w 0x19da011c0230cf9 0xbf42b48897015e 0x11633c80030d02 0x1264718819010d)) (q (w 0x1260248081010d 0x232c44b820d0455 0x15a41b984e90532 0x20841af854905fa) (w 0xbf42cf82cb0702 0x1260f780488107 0x1aa042c391002d 0x1ae04783810e96))) (q (q (w 0x1542b980310161 0xd7c2a4837309d2 0x21e04783811042 0x21e04382f10619) (w 0x21c01f8031002d 0xd7c2a4837309d2 0x1ac04783811042 0x1ae24780a9007f)) (q (w 0x1ac01f87f3112d 0xc04782fd0ad2 0x5a01fc183008a 0x1b4c37387e900b2) (w 0xe042748821007e 0x2f4001818306e6 0xe022804b008a 0xb200bc0590109))))))) (q (q (q (q (q (q (w 0x1e341bd402d80e6 0xba446c86ea807f 0x276c026404586be 0x250c338405993aa) (w 0xbf42cf86810cfa 0xbc4ea406b8d0a 0x1aa017c34d0946 0xe6001803f0072)) (q (w 0x3e201fc4b50d55 0x1ae17e852300ee 0x1a8c35480170d55 0x1ae0358670802f) (w 0x1de33b809b01f9 0x1ae00d806b0d01 0x19fc310892d0d0d 0xc042c677011a))) (q (q (w 0x60c035835f0ac6 0x1a0201cc0390006 0xea011c67f0046 0x76c042403b812a) (w 0xd7c2b182270c06 0xe40f9834a80d7 0x1f41f940858006 0x2e400c809c810f)) (q (w 0xba437540198116 0x46c1a680228117 0xab404580590056 0x2041af88d900b6) (w 0xec00181ef0032 0x1dc03540198006 0x6402480030047 0x42c043802e8033)))) (q (q (q (w 0xae0d7807911c6 0x25c153816d0085 0x137c4ea805904de 0x792021c1af11c6) (w 0x26440218049869e 0xac0d78079058e 0x10c024804c8087 0xe400c802b010a)) (q (w 0xab402240198006 0xe400c8839009e 0x66001803b0006 0x640d788e30045) (w 0x22401640198006 0x16402383b30132 0x64001834d13aa 0x17d2011c0730a42))) (q (q (w 0x4c40d585fb06b6 0xb6c0d281588057 0x15403380730022 0x148401680230032) (w 0x19405940118306 0x1cc0118011000a 0x160c185210032 0x4608c853d005d)) (q (w 0xac30d835b0c25 0x24240d3816702d6 0x1fc008806705b6 0xc00280b70052) (w 0x64047818300aa 0x1619a82da8007 0x2f41c08821007e 0x6402a8099084e))))) (q (q (q (q (w 0x4608d80030306 0x5dc21381350909 0x200c001805500fe 0x6400880b706ea) (w 0xe00c804b0306 0x20841af84d1002d 0xf435840118702 0x694037800e802f)) (q (w 0x14ac02a801703d6 0x641c0874b06e6 0xc030807b0306 0x42007c00300fa) (w 0x3c2138055000a 0x640c1800300fa 0xc21380ac8007 0x85400c804b0032))) (q (q (w 0x53c1d5805c8007 0x141402f8024800b 0x26e4301400f8702 0xc08d800f0023) (w 0xca42af80aa801f 0x17c00480510eba 0xd7c26885490462 0x10cc008805f04e2)) (q (w 0xc00e80bf00fe 0x15a004c00f0036 0xf74244884107b2 0x29e4375401780a2) (w 0x6b408282b308a2 0x5c1af854911b2 0x10cc0dd801100be 0x2405f807f02ee)))) (q (q (q (w 0x19c2004c003001e 0x181a007c0030212 0x24007401183b6 0x2540e480028013) (w 0x39432040098012 0x6c338401781ce 0x66340800305ae 0x9fc04180310149)) (q (w 0x8e1af854909a2 0x90c19480630c41 0x152c4a288970686 0x8c06540258aea) (w 0x1a0431e802509d2 0x14c19985e2804b 0x19e400182d70ce2 0x19fc340817b004a))) (q (q (w 0x17c12786870126 0x2600c80090006 0x58402f846506e5 0x32c01a80268033) (w 0x1ba437f894d038e 0x2d400c86f500be 0x13442a48509002e 0xc02a835f06e6)) (q (w 0x28a012c24f0012 0x2402a805f0022 0xa3c00a40118006 0x17c051890f0c0e) (w 0x1541af85490d52 0x2540348a80802b 0x2534065806d0486 0x6402f8075018e)))))) (q (q (q (q (q (w 0xdcc2688549002a 0xc004805506be 0x10200ac025049e 0x1ac44b781c90026) (w 0x1524354805f0d4e 0xdc020402586be 0x1bd438786ff0026 0x152402f81c905ae)) (q (w 0x142400b802506be 0x2402a801506e6 0x4e12783db0006 0x2416b80550169) (w 0x197416740158006 0x4c0048003035e 0x6943b581a0802f 0x15435683a904d2))) (q (q (w 0xbd410d40258dd2 0x72c26381b5034e 0x1cac01280710066 0x7243c585bb02ba) (w 0xd7c17e8909038e 0x1ba438380170e1e 0x1bd4326805f0d5a 0xc0048055002a)) (q (w 0xb3c0d740158026 0x19c0088014804b 0x2400b801300aa 0x4600180090032) (w 0x154356827b13d1 0xc0048011004a 0x4605e80098026 0x234310819f0ced)))) (q (q (q (w 0x5600886028027 0x6c007c011001d 0x542a7800e8023 0x544dc800e802f) (w 0x95400e880e804b 0x3c06c81b90042 0x7c0074021802a 0x1a040118686803f)) (q (w 0x15400f863d0cf2 0x3c012824f0022 0x240488004803f 0x19e2002c0170042) (w 0x1541af85490562 0x16007801f000a 0x1fec20287eb0391 0x941fa800f003a))) (q (q (w 0x160018011000a 0x19f414e8163093d 0xc2f186810d0a 0x2400281310002) (w 0x60078055002a 0x58c512824f0cfd 0x178c34086870002 0x154098801b0006)) (q (w 0x17c0078005002a 0x15400180130006 0x824000c00f000a 0x1600380008007) (w 0x2003c2070001 0x3400040098016 0x15400c86a08017 0x2c000858b0cea))))) (q (w 0x854006c0050012 0x12c46b86cc801f 0xdd441a8675014e 0x162c006809f0d8a) (w 0x2c000800f0d82 0x1400480070006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h79 h84 h94 h95 h107 h120 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2575826 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u34 (R u1 Z1669 1) 34),Z2761,(R Z3922 u12 12)⟩,⟨(R u65 Z450 65),(R u39 Z1962 39),(R Z3096 u59 59),(R (R Z4046 u27 27) u120 120)⟩,⟨Z961,Z2267,Z3536,Z4155⟩,⟨Z1274,Z2470,Z3786,Z1274⟩⟩,⟨⟨(R u84 Z184 84),(R u43 (R u39 Z1763 39) 43),Z2872,(R Z3944 u27 27)⟩,⟨(R u15 Z633 15),Z2028,(R u94 Z3223 94),Z4066⟩,⟨Z1038,(R Z2325 u125 125),Z3613,Z1038⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3827,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1839 98),Z2946,Z3987⟩,⟨(R u94 Z714 94),(R u34 Z2119 34),Z3318,Z4092⟩,⟨Z1129,Z2344,Z3680,Z1129⟩,⟨Z1447,(R Z2645 u123 123),Z3863,Z1447⟩⟩,⟨⟨Z329,(R u34 Z1906 34),Z2989,Z4026⟩,⟨(R Z824 u79 79),(R u43 (R u11 Z2174 11) 43),Z3460,Z4132⟩,⟨Z1191,Z2370,Z3738,Z1191⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z2721 u55 55) u61 61),Z3900,(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1695 65) 98),Z2776,(R Z3926 u12 12)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4050⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2273 u107 107),Z3543,Z4160⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2485 u128 128),Z3793,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z194,(R u34 Z1800 34),(R Z2880 u55 55),Z3948⟩,⟨Z651,(R (R Z2061 u103 103) u120 120),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4073⟩,⟨Z1063,Z2329,Z3618,Z1063⟩,⟨(R (R (R Z1415 u12 12) u20 20) u27 27),Z2594,Z3831,(R (R (R Z1415 u12 12) u20 20) u27 27)⟩⟩,⟨⟨Z244,(R u39 Z1866 39),(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u15 (R u11 Z735 11) 15),(R u34 Z2134 34),Z3325,(R Z4096 u120 120)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2356,Z3686,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z2653,Z3874,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u34 Z1918 34),Z2997,Z4031⟩,⟨(R u18 (R u1 Z838 1) 18),Z2223,Z3467,(R Z4137 u120 120)⟩,⟨Z1198,(R (R (R Z2430 u79 79) u103 103) u107 107),Z3758,Z1198⟩,⟨(R (R Z1628 u30 30) u31 31),Z2727,Z3904,(R (R Z1628 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1735 98),(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z3934 u12 12)⟩,⟨(R Z616 u75 75),(R u39 Z2013 39),Z3194,Z4056⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2294,Z3581,(R Z4164 u120 120)⟩,⟨(R u18 Z1297 18),Z2499,Z3801,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1811 34),(R Z2884 u55 55),Z3955⟩,⟨Z663,(R u43 Z2067 43),(R u63 Z3268 63),Z4077⟩,⟨(R (R Z1070 u81 81) u86 86),Z2333,Z3635,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1427,(R (R Z2616 u55 55) u59 59),Z3837,Z1427⟩⟩,⟨⟨Z300,Z1877,Z2965,Z4015⟩,⟨Z816,(R u98 Z2151 98),Z3337,Z4102⟩,⟨(R Z1176 u95 95),Z2361,Z3706,(R Z1176 u95 95)⟩,⟨(R u94 Z1481 94),(R Z2671 u20 20),Z3882,(R u94 Z1481 94)⟩⟩,⟨⟨Z400,(R u98 Z1936 98),(R (R Z3017 u90 90) u114 114),(R Z4035 u27 27)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u43 Z2229 43),Z3495,Z4141⟩,⟨Z1216,(R (R Z2458 u16 16) u47 47),Z3762,Z1216⟩,⟨(R u94 Z1643 94),(R Z2748 u125 125),Z3910,(R u94 Z1643 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1746,(R u127 Z2847 127),(R Z3938 u12 12)⟩,⟨(R u15 Z621 15),(R u39 Z2019 39),(R (R Z3201 u30 30) u61 61),(R Z4061 u120 120)⟩,⟨(R u84 Z1021 84),(R (R Z2302 u47 47) u61 61),Z3593,(R u84 Z1021 84)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2525,Z3810,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R (R Z694 u16 16) u30 30),Z2109,(R u63 Z3272 63),Z4085⟩,⟨(R u18 Z1077 18),Z2339,Z3661,(R u18 Z1077 18)⟩,⟨(R u84 Z1437 84),Z2636,Z3854,(R u84 Z1437 84)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1900 u103 103),Z2971,Z4020⟩,⟨Z820,(R u98 Z2160 98),Z3399,Z4128⟩,⟨(R Z1181 u95 95),Z2365,Z3722,(R Z1181 u95 95)⟩,⟨(R u94 Z1530 94),(R u84 Z2693 84),Z3886,(R u94 Z1530 94)⟩⟩,⟨⟨Z405,(R u98 Z1944 98),Z3091,(R Z4041 u27 27)⟩,⟨(R u84 Z950 84),Z2261,Z3505,Z4149⟩,⟨Z1242,Z2463,Z3771,Z1242⟩,⟨Z1659,Z2753,Z3916,Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1689 65) 98),Z2762,(R (R Z3923 u12 12) u27 27)⟩,⟨(R u65 Z452 65),(R u39 Z1965 39),Z3111,(R Z4047 u27 27)⟩,⟨Z963,Z2268,Z3538,Z4156⟩,⟨Z1277,(R Z2482 u128 128),Z3787,Z1277⟩⟩,⟨⟨Z185,Z1782,Z2874,Z3945⟩,⟨(R u15 Z634 15),Z2052,(R (R Z3224 u125 125) u128 128),Z4069⟩,⟨Z1043,(R Z2326 u125 125),Z3614,Z1043⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3828,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1852,Z2947,Z3990⟩,⟨Z715,(R u34 Z2122 34),Z3319,Z4093⟩,⟨Z1132,Z2345,Z3682,Z1132⟩,⟨Z1464,(R Z2646 u123 123),Z3866,Z1464⟩⟩,⟨⟨Z332,(R u34 Z1910 34),Z2990,Z4028⟩,⟨(R Z827 u79 79),(R u43 (R u11 Z2179 11) 43),Z3462,Z4133⟩,⟨Z1192,Z2371,Z3739,Z1192⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z2722 u55 55) u61 61),(R Z3901 u27 27),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R Z1729 u2 2) 34),Z2778,(R Z3930 u12 12)⟩,⟨(R Z612 u75 75),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4051⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2276,Z3553,Z4161⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2486 u128 128),Z3797,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z195 1),(R u34 Z1801 34),(R Z2881 u55 55),Z3951⟩,⟨Z652,(R (R Z2062 u103 103) u120 120),(R u63 Z3265 63),Z4074⟩,⟨Z1064,Z2330,Z3619,Z1064⟩,⟨(R (R (R Z1418 u12 12) u20 20) u27 27),Z2597,Z3832,(R (R (R Z1418 u12 12) u20 20) u27 27)⟩⟩,⟨⟨Z275,(R u39 Z1867 39),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z2137 34),Z3327,Z4099⟩,⟨(R (R Z1154 u31 31) u55 55),Z2357,Z3688,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2655,Z3875,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 Z1922 34),Z3003,Z4032⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z2224 43),Z3488,Z4138⟩,⟨Z1202,Z2435,Z3759,Z1202⟩,⟨(R (R (R Z1629 u16 16) u30 30) u31 31),Z2736,Z3905,(R (R (R Z1629 u16 16) u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1736 98),(R (R (R Z2802 u86 86) u114 114) u120 120),(R Z3935 u12 12)⟩,⟨Z617,(R u39 Z2014 39),(R Z3198 u61 61),Z4057⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2297 u47 47) u61 61),Z3582,Z4165⟩,⟨(R u18 Z1302 18),Z2511,Z3803,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1813 34),Z2912,Z3956⟩,⟨Z664,(R u43 Z2076 43),(R u63 Z3269 63),Z4078⟩,⟨(R (R Z1071 u81 81) u86 86),Z2335,Z3637,(R (R Z1071 u81 81) u86 86)⟩,⟨(R u84 Z1428 84),(R (R Z2619 u55 55) u59 59),Z3841,(R u84 Z1428 84)⟩⟩,⟨⟨(R u15 Z302 15),Z1886,Z2966,(R Z4017 u27 27)⟩,⟨Z817,(R u98 Z2154 98),Z3339,Z4124⟩,⟨(R Z1177 u95 95),Z2362,Z3716,(R Z1177 u95 95)⟩,⟨Z1490,(R Z2673 u20 20),Z3883,Z1490⟩⟩,⟨⟨Z401,(R u98 Z1937 98),Z3071,(R Z4036 u27 27)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R u43 Z2231 43),Z3496,Z4143⟩,⟨(R u84 Z1225 84),(R (R Z2459 u16 16) u47 47),Z3763,(R u84 Z1225 84)⟩,⟨(R u94 Z1644 94),(R Z2750 u125 125),Z3912,(R u94 Z1644 94)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u43 (R u39 Z1751 39) 43),(R u127 Z2850 127),(R Z3939 u12 12)⟩,⟨(R u15 Z622 15),(R u39 Z2020 39),Z3220,Z4063⟩,⟨Z1023,Z2303,Z3594,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3813,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R (R Z695 u16 16) u30 30),(R Z2112 u107 107),(R u63 Z3273 63),Z4086⟩,⟨(R u18 Z1083 18),Z2341,Z3665,(R u18 Z1083 18)⟩,⟨(R u84 Z1438 84),(R Z2641 u123 123),Z3858,(R u84 Z1438 84)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1901 u103 103),Z2972,Z4021⟩,⟨Z821,(R u98 Z2161 98),Z3445,(R Z4129 u120 120)⟩,⟨Z1182,Z2367,Z3733,Z1182⟩,⟨(R u94 Z1536 94),Z2700,(R Z3895 u12 12),(R u94 Z1536 94)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1948 98),(R Z3092 u59 59),(R Z4042 u27 27)⟩,⟨(R u84 Z951 84),Z2262,Z3517,Z4151⟩,⟨(R (R Z1256 u9 9) u27 27),Z2465,Z3773,(R (R Z1256 u9 9) u27 27)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2755,Z3917,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1692 65) 98),Z2767,(R Z3924 u12 12)⟩,⟨Z486,(R u39 Z1971 39),Z3112,(R Z4048 u27 27)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2269,Z3540,Z4157⟩,⟨Z1280,Z2483,Z3789,Z1280⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1794 u103 103) u107 107),Z2875,Z3946⟩,⟨(R Z643 u9 9),Z2055,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4070⟩,⟨Z1044,(R Z2327 u125 125),Z3615,Z1044⟩,⟨Z1394,(R u34 (R u18 Z2560 18) 34),Z3829,Z1394⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1854 39),Z2948,Z3997⟩,⟨(R u94 Z716 94),(R u34 Z2128 34),Z3321,Z4094⟩,⟨Z1135,Z2348,Z3683,Z1135⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z2647,Z3868,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 Z1911 34),Z2992,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u43 (R u11 Z2185 11) 43),Z3464,Z4135⟩,⟨Z1196,Z2380,Z3745,Z1196⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z2724 u55 55) u61 61),Z3902,(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1731 98),Z2779,(R Z3931 u12 12)⟩,⟨(R Z613 u75 75),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4052⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2281,Z3559,(R Z4162 u120 120)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2487 u128 128),Z3799,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1802 34),(R Z2882 u55 55),Z3952⟩,⟨Z653,Z2064,(R u63 Z3266 63),(R Z4075 u120 120)⟩,⟨Z1065,Z2331,Z3620,Z1065⟩,⟨(R u84 Z1425 84),Z2604,Z3833,(R u84 Z1425 84)⟩⟩,⟨⟨Z288,(R u39 Z1868 39),(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨Z814,(R u98 Z2145 98),Z3328,Z4100⟩,⟨(R (R Z1155 u31 31) u55 55),Z2358,Z3697,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u94 Z1478 94),Z2664,Z3880,(R u94 Z1478 94)⟩⟩,⟨⟨(R Z375 u16 16),(R u34 Z1923 34),(R (R Z3015 u90 90) u114 114),Z4033⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u43 Z2226 43),Z3489,Z4139⟩,⟨(R u84 Z1213 84),Z2446,Z3760,(R u84 Z1213 84)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u31 31),Z2745,Z3908,(R (R (R Z1630 u16 16) u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R Z3936 u12 12) u120 120)⟩,⟨Z618,(R u39 Z2016 39),(R (R Z3199 u30 30) u61 61),Z4059⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2299 u47 47) u61 61),Z3589,Z4167⟩,⟨(R u18 Z1303 18),Z2512,Z3805,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1826 98),Z2920,(R Z3957 u120 120)⟩,⟨(R Z665 u79 79),(R Z2089 u9 9),(R u63 Z3270 63),Z4083⟩,⟨(R (R Z1072 u81 81) u86 86),Z2336,Z3639,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u84 Z1429 84),(R (R Z2620 u55 55) u59 59),Z3848,(R u84 Z1429 84)⟩⟩,⟨⟨(R u15 Z308 15),Z1888,Z2968,Z4018⟩,⟨Z818,(R u98 Z2157 98),Z3341,Z4125⟩,⟨(R Z1179 u95 95),Z2363,Z3719,(R Z1179 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2681,Z3884,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z3086,(R Z4037 u27 27)⟩,⟨(R u84 Z948 84),Z2235,Z3498,(R Z4145 u120 120)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z2460 u16 16) u47 47),Z3764,(R (R Z1232 u86 86) u120 120)⟩,⟨(R u94 Z1646 94),(R Z2751 u125 125),Z3913,(R u94 Z1646 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),(R u39 Z1752 39),(R (R Z2855 u103 103) u120 120),Z3941⟩,⟨Z628,(R u39 Z2021 39),(R u94 Z3221 94),Z4064⟩,⟨Z1032,Z2313,Z3595,Z1032⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3823,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),(R Z3983 u27 27)⟩,⟨(R u94 Z703 94),(R Z2114 u107 107),(R u63 Z3274 63),Z4089⟩,⟨(R u18 Z1088 18),Z2342,Z3668,(R u18 Z1088 18)⟩,⟨Z1439,(R Z2642 u123 123),Z3860,Z1439⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1904 u103 103),Z2977,Z4024⟩,⟨Z822,(R u98 Z2163 98),Z3452,Z4130⟩,⟨Z1184,Z2368,Z3735,Z1184⟩,⟨(R u94 Z1542 94),Z2707,Z3896,(R u94 Z1542 94)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1950 98),(R Z3093 u59 59),(R Z4044 u27 27)⟩,⟨(R u84 Z952 84),Z2265,Z3521,Z4153⟩,⟨(R (R Z1259 u9 9) u27 27),Z2466,Z3774,(R (R Z1259 u9 9) u27 27)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2756,(R Z3918 u12 12),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1694 65) 98),Z2768,(R Z3925 u12 12)⟩,⟨Z498,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),(R Z4049 u27 27)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2271 u107 107),Z3542,(R Z4158 u120 120)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2484 u128 128),Z3791,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u84 Z187 84),Z1799,Z2877,Z3947⟩,⟨Z650,(R (R Z2060 u103 103) u120 120),(R u127 Z3260 127),Z4071⟩,⟨Z1046,(R Z2328 u125 125),Z3617,Z1046⟩,⟨Z1407,(R u34 (R u18 Z2561 18) 34),Z3830,Z1407⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1855 39),Z2958,Z3999⟩,⟨Z719,(R u34 Z2132 34),Z3323,(R Z4095 u120 120)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2354,Z3684,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z2652,Z3873,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u34 Z1916 34),Z2994,(R Z4030 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3465,Z4136⟩,⟨Z1197,(R u127 Z2411 127),Z3756,Z1197⟩,⟨Z1606,(R (R Z2726 u55 55) u61 61),Z3903,Z1606⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1732 98),Z2787,(R Z3932 u12 12)⟩,⟨(R Z614 u75 75),Z2011,Z3177,Z4055⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2285,Z3560,(R Z4163 u120 120)⟩,⟨(R u18 Z1290 18),Z2488,Z3800,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1810 34),(R Z2883 u55 55),Z3953⟩,⟨Z654,(R u43 Z2065 43),(R u63 Z3267 63),Z4076⟩,⟨Z1069,Z2332,Z3632,Z1069⟩,⟨Z1426,(R (R Z2615 u55 55) u59 59),Z3835,Z1426⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1872,(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨Z815,(R u98 Z2148 98),Z3335,Z4101⟩,⟨Z1167,Z2359,Z3703,Z1167⟩,⟨(R u94 Z1479 94),(R Z2670 u20 20),Z3881,(R u94 Z1479 94)⟩⟩,⟨⟨Z392,(R u98 Z1932 98),(R (R Z3016 u90 90) u114 114),(R Z4034 u27 27)⟩,⟨Z917,(R u43 Z2228 43),Z3491,Z4140⟩,⟨(R u84 Z1214 84),(R Z2456 u47 47),Z3761,(R u84 Z1214 84)⟩,⟨(R (R Z1631 u16 16) u31 31),(R Z2747 u125 125),Z3909,(R (R Z1631 u16 16) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 Z2843 127),(R Z3937 u12 12)⟩,⟨(R u15 Z620 15),(R u39 Z2017 39),(R (R Z3200 u30 30) u61 61),Z4060⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2300 u47 47) u61 61),Z3591,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1369,Z2513,Z3806,Z1369⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1827 98),Z2922,Z3959⟩,⟨Z671,Z2096,(R u63 Z3271 63),Z4084⟩,⟨(R (R Z1074 u81 81) u86 86),Z2337,Z3641,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1430,Z2621,Z3849,Z1430⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1898,Z2969,Z4019⟩,⟨Z819,(R u98 Z2158 98),Z3352,Z4127⟩,⟨(R Z1180 u95 95),Z2364,Z3721,(R Z1180 u95 95)⟩,⟨(R u94 Z1529 94),(R u84 Z2682 84),Z3885,(R u94 Z1529 94)⟩⟩,⟨⟨Z404,(R u98 Z1943 98),Z3087,(R Z4040 u27 27)⟩,⟨(R u84 Z949 84),Z2240,Z3500,Z4147⟩,⟨Z1235,Z2462,Z3765,Z1235⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z2752 u125 125),(R Z3914 u120 120),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z172,(R u43 Z1754 43),Z2871,Z3943⟩,⟨(R u15 Z632 15),Z2025,(R u94 Z3222 94),Z4065⟩,⟨Z1037,(R Z2323 u125 125),Z3596,Z1037⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R Z2539 u81 81) u114 114),Z3826,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u94 Z713 94),Z2117,Z3317,Z4091⟩,⟨(R u18 Z1089 18),Z2343,Z3670,(R u18 Z1089 18)⟩,⟨(R u84 Z1440 84),(R Z2644 u123 123),Z3861,(R u84 Z1440 84)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1905,Z2978,Z4025⟩,⟨Z823,(R u43 Z2172 43),Z3456,Z4131⟩,⟨Z1190,Z2369,Z3737,Z1190⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2710,Z3898,(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩⟩,⟨⟨(R u65 Z449 65),Z1955,(R Z3094 u59 59),(R Z4045 u27 27)⟩,⟨Z960,Z2266,Z3524,(R Z4154 u120 120)⟩,⟨Z1273,Z2468,Z3784,Z1273⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2757,(R Z3920 u12 12),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
