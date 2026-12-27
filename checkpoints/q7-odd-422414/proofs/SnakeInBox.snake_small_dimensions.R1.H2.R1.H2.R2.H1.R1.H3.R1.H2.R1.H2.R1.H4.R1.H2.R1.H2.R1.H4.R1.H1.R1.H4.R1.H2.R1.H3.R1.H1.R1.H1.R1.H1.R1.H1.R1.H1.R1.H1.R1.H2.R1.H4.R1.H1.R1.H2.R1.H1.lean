import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (lf 7315267629) (lf 15906480269) (lf 68727597867061)) (node (node (lf 9961593089371192508422) (lf 16107552880) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 31339772796967) (lf 16443482325) (lf 2023647)) (node (node (lf 100065692762246) (lf 133056342933606) (lf 100065692762246) (lf 100065692762246)) (lf 103916399648939) (lf 1876195) (lf 3522871)) (node (lf 1482915) (lf 1876169) (lf 68726792478797) (lf 3178857))) (node (node (node (lf 4765048839) (lf 11678220316) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 999913480378728646) (lf 9150688575524852891828)) (node (node (lf 7674566190327676371080) (lf 105565599039546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1107986675685277862) (lf 14967087307) (lf 3285391)) (node (lf 3959644171) (lf 68723570860061) (lf 1108013067185963206) (lf 3522881)) (node (lf 100616656707719) (lf 113263121064070) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 2885787659) (lf 12214255651) (lf 2885787659) (lf 2885787659)) (lf 102816619602099) (lf 5436416017) (lf 1693423836756607032)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 8389369941) (lf 3359007)) (node (lf 121506840682637) (lf 139101174472885) (lf 136905372803303) (lf 3408207)) (node (lf 7046832169) (lf 14564270217) (lf 16175169768) (lf 3539321))) (node (node (node (lf 9887797121271134789642) (lf 16107462768) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094074931) (lf 7718199315) (lf 68726792364093)) (node (node (lf 1677910035) (lf 136353267253326) (lf 1677910035) (lf 1677910035)) (lf 136902151184553) (lf 193522637176912) (lf 3326247)) (node (lf 106113677861009) (lf 106115557171361) (lf 58830516477995) (lf 3277149)) (node (lf 129205167038635) (lf 1053955576194228362) (lf 134706483585203) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 44535523139599) (lf 112434676557187076642734132)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828646) (lf 5570617367) (lf 1056893)) (node (node (lf 119307817394327) (lf 133056611369066) (lf 119307817394327) (lf 119307817394327)) (lf 103366643826858) (lf 1892455) (lf 3359035)) (node (lf 1482925) (lf 125358554317000) (lf 110016382146554406048989228) (lf 3391851))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 11216124826914660876304) (lf 999912930287337614) (lf 16712130791)) (node (node (lf 936836693155217544) (lf 126456320278586) (lf 936836693155217544) (lf 936836693155217544)) (lf 1515577) (lf 14832722075) (lf 3449251)) (node (lf 102814874558603) (lf 68723839311917) (lf 1108012517094375590) (lf 3227973)) (node (lf 127005875364007) (lf 5436416071) (lf 9298240007367613317292) (lf 3424627))) (node (node (node (lf 2885902347) (lf 12885426211) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 114912858316945) (lf 136905641238713)) (node (node (lf 7748434236364146507923) (lf 1876035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974297) (lf 8389369885) (lf 3490079)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 136904835915945) (lf 3260753)) (node (lf 15637749927) (lf 58829174317131) (lf 64329148555347) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 16644333688) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 16309182611) (lf 14020102025498287898684)) (node (node (lf 3691192343) (lf 15704342629) (lf 3691192343) (lf 3691192343)) (lf 9150449853405433594024) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 319523) (lf 12953551008) (lf 1630361895557480490) (lf 3408225)) (node (lf 129204361715851) (lf 7315497035) (lf 1108019665061036242) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 126454038577176) (lf 89070240874630) (lf 89070240874630)) (lf 1062952877763674252) (lf 1504246261309063182) (lf 139104664576213)) (node (node (lf 927820697673220230) (lf 12214640694) (lf 927820697673220230) (lf 927820697673220230)) (lf 101717107957927) (lf 188021991850006) (lf 8658034753)) (node (node (lf 7969822190145161576596) (lf 136355548954736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1548349) (lf 1612345848116068390) (lf 3506491)) (node (lf 1368103) (lf 6912811079) (lf 132507057873101) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 63225878454323) (lf 5436465225) (lf 16577781943)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 35737953558553) (lf 14161633435) (lf 3383707)) (node (lf 12550627467) (lf 106115557187741) (lf 62129454243881) (lf 3162439)) (node (lf 8486322024707295297670) (lf 14027399367) (lf 62129722499121) (lf 3277173))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 133602945163411) (lf 132505178579089) (lf 1121531563521933496)) (node (node (lf 117108257235091) (lf 16241279043) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184567) (lf 16980353229) (lf 3227941)) (node (lf 1812127759) (lf 9298010295745849426076) (lf 136904835670185) (lf 3359063)) (node (lf 58827831877675) (lf 13893214411) (lf 1666395641519816754) (lf 3383707))) (node (node (node (lf 918828891648401546) (lf 12483674170) (lf 918828891648401546) (lf 918828891648401546)) (lf 12148170901) (lf 7852433491) (lf 139104664395965)) (node (node (lf 188423) (lf 16241279077) (lf 188423) (lf 188423)) (lf 33539064487979) (lf 1053968771944571042) (lf 3309875)) (node (lf 1368227) (lf 680003) (lf 129207851638955) (lf 3539297)) (node (lf 8633859947400709554314) (lf 7315496973) (lf 1108019114164240562) (lf 126453501706256)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 11745443982) (lf 114912858267791) (lf 139104933028021)) (node (node (lf 88520417992845) (lf 131953610063926) (lf 88520417992845) (lf 88520417992845)) (lf 100617327796375) (lf 119311240331416) (lf 3187075)) (node (node (lf 1946378259) (lf 138555109113976) (lf 1946378259) (lf 1946378259)) (lf 68723839311931) (lf 128108608413863) (lf 3408193)) (node (lf 10847144904496058220550) (lf 98531217785703672605851654) (lf 130307900154029) (lf 3285391))) (node (node (node (lf 756688309946753158) (lf 136349911810076) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225878437907) (lf 62127843434513) (lf 66528306077753)) (node (node (lf 12013707411) (lf 12885729344) (lf 12013707411) (lf 12013707411)) (lf 35737953542169) (lf 122060556288154) (lf 3457297)) (node (lf 103914654638235) (lf 103916399599773) (lf 66528037642281) (lf 3162443)) (node (lf 2751782921) (lf 14564335817) (lf 13577380161132188794928) (lf 3375481))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 8929043885775664726162) (lf 1080978823360086160) (lf 2072701)) (node (node (lf 810733705035423890) (lf 126457662455886) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288703129) (lf 139103053652125) (lf 3162407)) (node (lf 157231907782670) (lf 11806492703664571351088) (lf 9150666052578913616040) (lf 3490135)) (node (lf 102816082665643) (lf 15772278987) (lf 135806129692883) (lf 3506559))) (node (node (node (lf 1140973575) (lf 1425509) (lf 1140973575) (lf 1140973575)) (lf 12685058197) (lf 16443416787) (lf 139104597278908)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001642) (lf 827491) (lf 3408183)) (node (lf 434217) (lf 696397) (lf 1062978719843958954) (lf 3359079)) (node (lf 4094009387) (lf 13758980237) (lf 66528306159669) (lf 136349106503696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678187544) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 8707854109071898132620) (lf 66528305913909)) (node (node (lf 96216999387275) (lf 16241770610) (lf 96216999387275) (lf 96216999387275)) (lf 31339772796951) (lf 14832803989) (lf 2015454)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 1908965) (lf 3211577)) (node (lf 1417385) (lf 1745101) (lf 68726792478765) (lf 3211625))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 936862535504150670) (lf 9298262528114529304756)) (node (node (lf 936828446616682632) (lf 113262180548666) (lf 936828446616682632) (lf 936828446616682632)) (lf 1107986675685277846) (lf 14967087259) (lf 3293443)) (node (lf 10404224881745549475850) (lf 35738221977629) (lf 1108013067185963174) (lf 3547567)) (node (lf 127005875314855) (lf 126457260597382) (lf 9298240007368016167116) (lf 3506545))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 100617462112403) (lf 7583965201) (lf 1693423836756508728)) (node (node (lf 12013756563) (lf 133053792796736) (lf 12013756563) (lf 12013756563)) (lf 94298575369917379513745432) (lf 6241820701) (lf 3408159)) (node (lf 121508719763613) (lf 106115557073053) (lf 132506789404873) (lf 3457359)) (node (lf 7046897705) (lf 15638012041) (lf 16175169744) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 16241279011) (lf 86321394720907) (lf 86321394720907)) (lf 4094107701) (lf 12470512450370236071954) (lf 14020102025498824900700)) (node (node (lf 1677910023) (lf 138552290541646) (lf 1677910023) (lf 1677910023)) (lf 136902151184537) (lf 23623368784) (lf 3244331)) (node (lf 88521156264080) (lf 106115490054304) (lf 1630362445917470794) (lf 3293533)) (node (lf 129204227498123) (lf 1679437) (lf 135805995344051) (lf 11678122000)))) (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 44535523106831) (lf 139104933028083)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501828630) (lf 22951903302) (lf 8658067521)) (node (node (lf 119307280490633) (lf 136355146301546) (lf 119307280490633) (lf 119307280490633)) (lf 103366643826842) (lf 57731273482311) (lf 3391803)) (node (lf 1876141) (lf 1630279) (lf 110016824868412175078228012) (lf 3457387))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 1712209) (lf 16712130743)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 14967005387) (lf 3482023)) (node (lf 10537361547) (lf 68723839311901) (lf 1908841) (lf 3260741)) (node (lf 127005338427527) (lf 7047028807) (lf 1974385) (lf 3473779))) (node (node (node (lf 5033385995) (lf 12886237248) (lf 5033385995) (lf 5033385995)) (lf 133602810945683) (lf 132505178595529) (lf 136905641107641)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297269) (lf 12839492372788570325020) (lf 3522847)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 136905372803273) (lf 3162451)) (node (lf 15637881001) (lf 58829174300683) (lf 64329148555315) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 93091568025198314593337364) (lf 133055135768722) (lf 114852675792886373586534460)) (node (node (lf 3691175955) (lf 15705350250) (lf 3691175955) (lf 3691175955)) (lf 9150418326558640242840) (lf 106994141352965631956762658) (lf 3211569)) (node (lf 352291) (lf 12953518240) (lf 130307900334283) (lf 3440993)) (node (lf 129205167022219) (lf 6241787981) (lf 1108019665061036210) (lf 113259361976336)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 1504246261309030414) (lf 139104664576181)) (node (node (lf 1187857) (lf 15369420854) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 136903762026649) (lf 1056881)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026805) (lf 1612345298024710182) (lf 3522875)) (node (lf 56628540153895) (lf 6912860231) (lf 132507057873069) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 32439284424723) (lf 62127843434569) (lf 1117028513516142774)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 66524816023607) (lf 122060556353738) (lf 3178765)) (node (lf 837755303000948874) (lf 139101174472891) (lf 66527500755017) (lf 3211591)) (node (lf 1384489) (lf 14564270279) (lf 62129454063665) (lf 3309941))) (node (node (node (lf 10403045515) (lf 1876003) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 132505178546321) (lf 1121531563521802424)) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (lf 101717107875993) (lf 14832738461) (lf 3260709)) (node (lf 19193348118) (lf 9298023808193998979228) (lf 9150666052579048063144) (lf 3408215)) (node (lf 58827831861259) (lf 129206509478091) (lf 1666395641519685682) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 12886327360) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154611) (lf 7852499029) (lf 139104127525053)) (node (node (lf 450583) (lf 16242221170) (lf 450583) (lf 450583)) (lf 33539064487963) (lf 1089997568963535010) (lf 3326259)) (node (lf 1400995) (lf 811075) (lf 129758144512202) (lf 3162467)) (node (lf 8633913990596238000266) (lf 14027432139) (lf 2007157) (lf 128652524994576)))) (node (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 11745411214) (lf 122609573945487) (lf 136905641074869)) (node (node (lf 88520417992841) (lf 133053121708086) (lf 88520417992841) (lf 88520417992841)) (lf 135801968418983) (lf 136354006204568) (lf 3195139)) (node (lf 1946378251) (lf 33539064504349) (lf 135805190037671) (lf 3440961)) (node (lf 100617059377319) (lf 127007486189767) (lf 139104396091597) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 138548935098396) (lf 900803498022609030) (lf 900803498022609030)) (lf 92484965266054652776169490) (lf 7583965261) (lf 70926621024313)) (node (node (lf 14161191059) (lf 15369502784) (lf 14161191059) (lf 14161191059)) (lf 66524816023605) (lf 120960373571738) (lf 3490073)) (node (lf 121506840682651) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3244363)) (node (lf 7046766631) (lf 15638077641) (lf 13577380161131920359472) (lf 3424633))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 8929061900174174208146) (lf 1080978823225868432) (lf 68727329366109)) (node (node (lf 954862087519248530) (lf 128656685744206) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184565) (lf 1827023) (lf 3211559)) (node (lf 88521223381137) (lf 1441222253865304120) (lf 1925227) (lf 3539287)) (node (lf 96218878664843) (lf 13893197963) (lf 135806129692851) (lf 3539327))) (node (node (node (lf 5301739535) (lf 1876142) (lf 5301739535) (lf 5301739535)) (lf 16443220149) (lf 14295916693) (lf 139104060407996)) (node (node (lf 83573018345606) (lf 16913309820) (lf 83573018345606) (lf 83573018345606)) (lf 1414163272303001626) (lf 860261) (lf 3424567)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 129207784521898) (lf 3424615)) (node (lf 3020251149) (lf 14832771277) (lf 68727329415253) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 7315234829) (lf 1695823) (lf 112434528969722038816768052)) (node (node (lf 113809185431691) (lf 16644423800) (lf 113809185431691) (lf 113809185431691)) (lf 31339772698647) (lf 16443416725) (lf 8658067577)) (node (node (lf 1261038683667218452) (lf 138553901154406) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 103916399583387) (lf 1941733) (lf 3309881)) (node (lf 1482921) (lf 1876173) (lf 68727060930637) (lf 3309929))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 999913480378728590) (lf 9298276040562678857908)) (node (node (lf 936836693155233932) (lf 12483076154) (lf 936836693155233932) (lf 936836693155233932)) (lf 1107986675685179542) (lf 14832787659) (lf 3326211)) (node (lf 102814874558611) (lf 68723839311925) (lf 1044962122311188646) (lf 3178821)) (node (lf 127004935774343) (lf 126457663250566) (lf 8855504637150434525356) (lf 3359091))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 133602945179827) (lf 101553901283135817486237712) (lf 136905775456473)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 94300641405253634983526424) (lf 8389369933) (lf 3440927)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 132506789404841) (lf 3490127)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 16175136976) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 16241680498) (lf 112709673787531) (lf 112709673787531)) (lf 7852204085) (lf 16309199059) (lf 14020102025498824900668)) (node (node (lf 3691192343) (lf 15435874405) (lf 3691192343) (lf 3691192343)) (lf 136901614182553) (lf 1859683) (lf 3309867)) (node (lf 105563922071696) (lf 12953551032) (lf 1630362445917470762) (lf 3318163)) (node (lf 102816082649227) (lf 5436448843) (lf 135805995212979) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 43435743043599) (lf 136905641320661)) (node (node (lf 113811198697611) (lf 12214362166) (lf 113811198697611) (lf 113811198697611)) (lf 1396146674501730326) (lf 22951903254) (lf 8658034801)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643761306) (lf 1612345848116297798) (lf 3440955)) (node (lf 1876149) (lf 5302198343) (lf 110016824881924623227781164) (lf 3539307))) (node (node (node (lf 13356032135) (lf 10469810204) (lf 13356032135) (lf 13356032135)) (lf 32439284441139) (lf 5436465229) (lf 16577880295)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 66524279136309) (lf 14967005339) (lf 3514795)) (node (lf 12550643867) (lf 106115557187765) (lf 66528037642343) (lf 3293509)) (node (lf 6715398561535624495238) (lf 7047094345) (lf 62129722695761) (lf 3539315))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 114912858284177) (lf 136904835801273)) (node (node (lf 86321931657363) (lf 15704342595) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719529) (lf 16980353237) (lf 3178789)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 136905372803241) (lf 3277139)) (node (lf 1044936279962468488) (lf 12175202411205714526218) (lf 64329148424243) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 12416622771) (lf 1744981) (lf 139104664527069)) (node (node (lf 188435) (lf 16107044965) (lf 188435) (lf 188435)) (lf 9150449853405299277976) (lf 106994141370980030466244642) (lf 3162419)) (node (lf 417827) (lf 581699) (lf 130307900334251) (lf 3490145)) (node (lf 6862972516324592599178) (lf 7315529805) (lf 1108019665060905138) (lf 9664503824)))) (node (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (lf 96218677297294) (lf 1504245711217672206) (lf 134706483601589)) (node (node (lf 10035389090457605750796) (lf 126456051843126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 135802102669491) (lf 136903761928345) (lf 1056833)) (node (node (lf 7969822190145161560200) (lf 136355683172466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026797) (lf 128108608643239) (lf 3350935)) (node (lf 56628540137479) (lf 5302181895) (lf 139104127639757) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 63225878470707) (lf 7583965263) (lf 2039929)) (node (node (lf 5570256915) (lf 12885450816) (lf 5570256915) (lf 5570256915)) (lf 66524279136297) (lf 999920077649821850) (lf 3244301)) (node (lf 1286173) (lf 103916399665309) (lf 66527500754985) (lf 3342663)) (node (lf 3288670247) (lf 15638012103) (lf 13577380161132188991568) (lf 3342709))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 6863008549520194945170) (lf 941365585509941392) (lf 1121531562716496056)) (node (node (lf 99516339658901) (lf 13825253454) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 16980353181) (lf 3309861)) (node (lf 19193348110) (lf 1581121) (lf 8855486620552901755048) (lf 3424599)) (node (lf 10994520700901422022666) (lf 15772262603) (lf 1666395090623021106) (lf 3441023))) (node (node (node (lf 1171471) (lf 1425475) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 14564368595) (lf 139104597410012)) (node (node (lf 3691175943) (lf 16643981413) (lf 3691175943) (lf 3691175943)) (lf 33539064422427) (lf 1089999767986790562) (lf 3391797)) (node (lf 1466531) (lf 630857) (lf 129758144512170) (lf 3309923)) (node (lf 1417261) (lf 14832738507) (lf 68727597867123) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 113813078204559) (lf 139104664330421)) (node (node (lf 114909770817679) (lf 136351656640566) (lf 114909770817679) (lf 114909770817679)) (lf 135801968320663) (lf 136354006106264) (lf 3227907)) (node (lf 3959660571) (lf 68723570860085) (lf 127008828350631) (lf 3473729)) (node (lf 96218610196615) (lf 113812943986823) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 900812294115631238) (lf 1425443) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031301390908245950482) (lf 5436448785) (lf 1693423836756607080)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 35737953443865) (lf 122059885199514) (lf 3244315)) (node (lf 103914386186389) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3342667)) (node (lf 3825606697) (lf 14027399305) (lf 132507057856721) (lf 3449251))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 1728595) (lf 68727329366077)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 193522637176912) (lf 3260711)) (node (lf 106113677893785) (lf 1441222253865304112) (lf 59930565173323) (lf 3178845)) (node (lf 129204361732267) (lf 129206509461643) (lf 134706483716307) (lf 83572547584016))) (node (node (node (lf 5301723147) (lf 15436464230) (lf 5301723147) (lf 5301723147)) (lf 16443154581) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 100065759912082) (lf 128658296356966) (lf 100065759912082) (lf 100065759912082)) (lf 1414163272302936090) (lf 893029) (lf 3473719)) (node (lf 1384611) (lf 1679561) (lf 1941613) (lf 3457383)) (node (lf 7315234859) (lf 15906513101) (lf 68727329415221) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 44535523139655) (lf 112434676543674628493180980)) (node (node (lf 96216999387271) (lf 16912859260) (lf 96216999387271) (lf 96216999387271)) (lf 30239992635415) (lf 9003002018649834406036) (lf 8658067569)) (node (node (lf 1261038683667218440) (lf 131957099724906) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 102816351084699) (lf 2007269) (lf 3326265)) (node (lf 1876137) (lf 1876181) (lf 68727060930605) (lf 3342697))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 999913480378695822) (lf 16712130803)) (node (node (lf 936836693155233928) (lf 15369453626) (lf 936836693155233928) (lf 936836693155233928)) (lf 1107986125593821334) (lf 14832787611) (lf 3350935)) (node (lf 10537361555) (lf 35738221912093) (lf 1108013067185733798) (lf 3195205)) (node (lf 100617059360903) (lf 1646665) (lf 9298226494919463764140) (lf 3391859))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 102816485367955) (lf 132505178595533) (lf 136905641238745)) (node (node (lf 14161436819) (lf 138551351017536) (lf 14161436819) (lf 14161436819)) (lf 106115288719541) (lf 6241755165) (lf 3473695)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 136904835915977) (lf 3178833)) (node (lf 11342766217) (lf 1663051) (lf 1990771) (lf 3375485))) (node (node (node (lf 95118293049483) (lf 16643981347) (lf 95118293049483) (lf 95118293049483)) (lf 4094074901) (lf 14295916691) (lf 14020102025498824769596)) (node (node (lf 204823) (lf 15436914790) (lf 204823) (lf 204823)) (lf 7084382990303170461848) (lf 63229100089443) (lf 3326251)) (node (lf 1335331) (lf 106115490054304) (lf 1630362445917274154) (lf 3375457)) (node (lf 129205167055019) (lf 6241755211) (lf 133605898215603) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 1504246261309063238) (lf 136905641320629)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 1396146124410372118) (lf 22951804950) (lf 1056889)) (node (node (lf 7969714099905612644488) (lf 133057014022256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816283967642) (lf 1612345848116297766) (lf 3473723)) (node (lf 1026919682631073954) (lf 56630151028807) (lf 139104396091627) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 15369207836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439150206995) (lf 62127843434573) (lf 16577880247)) (node (node (lf 3422740499) (lf 133053390143546) (lf 3422740499) (lf 3422740499)) (lf 35737953558569) (lf 14966939803) (lf 3547567)) (node (lf 12550627475) (lf 106115557187757) (lf 62129454243913) (lf 3342661)) (node (lf 8486322021408760414342) (lf 12101532530700077023240) (lf 62129722695729) (lf 3178869))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 133603213631667) (lf 132505178595473) (lf 1121531563521933528)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719513) (lf 14832803997) (lf 3195173)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 132506789159081) (lf 3342675)) (node (lf 1400875) (lf 12175328511995280900106) (lf 1666395641519816786) (lf 3359103))) (node (node (node (lf 918820095555379338) (lf 12215238710) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685058227) (lf 6241820755) (lf 139104664527037)) (node (node (lf 3691175943) (lf 16108003440) (lf 3691175943) (lf 3691175943)) (lf 1531963) (lf 133606435250403) (lf 3277107)) (node (lf 811043) (lf 614467) (lf 130307900137643) (lf 3514795)) (node (lf 8633913991695816810658) (lf 7315628109) (lf 1099011914909499570) (lf 15369109520)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 11745444006) (lf 114912858300559) (lf 139104933028053)) (node (node (lf 79724190736521) (lf 128655075131446) (lf 79724190736521) (lf 79724190736521)) (lf 101717107859607) (lf 136354006204616) (lf 3162371)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 135805324288167) (lf 3375425)) (node (lf 10846928731713944436742) (lf 6912794631) (lf 139104127639725) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 133051376877596) (lf 110512261177481) (lf 110512261177481)) (lf 63225610002451) (lf 5436465169) (lf 70926621122617)) (node (node (lf 5570453523) (lf 113262583201856) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 122060556353690) (lf 3244303)) (node (lf 10478164998020038606860) (lf 139100906021045) (lf 66528037642313) (lf 3424585)) (node (lf 3825541159) (lf 13490512009) (lf 13577380161132188991536) (lf 3252619))) (node (node (node (lf 13624270987) (lf 15435874339) (lf 13624270987) (lf 13624270987)) (lf 8929061901273753084066) (lf 1080978823360118928) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 15369617486) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 139103053717661) (lf 3326245)) (node (lf 19193315342) (lf 35738222010417) (lf 9150634525732254580904) (lf 3473751)) (node (lf 10994736873683535806474) (lf 13758980235) (lf 135806129692899) (lf 3473791))) (node (node (node (lf 1140973579) (lf 13825851470) (lf 1140973579) (lf 1140973579)) (lf 16443187381) (lf 14832804051) (lf 139104597409980)) (node (node (lf 100615582834835) (lf 16644874360) (lf 100615582834835) (lf 100615582834835)) (lf 32439015923739) (lf 1876069) (lf 3359031)) (node (lf 1859747) (lf 696393) (lf 129758144315562) (lf 3342691)) (node (lf 3288703019) (lf 15906480331) (lf 66528306159701) (lf 133050571571216)))) (node (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 122609439662223) (lf 9298276040563618513076)) (node (node (lf 720655664502898824) (lf 138550679928886) (lf 720655664502898824) (lf 720655664502898824)) (lf 828762948696850582) (lf 14967087315) (lf 3260675)) (node (lf 3959644179) (lf 68723570860077) (lf 135805189808295) (lf 3506497)) (node (lf 127005338443943) (lf 127007486173319) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 1138699) (lf 1425571) (lf 1138699) (lf 1138699)) (lf 92487031319405306755432466) (lf 7583965257) (lf 13872528070710125199416)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (lf 66524816023593) (lf 1810525) (lf 3522845)) (node (lf 103914654638229) (lf 106115557138589) (lf 108807751488355205353373736) (lf 3359055)) (node (lf 3288670217) (lf 15638143177) (lf 132506990739664) (lf 3506553))) (node (node (node (lf 9887797121270329483274) (lf 16107044899) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825639475) (lf 7718215763) (lf 68727329235005)) (node (node (lf 1677910035) (lf 133054732320846) (lf 1677910035) (lf 1677910035)) (lf 106115288604825) (lf 23623368796) (lf 3309863)) (node (lf 106113677893777) (lf 1441222253865271344) (lf 59930565173291) (lf 3244381)) (node (lf 102815948431499) (lf 15772246155) (lf 134706483716275) (lf 85771570872336))) (node (node (node (lf 5301723143) (lf 15704899690) (lf 5301723143) (lf 5301723143)) (lf 1499191) (lf 16443449557) (lf 3129472)) (node (node (lf 100065759912070) (lf 131956831289446) (lf 100065759912070) (lf 100065759912070)) (lf 1414162721943142426) (lf 958565) (lf 3506487)) (node (lf 1417379) (lf 1745097) (lf 68727060930667) (lf 3506535)) (node (lf 4094042157) (lf 15906611405) (lf 68727597867093) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143248dc435081d 0x143a48ec36d06e6 0xe2248fc16902de 0xec421249218772) (w 0x1f443bc49238852 0x1b063e886c0924b 0x1f4438b49278e2e 0x22c22484249253)) (q (w 0x1c8635787209257 0x1c6c496c7bd0f75 0x1e763de879c925f 0x1daa498c4ef0a41) (w 0x24d63dd89338f7a 0x18f249bc64109c6 0x1b043b349398a5a 0x1ac43e7867e9277))) (q (q (w 0x24fe3e887b8927b 0x1f3a4a0c7d10ecd 0x19fc3b389438fa2 0x1ee24a3c4e3128b) (w 0x14b449c850d124a 0x1c263e88708924b 0x252647f84430fe1 0x5ec39687650da9)) (q (w 0x1aac3be494b86f6 0x1ee24a7c513129b 0x24e433f89439286 0x254e49f86f692a3) (w 0xa8a4aac3d90965 0x7242ac49578552 0x256e1f9892092b3 0x1f3c4aec7d10f35)))) (q (q (q (w 0xe224afc67f0b76 0x1b2a224c449089a 0x1edc3c9444d8d5e 0x162e0bd858b0da2) (w 0xa924b0c1e70439 0x15ca4b1c0f9034e 0x1f6433f49658bba 0x19fc35787da92cf)) (q (w 0x20d2365c6cb12d3 0xe2c213496b862e 0x25be07b82a292db 0x138a4b8c0dd0545) (w 0x94c00849738ece 0x1f0c376497582ea 0x5ec11e86cd0ddb 0x25de1598288847b))) (q (q (w 0x25e61da85190aad 0x18921acc31906b1 0xc74332497b84ee 0x1de24bec6850c02) (w 0x15da4aec5b512ba 0x164c4bfc21900ae 0x3940ab498183ba 0x261613682549307)) (q (w 0x261e10382090ced 0xbe44c4c7090e2d 0x262e344831906b6 0x17024c6c58f0b7d) (w 0x6a4291498f8a82 0x264e2c785729323 0x1da24cac2d9031d 0x193a4cbc7c90f96))))) (q (q (q (q (w 0x1ac43e349998a96 0x266e3b7876c8d63 0x1e843a1499d8e3e 0x19fc20987d7133f) (w 0x268e34a88089343 0x1bea3a2c76f0e89 0x24ec27046fb8d52 0x49c0958010934b)) (q (w 0x26a63e5870a934f 0x21b400849ab8d86 0x212e4258010935b 0x1cba423c8470021) (w 0x1f5433f49af8d4e 0x25a64b487009363 0x26524d9c34506d1 0xf4425c499585be))) (q (q (w 0x6a410b49b589a2 0xe2442a8010936f 0x1bde3e886f690ab 0x1c5a4dcc92f0c81) (w 0x1ab437f49bb8dee 0x26fe364828d137b 0x270628285070ce9 0x1b144e1c7bd0ea9)) (q (w 0x1d424e3c48f138b 0x1bec36249c98fa2 0x1b244de828e9397 0x210e4218010939b) (w 0xa9a4e7c1db0431 0x13441c449d18352 0x27564e4876693a7 0x1b224ebc7cb0f91)))) (q (q (q (w 0x7240c746ad8d5a 0x1c0c3e286ce8d93 0x21b44ca49d982f6 0x276e197833311f6) (w 0x1b4c11f86a10ddd 0x2776392837a8d43 0x277e0b981750611 0x278628285070ced)) (q (w 0x63a4cac9df132a 0x2654436c8fb10da 0x1b5a4cac2d905be 0x1a0a353c17b0d4e) (w 0xf6c25c46d78c5e 0x278e305865293bf 0x1b224f2c32f06c9 0x194c32a85070c1e))) (q (q (w 0x141c2f546c982e2 0xc2a4f4c50113cf 0x16418449eb8666 0x27be0f3821693db) (w 0x123a4f8c1e70aed 0x26a437c49f39386 0x27de14782fb13eb 0x15d24fcc60b0bd5)) (q (w 0x1f4439f49fb89de 0x244a4ffc76713fb 0x1442500c9050a82 0x182c3274a038ef6) (w 0x267c3634a058c4e 0x280a504c413140f 0x1a3c46246a98d52 0x15142934a038d2a)))))) (q (q (q (q (q (w 0x1a3c44e4a0b833e 0x283e4e38156941b 0x149a508c3db0965 0xc5c41d4a138352) (w 0x24a43e74a158632 0x20c2494c67f06ba 0x22ba50bc8a9062e 0x85a50cc837062e)) (q (w 0x14b42884a1b8412 0x23d44ec82c4943b 0x287e41f801093b3 0x36a428c8510021) (w 0x134c0a34a2184e2 0x289634789029447 0x289e28085070bd1 0x234514c1e50431))) (q (q (w 0x13641a5814c9457 0x17041dd8556945b 0x66c10d4a2f8b86 0x22a408e88309463) (w 0x1f663b787d89467 0x244251ac6cb02ad 0xc2251bc6930d1e 0x194251cc32d0482)) (q (w 0xa8a51dc5030a0e 0x171251ec0f7049a 0x1e7a51fc3b9077e 0x8342bb46ab8d56) (w 0xe0c22d4a41840e 0xe7c2134a4386fe 0x1ea63de87a8948b 0x13e0278055013d)))) (q (q (q (w 0x1702523c7d10f49 0xff42d34a498afa 0x61c0e585c50b82 0x60c0c482e89497) (w 0x12f41fa83e0949b 0x1f2c37c4a4f896e 0x1ac43d24a518f4e 0x1e9613a83508d63)) (q (w 0x169a529c42b084d 0x9d41854a558a0a 0x1f0c34b4a5784da 0x5ec00186cd14b3) (w 0x29762fb864094b7 0xf23d3c7cb0f4d 0xacc45f4a5f8782 0x8ac14f4a619216))) (q (q (w 0x1a6434b800294c7 0x1a661d883a28d2f 0xa3a532c5f50ba5 0x299e11a82f913ea) (w 0x254e14689530c85 0x1a6621486990849 0x29a615882b31031 0x614535c35106c9)) (q (w 0xacc4394a6d8306 0x112c1c44a6f90de 0x1abe357871294e3 0x15ca539c5f50ccd) (w 0x13ca53ac50d09ca 0x1f1a53bc1770a02 0x16c2bd4a798e12 0xf642144a7b80b2))))) (q (q (q (q (w 0x170c1dd845494fb 0x15c2bd4a7f8b82 0x163c2ba4a8180aa 0x2a162f986749507) (w 0x19e2543c1e70431 0xa22544c5f30622 0x163c33a49f593ea 0x18a431384f29517)) (q (w 0x18bc31884f2951b 0x274e26689d289e7 0x15f45424a8f8966 0x17cc33c4a918b9e) (w 0x2a5609784b69527 0x1c3c3c5c7a10f15 0x19ec13d8674952f 0x2a6e10482189533))) (q (q (w 0x19ec54ec2070431 0x16410e4a9f9536 0x2a8e11a82fa9543 0x12ca3c4c7cb0f11) (w 0x2a9634084cd08ca 0xd92553c47908d5 0x112c2134aa9859a 0x2ab635782f89557)) (q (w 0x158a557c5430b7d 0x15f42df4ab18afa 0x2ad6240867a9567 0x1c943a5c7c30e95) (w 0x2ae6295850c956f 0x1c9439cc7c30e71 0x238a55dc37b079a 0xccc33c4abd8bea)))) (q (q (q (w 0xedc1da81cc957f 0x2b0e2bf86689583 0x2312562c1cf061d 0x1ef43bd4ac7856e) (w 0x2b2e19088269593 0x144a566c47d0711 0x1cfa567c8bd09ce 0xf041c4493f927e)) (q (w 0x60c1764ad188fe 0x195413b862295a7 0x139c45f4ad58c9e 0x1f2c3a04ad7917a) (w 0x2a442b1470b8e16 0x2a4613682e68e83 0x193c32981cb0aa9 0x2b6e0d6852295b3))) (q (q (w 0xda2400c8010021 0x1c9256ec36b04ea 0x29661bd800314b2 0x8ce116823314b5) (w 0x2b7e338827b0c49 0xa9a0bec17d0021 0x93c1874ae1849e 0x2b96188867a95c7)) (q (w 0x12ca573c47f0ce9 0x2b041d14ae988ea 0x13c628084f09583 0xde0c380370711) (w 0x2bae3448695118d 0x1e8a576c44309c5 0x18bc1534aef8ede 0xf5425c4af1849e))))))) (q (q (q (q (q (q (w 0x189c4f14af389a2 0x2bd61ec842093c7 0x2bde32781cb0ca5 0x12da350c6a102f5) (w 0x54a57cc4bd07ea 0x93c2f84afb81ce 0x147628e8a7695fb 0x55257fc2430545)) (q (w 0x2c0618c82fb1356 0x2c0e33f89430c81 0x251426f4b058bea 0xeec1d88526960f) (w 0x2c2e4d582fc9613 0xf82586c11d15f6 0x2c3e25b84b300b6 0x2c4614589cb02ad))) (q (q (w 0x19d413a820d031d 0xd6a589c65315ee 0xd6a58ac68b0656 0x169a4dcc6911372) (w 0xbdc2ea45a787fe 0x17cc31e4b178ad2 0x15fc2b14b198a56 0x2c762a085c49637)) (q (w 0x123c58fc9d509c5 0x2c8e0ae83669643 0x1e843ebc7d70cfd 0x2c9e3148650964b) (w 0x190c594c52b0b89 0x9ec1844b2b8582 0x24ec2714b2d84e6 0x10dc598c155165f)))) (q (q (q (w 0x4740a94b3380f6 0x2bec07389c6966b 0x16c0298424966f 0x2cee2ca85729673) (w 0x17aa577caef0ed9 0x10fc2da4b3d849e 0x164c2ac452f8a5e 0x2cfe30a860d031e)) (q (w 0x13bc5a0c3df0af5 0x7ac30a82549687 0x13bc5a185e90be2 0x2d160058681107e) (w 0x103a5a3c9690515 0x1d625a4c4e313fe 0x2c943a149bd937a 0x1b2c0a94b4b882a))) (q (q (w 0x54c4e5828a969b 0x2d3e2c788869397 0x63a5a8c07b1469 0x2bdc56c826d0b26) (w 0xa2a5a9c6810ca6 0x143429586510552 0x1d643b786ff0efe 0x8ac4378681091e)) (q (w 0x124c074880296ab 0x13945a9839316aa 0x20fc30685e90bda 0x21f4437868110f6) (w 0x2d3e5a7888096ab 0x137a5abc68d0d0a 0x3cc24787551266 0x2d5c25d84bf0726))))) (q (q (q (q (w 0x21f443b8b55110a 0x2d3a499c86f168a 0x24ca5a7c6930d12 0x2cbc0a9493389b6) (w 0x271e4e38152965f 0xe4c08b8b5581e6 0x136c43b893310de 0x148a499cb4510fa)) (q (w 0x16a40d18b458a8a 0x78c30a8611031e 0x20fc2778b430bd2 0x78e340838310f6) (w 0x2c1a5a1c43109c5 0x2d6e25d8b59897e 0x65a5aec0e7165d 0x1dfc289850d0376))) (q (q (w 0x118c24587590ede 0x1d9438a86df0e9e 0x3b400186a30d4a 0x271c41e887501e2) (w 0x21dc1c98117007e 0x139413f846d0b8e 0x78c43e80590af6 0x2d3c4998b5b09b6)) (q (w 0x24ce3e9867e83c7 0x19945afc7c90f96 0x2d8e0a6882096c3 0x28d20f1c3df03c5) (w 0x1f643ac4b6580ea 0x2d9e24787d98cfe 0x13245834b698726 0x20fc4d3882116d7)))) (q (q (q (w 0x30c2f68611110e 0x78c008868116b6 0x27ca5b6cb4f107e 0x27ce33f87d501e6) (w 0x2dc643e8b6f8726 0x441288b7390de 0x2d5c26d8877107e 0x17a42f8860d110a)) (q (w 0x78c5b686810ad6 0x14a40e48b3e83c7 0x136c0f183a10a42 0x20fc5b6856b0bd2) (w 0x2cda0f1c68110f6 0x21dc1c984bb022e 0x124c23e880309b6 0x20fc30685ed16a6))) (q (q (w 0x2d4e43e868110f6 0xa925b6cb5f0cc5 0x2dde0d08b7585a6 0x2c8a5bcc2cf06d5) (w 0x1f2c3e94b7b8662 0x29040c747c98f92 0x17b40d083090c2a 0x2bf41278ae10ada)) (q (w 0x1cbe397837a8fa7 0x4b40c782cd06a5 0x185430882a11482 0x17b40148309061e) (w 0x2bf412787d30ada 0x164c0d0818e8fa7 0xaa444080dd054a 0x1d543208939091e)))))) (q (q (q (q (q (w 0x1f543e887bd0f72 0x17cc30a867f0f9e 0x53a570c87b107e 0x56c0c78a41041e) (w 0x1f8c07c8b7701ae 0x128c59b8b331006 0x20fc5ad81170266 0x1c002868110f6)) (q (w 0x1f4c57085ed048a 0x1a0443d883f10de 0x137a3e9c8770726 0x27cc3e94b5b897e) (w 0x136c43b8393110a 0x1f4e43e81e316a6 0x17a43068ae11109 0x1324198882095c3))) (q (q (w 0x1f1c320866b14de 0xc443a887d10f72 0x954079830d091e 0x21dc1c98ae110de) (w 0x221444384db095e 0x17cc30a860d0c22 0x15ac2b785e90be2 0x15f441f887d0fa6)) (q (w 0x19ae0f180070d02 0x63c2d481a51689 0x14840168522834b 0x18440d28183167e) (w 0xe0c27785e90c2a 0x6945a7866a834b 0x21ec41f868103c6 0x78e272857a834b)))) (q (q (q (w 0x78a335c1a50d05 0x257428641e38412 0x257631386828fa7 0x16d43cfcb250f3d) (w 0x2b860748b2094df 0x2c9629684350fa5 0x19a259fc76f0eb1 0x25d23e4c67f0f92)) (q (w 0xec0e64b4583d6 0x95400581ec8077 0x2dde35787da96a7 0x19a25bec67f05fe) (w 0x21c419082fb14f2 0x8ac06180110262 0x20fc4d38821022e 0x2d6c49d8152934f))) (q (q (w 0x17b4317886f01e6 0x13342408887134e 0x12f42598117097e 0x1c024d3c1a50afa) (w 0xadc5a347018e46 0x2dbc43b4a7981d2 0x18bc5adc86f07b2 0x269e43e89a70cd6)) (q (w 0x2dfe1c5842b0841 0x2e0621280270841 0x10ac5c1c94509b9 0x10a41c587d2970b) (w 0x2e04215845b0112 0xe4c59247d38a5a 0x1f4e44087d310ee 0x2e1e24787a10ead))))) (q (q (q (q (w 0x12cc1ec8b7110ed 0x2dc6317886f0902 0x2e262da8aef09b9 0x2e2e213838b13e5) (w 0x16a25c6c2a906d5 0x15f443d87d303c6 0xc1c0f641e390fa 0x2e3e2f1857b0fa7)) (q (w 0xc44190830910e1 0x1dbc3e686689723 0x2e443e447cd8eda 0x164c5c785ef0ada) (w 0x133c443882103c6 0x12f42598aa5097e 0x141c1857d107e 0x19ac5b88627110a))) (q (q (w 0x21ba0d2c1a5134e 0x2d6c0d241e393e6 0x69643e866b0c5e 0x6960d2862d0cd5) (w 0x692335c689110d 0x2e041d141a5969e 0x2e1c3be49a78842 0xa8c0c880dd0a26)) (q (w 0x183c0c782d50542 0x1f4e02c87d28efb 0x1432552c5f10af6 0x19fc29587d51592) (w 0x21bc16b8651169f 0x177c56c849913e6 0x21f4440868710f6 0x1df40f14b5b89ca)))) (q (q (q (w 0x2c944428b5b0bda 0x21dc1c98aa509ca 0x20fc25984bb09b6 0x16641ff83f70afa) (w 0x165444388810d0e 0x6941c4859110fa 0x1a0425941e390f6 0xe241ff83f703c6)) (q (w 0x2d4a0f1c87b034a 0x148c01681a3168a 0x63c31285490a42 0x17a42f8857b04e6) (w 0x16640f184ef0c5a 0x6941c483f70b2a 0x200a0d2c87b107e 0x2c7c24541e385ae))) (q (q (w 0x3cc0a94aa5886a 0x1dcc3e18724963f 0x10cc2ff84ed06f6 0x1dfc2da89390a1a) (w 0x1f443b7879b0f72 0x14b424587510eb2 0x136c34144338726 0x21dc1c98aa489db)) (q (w 0x21f40d2845d09da 0xe22392c8810d26 0x14b42864b4588ca 0x1d543ce85b496a7) (w 0xe4c219848b085e 0x270c246442f8a5a 0x1f6424544338ed6 0x1e762c88b448eab)))))))) (q (q (q (q (q (q (q (w 0x1c960d2887b0e4a 0x19525b8c0c10545 0x2e1e2a48523038a 0x183c1c48599031d) (w 0x68c2914b8f88f2 0x183c12285ea9723 0x11dc58986789727 0x1654305838908ea)) (q (w 0x78e0f1886e9627 0x16642bd87d30971 0x11941c483f707fe 0x1ca41bd47d389de) (w 0x2e56079828a8e53 0x17ac138826f16c5 0x2e245c7818f0992 0xe2c290852b0a92))) (q (q (w 0x13bc22e857d154a 0x69458988870e4a 0x100421a883f10f6 0x136c1c488770b32) (w 0x1a0c2568465093e 0x2d8e44081a510f6 0x2e3e291802d0741 0x2e662958b978a42)) (q (w 0x14a25cdc39f0a51 0x2e624acc52112b2 0x17cc008863d1702 0x1f4c25c85eb00b2) (w 0x15ec1fe83ff08d2 0x13bc232838907ee 0x136c55288768fa7 0x1d443e887b90fa6)))) (q (q (q (w 0x69422e883f0916 0x25641c588851102 0x21ec39284ef16c6 0x1d462a0864e8e4b) (w 0x69443d879d0e49 0x2214589866a8e4b 0x21ec41f872516ae 0x10bc43b4725834a)) (q (w 0x16541fe89a7110e 0x21e441e887507ee 0x2d5c43e857d0ab6 0x21ec5a28881110a) (w 0x694340845d0b8e 0x10be39286270c5a 0x10ba392c0f30919 0x69643d81a50f3a))) (q (q (w 0x19d2217c2d10549 0xb44439479d8c16 0x2a961e989a68fa7 0x1f3c3e8876709b9) (w 0x7242aa47cf886a 0x14325abc6551627 0x39c4014b6389ca 0x123c4ea84dc9733)) (q (w 0x220434989f2973b 0x17b25cfc87d0726 0x1df612781e10efa 0xbf415083190fa5) (w 0x144c08b8b5b0322 0x12fc389877b0976 0x1f543e787230f7a 0x1df4438867f0fb6))))) (q (q (q (q (w 0x73c1c98b9f10de 0x15cc2bb887709ca 0xe2441f83d509b6 0x694440869310f6) (w 0x1e72389c68310fa 0x1c4c443877b93a6 0xdea389c87b034a 0x1d941c7872d8e5a)) (q (w 0x5ec27286d50a1a 0x17fc30081bd0bd2 0x24e432185bb0be6 0x1dbc3df877f0f46) (w 0x2e2426e85870eda 0xe3e21a852d0d1a 0x17fe33f89430c85 0x17a42f882730c49))) (q (q (w 0xdec4d786e08edb 0x137425f86748dc3 0x1de42f987d10ece 0x14b4346850d124a) (w 0x1df6440843510fa 0x137449c84bf1509 0x221c34687670f72 0x1f4e49a863c8f9f)) (q (w 0x1d9c3e7865b09b9 0x2c9449287790fa2 0x13941c984350a1a 0xf5426d857310ee) (w 0x2214346852d0d06 0x21f40d288810e26 0x170a389c87b0712 0x6ec29f47cf88a2)))) (q (q (q (w 0x63a3eac50d0a26 0x9bc52085bf0a9a 0x17b433b83f507f6 0x16fa49ac60b0f3a) (w 0x1b1c0aa4943969e 0x104c3a1c7430f42 0x12ec3f1811700f6 0x250c21583fb08a2)) (q (w 0x136c43b83930d12 0x20fc49a88870d06 0xf542b984e510f6 0x250e55b837a926b) (w 0xe4c3f1807b1341 0x21dc21584510d1e 0x221434184db0b86 0x21ec1c48713126a))) (q (q (w 0x12f2389c87d034a 0x2ddc33f49358262 0x1a541a28872935f 0x11f41378af7031e) (w 0x1a24443879d0cee 0x18342f6887b107e 0x200c0738b20950b 0x220456c84350926)) (q (w 0x2ade43e839310f6 0x1dbc2df877f1571 0x123c59087590856 0x1d66249880301ce) (w 0x2adc3ac8b4f0c9d 0x2a1426d88770726 0x18342f484e50d06 0x1d66389887d034a)))))) (q (q (q (q (q (w 0x24fe48d893f1271 0x19d2542c5851711 0x26bc17d4ab7899a 0xe3c21a8a84935f) (w 0x24bc1ad438f8a5a 0x196c4924a858c86 0xe3e1c9838f164a 0x22041c7877d110d)) (q (w 0x1a3c43c883d10ea 0x21f41c985e909ca 0x138c4a087788efb 0x21f42e0852b0a1a) (w 0x2496079886e8ef3 0x1df42e1842b0ef1 0x1a3c43e88770726 0x136c2f484e5110a))) (q (q (w 0x1df60d287590d06 0x24fc27283c70ae5 0x2d221c7c393071e 0x1de249fc573078e) (w 0x170c215893f09ca 0x21dc1c9838f1102 0x21f443c883d10ea 0x1df42f98611110e)) (q (w 0x69438988850d1e 0xe3e34184db0eb2 0xd92389c183145d 0xcc418547598622) (w 0x1df60e583648ef3 0x269a49fc62f16e5 0x25541ec84bf170a 0xe3c340893f10ee)))) (q (q (q (w 0x25061c9891a927f 0x189c442868f127d 0x156456d438f871e 0x440f682510306) (w 0xe2249fc39f12ea 0x14ac31e4adb87aa 0x1ee4592c885172e 0x21dc48d873f0fa2)) (q (w 0x25641c58881078e 0x20fc4ac893f10f6 0x1cfe02e862d10f6 0x138a3e8c62d0d05) (w 0x1dac41fc5c30856 0x1cfc59287bb0f7a 0x17c42f485f30c1a 0x15cc4fd83d90c5a))) (q (q (w 0x2b6c1c781a509de 0x694277857310f6 0x15042df473f871e 0x221430588868f77) (w 0x17a439f868f0d12 0xe3e1c784ef0c5a 0xa8239fc07b02a9 0x1f8a48dc2a30052)) (q (w 0xb4432947e380f6 0x256605c8a20927f 0x96a278c17709e1 0x5c40d6425b82ea) (w 0x6c60b881b0835b 0x188a310c5070c41 0x5dc27a46238a0e 0x9660ba825889eb))))) (q (q (q (q (w 0x7ba0f6c17303d9 0x5cc0f941ef82e6 0x7c60b981f083e7 0x25e20d7c171035d) (w 0x141c30f49798a06 0x95e0ba82568c3f 0x25ea12ac17504a9 0x141c312497b8a0e)) (q (w 0x169628285a48c4b 0x15522a9c5030aa5 0x140c2ac45558a06 0x16a628285a88ab3) (w 0x155a2d1c5050b45 0x136c4da45578a06 0x26160ba8984936b 0x2b424fdc6311425))) (q (q (w 0x5dc5464a138a0e 0x13ce0bb84f29443 0x2b7a546c62f15f9 0x18a43a84ad18902) (w 0x75e0b581d68ea3 0x14ea49cc68d1271 0x13fc303453b89f6 0x2b6e34a84e28c0f)) (q (w 0xf321e7c36f079d 0x13ec29e43cd86de 0x14fe27d853e8a7b 0x1812304c4ff0c11) (w 0x5b411f460589fe 0x8ee0b6823a847f 0x16320cbc169032d 0x13f42c4458d89fa)))) (q (q (q (w 0x118e1b884628b13 0x6620eac16b03a9 0xdb41cc419982d2 0x13ae0b784ea8733) (w 0x28b2274c16f09d1 0x136c5084a2d80da 0x255626d89549423 0x1b224cac9db1329)) (q (w 0x1a4c57646c98c4e 0x2b7e3148b8693b7 0x276211ec16d0479 0x1a444b949d990ce) (w 0x1a8e351800292e7 0xa352c6a50005 0x1a74001469b8d36 0xe34f80028d3b))) (q (q (w 0x5ea34fc6cd02f5 0x1b440bd46cd8d9e 0x1b46369817a8d9f 0x9aa0bdc6d502f5) (w 0x1c9c1bd426b8dea 0xdee395837a8da7 0x19fa1d7c737075d 0x1f2c135467f8fb6)) (q (w 0xebe3de83ae84d7 0x1aea35cc7a10d71 0x1c8c35f46bb8ede 0x1b563e187728d7f) (w 0x1b6237ac7c30e61 0x1f143c846d98f86 0x1a6e3e2869a8e47 0x1b4a366c7c50d99))))))) (q (q (q (q (q (q (w 0x1edc34e46d38f8a 0x1b3e3db86ce8d3b 0x1b72393c7b70e51 0x1e643a446dd8f32) (w 0xe3cc80028e53 0xdea368c7990da1 0x1d943b1437b8f32 0x1a8e3b286a28e57)) (q (w 0x1b9a396c7650e59 0x1c5437946e78e2a 0x1c1e38a87068de7 0x42352c7150d49) (w 0x604008417182e2 0x5de0bb80108303 0x420b3c1670021 0x5d4008417382e6))) (q (q (w 0x5fe0bf801082eb 0x4238ac84d0021 0x2194008473190b2 0x1d2643080108e6f) (w 0x423b1c81f0021 0x2174008476590d2 0x463f080108edf 0x63a004c009031d)) (q (w 0x3c0c7400d801a 0x63e1b984ea801f 0x63a274c37309d1 0x13e4274418f89f2) (w 0x13ae28084f489d3 0x2b4227ac1c912f1 0x1a2c1ac47738a0e 0xe3c43d8b4486b3)))) (q (q (q (w 0x3400481748f23 0x1e8618b835a8f33 0x252a3dbc3ff0b85 0x7c23dec5330a6a) (w 0x81c0f847c380b2 0x1c5a3e2c30f0616 0x1e7c2dc47cb927a 0x1f6e35186f08f3f)) (q (w 0x17c23f0c3d1134d 0x105240fc5eb08f2 0x1e2c3eb47438e86 0x213643f88811636) (w 0x216633c820d0b49 0x217607880ed0d49 0xca4353486182ae 0x21a6306875090cb))) (q (q (w 0x25e61ca838d14b1 0x158a568c34306d1 0x7043534aed89ca 0x2c963e5835e95fb) (w 0x287a5a4c71706b9 0x2d3e006800f0012 0x2d6e115845d0bd9 0x5525b9c2b71605)) (q (w 0x7444a54b7780ea 0x194428a82a0970f 0x255e11589569713 0x1d62507c0e7141d) (w 0x15fc3cf47598552 0x2e7e02683cc8f3f 0x45c5d0c45d096d 0x2e9631486829747))))) (q (q (q (q (w 0x21ec16d82e1169d 0x1f2e3e5835a974f 0x19e25d4c33106d1 0x8242d44bab88f2) (w 0x15cc5d7c57b175b 0x19d42be85b49763 0x2ed601281709767 0x12324b8c22b12e1)) (q (w 0xc443e54bb7967e 0x2eee39687849773 0x1e525dec6310d05 0x55a5dfc5890e5a) (w 0x1e0c29d4bc180f6 0x1d44b64bc38d9a 0x1d4214496d891e 0x122c08b838b02aa))) (q (q (w 0x2ce45c08a1e978b 0x24b45954bc78962 0x16144a54bc98d8a 0xcbc1b445858b0e) (w 0x26861c989a09797 0x28d25e6c57f0b69 0x216433a4bcf81ce 0x12e25e8c61710b3)) (q (w 0x2c7c0f14bd3822e 0x2f5630b867483c7 0x2f5e22e83c70965 0x2ec25ecc491081e) (w 0x45c58f4bb187b2 0x2f7618c892897b7 0x18825efc27b0cf5 0x8ac1854be184f6)))) (q (q (q (w 0x2f8433d4be3822e 0x21ec5a74be18cea 0x2f9621a8b82969f 0x2f9e31e81c30a75) (w 0x13641c44be99606 0x1a9c3cb44d789ae 0x2dd60d18b748f2f 0x2b9a5f5c383092d)) (q (w 0x2fb65f08ae788fa 0x170a5f7cae7092d 0x15fc3314bf18856 0x2fd6101858897e7) (w 0x14822c4c7930b11 0x14ac55947938a86 0xed41d885be97ef 0x170c1dd85c097f3))) (q (q (w 0x198c2cd888697f7 0x21ec23684710712 0x13bc3b64bfd8afa 0x5c20a4bff8c5a) (w 0x15ca600c395091e 0x9943034c0389de 0x17aa602c63d0c86 0x1f420a4c078c26)) (q (w 0x10b439786a50796 0x21fc07884e30862 0x20f443a88790b1e 0x5414281969813) (w 0x104c28886430372 0xdec2188533075e 0x2b2443a88790dba 0x2c8c5cc41b9925a)))))) (q (q (q (q (q (w 0x1cb40bd832910e6 0x70c299831104c6 0x2c1431e86650552 0x6e43a684630bea) (w 0x221c26484c51042 0x21d443c857d1812 0x24cc4eb892d107a 0x11bc4b3899b0e8a)) (q (w 0x270c245848f0162 0x103a142c3931362 0x17021d7c3eb07ce 0x19d42f9863d0a56) (w 0x5c35246dd910a 0x3026209840f008e 0x123c24580b117e2 0x1cbc43a883d0726))) (q (q (w 0x221c2fa863d0a66 0x6e43a684630dba 0x11bc0588285075e 0x24b43a2848b091e) (w 0xe4c4d889671386 0x12fc442887510f2 0x70c3038b028373 0x1ecc602853b02f2)) (q (w 0x24b4369872d0f06 0x2bb429041799362 0x122c2a1838b080e 0x5e4236846f0712) (w 0x21e443d88830c5a 0x270c43e85ab10ea 0x5e649987891362 0x7dc17c85cb0ac9)))) (q (q (q (w 0x21cc1ae82bf0452 0xc4419b834110e2 0x190c5a785f30cf2 0x171429585450c7a) (w 0x21d443c86d30dd6 0x1482142c5ab097e 0xa0c1c5886f0c62 0x174c246848b0a86)) (q (w 0x17dc2378a5d0712 0x171c275828508da 0x163c2cd887f02f2 0x21f443d86590b3a) (w 0x270c33f86af0e42 0x1e244d8892d0f52 0x5e6215857d1266 0x118a142c5430b89))) (q (q (w 0x181e245848f0162 0x69443f8563080e 0x21f4441818f050a 0x2c1236ec42b0afa) (w 0x1d2c36e85f517ce 0x1cb44ee87830eea 0x5e444384c10da6 0x21e4218842d086e)) (q (w 0x6e42d5888510ea 0x1e244d8892d1386 0x30243a741799266 0x122c24780b108c6) (w 0x6942a189308373 0x5e427144638c5a 0x21fa0bcc9671336 0xe2c20384630ac6))))) (q (q (q (q (w 0x1dd43a5818f0c0e 0x21e4218872d13ba 0x220c2be887d10ea 0x1b761fb83e088c7) (w 0x2bb6218838d0371 0x5e44b3899b107d 0x20fe4a1860682f3 0x1d341c783a706f5)) (q (w 0x21e4245860708ba 0xda24a1c88310ea 0x1e0c5f44be782be 0x7fc3324c0b8da6) (w 0x266c2714c0d8b72 0x304621a8946981f 0x49c50f4c139102 0x1c9c3af84ca982b))) (q (q (w 0x5e60bc8c128e4f 0xa0c43786310545 0xaa406e85d30456 0x16441ea85728ebf) (w 0x30660af836a982f 0x104c2078047079d 0xfbc1f385629837 0x5e60bc8b0687cf)) (q (w 0x1e1a3afc75f0919 0xf543c84c1d8d4e 0x199c4cb84de983f 0x2fce2fa8bf29843) (w 0x308e09883df0975 0x694104837d0b51 0x30962778c030af6 0xed629483b50a45)))) (q (q (q (w 0x137a613c3330619 0x4b418544338866 0x30ae26484de9853 0x2a2a616c12d1042) (w 0x29624b2c58f12ca 0x9bc12c4c2f80fa 0x30ce187830d1863 0x30d61dc83bf1319)) (q (w 0xc3261bc22b0515 0x3340644c398252 0x12e4062846a9877 0x30fe0738bc0987b) (w 0x122a620c3930915 0x18b44984c4388ba 0x16a2622c87d1263 0x311e2bd857303c2))) (q (q (w 0x312619781e10619 0xfdc61ecc3d0965 0x31362cd8be09897 0x314627c3e10971) (w 0x3146587846b0016 0x314e317824f0541 0xd6a62ac5431319 0xd6a544cb031512)) (q (w 0x133c1c44c578552 0xffc5d64c5989a6 0x75a5d6c5730af6 0xe22371c6cf0dc6) (w 0x15cc30b83d517f6 0x316e43d858f1516 0x263262ecba502f1 0x10ac21a88810a96))))))))) (q (q (q (q (q (q (q (q (w 0x2eee5dd853c98bf 0x1382630c2d106c9 0x1f3626483210f9a 0x1d02631c59b0ce9) (w 0x12dc25c845d078e 0xa94136825a8e83 0x2c744404c65854e 0x1712633c42b086a)) (q (w 0x10d44408c698a96 0x5e425f84e10856 0x1242635c9671336 0xe22636c46101da) (w 0x10b46174c6f8a96 0x103c20a845f0862 0xe4c6008c6d0916 0x31c62a38520985f))) (q (q (w 0x200c293838b166d 0x12ec17281c5022e 0x17042c9856b169e 0x186c1bf8479172e) (w 0x15043a88ad50caa 0x1372639c62910f6 0x8d44384c758982 0xb445d3886f1892)) (q (w 0x10146398c129893 0xecc5cb4c7382f2 0x15ac2e04c778a42 0x1254249838898f3) (w 0x200c08b8b5c98f7 0x2d7623a84930976 0x2c9c15182730c45 0x3cc401886f05ae)))) (q (q (q (w 0x31f631480dd01ce 0x31fe25d8117165d 0x17cc4398c490ca1 0x1dac2e785d515b6) (w 0x12343a989c30f4e 0x31f463f845d095a 0x1504441862916ba 0x2d762158b1c8ea7)) (q (w 0x31dc2728c790ea6 0x5e431484050a82 0x3126171836a8ea7 0x317463987531825) (w 0x218439e83ce8ea7 0x30bc20481550096 0x20f443a8879085a 0x13142704c5d8ab6))) (q (q (w 0x1fc34e873b1836 0x21d462e841300fa 0xe4c636855b107a 0x270c4cf86ad1336) (w 0x21f44d887d712ce 0x221c441875318bb 0x31ce21585c48ea7 0x18a43a8848115a9)) (q (w 0xfec4904c798a82 0x31e42e2892188fa 0x31e60bc887b0a82 0x2b561bf854b15a9) (w 0xe2263ec393091d 0x2f944404c7f947e 0x317425f8c791903 0x1d4e44188870ea6))))) (q (q (q (q (w 0x2d3a62ec58f131d 0x31746094c7984ea 0x316c6094c5d82f2 0xb8c32a4c5b82f2) (w 0x317453b8c5a9907 0x31ac4e94c5b8ea6 0x1d4e43d875318b6 0x18a42a08ad5172d)) (q (w 0x316e18c835a95ab 0x304a5ddc1c11775 0x5e443d840515aa 0x317609384b695ab) (w 0x31da635c31906b9 0x18a42028c858a82 0x304c2758ad502f2 0x17f411885d095ab))) (q (q (w 0x21e437386a703aa 0x17ec33146e7907a 0x14c4373872f0982 0x15942da85b903ee) (w 0x15fc1e583c90a5e 0x21e4440884d086a 0x1f1c3cd84e710ea 0x1e244d887a9127a)) (q (w 0x1f521e4c87f1266 0x1cb43c285fb8726 0x2c1c218842d0982 0x24f43b384e709c6) (w 0xf242d589b11592 0x21e44438ad510fa 0x220c0bc863510ea 0x2e5a1e4c75310fe)))) (q (q (q (w 0x18645a7859d17f6 0x18a42a0875115be 0x2cfc3a28c2e8dcf 0x45c57d81e295ab) (w 0x117456a83c70976 0x195432785f30b9e 0x21e41c9850d0a56 0x5e4356883d10ea)) (q (w 0x26c43d48ac912ce 0x2f6c43741e389ce 0x78c340862b0e82 0x1ea44b386ad02f2) (w 0x139c49987891362 0x5e420286e710fa 0x1b9e21a84e283c7 0x13ac1e481e31102))) (q (q (w 0x21fc49e87671106 0x18a464241e38ea6 0x14ac3238bb28793 0x10141e48c129767) (w 0x1a8c36f4c1382f2 0xf2c0dd801d032e 0x144c63689f3091e 0x21e41c98ad50a1a)) (q (w 0x2cfc273883d10ea 0x21f44b389b11592 0x220c0f18c130377 0x78e3a9887f09d6) (w 0x12fc0bc8c671705 0x78c43f88830376 0xf5459d41bb8ea6 0x186419b867883c7)))))) (q (q (q (q (q (w 0x200c570886e8ea7 0x96256ac2e505aa 0x2b86184830d0186 0x1cf256acad5169d) (w 0x1f403f8b3b8d4a 0xe4c63684131836 0x26c43d485ce9827 0x319e12682a6985f)) (q (w 0x188a636c2cb0ca5 0xd2c33d4c8584f6 0x1702644c597190f 0x32362c78c8b8a9a) (w 0xb9440180e910dd 0x13bc63b4c8f85aa 0x189c3078c6c9923 0x151c60f8c2498db))) (q (q (w 0x309623485f0983f 0x324e43d81a50ef5 0x19e264ac3b90509 0x1f442784c97841a) (w 0x54a64cc6270bd2 0x303c3d14c9b81ca 0x150444084351766 0x2ece1fd83888f47)) (q (w 0xc2a607c4bf17a5 0x253453a4c9d849e 0x21f41c9848b0eae 0x1e4422e83d51806) (w 0x2f320d2c38f034a 0x310c2f44a75886a 0x21f42788393179b 0x2cfc53a88810a82)))) (q (q (q (w 0x21fc49e89670f36 0x14ac1df8647034a 0x6960dd81790c4e 0x1d1459f84c10371) (w 0x10d41c9896717ca 0xe3c24a8b98993f 0x1f64245848f08ba 0x1014648887d0726)) (q (w 0x6940dd81790c4e 0x13145768bba871f 0x327c5f28c750b72 0x1d9c21a857f14ea) (w 0x2cfc3a2893d0f36 0x2ff424547d992ce 0x118c2b184c1080e 0x10ac21685bf0afa))) (q (q (w 0x325463b84e509c6 0x189c2e3840510fa 0x6e2576c87f110e 0x2acc3314b9998ea) (w 0x2ace215893d0f8e 0x10b455984c1107d 0x17a42f98b990862 0xe4c278848b08ba)) (q (w 0x1f644408aed0a12 0x1f1c3a28b3f0f12 0x24f44b389330ece 0x221c0d2838f10fe) (w 0x18d441e887510f2 0x5e40dd86270b8e 0x1cf41bc8c1a834b 0x27f44e48c090372))))) (q (q (q (q (w 0x13745ce876701c2 0x165c13a8ad481c3 0x38425f879d0cf2 0x1944648887d0726) (w 0x12541df8c5f1006 0x20f443a855b1926 0x182c31385c7080a 0x3860dd81a502f2)) (q (w 0x27241458b5b0919 0x21bc1ad87170dee 0x2d3c4398c8f05aa 0x19441548275174e) (w 0x19e4188820d0f46 0x189c58384bf0f3a 0x5e40dd81a50c16 0x17a422e87548373))) (q (q (w 0x6e443e84f10726 0x189c0d2860b01c2 0x305a070c1790376 0x21f43c8839316c6) (w 0x69629585410a96 0x2b240dd81791902 0x189c5e641b99362 0xde61c981bb02f2)) (q (w 0x15f42ae8bf1081d 0x14341bc85f30cc6 0x150443e84f10726 0x6e443f8a751102) (w 0x1e6c44381790a56 0x2cfc3a2893d0f8e 0x6e64d88ac912ce 0xe3e1c583931889)))) (q (q (q (w 0x193c2f98a490cc5 0x5e43138be51102 0x1f1c0dd888701c2 0x21f20dcc1b9127a) (w 0x29d443f8c1f193e 0x171c41e88750b56 0x5e449e879b110e 0x1f8a2aec52b0376)) (q (w 0x104c1e3840308a2 0x1324410806d081e 0x183c5a7859f110e 0xe4c1bc860d0712) (w 0x26c456481a509e2 0x12fc2a6854110fa 0x259c3a28b3f0372 0x1574440854b0376))) (q (q (w 0x20fa0d2c87b02f2 0x21f41c981a50862 0x21e42ae88810a82 0x259c59f85c710ea) (w 0x6e444384c50982 0x250a0d2c1bb02f2 0x21fa1bcc5c7071e 0x21d443c83790fb2)) (q (w 0x2cfc2e38635107a 0x221c26284c112ce 0x6940dd81790372 0xe4c23185be86f3) (w 0x10c41bd874d0c0e 0xde444089470856 0x1e2426084c5034a 0x259c49981b9167e))))))) (q (q (q (q (q (q (w 0x221c2e3887510f2 0x2cec1e741a58376 0x27e034809e8373 0x2fc21bcc59d0ced) (w 0x166c3ce438f8b1e 0x11944e984638712 0xe3c27885e90abb 0x15042a5894509c2)) (q (w 0x193c43d8be51102 0x189c07081a50c16 0x31e23aac1790376 0x12fc3ce8679041a) (w 0x182c57b86530eaa 0x6ec31380e1034a 0xe0c61e40e182f2 0xe220bccbb1175a))) (q (q (w 0x13455d41a58b22 0x1d5623a89548377 0x5523c8c3d11879 0x122c22e84bd022e) (w 0x1084212838b00ea 0x1f6610481ec8f47 0x1f8e1c584e70a19 0x1bae11486cd0dd5)) (q (w 0x200e1bf861715b1 0x20fe0448085143d 0x19da4a1c6170711 0x11e44aa49458b2e) (w 0x2f441c44a498902 0x1e461c1879094eb 0x2ace4e98bd50711 0x2aee0aa811b10c1)))) (q (q (q (w 0x2dda0bcc3d902f1 0x316425c4ad5822e 0x2bb63b384de95b3 0x1234245801f0731) (w 0x163c61a8bee9677 0x1d5623e875496b7 0x12e45b1c0c5178d 0x2f125ccc3d912aa)) (q (w 0xf644aa84b908ba 0xd141a08b4e973b 0x2f160b0836a9777 0x2f1e11082250d4d) (w 0x2f3629a81930a1d 0x55a5e8c3330611 0x29245454bd581e6 0x2eec33c4bef93a6))) (q (q (w 0x30261e3842497fb 0x181260fcaf110e1 0xe62622c72d0f66 0xfd45664c5f8036) (w 0x31e61ee842498eb 0x12f2640c60d0bd1 0x662647c469025e 0x3d6145828901ea)) (q (w 0x31a2538c44714e1 0x324e1c48c918896 0xe22552c37d1549 0x30d62c78c3515ce) (w 0x9525f5c37d17d5 0x8341b44c9584de 0xf1c2144c9f8b86 0x328e2a285c09943))))) (q (q (q (q (w 0x1eca652c253061d 0x14bc0dd47b38e5a 0x21343c486ab0aca 0x21e427389330fae) (w 0x22042bf80e110ea 0x317c51a41bb90fe 0x21364d889c3091e 0x4842b3804702a9)) (q (w 0x21744264c5f83a6 0x10fc39789dd0dea 0x2c82426c4c50982 0xe2c529485d98e6) (w 0x55c24784e300ea 0x1efc22689c91336 0x2172653c7c10f72 0x302c31e852b0756))) (q (q (w 0x136c43a8879194e 0x21762d580e110ee 0x20fc653c39f0851 0x3140958a43143e) (w 0x5e425c8c3d14ee 0x136c5cc895507b2 0x122c6168ba0907f 0x317c37a839910e2)) (q (w 0x10fc42689dd0002 0x20f443a887909c6 0x136c26284c1097e 0x15fc0708877160e) (w 0x2cfc356893d0ece 0x6ec499878912ce 0x21dc440883f10fe 0x131426084bf01c2)))) (q (q (q (w 0x220c58384c91042 0x27245ce4001910e 0x138c3b88767089a 0x2c1c25f8b990856) (w 0x6ee070887709b6 0x302a41fc4db1749 0x1ee4271863d075a 0x305425b484d8ece)) (q (w 0x1d7c1cf845d1422 0x18f4320852b0a42 0x119c25b475f89b6 0xe240aa8a1f022e) (w 0x14a42a18075004a 0x136c43d8521084e 0x290e22e8c5c9423 0xe2c1cf848b143e))) (q (q (w 0x1e8c1ed83d11422 0x1efc4cd84e30856 0x132441084bf0ebe 0x1b04070887709b6) (w 0x17d44268a471392 0x130426285ab0a12 0x1d7e43c8875160e 0x1d7c318892510b9)) (q (w 0x142441f88850bea 0x21dc58384c50982 0x221c0dd84eb01c2 0x2772000c8830002) (w 0x1142868697075a 0x2d340aa80f10912 0x2dc22e84b7022e 0x158c32d85d10b9e)))))) (q (q (q (q (q (w 0x10ac3d183c70ad2 0x1e243d38ac909c6 0x26c43b386ad167e 0x139c49e89671266) (w 0x21d443c800110fa 0x131426084bf107a 0x38443b8b0709b6 0x220c44381bb10fe)) (q (w 0x1d7e0e985688003 0x23dfc46918b9 0x38443b84db0fa2 0x21bc0908c1e907f) (w 0x2ddc01280f310c2 0xe44213872f00ea 0x123424580dd0716 0x213641e887510f2))) (q (q (w 0xc115804516f9 0xe24317874d103e 0xe7443780b10c0e 0x2c7c0a981550716) (w 0x4b45bb8871084e 0x213422e84b7022e 0xf6c1e88a1f0026 0x2cfc271842b0f46)) (q (w 0x24f44b387670d5a 0x20fc43e81bb09e2 0x130441e887510f6 0x43df85c7098a) (w 0x2084070887709b6 0x2c1c25f88870992 0xe3dc863c8003 0x31323d1c7d309c5)))) (q (q (q (w 0xb9432a47d38706 0x31c2410c6290a92 0x13b443b483d8736 0x1b2c58f483f81c2) (w 0x18c442ec86f109b 0x117425b8117107e 0x21dc26d8b07097e 0x2cfc392487581c2)) (q (w 0x20fc318886f12ce 0x10ac4a3487590ea 0x16b42df888090f3 0x15f41c5850d0a56) (w 0x2b542b1842b084e 0x1ab43c48ac909c6 0x259c49989b10ece 0xf1c43f84e7127a))) (q (q (w 0x12fc25984b712aa 0x38443b84db160e 0x2496441887510fa 0x138c3a0842b16c5) (w 0x24cc3b387890f4e 0x6ec43f84e7127a 0x458384bf124a 0x21f4070887709b6)) (q (w 0x1a9a492c88310ea 0xe0c2d24a118576 0x190c2d9835e9733 0x266c496871709c6) (w 0x2e764b389b1127a 0xf444da8b630965 0x3252605c3fd09b6 0x12dc2f780c30606))))) (q (q (q (q (w 0x259c3568bd48607 0xe742138075182b 0xe2425c83db143e 0xc0c232846916c6) (w 0x21ec41f862f10de 0x38443b8c0b09b6 0x12fc43c86750cf2 0x24940dd84f1160e)) (q (w 0x2172000c8750002 0x18bc2ec84b7022e 0x136c58384bf107e 0x249400080e110ee) (w 0x276c57785ba8003 0x17d44dc40e18886 0xc0e4ba830a8377 0x2ff241fc6190ca5))) (q (q (w 0x19e242ec54d0c8e 0x21742e248758c32 0x19e42cd894290bb 0x152c2a68bbb0cf6) (w 0x2e9c1b2492590f6 0x15345dd85c30b3a 0x12041c449438b8a 0x24945dd83fb0cee)) (q (w 0x21ec1dd85bd0a9a 0x194433783649373 0x2c4250fc59d174e 0x2e9c32b4aef81ca) (w 0x184c33c4b638cda 0x302e35782fc97fb 0x19e432b82e11775 0x191c33a4bbb9372)))) (q (q (q (w 0x220260fc59b0b7e 0x21744e98693147e 0x221434a887310f6 0x221c34988810d1e) (w 0x11d45874c2d8d12 0x163c62ec389189b 0x24844dc85c10b36 0x22044438c2d0772)) (q (w 0x1a4c3448873110a 0x443d86950d1e 0x317e063846a985b 0x220442e8a3f13a5) (w 0x21ec34a869310e6 0x21760008689110e 0x8d42b18a9705f5 0x21c4441886f09ce))) (q (q (w 0x45c64c862b10fa 0x2c9c1888333078e 0x19e425984b70ca2 0x21fc23f8475174e) (w 0x30d41c4857d0b3a 0x221c22389251566 0x1a4c34488731102 0x21741dc89210d2a)) (q (w 0x2176616800110f6 0x2174438c68f1109 0x250c443485d8002 0x1a2443988851102) (w 0x21f634a868f0d26 0x19ac000487f8002 0x249617086548cd7 0x17042cd858f18a1)))))))) (q (q (q (q (q (q (q (w 0x26e45dd860b0c2e 0x17042ce8b62952f 0x21cc44089b9152e 0x217400086950d26) (w 0x4438866b10fe 0xe2430b8bba90ff 0x221c223844b13a6 0x1a2443e88731102)) (q (w 0x21c443d86950d26 0x2176000885d10fe 0x243eca1f0b81 0x26e443e487f8d26) (w 0x1a54439487d9286 0x21fc440866b10fa 0x21c442e80010d02 0x191434140018002))) (q (q (w 0x194423f86228c8b 0x217631586828cd7 0x1c2438c4c91841 0x18ac32a407187f2) (w 0xa4060817090fb 0x208c264889e90ff 0x250e0f2830c910f 0xc3a4dcc2c11139)) (q (w 0x13bc2bd4a1f83ce 0x2d8e0e78218952f 0x14e629b85390b09 0x161608f81210d49) (w 0x2eee15d832506b5 0x3086186826f061d 0x2d2649e83171691 0x224c007800d1085)))) (q (q (q (w 0x31c6096830c985b 0x85a616c0091859 0x11d42f44ca98a2e 0x136c57a4cab88fe) (w 0x32b6043821a95eb 0x155a657c1e70619 0x13bc6554cb18392 0x148464c84ea9967)) (q (w 0x86a64cc5410c52 0x2a6c2e04cb58a2e 0x32de04684289537 0x2b6a659c62d1965) (w 0x31425949d593aa 0x7cc10b4cb98972 0x32f61a486789977 0x12da65fc19f0a45))) (q (q (w 0x3306340847d08ea 0x330e27885ef0c65 0x1042662c2490611 0xdfc24e49ff93fe) (w 0x1ecc602449b8936 0x1ece4498c2c893b 0xd9a616c2df06d5 0x332619f8cc785b2)) (q (w 0x522665c2530615 0xd9a666c33d024a 0x22c10d4ccf867e 0xd0c19f87b299a3) (w 0x335628f81ae99a7 0x2eba66bc1c9035d 0x30925d7cc0309de 0x17aa66cc84312ea))))) (q (q (q (q (w 0x85a66dc2490c1e 0x30c1844cdd833e 0xb7c3d94cdf861a 0xe6c1c44ce185b2) (w 0x33960c8821c99c7 0x1082673c9d3096d 0x15f42b24ce98896 0x33b6367873a99d7)) (q (w 0xd4a677c3f308a9 0x2fc0ba435384de 0x12e423b8bb299e3 0x9cc12a4bb3897a) (w 0x1992679c5f10bd2 0x7946194cf58b06 0x33e60d482a499ef 0x33ee0b981710439))) (q (q (w 0x148429481c90359 0x33f618b835c835b 0x16a24fac9f505f5 0x1f642b94cff87fe) (w 0xec45d947d98af6 0x15ea680c429084a 0x28ec47b4d0387b2 0x341e1fd845a9a0b)) (q (w 0xa22684c7a70ba5 0x13e452d4d0b846a 0xf1c2b44d0d86e6 0x1a7435a805e9a1f) (w 0x1ad63388c8480bf 0x14a2642c20d0b51 0x14a2688c025004e 0x11dc25c402b8056)))) (q (q (q (w 0x11aa689c93508d6 0xe745554d1588ee 0xe242328ce6873b 0x13345d58ce69557) (w 0x10ac5944bab86fe 0x8b418e82f89a2f 0x16862d0867a845b 0x193a0d2ca3f0349)) (q (w 0x15fc3324ab99572 0x346e137825a9a33 0x16fa68ec4e70ba1 0xc0412a4d1f8a96) (w 0x19dc1fa826f0af2 0x15e2690c5950cea 0x19d433b84a50602 0x349625586829a47))) (q (q (w 0xc04341849f0cf1 0x19444c28d250af6 0x31c6908389077e 0x32ac30585eb0bd2) (w 0x348c12a4d218c4e 0x31c690818d0a0a 0x182c31385eb0bd2 0x165c19d86769a43)) (q (w 0x261413685030f32 0x34843298af70c9e 0x182c2f585e9018e 0xfdc2bd4d218c4e) (w 0x79c0004d238aea 0x15540c282551a4f 0x17ac2f480c7077e 0x10d45374d298c4e)))))) (q (q (q (q (q (w 0x27fc2714d2b8d26 0x348a4ffc693086a 0x140c1df83891a52 0x15e2694c6271956) (w 0xb943cc859903c2 0xdf41c283d50932 0x14142b9457984da 0x15e46928c469a5b)) (q (w 0x19444c28cab1a42 0x17ac2f480c71a52 0x47441545798c4e 0x47441a4c479146) (w 0x311c6958d29915a 0x1c944e28b1e9a5f 0x2262698c52b1a5e 0x534698888f1a56))) (q (q (w 0x1e64137824904e2 0x10042cc852b0a92 0x2ebc63b85050afa 0x12b424f84db1806) (w 0x117469087d10956 0x189c2f585e9018e 0x141463f45798af2 0x1a0c60b84ab0ae6)) (q (w 0x189c2f48cab0af2 0x2ebe2c985748af3 0x17a2588c0f31621 0x26140f0857b1a4a) (w 0x2bdc329826d0f32 0x31c2bc864f0a06 0x78631385eb0bd2 0x10522bcc4350821)))) (q (q (q (w 0x300e46e88ff0726 0x348c2ba8c850619 0xc64556867e990b 0x75435186e4955b) (w 0x34004873683ab 0x5cc10b4d2591e6 0x240b8800d0012 0x244234d31801a)) (q (w 0x2ed2699c8a7001a 0x2ed610c821700a6 0xc340ec8cdf03b2 0x3c6994d3583b2) (w 0x34de0f281729a67 0x34c269cccdf1769 0x34e41864d31801e 0x19dc24086209a73))) (q (q (w 0x3c4254d3b8cf6 0x7640f280091a7b 0x3469e4d3f9176 0xa9a69ec8bb0012) (w 0x25ea6a0c1a701f2 0x29526a1c5eb103e 0x17042e28d4587fa 0xc3c103830a9a8f)) (q (w 0x9b414882e89a93 0x31c25e42e9838a 0x353631885289a97 0x14a26a7c3b50741) (w 0xe4c45e4d5189de 0x355627785229aa7 0x85a6abc2750611 0xcec5704d59838a))))) (q (q (q (q (w 0x2ad655a86209ab7 0x19d26aec9870412 0x16743894c97992e 0x7742cb85749abf) (w 0x355e1368d569ac3 0x237230fcab50c3d 0x87255ac4370886 0x9b41534d63834e)) (q (w 0x359e2c785c09acb 0xc2a6b4ccf1061d 0x237a6b5ca5704b2 0x17d43fb4abd957a) (w 0x182c33b4d6d8ff6 0x35c61c9888e9adf 0x16926b9c4e71129 0x79c2bd4d7587fe))) (q (q (w 0x330e3168cc29aef 0x35e631684eb0a49 0xcbc1968d591a61 0xe042818b969af7) (w 0x79c6ac4d7d8a02 0x3606170836a9aff 0x35d633b8d750cf1 0x129c2f74d8384ee)) (q (w 0x34440d5821a9b0b 0x36260ce8cac9b0f 0x362e043808302e1 0x86a6c6c0870429) (w 0x33c46c7c0230052 0x1a0415282a11b23 0x36564e9867a9b27 0x2c4a6cbc1dd175d)))) (q (q (q (w 0x2c4e3288653077e 0x188c23f837f16ad 0x4ac25c4b579626 0xdf422c4d9987be) (w 0xe0c22a445788ae 0x366e21a84e088b3 0x356410d805503e5 0x16da6cec1c50306)) (q (w 0xd40874d9f8a5a 0x368e19983649b43 0x2f7e2c78bdf1515 0x2ebc6d2c515042d) (w 0x8625d7c5c1040e 0xcdc33b4da780ea 0x15342e24da98c32 0x36b616a887c9b57))) (q (q (w 0x12da6d7c4530711 0xff42b94db1825a 0x1a1c2bf8a6e9b67 0xefc1d9893094df) (w 0x36de2a485229b6b 0x10926dcc4bf0cf5 0xb444f24dbb87b2 0x1a2434789189b7b)) (q (w 0x370616882a09b7f 0x253e273894f0fad 0x21f26e1c3bb0ab1 0xb341b54dc585a2) (w 0x1ac635886649b8f 0x85a6e4c34506c9 0x2fc12d4dcb80aa 0x28ba6e6c2a50542))))))) (q (q (q (q (q (q (w 0x81c10682170352 0x7a44bf4dcf8306 0x372e6e5821a92ff 0x351c328847f0349) (w 0x72410d41a58caa 0x374e31385f09ba3 0x34c26eac54d1a8d 0x375e28084f1033e)) (q (w 0xe1c28184990c9d 0x33c26ecc3810a0e 0x376e185830d03ca 0x3776171833106cd) (w 0x223a6efc1e71659 0x1ca6f0c899086a 0x18741c4407380a2 0xdf41c184988c3b))) (q (q (w 0x28862808a209bc7 0x1ad2279c50109e5 0x14403846b58902 0x169e28285a680e3) (w 0x338241ec6291079 0x5746644ce1859e 0x37960b08c2c9993 0x27e266ac02d19a9)) (q (w 0x5746ee49f98c4e 0x2ade3088ab69bbb 0x1e62635c68b18d5 0x112c68f4799801e) (w 0x29ce3428a729bcf 0x24fa6f4c6871585 0x62c6af493f8c56 0x37ae0ee82189abf)))) (q (q (q (w 0x34325ddc6851775 0x1a4c6cd4d0d82de 0x37b634a835a9b37 0x200a3b6ca270ed9) (w 0x13fc6224803870e 0x7560b581d4988b 0x2c4a5d5c3871755 0x60c6ea4b139476)) (q (w 0x254634689509bab 0x1f82582c6851609 0x1a4c5f247e186fa 0x14e627d853897cb) (w 0x3402438c68910e1 0x13ec3de4d0189b6 0x1e8e34787a28f7b 0x2caa5e4c6911791))) (q (q (w 0x1c07f4b2b8d22 0x189c66d40fd81fa 0x14be349852e81ff 0x1c4a5f9c68d17e5) (w 0x2c67b47138316 0x1f8626d87e099b7 0x1f325d4c15f1751 0x136c0bc47cd8d12)) (q (w 0x2f763458bdc82f3 0x1692556c68b1559 0x1adc0404cf78412 0x229c6994def8d3a) (w 0x207c31285ea9a67 0x37ce0d38c649be3 0x37d600280070265 0x12da326c64d0b81))))) (q (q (q (q (w 0x13bc5c74df7897e 0x11525c7c9310c5a 0x139c2874df987fa 0x37f61ec8d009bf7) (w 0x1466016851919ad 0xd926ffcd31169d 0x380e1638e018682 0x10dc3fd4e059a62)) (q (w 0x10dc4154e0791c6 0x8240f94e098fbe 0x38362b7805d1c17 0x382e10b8dcb1c15) (w 0x34c4707c2c706c9 0xb341638d309c23 0x38561be8a549c27 0x1d470bc1910435))) (q (q (w 0x14ac70585c09c33 0xb1c5a74e1b8322 0x14142e04e1d859a 0xe4c4824e1f8a06) (w 0x66c5174e2191c6 0x18bc68d4e238352 0x1c01182a5053e 0x385670a85569a37)) (q (w 0x38963b489d71bd1 0x389e31581a91625 0x94469e81db02fd 0x17434c41db848a) (w 0x18ac71382a49c53 0x38b602c8bb49c57 0x156629183b50ab1 0x1c0e36687030585)))) (q (q (q (w 0x38be482852d1231 0x109a438c5f510e1 0x1740f64e3189b6 0x14f20f6c5750ae6) (w 0x9cc151453d983a 0x33e260ec62b0ca2 0xf644914cf98c62 0x15d469185a89c67)) (q (w 0x240429689148b53 0x38de0078cfa9c6b 0x24006800f0ec9 0x353c2944e3991ee) (w 0x141ee86988a53 0x353e0f38d3887bb 0x58a71dc1dd042d 0x22c0514e3d889e))) (q (q (w 0x390622e80c89c7f 0x390e197832d1a61 0x39162e184170ae5 0xc2a217c62b085d) (w 0x1f0c1854e47817a 0x1f0e19681891472 0x19ea724c56d0b81 0x187c1bc4e4b8b3a)) (q (w 0x34d47094e4d8b3a 0x390c1b44e1386c2 0x17d447d4e139c26 0x3492727c8f711e6) (w 0x3c3b289ad0bea 0x39467278009001a 0x5da729c1e70ae9 0x1404004800d001e)))))) (q (q (q (q (q (w 0x15940e783089cab 0x18c40d485589caf 0x396e12087989cb3 0x243a72ec00f02e1) (w 0xd9272fc9130bea 0x17d444e4e61865a 0x399617083649cc7 0x352e0978d4b0615)) (q (w 0x12f2653c08f194d 0x4643524e6789b6 0x4b425c41198236 0x39ae31785ec9cd3) (w 0xc3c18683391cb5 0x314c01482a29cdb 0x396c1514e6f849e 0x1cba0d0c0290342))) (q (q (w 0x76410b4e71978e 0x360e0c48d829ce7 0x35d469d8b990c41 0x185c23e86529733) (w 0x93c12086229ceb 0xc3c0298a9c8c47 0x2f41874e778612 0x385670a8d469cf3)) (q (w 0xa8273dc3c70979 0x11746fb4e7d8352 0xa940d18e5a9bef 0x29ca73fc6310546) (w 0x143a5afc68516be 0x38f42e24e818a5a 0x15343358dc49c7b 0x2a0420b80909b8b)))) (q (q (q (w 0x4bc5da4e838af6 0x136c1ec89a69d0b 0x3a260f38cdc9d0f 0x254e15b80e912a5) (w 0xa2a745c2e1164d 0x2740484e8d846a 0x1ac635885d09d1f 0x2c9c74582db1ca9)) (q (w 0xb2c16a8e549d17 0x3a4e19b830a9d23 0x203c006800f1001 0x361a400c80f0012) (w 0x243b74e958d02 0x3a5e475800f001a 0x1a04169819b0549 0x3a6e0ec8cde9d33))) (q (q (w 0x3a76007800902e5 0x214274fce551be1 0x235c007800d0012 0x17142cd84549d43) (w 0x90c1504ea38b82 0x5cc10b8b4e9d4b 0x3a9e1a0834502e2 0xd141a08e1f0011)) (q (w 0x387c0064ea986ca 0xd941a283411d4e 0x387c0074ea79d52 0xd941a083451d4e) (w 0x3aa633785c09d4f 0x3aae313860b0ca1 0x3aa432b84951d45 0xd946c0834702c6))))) (q (q (q (q (w 0x195a751cea70a9a 0x111c2e0866f18f6 0xd1c0b18ea30b8a 0x15341b28d81030e) (w 0x11441c44ea39d4e 0x153475483649d5b 0x313424c4ea99d4e 0x28fc71e859b0ce6)) (q (w 0x194432b86810b82 0x3a8c0b08d67068e 0xd94753854d1b02 0x85c5d34c4d9d52) (w 0x3c004817102e6 0xb6c282859d001a 0x19da5d3cc4d05c2 0x387c6984e3d8666))) (q (q (w 0xb8416d8b4f1d47 0x73c10b4b4f989a 0x19241bc4ea78322 0x2d3c1a28c4d0b82) (w 0x1a3c5c14b4f974e 0x31363478b06974f 0x862754c68f128d 0x3abe002802503e6)) (q (w 0x39c4034eb1835e 0x3cc07388049d67 0x3ade00680109d6b 0x3400780090e61) (w 0xd041b34eb991ce 0x34960078d249d77 0x222275ec44f0b89 0x1a1c3eb4ebf81e6)))) (q (q (q (w 0x3b0e079828c9d83 0x2732762c11d1935 0x9940bd49cd81e6 0x2492763c4ff036e) (w 0x18645014ec98a92 0x1a0473e4ecb95d6 0x141c281864e9cfb 0x3b3e1598b249d9b)) (q (w 0x3b461848291042d 0x3b4e16e82e51d41 0x104a735c24f1cd5 0x6245694ed58726) (w 0x3b5e2c785c295a7 0x286a6ddc4db1b75 0x67410d4ed98352 0x3b7610086649db7))) (q (q (w 0x37b276fc4c10e59 0xc944324ee18582 0x21961068d38864b 0x1ed2771c1cf0acd) (w 0x13043974ee5978e 0x3b943024ee7898a 0x131476f4ee584ca 0x3ba62e38dcc9dbf)) (q (w 0x2e6a775c1b50331 0x91c1854b9b8356 0x148c6e885589ddb 0xad415686a69ddf) (w 0x39de0f28e769de3 0x3bce2db86390cc9 0x36ea77ac0630289 0x22c6dd4ef780ea)))))))))) (q (q (q (q (q (w 0x3bee03a84269df3 0x291277ec4691529 0x1d46044eff8112 0x343e0e78d0e9813) (w 0x3c0634f86d90331 0x28a2781c1e90431 0x1e2c2b24f058106 0x3c2604682189e0f)) (q (w 0x14a2785c3d91971 0x23c10d4f0d9a22 0x23c0d3821a9e1f 0x3c4e1ec8b809e23) (w 0x12e278ac58502a9 0x1a5a687c30f1a1e 0x15045934f178242 0x36de0cf8db69e33))) (q (q (w 0x1b3c2c44f1b89de 0x263c1048d468b13 0x15fc7838ec08d9f 0x302e605867e9e3b) (w 0x3c7e2c883d50aed 0xa3a790c0350711 0x1d410d4f238322 0x3c9e76f817a9e4b)) (q (w 0x3396147807519c9 0x3ca630782db0ca5 0x137a795c0ef0d2d 0x132417d87111336) (w 0x3cb63448321023a 0x3cbe137826d06c9 0x135a798c5451acd 0x3cce2ce867b17f6)))) (q (q (q (w 0xef61e183bd0b89 0x3b3a1e1c43b1ce1 0x2fec4e94e718d22 0x3cd60128cd69d9f) (w 0x1a7a79bc4710c11 0x31ec32a46d98db2 0x3cee0c882889e73 0x19e279ec11d05f5)) (q (w 0x19e279fc26f04e6 0x19b43274f418c16 0x248c68384249e87 0x72c6b38d9c9a0f) (w 0x144c1d5853e9e8b 0xffc1c4453f8a1e 0x3c5a7a3c5c3147e 0x3d2634f8f17823e))) (q (q (w 0x1752795c0eb1e55 0x13a479bc5d11e6e 0x1a7c35386d50f6a 0x3d2e2778d208dab) (w 0x5ec27485f90ba1 0x31c12a4f4d8eea 0x3d1e23e8f469e9f 0x14a27a8c6950f95)) (q (w 0x1646804f5389de 0x15da7aac57b1502 0x18ac5c94f5783ba 0x17142cf8c6e9727) (w 0x11446d7459f8b86 0x36422cfc59f18df 0x6a467c82a11b96 0x2c4c1398b569b23))))) (q (q (q (w 0x364e6e58d929b5f 0x372c65d4f598336 0x36527adc19b1977 0x6447054f5d97f6) (w 0x18c40e58b909ebf 0x3d8601a81129723 0x2aba603c245180d 0x6442884aaf88a6)) (q (w 0x301e3178c069ec7 0x17123cbc7970b19 0x15a27b2c54308a6 0x139c7b3c9330f12) (w 0x3dae0cd8dcc9ed3 0x1702604cc090acd 0x81402f41a5834a 0x37c07183f10082))) (q (w 0x2cd409b82fd0cd2 0x113435f86af13ae 0x47419087710ed2 0x20dc2fa883a8083) (w 0x4de159882280bf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,1855553423341944936),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(21,9076838540034977226887),(27,954875282531164297),(29,574464631308560197743736389766),(32,58654781771951497856126905780153819152),(39,770203506942501000),(47,9298248970029465772060),(56,111611974123661),(57,918845935957803149),(79,6383294111765278867592),(112,576522881690107921),(122,93702598165047054264844328),(126,12215058583),(127,1121529913046163637),(140,15089733908563463725062),(155,6715317470896962609180),(179,80273610948643),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,9298249016216605442255),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(203,1324087979945549830),(204,1324114368224616454),(208,609135415000036175628993880199),(210,623997044508986248549230903468),(214,74357461319984127709397126),(215,1035927981128999046),(216,1035927981531652230),(220,262466260686382163557678661638),(221,4612231017208580898872),(234,19949416044135956002979846),(235,1342130966025822218),(237,4929100957977402469016370397888576),(240,9187577560622870315190),(241,139103993348301),(246,8707921672960638042284),(247,1053944579064430763),(248,1053937981860438154),(249,1053944578930204810),(278,11585118260682304167978),(281,16616688732438838669006218255830958086),(285,11289668611578937106450),(286,282280554095039643588122443794),(287,11289920815357093109778),(298,837769598330101906),(299,1089973376620331187),(300,1089971177462849682),(301,1089973376486105234),(309,126034796609696959604080660),(322,132506654998729),(372,1116998273120755879),(385,8965964399367460831366),(402,123617277192009961460531234),(425,9298023808193931870364),(428,11806479192865622130736),(444,1139544862318100653),(445,14794739153262386675778),(455,139104396075089),(460,12027736546106405347334),(462,8892330556458223648903),(471,1504253408134668358),(474,1108012517094400166),(478,16174882953),(481,18777373889420711876228171802628988962),(484,9187564043226314383566),(486,1486230763086635018),(487,1486246156249423882),(494,8671005664617467854987),(499,1630361895557636173),(535,1121502422369616022),(537,70374918864918),(548,1026937277300465809),(550,3547423),(555,131955422773392),(556,959381633421082768),(561,626472924476876542457211945160),(589,16644776088),(590,511805950012342414503419297276739015213122),(619,1139536064882999453),(628,194620672491619),(629,16242262243),(630,2015439),(632,15705358563),(633,16577749175),(634,136355079839911),(652,128106460790951),(654,133056142303399),(660,9076838540037661704326),(663,1657386792527913033),(668,2535600816102142132265419658395682),(669,13282160193960348811304),(670,2434149150677748454006948261855266),(671,891425031574052344718489354278),(681,1117024664621465768),(682,1080992019110232232),(683,1117020816129196200),(684,74962477695182193261084838),(686,76473745663681218561597640),(700,1504264403250921486),(706,15089733922307694616582),(708,2271899778577775211286597128749090),(709,2515288693821595256373964144181282),(710,13429788193594314162220),(719,9187564041576107057297),(720,1139531665762648237),(721,1135039063399416012),(722,1080994218401956012),(723,1135037413930541228),(724,9298240006267967209642),(765,7302553858654636807934968194523208),(767,70376865202232),(770,13724918087124272185396),(771,1540416897676902470),(772,13724936103172250435636),(782,9335156008563756302517),(783,9150688575525389566132),(784,1117027414004367540),(785,9298262511619103187123),(786,1135043461982617780),(802,136904835842265),(806,1121528814205870265),(821,623997044508990752148120076468),(831,3539072),(843,14351864145614343323654),(844,8486502186836680622214),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1896072624640409638),(853,3481969),(854,3514655),(855,3547451),(856,316950433269082905973854011442),(858,134706416558269),(860,3481873),(861,3514649),(864,3383583),(868,9187573042176412975271),(869,2351232),(870,14499591230488700059682),(871,76171514199766513991082155),(872,14794739135668052885538),(873,14499591248083033849922),(874,4125806661722910743014263376384913609589063714),(875,16309272759),(876,10884029392041627942946),(878,1067481768373346442),(880,10884029409635961733186),(881,262473513392650549699564290058),(883,193522637348943),(885,277328793864097631546246447120),(886,3186995),(889,3350835),(890,3187015),(891,3383607),(893,3449143),(896,3547447),(897,2028399433919380983149711151349784),(899,3350841),(900,3383611),(901,2744635),(905,1117025214578606253),(906,80273610948675),(912,3547457),(913,3219821),(914,22951903287),(915,307039356319737415769300418588),(916,3285329),(917,3318109),(918,14942313105852063088706),(919,15052993570294320398402),(920,1035908187906162790),(923,1089951383434608754),(924,3187019),(927,157235464585233),(928,7505387898412310108050120418091106),(929,355825057190330382),(930,3514703),(932,1080944184179867760),(933,3187027),(936,1121530463808970968),(937,1139547609687875765),(938,129207180632271),(940,12952510521),(943,13355924648406880313355),(945,702641815480746012),(946,1116972981198831736),(950,76171477328801312108347602),(951,1053922586415644778),(953,136355885326525),(956,869297544366366874),(957,9335174031210750705864),(958,128106058186921),(964,3416427),(965,3481963),(968,1089993170379989197),(969,9076883578784056942790),(971,2515296122368525333366585419956258),(972,1026919683100868776),(974,1139547611231781084),(975,4722929494952654798896),(976,11806492703664504242205),(977,66528238960720),(978,9298010295746184970396),(979,3416435),(980,3449203),(985,819754099772031030),(987,132505983910093),(989,1121528814205984976),(990,2454431560583041301546289728946210),(991,1094496770006950035),(993,70729281732942006387622062),(994,8633918497494601515146),(996,576529479028670524),(997,70373106745400),(998,563009332418404381),(999,132506990518417),(1000,16309346526),(1001,9335169527061703000269),(1002,7302553858654636807934968194465862),(1003,3473536),(1004,8670987639222433071242),(1005,11326598117525976858630),(1008,126457797533901),(1009,13208765036330985783399),(1024,810742502202212376),(1025,76473745677191467822153941),(1039,1108019114164265138),(1040,1121523315305160857),(1054,1121523315976560841),(1055,9335174032858675609781),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,8590385178),(1064,927821796849270862),(1066,7822338331537795268742),(1068,9335151511563212128460),(1070,16711925943),(1072,15090724718074006716426),(1074,1067455927769473194),(1076,9187573055923462799573),(1078,1135006073687965820),(1080,563016481592803357),(1082,1139547609687883957),(1084,1712256),(1086,1121523865061097655),(1087,116009685147786),(1091,1135007172125237302),(1165,1107986675685277831),(1166,196819561537603),(1167,196819561537571),(1168,125359158403281),(1169,999912930287362190),(1170,9187586561773535764649),(1171,2629919),(1172,70373106745392),(1173,8191286726563405881489),(1174,3449209),(1175,3088705),(1176,1094503917638443206),(1177,3408000),(1178,999914579554689163),(1179,576527280542187576),(1180,1693419988130340967),(1181,2892063),(1182,3383424),(1183,1121530462130938039),(1184,1504264404861575242),(1185,846779546028163211),(1186,1139544861915447469),(1187,1048656),(1188,1080990364070625361),(1189,2028448957264014187371642338213922),(1190,3481959),(1191,4722884455657577693222),(1192,66528239034471),(1193,4722911475602852986905),(1194,129207381934287),(1195,1107986123713880115),(1196,116560246309013),(1197,1026940026280878283),(1198,16712098014),(1199,576522881690370096),(1200,1058448728514674830),(1201,9076626847213594812551),(1202,76473524293741835720483018),(1203,3506304),(1204,2547840),(1205,8855139778499468304443),(1206,12618572859897710559247),(1207,9076626847213796139155),(1208,1107986675684237335),(1209,226507516149825),(1210,1094477525801844870),(1211,11437526296992653131814),(1212,2028448958170856148560897942634506),(1213,1135043461982617785),(1214,14020088512500382261301),(1215,129758144094347),(1216,1085496714558021771),(1217,157233853964302),(1218,837771247731761298),(1219,139104596893867),(1220,2629947),(1221,4611978784842518511658),(1222,1139543212648366288),(1223,136905372827879),(1224,9076843046387410460847),(1225,1139543212648317130),(1226,7121285487298574753916),(1227,3121505),(1228,9187586568372283441353),(1229,3514721),(1230,2892097),(1231,3481935),(1232,576517382521610254),(1233,105563317870616),(1234,157788509274192),(1235,8486502187386772472008),(1236,3416379),(1237,2580767),(1238,1134987379708313724),(1239,576493741612089370),(1240,3440768),(1241,139101174341792),(1242,139102114128026),(1243,127005875364010),(1244,9150404751430072582169),(1245,2629943),(1246,2810167),(1247,1292563883072208918),(1248,16980418780),(1249,3449175),(1250,2810143),(1251,4697833494),(1252,3383639),(1253,252231819058167830),(1254,157783609983014),(1255,96218878427275),(1256,9076838516396282732694),(1257,139103523545288),(1258,23018995777),(1259,3416445),(1260,614054529363309102598229131288),(1261,23623245841),(1262,14315123807345938333762),(1263,999920077448102027),(1264,16980418748),(1265,1139547611231617208),(1266,106115422945453),(1267,1108019114365698226),(1268,135256239546546),(1269,1139516821147631770),(1270,846779546229497995),(1271,129205167055014),(1272,1062978718233223343),(1273,8590508087),(1274,18136064262251954405949466),(1275,18136064257745605194104854),(1276,1139547611231699122),(1277,1044962120432017583),(1278,3383631),(1279,62127709175822),(1280,9298280537558256320614),(1281,16644571265),(1282,1139547611231748312),(1283,2744607),(1284,1292577078822617102),(1285,9076883578782177681577),(1286,136351656714294),(1287,4697825294),(1288,1012671525831125987456742391842),(1289,134704738697353),(1290,1134992872366907451),(1291,8486340029205837258813),(1292,8929061886975671803965),(1293,130303873360038),(1294,13208413754460270542886),(1295,1058448728716075162),(1296,16712130787),(1297,7563885732483294199948),(1298,136354877939814),(1299,135256239546578),(1300,102816082411659),(1301,113812004266123),(1302,9334975834338937225364),(1303,9150670557827942875304),(1304,100617059377294),(1305,1035930179346415643),(1306,8590114830),(1307,16644964481),(1308,869297544702107818),(1309,136905708314808),(1310,9076640358562769608851),(1311,16175014089),(1312,129206173802669),(1313,999920074092601427),(1314,8523395675534191083655),(1315,3383667),(1316,134705946730703),(1317,9298244509315087302825),(1318,1116998273120780461),(1319,8634076141075893010570),(1320,3039543),(1321,999912930018443345),(1322,1135037413930401964),(1323,102816753819802),(1324,2028448957264014187361744988487686),(1325,2028404384168011861222355525255174),(1326,13872528070710057934904),(1327,977373487780929670),(1328,9150639008432972570679),(1329,828762947891413043),(1330,13651153631026661179442),(1331,34758831188952051322503190),(1332,1116976274834137143),(1333,76169447916704787735085212),(1334,9298028310144627318940),(1335,563012083009781840),(1336,1085492868750647503),(1337,14020088512500852293692),(1338,626472924366164552817562976456),(1339,16242229475),(1340,576527276448301081),(1341,129207784136843),(1342,1058467972115906702),(1343,1085497266394464400),(1344,129207784038539),(1345,1139543212648317098),(1346,4722911475603524255800),(1347,129205167054990),(1348,96723400612533925896003640),(1349,1139544862318485724),(1350,1094498968359362743),(1351,9335079444071958790344),(1352,7084382990303103352984),(1353,139102986403957),(1354,999920077649698963),(1355,1094503917571096746),(1356,139104060407989),(1357,1085495065290580110),(1358,103915594293390),(1359,1139531663749259406),(1360,788221204657979531),(1361,11585073225236054728730),(1362,8671005664617535496397),(1363,134706416476306),(1364,106115490046121),(1365,76473524235187892665254042),(1366,562985691509047338),(1367,1085497268072161425),(1368,1630433364417462346),(1369,9335174027361922941128),(1370,131955220422673),(1371,139104530301141),(1372,886440332837500368822245015622),(1373,15090724718074006839310),(1374,9298248997517256466510),(1375,1139544860908855483),(1376,8486398591398652985478),(1377,114852675792884724251983932),(1378,102816283836459),(1379,9150449786876590481433),(1380,3449191),(1381,7084252354570109820987),(1382,1026942225639637192),(1383,886434588447027815095504207910),(1384,106114483224733),(1385,1116998273120706712),(1386,19194405007),(1387,8634112159971199967296),(1388,8412715207792929251482),(1389,23622975553),(1390,12953493664),(1391,1121523315976634537),(1392,8929070911221921120426),(1393,1094477526070542490),(1394,139104060407869),(1395,139104060383445),(1396,999920078119674058),(1397,16913006721),(1398,27649900636),(1399,252231819058159630),(1400,1094477526070509718),(1401,1139539913240846490),(1402,129206576603334),(1403,1121531563521802409),(1404,122059885224090),(1405,19193348121),(1406,123616539322239865447612450),(1407,9076626847213997441171),(1408,4611978784842115661838),(1409,70376865300536),(1410,68727597850680),(1411,1048668),(1412,1108012515953549478),(1413,1292566082363932698),(1414,270248416054059033),(1415,8634076146573720010956),(1416,30790016974862),(1417,75264709168105197135134887),(1418,1441220604597829661),(1419,7505387856700126030729720984199195),(1420,1693488165703123065),(1421,13356005721448725102666),(1422,136905372786896),(1423,19193585690),(1424,70374113460246),(1425,869298094524833945),(1426,70373106712624),(1427,1121530463204991160),(1428,16174940265),(1429,13873037025297109098521),(1430,134702725243050),(1431,70374113099798),(1432,70374113099790),(1433,70374045990929),(1434,157234122432534),(1435,4697833497),(1436,999913480378343563),(1437,12619041175976452669512),(1438,9076897096180008706231),(1439,3514711),(1440,129207784259723),(1441,193522637070409),(1442,1094500067938238664),(1443,576491542320398358),(1444,576496490391142429),(1445,576504187979350030),(1446,8590147606),(1447,139104932995265),(1448,70374045958161),(1449,13208413754460270772294),(1450,4698071066),(1451,41875732796355807458372374231394975911),(1452,1810560),(1453,1139547061341741273),(1454,136905372786769),(1455,563016481593065532),(1456,576529479565672508),(1457,11745214507),(1458,9597616150),(1459,8590508054),(1460,70375657037846),(1461,8590958621),(1462,576529479565672540),(1463,70375657037879),(1464,9076748444953826705555),(1465,576527280541982745),(1466,9076838516395678572694),(1467,19194306586),(1468,106115154313369),(1469,869297544769020057),(1470,576493191252230170),(1471,999912930286379079),(1472,999913480378728583),(1473,8590688336),(1474,14026801244),(1475,145657470096019569166547312004427082432546),(1476,616568497505077240885111349426),(1477,8191291231258517962807),(1478,12953321529),(1479,8966176093294126809288),(1480,1040455771153162409),(1481,1121529913046130869),(1482,170428060852274),(1483,9076843046387410649288),(1484,626472622208523650349258932396),(1485,9076838540037728886919),(1486,576527280340738104),(1487,1486230763086635051),(1488,122060555894867),(1489,122060555313179),(1490,16711999710),(1491,8120926288),(1492,106115422724241),(1493,1139532765811146906),(1494,9298240006267967611082),(1495,72846488553457117394493613),(1496,9298240006267967496396),(1497,8412715211641354518682),(1498,96218677207186),(1499,28790374422),(1500,103912439291960),(1501,1441220608355999797),(1502,15503966391),(1503,2271899778577775247328590166507564),(1504,157235464552465),(1505,2271889873848535090615370251567138),(1506,106115221364881),(1507,123616834470152191827386402),(1508,10589516580176808910873),(1509,106115422855328),(1510,13208413748962376736809),(1511,8590139406),(1512,1139516821147631786),(1513,122060556288027),(1514,19193585678),(1515,122060555313227),(1516,846851940368483134197918646294),(1517,19194404919),(1518,68723839295536),(1519,1139543212648267957),(1520,9335169527061367455956),(1521,103366642786331),(1522,7584055375),(1523,106115489833105),(1524,931039717589282765553613455432),(1525,16644776141),(1526,9335169527061367455961),(1527,76473450479740094357561544),(1528,16175169617),(1529,114852565094406983399596124),(1530,13429734148749316948029),(1531,132505110683753),(1532,132506990485703),(1533,16175169737),(1534,1139544311153000629),(1535,623996742166823858302160109778),(1536,1540414696304754695),(1537,100954161410918088182415374),(1538,931043344366755122988932989012),(1539,1139544311555612853),(1540,896335691500381770113010188303),(1541,576493741612023834),(1542,7708226811946787237148528652976173),(1543,122059347435547),(1544,8590860367),(1545,56831271429371022594806211699009929250),(1546,8590385166),(1547,132506923581645),(1548,106115221397649),(1549,100957481266335730660638790),(1550,9187523484988258820246),(1551,76473745654662473696542925),(1552,102816485294234),(1553,1058466872805515403),(1554,1108019114163978387),(1555,1139516821147566234),(1556,103366643826845),(1557,193522637447197),(1558,106114214789273),(1559,576524531696156754),(1560,1089975025887764626),(1561,8929066404872709161106),(1562,9335137998015148269772),(1563,1396214294534086678),(1564,846779545692643467),(1565,63475173277808086433841299),(1566,1089993170380030154),(1567,157235464577041),(1568,188023401234511),(1569,22952960070),(1570,297140974714950986839901093940),(1571,927843788289327131),(1572,136902150979737),(1573,8929291606847666159821),(1574,991324),(1575,70730351792729715171868810),(1576,73148646162831638923952332),(1577,1094477526137757862),(1578,9335137998015349522633),(1579,1441253594174595132),(1580,125359158263965),(1581,11806492736650255753272),(1582,579424855348621282471648526536),(1583,133055135768755),(1584,136902151209143),(1585,1139544862318362829),(1586,74357866968201516813566098),(1587,9076640358011872919699),(1588,136905372598473),(1589,1441220604597854256),(1590,1121529912375042229),(1591,1085492868750647441),(1592,103366643761309),(1593,16175136849),(1594,1026942225639629000),(1595,9076843046387410739406),(1596,8670969628123867496587),(1597,1121521666105114777),(1598,188023401209878),(1599,1085492869086216396),(1600,9187586567821520969938),(1601,9187586561773535764633),(1602,76171182131347188388020378),(1603,1139540462862180509),(1604,1139539913106366621),(1605,136905372827817),(1606,1139547611097555113),(1607,1094496768799236243),(1608,136905372590281),(1609,9187564041576107335884),(1610,851282596369686674),(1611,139104597278893),(1612,616567892931500482128722411718),(1613,157233853972505),(1614,1094478076094898330),(1615,1085481872359006368),(1616,999912930018443339),(1617,132506990731433),(1618,1094477525197996179),(1619,8523395674984099995783),(1620,1112517216568729770),(1621,1108019114164297941),(1622,96218408689799),(1623,1058449279075868826),(1624,1117020816129196199),(1625,1094503917571219669),(1626,1112517216568729742),(1627,8191286724913870004363),(1628,122060556288147),(1629,1053944579131539622),(1630,1139544860908757149),(1631,9076843046387410395305),(1632,135804250398874),(1633,614092919658015431038170742962),(1634,1094478076094881962),(1635,869298094323531929),(1636,106115020071065),(1637,1094478076094660755),(1638,76472675500278829288685715),(1639,869295895300276381),(1640,113811198886033),(1641,7121294492848293650486),(1642,1112498521582665895),(1643,1049465169229701254),(1644,609139949910719278484588380214),(1645,8929066404873044705419),(1646,127005338452137),(1647,103366643761299),(1648,869296444452053046),(1649,8523422699330979070151),(1650,93698208146201735961165839),(1651,9335079444071958773914),(1652,8892330556458291241158),(1653,1630433364417462314),(1654,12212194965348715659298),(1655,941365585442832528),(1656,98416425255046),(1657,74357904041848494076903570),(1658,114852675792886373519163437),(1659,1080994218401956011),(1660,1040432681274695830),(1661,788210208669253766),(1662,11806492703664504176669),(1663,1135039063399309484),(1664,1026934528051200142),(1665,129207784562858),(1666,135255299653752),(1667,72543740526655808182812814),(1668,1878064824006098994),(1669,11437499272096421175334),(1670,29922832695026112912244742),(1671,896335691943013594375553638498),(1672,1108012517093924999),(1673,73148203350883731512639627),(1674,133055739748498),(1675,16174096465),(1676,114852675792886373922201660),(1677,57128607994349596349423751),(1678,13651113095330943262770),(1679,1121528814205796553),(1680,9335174031210683580598),(1681,129207784546474),(1682,8929251051358054056050),(1683,15772115115),(1684,1080966175620202523),(1685,62129655578703),(1686,129207986045130),(1687,72543150073191418664124443),(1688,1026919682832433320),(1689,837768498281513018),(1690,103366643802285),(1691,842269349062525062),(1692,103366643802282),(1693,9335169527061367193780),(1694,864790096045736000),(1695,58035339234529919429312576),(1696,9076622340865188372615),(1697,76171477328801312108126386),(1698,1135037413930442924),(1699,1135039612953886892),(1700,102816283992218),(1701,999910180568653971),(1702,1040455772025577638),(1703,129205234262191),(1704,9076892588182670459046),(1705,1035933472713662528),(1706,9076892588182737838246),(1707,102816753819818),(1708,101716571013289),(1709,76473487157030168680571050),(1710,76473708765660331235451051),(1711,1139547061341700269),(1712,1139539913509036205),(1713,824254950485901447),(1714,9076631350813624942742),(1715,139104396075240),(1716,6899847980176555196550),(1717,73146948904731627220058258),(1718,9298248963432396005392),(1719,1139547611231781052),(1720,927841585709244470),(1721,8486321992267675230262),(1722,9335151511563211866284),(1723,1058470170803527855),(1724,9113745542284175786150),(1725,68915893012529461171970218),(1726,135255434240206),(1727,1058448729185837225),(1728,136902151053472),(1729,9335133493863080468661),(1730,9003105606939358675099),(1731,1108012517094187143),(1732,96218610016391),(1733,788221753809838223),(1734,788223404419457159),(1735,11745288327),(1736,1108012514275680431),(1737,1004403884255731878),(1738,1139540463399272636),(1739,1085496717980590253),(1740,1058467972987986059),(1741,193521630543951),(1742,1053944579802652841),(1743,111225898316026438285582384),(1744,65289410570967669760229521),(1745,139101174456504),(1746,1049465722005479594),(1747,11745443855),(1748,1139547610761617589),(1749,136905372598441),(1750,1121523865061089449),(1751,41875732796355807458372374231394967719),(1752,999920077649698973),(1753,1058470171273437386),(1754,1094503917571219657),(1755,9187586561224450891945),(1756,139104060145757),(1757,129206576603278),(1758,1121502422638190765),(1759,16913465473),(1760,9187586540330844307622),(1761,1117024664621293736),(1762,41875732796355807495099205003278450857),(1763,106115154387104),(1764,139101174431917),(1765,11745411211),(1766,74357866968202067710476454),(1767,74962293173675168007315629),(1768,128104850071694),(1769,1121529913046352050),(1770,1135044011470176425),(1771,8634098642579275219111),(1772,136905708314776),(1773,6936818041062713122950),(1774,1121502422637977753),(1775,1103511113872875695),(1776,1080977172481056822),(1777,14564303000),(1778,106114214731921),(1779,1121528814205788361),(1780,14020088508102268911676),(1781,129204361732238),(1782,175926223011896),(1783,193138594659002634868287946758),(1784,76171477328801312108085426),(1785,609139646203506830684535799943),(1786,102265051635847),(1787,122056126210131),(1788,1067468024477974672),(1789,13208386729564038815782),(1790,1058471270650429582),(1791,125356406571176),(1792,139101174431925),(1793,139101174423733),(1794,76472970675218251997610152),(1795,1135020365459718225),(1796,927827294809628700),(1797,1067481767030939814),(1798,130305752514731),(1799,106115490046133),(1800,68915893008023661850230952),(1801,68915893003521162271383720),(1802,623996742093045890855977975976),(1803,11745214503),(1804,11744370703),(1805,8892384588107134869543),(1806,869296445190422700),(1807,1974501),(1808,1135033563760001095),(1809,74962293209725405503021223),(1810,13023964328121953124412),(1811,75264635363083714307678375),(1812,69521425914549045226987654),(1813,75264635363083714307678358),(1814,96217670500491),(1815,9298276032309361516649),(1816,114363102445710),(1817,1058467972115931278),(1818,9150675058121249792105),(1819,564555066033151200969620537478),(1820,1116991675178483832),(1821,129204361732262),(1822,1139544861982597307),(1823,7674777876003038527624),(1824,6567734527056520831059),(1825,8412584596256037658792),(1826,8892393622247847878799),(1827,846779546229465235),(1828,1085496718383669419),(1829,1139543211641372845),(1830,76473708765689468830515373),(1831,1135043461781430389),(1832,76171477310752275358351477),(1833,1062978719843836079),(1834,124806650757288),(1835,109414723493166649204105314),(1836,74962256293718160435437736),(1837,8412557571359201657000),(1838,68915413320611904489603206),(1839,9298249016208954138736),(1840,106115422945461),(1841,9150404784419448447030),(1842,136902151209129),(1843,115462614106266),(1844,999920077112828061),(1845,1099011913835569335),(1846,68915671624569631903293594),(1847,9076892561791237152903),(1848,66524816007216),(1849,102816082665638),(1850,9335174032859011391672),(1851,842270998598623371),(1852,842270998262898835),(1853,122059884806219),(1854,8523400165938068603055),(1855,69823878640316744065187990),(1856,13208413754460270772262),(1857,71032730772026571004960902),(1858,102816082641051),(1859,1058472370229600456),(1860,1058472918575866025),(1861,75264635327080758764904620),(1862,11437499272096421175318),(1863,7711666852854114631814),(1864,1121521114201645228),(1865,1139513522210095258),(1866,1040455773703233671),(1867,1053941280395296874),(1868,8228072111824878903446),(1869,846779546028318867),(1870,8412526040113959207050),(1871,623996742277540323500534104232),(1872,927840490828922958),(1873,1085466477988249768),(1874,9076626847213997572243),(1875,11744403495),(1876,991312),(1877,1139547611231748280),(1878,8892357580805304287377),(1879,8633913992245572591751),(1880,579425458483194356601281904807),(1881,102264782405655),(1882,12215058455),(1883,564555065922452710034360025104),(1884,1035926881885814886),(1885,1139516820946329760),(1886,132506722099345),(1887,102266795671575),(1888,28455182449),(1889,170428060852262),(1890,1288061932712206361),(1891,14905496164052754554914),(1892,9187586561223779950761),(1893,134703060787329),(1894,136905708314840),(1895,1139543212715442397),(1896,6936818046562217615530),(1897,9187406391946964574286),(1898,1504258905759932430),(1899,139104396075216),(1900,1067480117562171565),(1901,96218609991815),(1902,114852675792886370364956717),(1903,14942425704639981224002),(1904,1441218405574606873),(1905,1630397080600928330),(1906,19940793260981850140194676532354359330),(1907,15053106169082238533698),(1908,74355800923858063028699251),(1909,1324114368828596230),(1910,846779546430816403),(1911,614092617278932527195276755086),(1912,123617129618052973334986786),(1913,63145794043468081231188187460934246448),(1914,56825417187140972093513867),(1915,129206576603151),(1916,1058460275534323857),(1917,999913480378695695),(1918,1094496770007195795),(1919,8523395675534191108231),(1920,252569993078367505851036745734),(1921,129204361478283),(1922,102816082436235),(1923,1914089222441812010),(1924,113811198918795),(1925,1058467972988395667),(1926,9076838540037661704335),(1927,113811198886023),(1928,113811735830663),(1929,1058467972183089287),(1930,123623216890476008258519046),(1931,14351864159359312551942),(1932,1121530463808970936),(1933,75264709163598848795730089),(1934,563012083009732650),(1935,132506923409578),(1936,8412670172893012959369),(1937,1396207697397170198),(1938,11745411087),(1939,2535548816574497813501294384840738),(1940,9187586567820849717429),(1941,14351864157160289263626),(1942,68723436568605),(1943,12953493683),(1944,1139543212648358057),(1945,9335137994164172857501),(1946,1049465169229701263),(1947,921139219441970303187357696050),(1948,75264709114055402792091801),(1949,1396207697464320050),(1950,1414163272303001629),(1951,139102986346675),(1952,1139547611231649980),(1953,76473745677189818688970968),(1954,9335137971074227364009),(1955,1085492869354692816),(1956,2028404386283927211470834052063238),(1957,9335174031210683621558),(1958,549957784193497929607120731413282958934050),(1959,950361788171845811),(1960,4362567736),(1961,74357904082392436937375878),(1962,8670996659617236861067),(1963,1062978718233125037),(1964,1004403884255731881),(1965,8633913996643820470441),(1966,1139543212715442364),(1967,1067481767030939687),(1968,65289410679054060817121425),(1969,1612380482799722566),(1970,132506654941329),(1971,576519582752784426),(1972,4722884455657577725994),(1973,609139646203511338684223185065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f52102c7db047d 0x197c320423f80f6 0x351a1f8c7b906b6 0x69c6c946bf83b2) (w 0x1f6e0f28c388ed3 0xa9a4b1c68112c5 0x3c004800d02e2 0x3af261cc6811cb6)) (q (w 0x1af40914f6d8a8a 0x82418641238d3a 0x1c927b7c20d0d7b 0x1b045764f7188ba) (w 0x3dce10d800095db 0x3dde03a8f758322 0x8160b680b30409 0xd7a7bcc1e71ba9))) (q (q (w 0x3cc4e54f7b8446 0x3dfe2cc85769efb 0x1a7a7c0c54d0349 0xd4c1874f838556) (w 0x36321a9c1e7061a 0x154432a4d8d83ce 0x3e1e106898e9f0b 0x2c827c4c4db11c5)) (q (w 0x8727c5c38d0862 0x1bec7914f8d811e 0x1d45ea4f238d8a 0x3e4670484e29f1f) (w 0x3e442648e0709c5 0x150444c4f9189be 0x10d43fa4f93912a 0x34c255acab50fd6)))) (q (q (q (w 0xefc24c4f959462 0x11f6329865108fa 0x8627cbc1d90431 0x26e44024f998106) (w 0x2b1c40449b994d2 0x1a0448d4a6994d2 0x2b1e0068e9c9237 0x3a7630c82dd0ca5)) (q (w 0x30e27cdc46f0e4d 0x1a0415182d30592 0x289e51388f29f3b 0x1af27cfc8f31a49) (w 0xcec72546bd8676 0x1fe415987e49c97 0x3e8e2a785c49f43 0x1b7602e856f0db9))) (q (q (w 0x347d2c1710541 0x1af469d4fa78012 0x27841858799049e 0x256235ec1830676) (w 0x1a5c3c74fa9890a 0x1e64563830e8f1f 0x131c261872e9f57 0x3ebe72d8f9c9f5b)) (q (w 0x37326fccdf9131d 0x13ec31e4fb18346 0x28441ad4fb389fe 0x2fec6774a119f5a) (w 0x3ed62c785771dae 0xc327dbc5410ca9 0x396c7494fb983be 0x10ac0544fbb801a))))) (q (q (q (q (w 0x3ee619c8fb89f7b 0x3ada7dfc3251dcd 0x20da75bc009001e 0xcec7d54fc18992) (w 0x9cc3cc4fab866e 0x3f1618882109f87 0x25ba7e3c54d0ca9 0x51a4b7c6810186)) (q (w 0x16827e4c4cf01ae 0x3e9a26cc34b09b2 0x5222d0c6810f32 0x3e927d3c0d50692) (w 0x12fc5ef4fa582ea 0x3f3612f89d89f97 0x3af2622c3ad1889 0x1a04786454f8a9e))) (q (q (w 0x1a041728fc69d7b 0xb7430786529e1b 0x1f3e2c887ce9f8f 0x1a547e7c2b30c85) (w 0x3f4e1c985129fa3 0x1a8a7eac2490615 0x4dc41c4fd7808a 0x223c15988e0826f)) (q (w 0x1ecc1598e389fb3 0x2400787629fb7 0x28ec7c04fdd801a 0x10c44a34f818d02) (w 0x2400787489fbf 0x1a545a44fe1801a 0x23b4467894a9693 0x8346a3494b90be)))) (q (q (q (w 0x82c0a34fe38b82 0x31c4c2434f869e 0x17aa4c2c5e90bd6 0x3f9634085e91e9e) (w 0xe227f3c20d0ae9 0x117425d45518aa2 0x3fae22f8a589fd3 0x2dd2602c5331809)) (q (w 0xd147264b758d02 0x3fbe08e81549fdb 0x24344838b4f1215 0xd141a08e549fe3) (w 0xd141a08e389fe7 0x6241a08d749feb 0x9bc13d85ea9fef 0x1a244894ff98d02))) (q (q (w 0x1e6474f4ffb8d26 0xd046634e9f8d02 0x168600785a0998f 0xa8448d80f702e1) (w 0x5f27fec6810546 0x184c6ba4fff87be 0x3cc61b50018312 0x3f864778fe0986f)) (q (w 0x20fa801c39311fd 0x2b1c5e8483f8596 0x1fbe3f78eb6a00b 0x3ade4058c4715f5) (w 0x238a803c4c91071 0x20d2804c82b0992 0x2462805c9130992 0x57c6c05007a00e)))))) (q (q (q (q (q (w 0x349674f8d24a01b 0x1e6274fcb051f3d 0x270c4b6500f9a0a 0x18f24b6c9b1146a) (w 0x26c44968b6d0b5a 0x251c215896ca023 0x404e3cc89f892db 0x3d0464b83411fe6)) (q (w 0x11cc24e4ff38c16 0x3fb60c48fec893b 0xf720f6c58f03d9 0x8c57843dd9502) (w 0x12f42f38baca02b 0x2eac62f50178972 0x4b426a8db10616 0x317e1a183649757))) (q (q (w 0x19e1a180670299 0x38e280cc15f15a1 0x12d274fc86d1d3e 0x10dc3fb501b8256) (w 0x2c14487501d91be 0x10d4804501f9226 0x38ba810c4df09c6 0x2c0c321805f0992)) (q (w 0x20c2811c9b1125a 0x407a812c05f1272 0x408e26f90072046 0x3ec60c286311f61) (w 0x24423e1c2410f85 0x35b449c5027a03e 0x35b63fc89490fea 0x371616681851b89)))) (q (q (q (w 0x20dc2648e2509bd 0x3972712c9171212 0x251272ec00d0012 0x182c5894945868a) (w 0x40a629685fe9627 0xd142cb861f1289 0x3a846088fe08c3f 0x60c2a28d46928b)) (q (w 0x266c80884dca057 0x10fc24e501192ce 0x2c1c4a887b90876 0x1276296893d1d52) (w 0x373257fc0f715fd 0x40b63158a3b16ae 0x34723ecc3d90fb1 0x347648789071cbe))) (q (q (w 0x240447e85f51a31 0x1d0268cc8ff120a 0x20dc419902f89ce 0x40c608b8a33023a) (w 0x4084819d00b160d 0x2db2810c93d0ece 0x5cc2bd50358afe 0x3f764178fdca06f)) (q (w 0x251c6b684432015 0x18d449e87b9160e 0x110c5c08010a073 0x60c53540118856) (w 0x40ee1ed8fa494d7 0x251c70384c91c11 0x110c41a503d960e 0x17d44a8503f8fbe))))) (q (q (q (q (w 0x37063158dc0a083 0x3b1a764c6291d91 0x4a47dc4ec782d2 0x29f626d8a7c8253) (w 0x3c6a6c1c2751b05 0x2d3c7f64f1b8c52 0x187e0c4861e9f73 0x346a60ec2cb1839)) (q (w 0x2fc7234d1b804a 0x367e3468d9e9c8f 0x371235ec1890d79 0x387c5174dc5969e) (w 0x14f627d853c945f 0x2efa726c1891c99 0x13f42c44bbf89fa 0x3e060c18f808b13))) (q (q (w 0x2c4a3cbc4fd0f2d 0x1a3c49b4b138c4e 0x38634980e0926f 0x167a119c16d0465) (w 0xcf45d5459f8316 0x2d5e51d8b569757 0x3cca6d7ca3b1b5d 0x387c0d24f338316)) (q (w 0x3fb63448aec834b 0x410e277862d0bd1 0x2cf2737c62f1cdd 0x18c44c84b3d8c5e) (w 0x2d0e3478b429323 0x37126c8c6311b21 0xb1c7304dc58c56 0x1e7e343879e9cc3)))) (q (q (q (w 0x3cca7a3ce1f1e8d 0x21c44d64f338696 0x411639b87630eca 0x344a823c4371da9) (w 0xdfc22c504980ae 0x236455e893888b3 0x347447f504b91ba 0x110c6b6504d9222)) (q (w 0x11dc1c18c4e9adb 0x190223bca4f08d6 0xc3a627c9111cbe 0x824563504f82ea) (w 0x40163cc9004a0a3 0x1872829c59d0b85 0x6344e986790fa6 0x3aee1638ebaa0ab))) (q (q (w 0x2cd2824c00b2091 0x267c76a505781ce 0x416e14a8308a0b3 0x41767288b031c71) (w 0x417e2ff8b051c5d 0x417615482cd20b9 0x418619f83431c71 0x31c2831c45d1b61)) (q (w 0x5c42944c718662 0x4196004800d001e 0xc0414f80dd1469 0x85c03a81f320cf) (w 0x40cd8a311b96 0x41a616683650306 0x28c410b807520cd 0x5e404850678336))))))) (q (q (q (q (q (q (w 0x79c1a88d1b02be 0x66c10d82171b96 0xd940c181850002 0x2ef48348a77059a) (w 0x41ae1268174a0d3 0x251c80f87b91ad9 0x408a80fc2a9127a 0x407c0af893d0ece)) (q (w 0x57c6b6501f8552 0x2c1c4a387b9200e 0xd9480f8911127a 0x483484eb1cb2) (w 0x408e55a8946a03f 0x41be53b906d82f2 0x41bc0af81792041 0x407e5de901f14ee))) (q (q (w 0x40862ff905f1c69 0x2bea82fd0571035 0x2d32838c8151a52 0x22c441c80e7023a) (w 0x5e445150739032 0x1ee44e4848f0726 0x22a475985f51272 0x22c445988af115a)) (q (w 0x1324808507594ee 0x3f74728886d1fc2 0x4046198832d065e 0x17d440d90571165) (w 0x40cc81289511c4a 0x34644b386ad0f72 0x40e268cc93d0f8e 0x25b268ccd1902c2)))) (q (q (q (w 0x2516400894501ce 0x34640ae833f0686 0x1f224b6c3112022 0x418468cc919200e) (w 0x2464488890b0afe 0x16a24b6c31112da 0x417a712c32f03ce 0x1ee4356902516d6)) (q (w 0x137a808c93d12ce 0x205441a84c90082 0x404442f88cf1226 0x106837809320ea) (w 0x29dc020816120d9 0x1040af906e8083 0x366c0bc88e08083 0x24f43b38911200e))) (q (q (w 0x25b4712804120c2 0x41a40008bbd14ee 0x416c3414041a03e 0x3896167836492db) (w 0x17fc29588790b89 0x21e45e7881890f3 0x34c4104821900ea 0xaa41638a2f1c3e)) (q (w 0x3894554800106ca 0x390a43ccbbd0082 0x1040008e1f20ce 0x28ba712c87906c2) (w 0x17c3324e159c2a 0x15f449e8b6b0f8e 0xe2c57a8e2080bf 0x4745978b370856))))) (q (q (q (q (w 0x20ec40d88b301ce 0x83470a8d1900be 0x29b41888a2f0afa 0x10443c83611c4a) (w 0x16f4225803a80bf 0x2b04722856f0842 0x372c68d809103e6 0x34c40cd8a31042e)) (q (w 0x17c0af833f0686 0x45de8a771c3e 0x10443c83611c4a 0x346c07b90448077) (w 0xc4410d8dcb053e 0x8642b7869880bf 0x84c53b8d028adf 0x17c0d3903d0ade))) (q (q (w 0x2ef4517820d1c2a 0xf61de803c80bf 0x8341a88f2f00bd 0x5840ae8a6d145e) (w 0x38940008bbd0076 0xee020887906c2 0xcbc15482cd1d3d 0xec56e836906d6)) (q (w 0x242c8038ac28083 0x409c3e390211232 0xc4453b8575127a 0x81c4db8207041a) (w 0xda41b583510552 0xd0c82e405f95ba 0x17c56e836906d6 0x10601d80010082)))) (q (q (q (w 0x3a8a02fd021204d 0xd466e3800115ba 0x62c1b48dcf0001 0x1b5c01d804106a2) (w 0x204482b88308077 0x415c41c40419152 0x20921dec8191162 0x32ea2b7c8b316d6)) (q (w 0x139c35848798392 0x6147b546b18bea 0x2b061908f3c94db 0x20ea561c2c7199d) (w 0x29aa667c8b31fde 0x1e92535c185059a 0x14b469547a5841a 0x34ec828896c9a33))) (q (q (w 0x27846d18e0f059a 0x38424b6c03b0666 0x25b269dcaa91abe 0xd1c1b2496d8dae) (w 0x3d6c70089449b9f 0x25b4000803b1b92 0x10fc3838fac9c23 0x247428781b70586)) (q (w 0x40a44a384df0bf2 0x139c7d989390a5a 0x3a5c7f08e391d72 0x259c4cd8fdd1f3e) (w 0x38044d88ac9125a 0x37247ad835504fe 0x38064b680010076 0x38967d680770d49)))))) (q (q (q (q (q (w 0x3844081815d1c01 0xef481480409c03 0x276c3f843bda0e2 0x38464b3899b2052) (w 0x17e44a3843d1295 0x1fd4299853514ba 0x17fc70888ff121e 0x10f64d8892d1606)) (q (w 0x10f448889db0ff1 0x25140fa83bd02be 0xb344b3899b0d5a 0x380415482c7059e) (w 0x10d476a43bd92da 0x334403a80411d6e 0x66c51886ad0e8a 0x10f60b1894512ce))) (q (q (w 0x259c21e86ad20e1 0xef430f83650682 0x373c01d896d0002 0x40a475c443d8076) (w 0xb1c1668fe11c72 0xef430f843d0552 0x32e4008443d8076 0x2ad425f83d907ba)) (q (w 0xef453b8947160e 0x2ad2008c43d02c2 0x251c0aa842b1dee 0x259c35680111a52) (w 0xef421e816102ba 0xb34698401192da 0x4636b8010877b 0x38e475c8b8d2051)))) (q (q (q (w 0x3aec4d98dc71fc2 0x20c2008c03b0022 0x391474743dd966a 0x372c68d858f1dae) (w 0xb340cd8a311eb6 0x34c41a88d3b14ee 0x357c70f8e030dae 0xec4b680110002)) (q (w 0x376a01dcbbd0023 0x251a1a8c0fb017a 0x10f64d8892d1ada 0x22b44549041115d) (w 0x66c6e549459166 0x29760418f0292db 0x230a68dc1730b51 0x22f446088c72082))) (q (q (w 0x205c2fa89389a77 0x1ee440a881b1022 0x373e1068cde9adb 0x17c49e82c11ad9) (w 0x35b636b803b1a76 0x1cdc39890411359 0x1ee4515904a9c03 0x3212708c93d1822)) (q (w 0x33c0894c8594f6 0x28741d983b71d72 0x3e5c213838b0746 0xa7c04581910336) (w 0x2b24154842b2096 0x3aa421e8c110f72 0x93449e89b100be 0x47088e0101ee))))) (q (q (q (q (w 0x418c61740cf9ada 0x2dac27384bf106a 0xede47f8907160e 0x1d2221ec1e51909) (w 0x79c2ba85a91b9e 0x397c48783b7087a 0x29dc00080cf1226 0x16c433240cf8dae)) (q (w 0x240418c8bdd0bea 0xc5449443b7920a 0x1cb4397817b178e 0x247448f895108e6) (w 0x10fc7d983b70a5a 0x2b2415f82bb0876 0x3aa458387b90f8e 0x251449e89b100be))) (q (q (w 0xede01d80cf1a76 0x19943de82011251 0xaec26284c10c7a 0x17c5af87b90f8e) (w 0x23fc467885f127a 0x244c18c890f1cbe 0x25141db803b1a76 0x3eea067c6d7019e)) (q (w 0x34fa1dbc30d0676 0x3eea21ec30f1d26 0x23620efc3b703be 0x5cc6b443b787b6) (w 0x9340b9494581ee 0x277a642c30d0616 0x10ca4efc8b7097e 0x12f425c845d097e)))) (q (q (q (w 0x2160428c788867 0x277e5838c1113bd 0x31e6066815b0219 0x21421187e3117d) (w 0x1274608842b116e 0x14b445c88b51d52 0x367a042c9b11592 0x2f1c35389290406)) (q (w 0xafc15d84730e5e 0x247448f902912a2 0x26c4564879b0a5a 0x108e49e87b91f66) (w 0x12fc21183b70971 0x3aa4583843b087e 0xede01d89df1822 0x108a3f1c1e91681))) (q (q (w 0x3aa4583843b087e 0x10d459c88d88847 0x276c3f449df8856 0x22f449e8767010a) (w 0x108c4ef8ea8810b 0x33c32c803b010a 0x16e1db805300b6 0x22dc3f4808b1461)) (q (w 0x93421e8c1113b6 0x108c49e87671096 0x10fc50840858076 0x3aa458387170442) (w 0x6cc1dbc93d1252 0xcf419d8ac71062 0x32141878e930622 0x22f44738731049a)))))))) (q (q (q (q (q (q (q (w 0x21442b88cb11ca 0x172424540858076 0x109c1c58b53087b 0x10ac45b87e90116) (w 0x12747548c1113b6 0x2cfc49e876712a2 0x26c4564891d12ce 0x247621188b90a5a)) (q (w 0xbf41158c3b142d 0x1a940aa804516fa 0x39c07888111e2e 0x117423789dd0e5e) (w 0xe2c247848b01ba 0x252446c808b084e 0x1abc215843b087e 0x2c1c60886ad167e))) (q (q (w 0x215c4b3867f1d52 0x22a445e88e51196 0x5124efc03b0156 0x277c398414582b6) (w 0x196401d8085123a 0x21602d8001019e 0x277e0f3824d061d 0x28460608b591529)) (q (w 0x284414f82a91509 0x108c3984a85849a 0x16c09784239096 0xeda5a0c0850076) (w 0x20c450b8b49044a 0x215c0428423024e 0x22a445e88e51196 0x1964000805b123a)))) (q (q (q (w 0x16e5a0803b019e 0x432042c4d5096d 0x77a1dbc11114be 0x2bc34b41df92da) (w 0x5544d789dd002e 0x34a418b8b350986 0x23b4467885f106a 0x108e45689670d5a)) (q (w 0x20540ad80350141 0x11cc1c48b030582 0x108c09a872708da 0xf5c46e8ab51686) (w 0x12e402b83db00a2 0x3aa425f842b07d6 0x23bc47688cf160e 0x77c49e8767007e))) (q (q (w 0x23bc01d88c10cb2 0x20544a2829e80a3 0x3f8415482c10336 0xc4419b833b1ea2) (w 0x40678c85049a 0x16c3a4803b1182 0xf5e0198c788143 0x1d42738b1702a9)) (q (w 0x23741ec8427120e 0x243c245838b0726 0x12dc1e3845d08d2 0x3aa425f842b1972) (w 0x259c59f86ad160e 0x1d2449987a70f12 0x23fc02880a1115a 0x146067800100b6))))) (q (q (q (q (w 0x7dc52d40a18262 0x302c15d82bf015e 0xc5c5a48f51135e 0x55400b812b106a) (w 0x22b44b38b4d0d5a 0xec460803f0142 0x16c47688cf10be 0x3f5a050c051022e)) (q (w 0x554067c17b002e 0x1ab415d82bf03ee 0x2d345a48f511816 0x49c41a831712ce) (w 0x1d24055812f115a 0x217c01d88c10142 0x45c02d88ed119e 0x16e442805180a2))) (q (q (w 0x20e2050c3150d4d 0x944612442389aa 0x2e8424548cb8c5e 0x1fe404584270716) (w 0x251c25f842b0886 0x259c59f805b160e 0x238202dc0511222 0x144488805b1822)) (q (w 0x3f3248ec13100b7 0x3d444a2c221044a 0x2bec18b8b49135e 0x259c356812b1072) (w 0x9fc48e88b1022e 0xec02888c51222 0x4bc3b2491d80b6 0x16c028891d142f)))) (q (q (q (w 0x26bc081894494bf 0xc5c8398b491ea2 0x297c09388b11072 0x244413f891d0eca) (w 0x45c01d8051118a 0x73c675405180b6 0x277c0f3904e80b7 0x251615f8f7a923b)) (q (w 0x10ac5458b191319 0x2c1c754892d097e 0x81c7264a5f9362 0x1ef20f6c1ed1506) (w 0x2eec31e86650402 0x13042fa831917ba 0x24f43e387b90e2e 0x2c664a38b0707d6))) (q (q (w 0x1c4a5a0c19b042d 0xea42884c258b26 0x24f438b8a889a77 0x250e4a18c849513) (w 0x277c48e83df1a25 0x34fe710848a990b 0x344c02b805d0431 0x2fdc332405d8016)) (q (w 0x9345624bf78c7a 0x196c48487370ace 0x1f1c3c48bf70bea 0x24f4499842b0f72) (w 0x12e41e38b07128e 0x2d644a1831100a2 0x12fc3c48d0e958b 0x2c1c499824d09ce)))))) (q (q (q (q (q (w 0x26b44828917121a 0x2b16000805d158a 0x2b165628c850001 0x3e8a687c6731d9d) (w 0x119c1f0838914e2 0x343c25b84b90fa6 0x22ec69e896d1096 0x35b670f8d0e9ad3)) (q (w 0x14ac0e48a8502f9 0x251c21585c51a62 0x2704188805d066e 0x32146b489431ada) (w 0x46af8943066e 0x176028803b158a 0x1174617850b0915 0x2c1c31e84bf096e))) (q (q (w 0x2cfc49e87b90bea 0x230c46388bd12ce 0x1a9c76e89288a17 0x5bc1b98ee7064a) (w 0x12dc1d6845d185e 0xaec15f863d1f66 0x2c143dc87c7097e 0x17d449e8b07128e)) (q (w 0x64469d8ede950b 0x73c0e8821702f6 0x196c31c83c70ace 0xd6c5fb84b9057e) (w 0x1e2425f842b1776 0x1c5c3dc87c71592 0x26c44998b07128e 0x218c4848319127a)))) (q (q (q (w 0x22bc48088f111a2 0xafc3cb465b950a 0x17e417881d106b6 0x30bc2ea85690ac6) (w 0x12dc25c845d078e 0x1ea43c484bf07d6 0x2c1c4a384e70e2e 0x243449e89b11266)) (q (w 0x241443589171166 0x31e232dc5ab0cb6 0x407406084671e42 0xaa41ef83d90e6e) (w 0xd6c25b84b9102e 0x1c5c25f88371dc2 0x24f4583894716d6 0x2a14457831911e6))) (q (q (w 0x142c32d8a77182e 0x11741ec8d3e950b 0x2cfc25f84b70972 0x196c5428967160e) (w 0x31c5b8450b8a16 0x17428580008cb7 0x532285c03b00a2 0x3a5c542d0310692)) (q (w 0x2d0405d815500e2 0x7cc3b780750116 0x22ac46d83db084e 0x12e425b8393205e) (w 0x11b44ee476f8716 0x2c01f846b0d2e 0x1d478a8734958b 0xf8420284271676))))) (q (q (q (q (w 0x215c45480ed158a 0x122c00f838b06da 0x3a562c45d091a 0x2d040aa8071150a) (w 0x7cc03a808b0176 0x237c1ed84270e6e 0x2b141c9876f115e 0x1174245838b0752)) (q (w 0x12dc25c87d31382 0x12fc21583eb1f66 0x1ab459f87a90f12 0x297c58389470f72) (w 0x24f44b389b11266 0x144000850b1abe 0x474393405d80ba 0x1dbe6a988b68a17))) (q (q (w 0x21c202ec6d700b9 0x1cdc4d6884b0656 0x4b409781310ec6 0x231c26488268ec7) (w 0x40f42158b3894bf 0x4ac0008f99128e 0x59c58c405980b2 0x26b442587150e62)) (q (w 0x2fda0b3c8470e6e 0x8f403a8ccf0bea 0x6f40e781f70432 0x24a4605835b04be) (w 0x10ac7d98a15135e 0x1ee43e386ad14be 0x15bc58389470e2e 0x49c000893d12ce)))) (q (q (q (w 0x9fc02c81670156 0x14401d8763022e 0x7dc11e405980ba 0x15be15f86ea82cf) (w 0x5d40b882a9053d 0x2c1c06e84bf1512 0x4bc098884b169a 0x16402e81170076)) (q (w 0x1d8e2448c2e8e2b 0x45c59c8b7719f5 0x17146588e0a908f 0x211c628837f0b86) (w 0x1ab421587d30002 0x2c1c4b38947097e 0x1c5402c805100ba 0x297e1b88f9a908f))) (q (q (w 0x7cc542cb770431 0x259c35680011abe 0x17408b88470016 0x211e38a805900a2) (w 0x2f7c33d81270699 0x15cc38984a902e6 0x211c2c78a8314f6 0xec53b80590e2a)) (q (w 0x16636b805d00a2 0x17606180c50be1 0x3f2405280351d59 0x3e640318083009e) (w 0x1c562308fea814b 0x1c441ad895705f5 0x4c468948478e3e 0xe0c62549578016))))))) (q (q (q (q (q (q (w 0x2b1628185c494f7 0x15d258ccb911f61 0xf6c4ab4b399a4e 0x5dc0bf8d1a92af) (w 0x2dde1958de896e3 0x194c57b8a910bd5 0x15fc2b34a918c4e 0x2fde5628c929723)) (q (w 0x2b825bbcb771131 0x330c2f64c4b8c4e 0x32c61548656990b 0x34b2532cba114c9) (w 0x29a44454ba18a02 0x1a34342891294d3 0x344e70585c29987 0x346e34286871221))) (q (q (w 0x34b644980e5101d 0x1cfa69dc07b0ff5 0x1eda69fc437134a 0x15346d643fb87f6) (w 0x35a612e86248f6f 0x36b615a81930519 0x3952661ccc31231 0x5746648ad1185a)) (q (w 0x38064df81529b9f 0x1a7a708c58f17f5 0x1a544604e8f8576 0x1a3c4704e9f8d26) (w 0x3ab63478e389d47 0x3a2a4b5c96b1181 0x3b3e2788e8b8a92 0x1e62661cd1b1985)))) (q (q (q (w 0xc0a76ec24903b2 0x3b7418543038fb6 0x6ac6564edd861a 0x3bde34488e29dc3) (w 0x25d409281730611 0x32181c7db0606 0xb7c5bd41298252 0xd6c1888d388fb7)) (q (w 0x3c562c78d949e07 0x2f9a790ce552025 0x2af44704f6b868e 0x396c6ab82a2957b) (w 0x35641524c399872 0x358a61ccc390336 0x2d3c48b4d638046 0x1a4c344890f1ef7))) (q (q (w 0x3e8e03a8f729f37 0x1d47d8c2190001 0x24962a689249f77 0x24027e4c2170001) (w 0x27042314fcd8726 0x118e313860b1332 0x223a4ccc9c50921 0x2c4444a4fd79622)) (q (w 0x3fae58888049fbb 0x6ba794c6271e51 0x401e10b8219004a 0x24410d50118002) (w 0x34c2809c1af1b96 0x86280fc2e105b6 0x2b8279ac2171e6a 0x40866d1833305b6))))) (q (q (q (q (w 0x368c19989e1203d 0x40be0c8853ea04b 0x408681081d92049 0x85c29481dd09d5) (w 0x249c0aa50259dc2 0x16e267ec11d19fa 0x1d9c3cd84e107de 0x281c2bc443b8876)) (q (w 0x40ce107814ca063 0x1044773804b0d49 0x2c07d503989c2 0x2d452c40fb800a) (w 0x185c3a84a5988de 0x4140568152a08b 0xb647cf40ad81be 0x412e1b580df85be))) (q (q (w 0x2a2827c42111bd 0x562087c10f1242 0x2c716505b8d96 0x51c08580a89c5b) (w 0xb247cf40a980d6 0xee41d98af48217 0x243c7bd89148767 0x1a4c34786891186)) (q (w 0x1b043b38b2f15b6 0x3e6c48a4f7b82a6 0x7fc3534f9b8d1e 0x417e52b82eca0bb) (w 0x39e2830c0831f2d 0xa4473b4e79849a 0x3045274e779b96 0xa6410b5063825e)))) (q (q (q (w 0x41a602c88c4a0cf 0xa8c0d3824d02e1 0x6a46a6506d854a 0x1a0416482a2a0df) (w 0x5664cc8158a0e7 0x41d674f8f191405 0x22f42e084e719d5 0x22fc27581f11b6e)) (q (w 0x15340e786811186 0x3a7c45d8f5c83e3 0x24843294ceb95d6 0x1a0413d82751532) (w 0x3a7c6458a02a0ef 0x41ee79a8000a0f3 0x3e1c2e0820704fe 0x41f66758a031d3e))) (q (q (w 0x2fec45d89d30ce9 0x3b5283fcaeb1d3e 0x139c287877f0e8a 0x3ed40c88fbb117e) (w 0x29c44618dcd116e 0x185c305864918de 0x14ac83e888b20fe 0xcec7c385c1117a)) (q (w 0x10ac74f8681040e 0x2bac45d8ceb20ee 0x41e469e477f9406 0x2bac50190770efe) (w 0x2a623bfcceb1176 0x414c2a68d3d13a6 0x3a7c3bf85bf1a3e 0x1dfe5758a031176)))))) (q (q (q (q (q (w 0x33ae22984511565 0x283a3bfc6950efd 0x274c33c4fb59f46 0x8d408e8f7ca0ef) (w 0x17b445088c320f3 0x128c24f88270616 0x19e434a868109aa 0x222c13682a915d6)) (q (w 0x9d434a8a030596 0x47459b507d9d96 0x228441384db0ede 0x11f433c87530692) (w 0x194c83a8c7b1012 0x280c3408ecb20fa 0x1dfc74f859b0a0a 0x354a83ac69515d6))) (q (q (w 0x41f6340838b0a42 0x382c6db8191159d 0x22fc50186810002 0x167483a8d3d0b1e) (w 0x1a543bf8aeb1d3e 0x86466d81f0959f 0x1e2c56788731462 0x45c03a8757129a)) (q (w 0x41f459b8a0f091e 0x15342c788c309d6 0x2bac2ce90751a7a 0x22dc5018e9f0efe) (w 0x7c634a80e709b6 0x3ed41c585271aa5 0x22dc0f88eab038a 0x34f42a6868109b6)))) (q (q (q (w 0x1dfc575859d20ea 0x7c634a8a031d3e 0x2022293cc7b1e19 0x41d469e852703e2) (w 0x3a7c34a859d0b36 0x280c575877f0a0a 0x1dfe13a867883e3 0x2c7a3c7c78f0b19)) (q (w 0x36de3888acf8d5a 0x1bfc4cf8b3f17b1 0x3dd41474bd98dfa 0x3dd654380009e1b) (w 0x3600680091c6d 0x28245e04e379bd6 0x1a5469e4a0980f6 0x16743278ecb1f6b))) (q (q (w 0x3b2e5758de70a96 0x6340c3818b1f69 0x140468e28a0eb 0x22f20f7c1ef03e6) (w 0xb745634e298d2a 0x1eec552507d85ca 0x2a966f38a710712 0x283fc695117d)) (q (w 0x355c57050819ab2 0x421613a8fb4a107 0x222a843caeb20a6 0x189c2f650898d2a) (w 0x8d4456508b8c16 0x36de6db8aa2a11b 0x2bdc3298c972109 0x2bac30b84cd0cf2))))) (q (q (q (q (w 0x379c2a58f42a10b 0x3b2a7a1cecd13a6 0x30f41e883891b56 0x7c45388f4308c6) (w 0x3a7c8428ecd15d6 0x3b2e742800088c7 0x36740004f43860a 0x7c47a18bb2a10b)) (q (w 0x12c406c84869767 0x119c61840d9825e 0x86c06c8ce70f8a 0x2eac4ab8bb3082e) (w 0x3ed417281c5210a 0x7c42de865704ea 0x19e423186270c56 0xe0c1bf8ab3192e))) (q (q (w 0x280c30b8a8b20ea 0x41ea06ccaeb1d3e 0x3ed432b875303de 0x2a2c06c8dab210e) (w 0x7c430b8679192e 0x280c23186290c56 0x230a06ccaeb1d3e 0x31a41c444b18d2a)) (q (w 0x36461e8a7107a2 0x280c231862703e2 0x274a06cce9f20ea 0x3a7c83a80d91922) (w 0x3a7a06ccaeb1406 0x2172231c0d9147e 0x2ed4000495783e2 0x18ac75a81529767)))) (q (q (q (w 0x7c463d8ce7022e 0x41d41c48aeb08ea 0x1a0c06c846307a2 0x189c6554c9183e2) (w 0x1e242b184e70962 0x13c47148c910d86 0xf1c0f88c9920fe 0x15f423a847f07b2)) (q (w 0xf4483a838915ce 0x280c57580d908c6 0x87610e80008963 0x280c63d8b371345) (w 0x339c08b84b10716 0x7c483a838908ea 0xf44575846301b2 0x157423544b19d3e))) (q (q (w 0x274c5478cb908ea 0x2bac23180d903e2 0x280c74f90750962 0x118e046800081b3) (w 0x274a258c6270bd1 0x1a5445b455d98d2 0x7443c749a381b2 0x307c62e478f83a6)) (q (w 0x2bac0f88a3f13a6 0x41d474f8a0301b2 0x3174322898c98bb 0x3a7c5018aeb03e2) (w 0x182c3368c508c8b 0x114461a8b0e98bb 0x11d40f880d91242 0x41d474f864518de))))))))) (q (q (q (q (q (q (q (q (w 0x191c6314c9195d6 0x324422a83fd0b82 0x41d432289210772 0x3645758a031d3e) (w 0x17b42798c848c8b 0x7f417e46478bde 0x26e45344c638406 0x28260798a0894d3)) (q (w 0x32162cd858f161d 0x3b0a648c6950fd1 0x2f642de86171962 0x3cc2158ceb18de) (w 0x34c43a98eae97b3 0x171476b854d19ae 0x38a40c8839317b2 0x18a454f821b2112))) (q (q (w 0x324483a80750c56 0x1914501800100f6 0x1a0c74f81f115d6 0x31bc6344a9f83e2) (w 0x324454f84cd13a6 0x3a7c575907500f6 0x41d42ae4a9f9406 0x15765758a031d3e)) (q (w 0x38a4504c3931411 0x280c31586292112 0x3a7c2a585c097b3 0x2f64327866d1406) (w 0x157421584531922 0x133483a83890a96 0x280c74f864509a2 0x255c501445395d6)))) (q (q (q (w 0x1d443058aa68abb 0xf1c7148cb90966 0x1b1c4cf84111daa 0x10ac2ae908917aa) (w 0x280c74f864503e2 0x255e2298aeb153e 0x1eec4c6859b18b9 0x26363a890450a82)) (q (w 0x267c2488bd70829 0x3cc36286c71386 0x15748444bd797aa 0x2634714839317ae) (w 0x3a7c32280d912ae 0x114c0f88a9f1406 0x167464340d995d6 0x2b7c64684ea83e3))) (q (q (w 0x268a229c54d140a 0x16744c740d981b2 0x1d4430c84531d42 0x114c5388b1c88a7) (w 0x114e3a890450a0e 0x1534562859d1bfd 0x41da2aec5c30b8a 0x157430c865304ea)) (q (w 0x157656285c50a96 0x2aca322c0d91469 0x41ec32b49579bce 0x243a9827503e6) (w 0x36ac33c858f158a 0x121a4c6c59d0c2e 0x268e13c818108ce 0x1d44d18c150f65))))) (q (q (q (q (w 0x36ac4c683a3084e 0x274c1ed86170cf2 0x1a0406c89a70712 0x1f844ab859d0c56) (w 0x114c6348ac50aba 0x15765b2821a8747 0x10ac4abc0d9128d 0x18ac41f43a38746)) (q (w 0xaa45dc8378907f 0x20fc750862b0ca6 0x1e84415498d8f6e 0x280e49e87171e66) (w 0x2a7e19d8d3510ed 0x20fc7508a031146 0x81c33d4a038f6e 0xfee2ce8a8307f6))) (q (q (w 0x2b24341902f1b25 0x236c27389b110ee 0x152c3c3838907f6 0xaf415c887d0d4e) (w 0x16ac31a8a030552 0x236446b884f11aa 0x237c30b81f50c56 0x22dc4c6860b14ee)) (q (w 0x1edc41f8ea101b2 0x373215ec4530746 0x26c4564850f0322 0x26c2501c8df09ce) (w 0x280a575c5d10f52 0xe241fd88db153e 0xb5c43e852b0a96 0x236446b82bd1016)))) (q (q (q (w 0x1edc41f8ea10c56 0x26343058a770c2e 0xe8c06c8453116e 0x14342448b46857b) (w 0x193c329852b0552 0x19d21fdc9b11592 0xc5c62b464f990a 0x13542a5882b0cae)) (q (w 0xfec340864f13a6 0x17442ea85f308ba 0x1ea446c88d7046a 0x223c49e87171362) (w 0xe8c22982bd116e 0x31cc5c143fb81b2 0x36425f89d30a96 0x1d02327c3a311ae))) (q (q (w 0x26c43d4864f17b6 0x259c35689330f12 0x237c15e888f01b2 0x3a823a0c3a30d02) (w 0x1ede33d833b1916 0x1edc2be866f1cad 0xfec45189330f12 0x17cc2e8822b0c32)) (q (w 0x237c06c89b10f52 0x2e1468f47b78746 0x36446b89d3107f 0x1edc33684bf0746) (w 0x3c0c02d86768f6f 0xaa443b835b0622 0x228c3a087b70ca6 0x24cc3c488df07f6)))))) (q (q (q (q (q (w 0xe8c45b893d0e2e 0xcec12a405b81b2 0x3a7476980c706f2 0x189c54885e90bd6) (w 0xe8c15e89e30c16 0x237c273805a857b 0x23642ad84f1057a 0x2a2a02dc4530746)) (q (w 0xe8c02d88db0c9e 0xfd441f8388857b 0xde646b80d9097e 0x19ec1038c8d1d41) (w 0xaf430c861706f2 0x236c2c78a830ae6 0xd6a15ec3a300b6 0x278c6b782a90622))) (q (q (w 0x236c2c782bd14ee 0x22dc49e871700b6 0x16e06c84530746 0x215ec19f0001) (w 0x79c78143798336 0x2e5c1d8852087f7 0x14860ee8ac688a7 0x22da327c3910a19)) (q (w 0x3af410d47419fb2 0x20fe59f84908f6f 0x243bc1d90001 0xa4432a498d9d36) (w 0x280e3408547076a 0x17b2548cd091265 0x1a0454fc27b04de 0x2e5e0ee8fe6970b)))) (q (q (q (w 0x15a25dccdcb0121 0x1ff25ebc16b02de 0x35ec1b54bd9987e 0x25edc1e71a72) (w 0x30fe1aa80d907f6 0x29a62bc3d91ccd 0x31e262ec0870062 0x390a634c0330396)) (q (w 0x8043344c87985a 0x32362a285c49917 0x36a648c0cd028d 0xcbc69c44838906) (w 0x9c1d04c9983b2 0x15fc3438b608743 0xc2c25685f096c3 0x353a655c2491ff2))) (q (q (w 0x2c4c10b4cb1841a 0x6c601281b099af 0x338a684cc7b13c5 0x1124212842707a2) (w 0x35ee063825899c7 0x2f2a6f3c44309c1 0x420a6ffc99502c2 0x9843504d5d9aba)) (q (w 0x16541ea89f084c3 0x1e4626d87908d43 0x35d24f8c1ab1f19 0x149230cc1890c32) (w 0x38a610d85c50832 0x10a272bc1e71505 0x7045e14e678a3e 0x14941d883a09787))))) (q (q (q (q (w 0x15140cf8c8d0436 0x17044328d468743 0x2196140853e8763 0xec274dc6cb02a9) (w 0xb641b243b18d7e 0xce419a8d308d7f 0x3a7e5a988bc9d3b 0x11400b81d114b5)) (q (w 0x1ab45a6815505fa 0x3b4e49989a912ce 0x2e0a595c7b91655 0x24a2781c6890992) (w 0x99c52d4f8d844e 0x4140df801503fe 0x55c083835f015a 0x2b618c87c8802b))) (q (q (w 0x3a3a082c5f516d9 0xd741ad821f0446 0x6fe31889d0820f 0x794133c12f0e91) (w 0x1f260d389431a72 0x1f2419b833b1fc1 0x117461743378336 0x241c3a484e70192)) (q (w 0x23fc1878a1f03ca 0x253c3b18b4c8f93 0xc142d4890709ce 0x243c72f87c9022e) (w 0x18ac31784f31222 0xcb413c82a301b2 0x23bc72d8fe104ea 0xcdc0d3819b0322)))) (q (q (q (w 0x3a1213cc1a911fe 0x41323b1c279040e 0xaa4151822b1b5e 0x19fc3d4872106b6) (w 0xc3a3e4c3111362 0x15d43e4829b8536 0x23043b18ae314ee 0xcbc106820701b2)) (q (w 0x9e619b81a904f2 0xcde13c81a71285 0xcdc06181310e91 0xb446614763834e) (w 0x1d8c18447c981b2 0x99a3b1c27903b2 0x23bc3b18e5b13da 0x69c19b82790336))) (q (q (w 0x79413cc21704cf 0x36419987c8866f 0xb341978fe08ec7 0x32641de47c984ea) (w 0xa5434143bd9b26 0xef401d8cc31b46 0x10bc47782670482 0x1ea482643bd84ce)) (q (w 0x85c18089b11732 0x10be0c1822b13de 0x18ac2178e731fc1 0x99c5788cf920da) (w 0xef406c83370482 0x9a41f48796885f 0x15942b486590ba2 0x87c68e84e706b6))))))) (q (q (q (q (q (q (w 0x23fc3d487210f16 0x26c433f87d7164a 0x13ac72d8d110366 0x73c0f381d9120e) (w 0x86c04387f504f2 0x8ac48788ef10be 0x36419b824d0e92 0xa5415483bd1182)) (q (w 0x99c5788911085e 0x3f840ec8278866f 0x904217833705aa 0x230438b835a866f) (w 0xc443b187c9127a 0xcdc133829f0552 0xb241698fe0877b 0x1d8e6c18b98885f))) (q (q (w 0x79c0ec83bd204e 0xa9c154862b04f2 0x99c5788337053e 0x1c5c00a835a84cf) (w 0x2d3402186bb0d5a 0x233c51a8967127a 0x230406c88ed10be 0x99c15480dd002b)) (q (w 0x10bc7f08815059a 0x9e4163801484f3 0x205413382a901ba 0x99c14b8e73085e) (w 0x39e45da830e84f3 0xccc661429784ce 0x419c14b40118022 0xa7410d429784ce)))) (q (q (q (w 0x1ee4627429d8d06 0x66c160893d1f56 0x1a047fe82a1102a 0xc04488827911de) (w 0x79446080d9060a 0xa76133829d052e 0x6a443f84f11519 0xcde0f281e718a6)) (q (w 0x23bc14e832d1f29 0x99c13c833703b2 0x44322429d852e 0x1d41098d931b22) (w 0x99c13c80dd053a 0x3dc1a84011852e 0x99c0f280230e92 0x23041608014853b))) (q (q (w 0xa7410d4015902a 0x5214ec2970022 0x69c3a480f706ca 0x244406e8011053a) (w 0xa5c133827903ca 0xcdc73c87488023 0x5613c82671cde 0x23fc0d4802b0a51)) (q (w 0x99c06e88dd16d2 0x21f2015c0110c56 0x13b401542978cd6 0x5427580110c56) (w 0x39e46b18748802b 0x52015c26703ce 0x3f8200ac02b01b2 0x66c713836504f6))))) (q (q (q (q (w 0x18ac1338cf10542 0xae13c801113ca 0x396c73283010429 0xac01480230542) (w 0x9e413388ef13ca 0x5600a80110c56 0x52014c0d91265 0x2d443fa402b9b96)) (q (w 0x374046808311ba 0x85606c8267002a 0x85610a8a290029 0x27947138b2d1fc1) (w 0x794015819b042a 0x5613c8011002a 0xae45882b31141 0x210acbd51135))) (q (q (w 0x18a47db4267943e 0xc2c3b984b684f3 0x189c34085db0bb2 0x83433985a6853b) (w 0xd4611a8b7c866f 0x259a1dec9ab1581 0xcbc76845a78d0e 0x35522ecc9e503b2)) (q (w 0x26f474645db8c5a 0x287c323466b891e 0x1a1e0978469053a 0x13c471e856d17a1) (w 0x175e31685d70bc6 0x316a2f1cc3500b5 0x233235dce8d1376 0xdbe1b783730ac6)))) (q (q (q (w 0x18121b9c5911549 0xc64056866508e6 0x28a302c93d0f8e 0xde1c480370772) (w 0x552051c31302f5 0xaac15783151e92 0x2c94494844d01de 0xd5406c867f146a)) (q (w 0xbec189869e8773 0x3e0a3e4c1511e56 0x1f245a68b471e2e 0x36433f86af0466) (w 0x1f403f823386aa 0xd7c1dc8315055e 0x36449e871706ba 0x2fbc53847c986aa))) (q (q (w 0xf647aa444b8896 0x75e37281d690fb 0x2b32372c15b1b41 0x233608681110782) (w 0x26e089809b0221 0x233e079899917a9 0xa5a490c9211e8d 0x139c57542978c56)) (q (w 0xa4c3b4906a9287 0x37dc24642938002 0x1da64d889c3160e 0x1ca149c29310b9) (w 0x54440407387f2 0x26ae0f282169103 0xa4e14c82930002 0xa5a14cca2b0001)))))) (q (q (q (q (q (w 0x2b124ddc2d50a9a 0x26f61c0838508aa 0x2564329810d0931 0x18ac0b284590c46) (w 0xf42a585c30526 0x27945da82971ede 0x26ac61c81290522 0x40f28f99137a)) (q (w 0x934127862b1376 0xa6400282930482 0x39dc0d48b56807b 0x372a094c62b1b96) (w 0x4a461c8a3b0522 0x904127862b03ca 0x39fc6d741298526 0xf4094800082cb))) (q (q (w 0x26ec0b282a4807b 0x93c315879905aa 0x3762094c2930482 0x5963158a3b05ae) (w 0x1e6214bc5d90001 0x90419989e11552 0x387c72145d9852e 0x188e18080011682)) (q (w 0x239c74b857f0d61 0x39548078e590b52 0x1a043cc886d1f3e 0x93c0088b410456) (w 0xc0431180010482 0x36fc14b83650622 0x394c47540118bb2 0x1ee452385d109ce)))) (q (q (q (w 0x148c4738e1d0c82 0x38e472885030a0a 0xb343cc8f9f1caa 0x36fc00882a90522) (w 0x904127822b0d02 0x4a2008c5d9052e 0x4431a82d11a0a 0x4634082970bb2)) (q (w 0x906730819b0b41 0x1f0c0f58e470301 0x9042d08a39065a 0xb4434086351a0a) (w 0x2794120800083d7 0x1a0431a8d050483 0xa5e16880111b82 0x4434082410541))) (q (q (w 0x3a5c81a88ee8483 0x394405e89df1c2a 0x141c2808b3d11f6 0xc3a2ecc187031a) (w 0x5c4311c1e50262 0xcc441784c90bb2 0x246c34082a30542 0x141471e88fb13ca)) (q (w 0x1a3c43d8e7d0a0e 0x44120836511ee 0x40a44774011852e 0x38744c888e71c3e) (w 0x62c28188f70d1e 0x4415482970a02 0x41668e128483 0x3132008c0110482))))) (q (q (q (q (w 0x17a2120c67b097e 0x364a14bc681093e 0x23ba24fc19b059a 0x270425f8e1f17ca) (w 0x235c1a283411a62 0xd0424f8d3109b6 0x34c2120c241068a 0x14141a28341093e)) (q (w 0x2aa42828e048bb3 0x3aa2358c2410bb2 0x8642ce808d156a 0x17cc58147c38412) (w 0xf1426b867910f7 0x24420d841f0936 0x1a3c01c81630f86 0x154c6e482a90a0a))) (q (q (w 0x26cc10482190b3a 0x22b468c88a28837 0x11cc285441f9152 0x3ecc3208155075a) (w 0x17fc58383eb06de 0x3aa43c4892d089a 0x1a3c49989b10cfe 0x1d420d808b083e)) (q (w 0xaa416781a70432 0x167476c85970412 0x2aa43588dc91436 0x44120857d0bb2) (w 0x10d459842418cb2 0x22c41c88e1023a 0x251a20dc0752032 0x86420d87f90886)))) (q (q (q (w 0x16741048a371222 0x106e12080111162 0x1dc422690570845 0x444588a3709be) (w 0x19ec12084bf1032 0x372416783450836 0x23dc1a2841b1eba 0x127c7fa441b8482)) (q (w 0x2aa47018e38883f 0x906120841b083e 0x415c20dc93b1855 0x5845bc441f9032) (w 0x47469f87f9083e 0x107e26d88e10992 0x2b0c6e38ad11c71 0x176649d81568a17))) (q (q (w 0x10dc03d80e709c6 0x57c0ae87f91032 0x238420f88390a16 0x44458891909b6) (w 0x41ca20fc2411b7e 0x914839450b84de 0x7742788d428d63 0x86c10c81a90522)) (q (w 0x36fc58347c38d02 0xe0c1f048e78482 0x191c05e897b0976 0x1a042348251054e) (w 0x10ac2e18ab48c8f 0x190c496876b09c6 0x21c01389fb0a56 0x23ee0d48d930552)))))))) (q (q (q (q (q (q (q (w 0x5fc04886472049 0x372c76c84bf11f6 0x85c0ee86811b26 0x191e26d81a90436) (w 0xf142cc8b450975 0xe4716897f00ae 0xe60c5809108ae 0x27fc8388a071805)) (q (w 0x101c5078814878b 0xd941548937086a 0x17cc1e283c71482 0x2dc412884690bda) (w 0xe480c80832012 0x1d425f86810936 0x127c612855314ee 0x77410b81a7074a))) (q (q (w 0x107c473864709e2 0xe600882411b7e 0x584106897f0121 0xe4167836b06ca) (w 0x13c40ee8217034e 0x36fc20f88e70c8e 0x28bc81140398482 0xd940b0820d074b)) (q (w 0xf1624f82cf06d6 0x11aa22bcdbf0749 0x58c6f8806708f6 0x8341b283690522) (w 0x38b402b84bb08ae 0x127c340800b1b96 0x36fc1e284bf0312 0x286c1d240678482)))) (q (q (q (w 0x127c0338091034e 0x107c47386470072 0x259a01cc2411b7e 0x2432033c2411b7e) (w 0x104452082fd0ac2 0x274677811d0a1e 0x20ec482852b0856 0x2fec2e085c31166)) (q (w 0x1b2c7fd8ef70d12 0x1d40c881a909b6 0x81c1068a9d042e 0x372462f836b0622) (w 0x267c03382d118c2 0x1b1c35689a91592 0xe9600886c30d8a 0xf1654e80751fdd))) (q (q (w 0x5843f384371e05 0xf1445181571d66 0x2a7403a8ccf06d6 0x38221e2cdc918be) (w 0x1d9c81c87fd02c2 0x3f7c07380f1133e 0x55c08f87d7127a 0x2074416882b02aa)) (q (w 0xdac1e288251052 0x2a7403a8ccf0d12 0xf1626d8dc918be 0xe9400882d118c2) (w 0xf161e2836488af 0x86c10c82091c45 0x138c0c58039156a 0x904033899b1b7e))))) (q (q (q (q (w 0x283c3fe403988ae 0x333c80483930992 0x136c01c90190082 0x107c32383c5059e) (w 0xe9412088e71b7e 0x17a01cc4570022 0x8643e182091c46 0xaa401c80750436)) (q (w 0x36fc4738647078a 0xe9422b8241083e 0x3fba01cc18b0022 0x17e03a80418d96) (w 0x1a04151826f1c1d 0x1a2420d4067858e 0x22a4482883107ba 0x136c62342cf8022))) (q (q (w 0x136c41543a582a6 0xe9436087671856 0x2da47c443a596d2 0xb3c0088dbf074a) (w 0x3747018365067e 0x3fb21d2c2c700ce 0x2da475b88e32012 0x2cdc08e88b2878b)) (q (w 0x1a2441d8e211036 0x24fc08484db078a 0x37400882cf074a 0x9ec19f8e0300ce) (w 0xb1c6c882c706ca 0x1682033c2c706d6 0x19c01c82d102ca 0x387c60888ee8213)))) (q (q (q (w 0x127c26d8ea11a62 0x19c01c82411b7e 0xe424f81088073 0x2d3c77b40398002) (w 0x124c17340679d46 0x167c30688691e32 0x2b1a084c1830312 0x86a0b2c1c514ae)) (q (w 0x9060d485291a22 0x9e423f8a3f0931 0x15b46bc42cf9e32 0x15145058cdd0a4a) (w 0xd92173cca3033e 0x86472181d9203e 0x1a04315803a874b 0x34c21eec683078b))) (q (q (w 0xef459a441b9eb6 0xf7442e8a36877b 0x18ac6df83c488af 0x154e6df803a893f) (w 0x3ab22b0c68f0ff1 0x2d3c6e389b31d76 0xf7603383dc8adb 0x16665a68971135d)) (q (w 0x35321eec3dd08ad 0x6a4275821b0832 0x1b5c6af861f20a6 0xb3401d8d311b7e) (w 0xb1e70f82c705a2 0x109a30fcdc91c09 0x127c34146478116 0x127e1638e1f0c3e)))))) (q (q (q (q (q (w 0xec6df858f1c89 0x106c36b8dc514ee 0x127c0c281831462 0xb1e1638d911c3e) (w 0x614535858f0835 0xb1c1ee449f9c3e 0xb1e01c84570002 0xf163158a370789)) (q (w 0xb1c1e280110d05 0xa4e14982a4878b 0xf76168862b1b82 0x115e16380110dad) (w 0x115c6e281eb0d05 0x36f409481a10546 0xb4451d8b4f07ba 0x4a61e282c70c56))) (q (q (w 0x396c5e88e0f158d 0xccc7dc8aa913c2 0x4a41e282c70aa6 0x4a400882c68253) (w 0x69c000401188ae 0x68601290148253 0x81c0b28e5513cd 0x714127862f15c6)) (q (w 0xa8c1538c9d04ea 0x230a0f5c24f0c5e 0x36445f88bd1286 0xb462688790858f) (w 0x16941e2c1891ab5 0x6ac1da43dd99ee 0xdfc30b9076876b 0x102c38a848a88af)))) (q (q (q (w 0x3eb455d807d00fe 0x18ac14982a08c3f 0x1f0e04380008527 0x4142434c08f0001) (w 0xb7c1b148e78a0a 0x23ee19e8c2886c7 0x12c248dcf9b01b1 0x2d3c02d44b18c16)) (q (w 0x19e03380d880b7 0x2bfa49fc6891855 0x13443e949438592 0x25c63458c5a92b3) (w 0x3624bdc6931bcd 0xe1c22b456d8ada 0x1b9e34986e688af 0x29ea02cc68f00b1))) (q (q (w 0x61c29343ff87fe 0x10ee349843a8a4f 0x32aa4ddc00b20c5 0x1a444a249bd8d02) (w 0x27466588e52928b 0x24824efc62b1895 0x27846ca49219c3e 0x27b606c906893cf)) (q (w 0x2f0a371c16b0dc5 0x1a2c35d4a0789f6 0x178e5a785e28d77 0x127a120c6310481) (w 0xf742d1449f8306 0x168e3448b6a87bb 0x296213dc27b1345 0x56c05449a386e2))))) (q (q (q (q (w 0xde0c380368153 0x2e7238ac3710e29 0x56c0524a0b8d2a 0x1e3e0b5878e814b) (w 0x2c1a514c33b1ab9 0x1a4454446958d2a 0xd5406c835c8d23 0x55c360871706bb)) (q (w 0x16631a80589473 0x412520c68d2051 0x1a2c05641058d0a 0x1a161298686815b) (w 0x3042343c1312091 0x4ac052468b8d26 0x28a60c48a28814b 0x3512523c5410349))) (q (q (w 0x4264c78b1d0212 0xa762f8829d0bdd 0x17b252cc08f1db5 0x2afc6c284a70bae) (w 0x55a253c3330616 0x6410245d7a062 0x3b0c5ca83230086 0x1c041ad8bd5163e)) (q (w 0x33d2191c721089a 0x2746774a6b863e 0x127c76b8e110ae6 0x2d046d1834703e6) (w 0xb345548a3112da 0x357c2798e031a62 0x2ef400884050d06 0xe42a9803b0ada)))) (q (q (q (w 0x2212008c8f7110a 0x4451b803b083e 0xe4347803a8023 0x82451740118022) (w 0x1d46f580008077 0x107e1a08bfc859b 0x401224fca9d06d1 0x42279c33313c2)) (q (w 0x1f32008c03910ba 0x291a01cc4350afe 0x444ab45539f0e 0x15b610685c30856) (w 0x5223e6cf3f0f31 0x574568434f869e 0x291e0ee900692af 0x29ee003800b0121))) (q (q (w 0x1e62544c4371705 0x27e47a0879d041a 0xae0158888954b 0x226446082b31221) (w 0x238434589109553 0x2b0623f86249577 0x1e767a0820d0f39 0x22ca561c2b312e1)) (q (w 0x285650a88250656 0x281a566c6131979 0x345425e4ad18f7a 0x1bd43c04aeb8972) (w 0x35dc0004af19676 0x15cc473857a95ff 0x250c4b18fa4965b 0x245a59bc6810592))))))) (q (q (q (q (q (w 0xbf417f8319046a 0x2dae80188dc968b 0x8725b8c0f31129 0x31ec6414b798322) (w 0x22540748810973b 0x22da5e1cc41091a 0x2cb25e8c8c1086a 0x7825f7c4ef15be)) (q (w 0x3d8a5fec60f1726 0x189c7e34c038a56 0x30a65fe8b2c9823 0x122c3928d7116e1) (w 0x367c44e4c2b891a 0x3b9a61cc899112a 0x312e26f84e30862 0x10d47738c8b0451))) (q (q (w 0x7dc37142298862 0x1b8e17d82f90092 0x135c1c4859b0cf5 0x21c018809e989f) (w 0x2bde3058af6813f 0x314e4158317116d 0x1f9262dc2a90b31 0x3cc356888f0e7e)) (q (w 0x1eda630cb4d12ce 0x33740004c83833e 0x3a343ac8aa29917 0x1b1437d86c31352) (w 0x30c05c81468eb3 0x37440004c9d84b6 0x32ae51a80751947 0x2272658cfa31469)))) (q (q (q (w 0x444134cbd81e6 0x330e15b82c11046 0x15d23bfc2770efd 0x32667c5c11b4a) (w 0x3d42285ca9d0a16 0x231406c868118b6 0x4446283170022 0x316e41c88b1023a)) (q (w 0x47462d8b1f1139 0x3eba62dc8391162 0x330c3fe4cf59d32 0xf941f685628ffb) (w 0x70c0db850e9987 0x263c1fe8b1c9a2b 0xdce1c1837287fb 0x2bdc76682751e41))) (q (q (w 0x6fa57bcf4113c6 0x17268cc251017a 0x2614329405d89de 0x1a245b649858c4e) (w 0x22ac27388a89a3b 0x35166b988969a87 0x10dc03d90590d8d 0x256461a4d4d9782)) (q (w 0x1d541d983889aab 0x3646a98b4a8767 0x35463168d508eab 0x21c3f484371341) (w 0x22f406c80750002 0x940138d51116e 0xf1c3aa4d5390d2 0x14c093884a9ab7))))) (q (w 0x35c64ba8a1e9abb 0x315c45b80750ea9 0x354c6ae84bd078e 0x259c59f8c409abb) (w 0x212c23180d9116e 0x354c6ae845d08d2 0xd5d8a12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,1855553423341944936),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1581239),(10,1080966727188471920),(20,3408064),(21,9150449853955188408377),(27,65592048052408128025772172),(28,4612194984014454939677),(29,9150670554525582319784),(30,76171514118675878886400139),(32,70372703838222),(39,770203506942501000),(40,74962256289212361784475776),(44,1035949972367917177),(45,1139547611097399374),(46,9076892588182670106771),(47,78623671803933),(51,132504976629838),(56,111611974123661),(57,111611974221965),(66,1139532765609566362),(77,65288783350142316842197135),(79,52896887902251792209158279),(80,1012665177679282912195445588002),(81,1000285777286429109445917474850),(82,72846193135295276053045387),(84,544759209186050273497125691537),(86,563009333223759931),(103,16616688715104353277841031299877453839),(108,1572993),(111,8929093428119875035250),(112,62129386684433),(122,93702598165047054264844328),(125,10201784459),(126,12215058583),(127,1121529913046163637),(130,563016481593196636),(131,7870367246532081557997141132328977),(132,5111783787710920992413176739315857),(133,73146838206245638688153714),(135,4624936607492623158634518515122312),(140,15089733908563463725062),(145,163425615864559321056148537350),(148,12282290311),(155,9150404801458388541468),(162,56825306493165181198278796),(172,369333654096363534),(178,68915671633577930871070874),(179,2312442299146564760276648040136722),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,9298249016216605442255),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(203,1324087979945549830),(204,1324114368224616454),(208,1094477526070321287),(210,76171514222288360418246828),(214,74357461319984127709397126),(215,1035927981128999046),(216,1035927981531652239),(220,262466260686382163557678661638),(221,4612231017208580898872),(223,1040432131183337622),(234,19949416044135956002979846),(235,1819512526527094794),(237,4929100957977402469016370397888576),(239,76472970648196654233239691),(240,9187577560622870315190),(241,139103993348301),(245,1094477526070411414),(246,626472622208528154501192302766),(247,70730646949642642327437483),(248,1139543211641249949),(249,1053944578930204810),(258,282270278373146871828672757766),(266,1288162546549669902),(270,11409866894),(276,37272529307330373591933398194145612818744223268880),(278,11585118260682304167978),(281,136123914217843328727649065152279419633670),(285,11289668611578937106450),(286,282280554095039643588122443794),(287,157235464822801),(288,1040455772562448559),(298,837769598330101906),(299,1089973376620331187),(300,1089971177462849682),(301,1089973376486105234),(304,2312442301262406305528384630046738),(307,129205167079578),(309,126034796609696959604080660),(316,1121528813870317752),(317,66498890031615083761713286),(322,132506654998729),(329,1121499123901980838),(331,1099011914909606109),(332,13893066891),(333,9113533846159560597658),(334,8966135548799899549850),(350,15503532199),(355,73148646198845036336513074),(358,15772000271),(359,1121528813870055576),(360,139104462954701),(371,1085494517078286505),(372,1116998273120755879),(385,8965964399368870273158),(401,8782600305488051472920060497420317),(402,123617277192009961460531234),(411,130307833176253),(423,5111711971772808855189187672096916),(424,4722884429266077171738),(425,623992811276126011666770133146),(428,11806479192865622130736),(430,175926223011888),(433,869298093518225561),(439,199027308986435),(441,75264524660125465786835149),(444,12282306727),(445,14794739153262386675778),(455,139104396075089),(460,12027736546106405347334),(462,8892330556458223648903),(464,8892371099300566261929),(465,76473745654660274002067534),(466,75264044855605821846126734),(471,1504253408134668358),(472,9298244509318241542319),(473,1058471271321952460),(474,9076838540037326233735),(475,455612715245090992391564951686),(476,247607957531442168561255333902),(478,562982392370012182),(481,18777373889420711876228171802628988962),(482,9335142475223409205418),(484,9187564043226314383566),(486,1486230763086635018),(487,1486246156249423882),(491,55616823408919120069157009),(494,73148867591322213893497014),(499,1630361895557636173),(504,1020159311159652016200616517688),(509,96722736381154323641933880),(510,136905372786893),(511,133056813580493),(525,70730573000523566361731244),(527,1139544311153041589),(529,1139547059998621724),(535,8855270421928506237040),(537,999910178286469142),(541,226506979254320),(542,1540295401709264966),(548,1026937277300465809),(549,9335137998015148204239),(550,3547423),(553,9076843046387410673870),(555,139104932765884),(556,117112015798416),(561,13892706443),(571,73148646162823938449752202),(574,9187586568370941001880),(577,995394484165582994),(589,16644776088),(590,316950131222090942203143422018),(591,869290946961080462),(595,9335151513209727836338),(600,1139547611231699154),(619,1139536064882999453),(620,139101979648157),(628,194620672491619),(629,16242262243),(630,2015439),(632,15705358563),(633,9334921798841533825192),(634,136355079839911),(645,4624941568018599409607088538828942),(652,128106460790951),(654,133056142303399),(656,8670996634326321684648),(659,9187564038826791084185),(660,9076838540037661704326),(663,1657386792527913033),(668,2535600816102142132265419658395682),(669,13282160193960348811304),(670,297137347494716228791800496162),(671,891425031574052344718489354278),(679,1085481323140030609),(680,9187528012779088347305),(681,76171514222288360351178936),(682,1080992019110232232),(683,1117020816129196200),(684,74962477695182193261084838),(686,96218408550422),(688,136349106577424),(694,132503836221613),(695,20106845313730116569565395107298164752),(700,1504264403250921486),(706,15089733922307694616582),(708,277331515939561726010775109666),(709,2515288693821595256373964144181282),(710,13429788193594314162220),(716,74355727132347923939418138),(719,1121528812594897041),(720,68916999794653686249390248),(721,1024029),(722,1080994218401956012),(723,28723617905),(724,9298240006267967209642),(747,508950193568399374),(748,23689609230),(749,1094503917638443174),(753,76473745654670720771915854),(765,7302553858654636807934968194523208),(767,70376865202232),(770,7545373322991838050063339166851124),(771,1540416897676902470),(772,13724936103172250435636),(780,9335174029561348718773),(782,9335156008563756302517),(783,3813816731086175021454671735064197153677393949),(784,1117027414004367540),(785,102816284008587),(786,1135043461982617780),(802,12885082126),(803,8191291231262276444305),(806,1121528814205870265),(807,1612345848116297801),(813,1108001519159402643),(821,4243066421366464372758),(831,3539072),(834,9150697583271111680147),(835,1089993168164872331),(837,925775),(840,1139531660124495928),(842,753729),(843,14351864145614343323654),(844,8486502186836680622214),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,1139539912099848367),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1896072624640409638),(853,3481969),(854,3514655),(855,3547451),(856,8966122023157207605398),(858,134706416558269),(860,3481873),(861,37783174906860530037088278),(862,9335169496821240537242),(863,106115490029721),(864,3383583),(868,9187573042176412975271),(869,2351232),(870,14499591230488700059682),(871,76171514199766513991082155),(872,14794739135668052885538),(873,14499591248083033849922),(874,4125806661722910743014263376384913609589063714),(875,16309272759),(876,10884029392041627942946),(878,130305953980587),(880,10884029409635961733186),(881,6368939089060312379133258705018920),(882,65289410557456870878118033),(883,23623245903),(885,277328793864097631546246447120),(886,3186995),(889,3350835),(890,3187015),(891,3383607),(893,3449143),(896,3547447),(897,2028399433919380983149711151349784),(899,3350841),(900,3383611),(901,2744635),(905,1117025214578606253),(906,284756435243629658348332335110),(912,3547457),(913,3219821),(914,22951903287),(915,307039356319737415769300418588),(916,3285329),(917,3318109),(918,14942313105852063088706),(919,15052993570294320398402),(920,1035908187906162790),(923,1089951383434608754),(924,3187019),(927,157235464585233),(928,9150512907648506642489),(929,355825057190330382),(930,3514703),(932,1080944184179867760),(933,3187027),(936,1121530463808970968),(937,1139547609687875765),(938,8486367008470524755982),(940,86747548518508491603918870),(943,13355924648406880313355),(945,626472622208523650349258973356),(946,1116972981198831736),(948,122056126496790),(950,76171477328801312108347602),(951,1035941176878358592),(953,136355885326525),(956,869297544366366874),(957,9335174031210750705864),(958,128106058186921),(959,139102986379445),(964,3416427),(965,3481963),(967,20605305834445075151186452002658992134),(968,133055672606925),(969,9076883578784056942790),(971,307042983687456028022492430370),(972,1026919683100868776),(974,1139547611231649965),(975,563012083009585200),(976,11806492703664504242205),(977,66528238960720),(978,9298226470177633411228),(979,3416435),(980,3449203),(985,819754099772031030),(987,8523413698178970935462),(989,1121528814205984976),(990,2454431560583041301546289728946210),(991,1094496770006950035),(993,9731956871),(994,8633918497494601515146),(996,247611886577276428050749587490),(997,70373106745400),(998,9335079442970366541992),(999,132506923409553),(1000,16309346526),(1001,9335169527061703000269),(1002,7302553858654636807934968194465862),(1003,3473536),(1004,8670987641971212140682),(1005,869297543762387097),(1008,126457797533901),(1009,129207784300683),(1015,810742502202146832),(1022,702645112874147868),(1024,810742502202212376),(1025,76473745677191467822153941),(1039,1108019114164265138),(1040,1121523315305160857),(1054,1121523315976560841),(1055,235850747658262),(1057,819735405792378934),(1059,8681480432176134195632561986166810),(1061,864771402066083904),(1062,8590385178),(1064,927821796849270862),(1066,7822338331537795268742),(1068,9335151511563212128460),(1070,16711925943),(1072,15090724718074006716426),(1074,59822521210098784730594229708680224808),(1076,13892706439),(1078,1135006073687965820),(1080,563016481592803357),(1082,1139547609687883957),(1083,12550774955),(1084,8634125667475574325417),(1085,134698765328440),(1086,1058471271925932171),(1087,116009685147786),(1088,131953946189936),(1091,1135007172125237302),(1125,133605830877331),(1126,564567458592767445992035500180),(1127,45084674809870),(1139,130304208887976),(1149,139100771729565),(1165,16241401970),(1166,71031291808897980798419078),(1167,196819561537571),(1168,16175046873),(1169,999912930287362190),(1170,9187586566721338089641),(1171,2629919),(1172,70373106745392),(1173,8191286726563405881489),(1174,3449209),(1175,3088705),(1176,1094503917638443206),(1177,3408000),(1178,999914579554689163),(1179,66528238764088),(1180,1693419988130340967),(1181,2892063),(1182,3383424),(1183,23623344157),(1184,1504264404861575242),(1185,1107986125795041427),(1186,1441218405574451217),(1187,1048656),(1188,1080990364070625361),(1189,594245071879327059109264850984),(1190,3481959),(1191,4722884455657577693222),(1192,66528239034471),(1193,4722911475602852986905),(1194,129207381934287),(1195,106114483200153),(1196,1139547061408899277),(1197,1026940026280878283),(1198,16712098014),(1199,576522881690370096),(1200,1058448728514674830),(1201,8228076619822955438215),(1202,76473524293741835720483018),(1203,3506304),(1204,2547840),(1205,8855301932278463569979),(1206,100617059377291),(1207,8228076619821613260947),(1208,1441220604597854264),(1209,226507516149825),(1210,1094477525801844870),(1211,11437526296992653131814),(1212,2028448958170856148560897942634506),(1213,193521630543889),(1214,14020088512500382261301),(1215,129758144094347),(1216,1085496714558021771),(1217,157233853964302),(1218,75264635376617605148655798),(1219,139104596893867),(1220,2629947),(1221,4611978784842518511658),(1222,103366643785875),(1223,136905372827879),(1224,1044962122311065775),(1225,1139543212648317130),(1226,7121285487298574753916),(1227,3121505),(1228,157785422086166),(1229,3514721),(1230,2892097),(1231,3481935),(1232,576517382521610254),(1233,2028471242300489109506482273075206),(1234,157788509274192),(1235,8486502187386772472008),(1236,3416379),(1237,102816082608267),(1238,1134987379708313724),(1239,576493741612089370),(1240,3440768),(1241,139101174341792),(1242,139102114128026),(1243,127005875364010),(1244,1116992773347090489),(1245,8634076138875594662035),(1246,1094498969231777973),(1247,1292563883072208918),(1248,16980418780),(1249,3449175),(1250,2810143),(1251,4697833494),(1252,3383639),(1253,252231819058167830),(1254,157783609983014),(1255,96218878427275),(1256,1058470169796796589),(1257,139103523545288),(1258,23018995777),(1259,3416445),(1260,614054529363309102598229131288),(1261,23623245841),(1262,14315123807345938333762),(1263,9187591041181961060522),(1264,16980418748),(1265,1139547611231617208),(1266,106115422945453),(1267,139104060244156),(1268,135256239546546),(1269,1139516821147631770),(1270,74961887318285597900062784),(1271,129205167055014),(1272,1040445325121503367),(1273,8590508087),(1274,18136064262251954405949466),(1275,18136064257745605194104854),(1276,1139547611231699122),(1277,1044962120432017583),(1278,3383631),(1279,62127709175822),(1280,9298280537558256320614),(1281,616563963369134864528970277043),(1282,1139547611231748312),(1283,277330306866150144393750085666),(1284,463914747386322961),(1285,66528037314616),(1286,136351656714294),(1287,4697825294),(1288,999901931748089984),(1289,134704738697353),(1290,1135009371148263485),(1291,9150427318911669158008),(1292,8929061886975671803965),(1293,130303873360038),(1294,13208413754460270542886),(1295,1058448728716075162),(1296,16712130787),(1297,7563885732483294199948),(1298,136354877939814),(1299,135255299866738),(1300,76473708765659781815255213),(1301,113812004266123),(1302,9334975834338937225364),(1303,1117025214578606248),(1304,100617059377294),(1305,1035930179346415643),(1306,8590114830),(1307,16644964481),(1308,292766964349321230),(1309,136905708314808),(1310,9076640358562769608851),(1311,16175014089),(1312,66528037625912),(1313,999920074092601427),(1314,8523395675534191083655),(1315,8671005642625088069800),(1316,134705946730703),(1317,9298244509315087302825),(1318,1116998273120780461),(1319,8634076141075893010570),(1320,3039543),(1321,999912930018443345),(1322,1135037413930401964),(1323,102816753819802),(1324,113811198910599),(1325,2028404384168011861222355525255174),(1326,129204361502859),(1327,37480390175748646505087004),(1328,9150639008432972570679),(1329,828762947891413043),(1330,916142732571431030846963736626),(1331,34758831188952051322503190),(1332,1116998272919207993),(1333,114852675792886373519155245),(1334,74357866968202067710435497),(1335,563012083009781840),(1336,1085492868750647503),(1337,14020088512500852293692),(1338,626472924366164552817562976456),(1339,16242229475),(1340,576527276448301081),(1341,113259563843727),(1342,129206509420686),(1343,1085497266394464400),(1344,129207784038539),(1345,1139543212648317098),(1346,157241908215834),(1347,129205167054990),(1348,70374918840337),(1349,1139544862318485724),(1350,1094498968359362743),(1351,9335079444071958790344),(1352,576524531696025650),(1353,139102986403957),(1354,999920077649698963),(1355,1094503917571096746),(1356,139104060407989),(1357,1085495065290580110),(1358,103915594293390),(1359,1108019113090326709),(1360,788221204657979531),(1361,11585073225236054728730),(1362,626472924476817994562544238760),(1363,134706416476306),(1364,9150666030035837517881),(1365,76473524235187892665254042),(1366,562985691509047338),(1367,1085497268072161425),(1368,1630433364417462346),(1369,9335174027361922941128),(1370,131955220938833),(1371,139104530301141),(1372,886440332837500368822245015622),(1373,136355549659256),(1374,9298276038911934242894),(1375,1139544860908855483),(1376,1135043461982658740),(1377,11806479223652350386231),(1378,16175112400),(1379,1026919682631098536),(1380,3449191),(1381,7084252354570109820987),(1382,1139544311152943261),(1383,28790153242),(1384,164715276911536210420766502787198669389858),(1385,1116998273120706712),(1386,19194405007),(1387,8634112159971199967296),(1388,8412715207792929251482),(1389,23622975553),(1390,12953493664),(1391,1121523315976634537),(1392,8929070911221921120426),(1393,1094477526070542490),(1394,139104060407869),(1395,139104060383445),(1396,999920078119674058),(1397,1089993169171595410),(1398,19261292636),(1399,252231819058159630),(1400,13320089508371453558856),(1401,1139539913240846490),(1402,129206576603334),(1403,76473745677193116418506924),(1404,122059885224090),(1405,19193348121),(1406,123616539322239865447612450),(1407,129207784521915),(1408,4611978784842115661838),(1409,70376865300536),(1410,68727597850680),(1411,1048668),(1412,1108012515953549478),(1413,1292566082363932698),(1414,270248416054059033),(1415,8634076146573720010956),(1416,30790016974862),(1417,76473745663680668939780263),(1418,1441220604597829661),(1419,7505387856700126030729720984199195),(1420,8929264587446643253417),(1421,13356005721448725102666),(1422,136905372786896),(1423,19193585690),(1424,70374113460246),(1425,869298094524833945),(1426,70373106712624),(1427,1121530463204991160),(1428,16174940265),(1429,15201202598604196814873),(1430,1058470170803470504),(1431,70374113099798),(1432,70374113099790),(1433,70374045990929),(1434,157234122432534),(1435,8228072115123816439946),(1436,129758144512187),(1437,12619041175976452669512),(1438,1099011914909311159),(1439,3514711),(1440,100617059385513),(1441,193522167308361),(1442,777502515926371432365142917146),(1443,576491542320398358),(1444,35738087718941),(1445,576504187979350030),(1446,8590147606),(1447,139104932995265),(1448,70374045958161),(1449,13208413754460270772294),(1450,4698071066),(1451,5111783788617652277633343510970535),(1452,1810560),(1453,1139547061341741273),(1454,136905372786769),(1455,563016481593065532),(1456,563013732679901244),(1457,11745214507),(1458,9597616150),(1459,8590508054),(1460,70375657037846),(1461,1080990368231456839),(1462,576529479565672540),(1463,70375657037879),(1464,126456051843095),(1465,576527280541982745),(1466,8523400165387373060246),(1467,7707909915617228704051703931387933),(1468,11409670183),(1469,869297544769020057),(1470,576493191252230170),(1471,999912930286379079),(1472,999913480378728583),(1473,8590688336),(1474,1094497319091937461),(1475,145657470096019569166547312004427082432546),(1476,616568497505077240885111349426),(1477,8191291231258517962807),(1478,12953321529),(1479,8966176093294126809288),(1480,13356005721448724906026),(1481,1121529913046130869),(1482,170428060852274),(1483,1058470169931014317),(1484,626472622208523650349258932396),(1485,9076838540037728886919),(1486,75264709114055402792165529),(1487,1486230763086635051),(1488,15772459210),(1489,122060555313179),(1490,16711999710),(1491,8120926288),(1492,106115422724241),(1493,1139543761531396253),(1494,9298240006267967611082),(1495,72846488553457117394493613),(1496,9298240006267967496396),(1497,11409776786),(1498,96218677207186),(1499,28790374422),(1500,7600846779572255056006),(1501,1441220608355999797),(1502,15503966391),(1503,277331515939597768003812868140),(1504,157235464552465),(1505,12618608874397387866191),(1506,106115221364881),(1507,123616834470152191827386402),(1508,10589516580176808910873),(1509,106115422855328),(1510,13208413748962376736809),(1511,8590139406),(1512,1080977173152145472),(1513,122060556288027),(1514,19193585678),(1515,199018785882147),(1516,10552240255271918862353),(1517,8670996641473952604320),(1518,68723839295536),(1519,1139543212648267957),(1520,9335169527061367455956),(1521,103366642786331),(1522,7584055375),(1523,106115489833105),(1524,931039717589282765553613455432),(1525,16644776141),(1526,9335169527061367455961),(1527,75264598447103409489789108),(1528,16175169617),(1529,114852565094406983399596124),(1530,13429734148749316948029),(1531,9187564032779745878220),(1532,132506990485703),(1533,16175169737),(1534,1121529913650462901),(1535,623996742166823858302160109778),(1536,1540414696304754695),(1537,1612416770911297606),(1538,7627107077052457967525338978877513),(1539,1139544311555612853),(1540,896335691500381770113010188303),(1541,576493741612023834),(1542,7708226811946787237148528652976173),(1543,122059347435547),(1544,1121529912375025817),(1545,56831271429371022594806211699009929250),(1546,8590385166),(1547,132506923581645),(1548,106115221397649),(1549,100957481266335730660638790),(1550,1121523862846480534),(1551,76473745654662473696542925),(1552,102816485294234),(1553,1058466872805515403),(1554,1117025214511497389),(1555,1139516821147566234),(1556,9187573052624592257192),(1557,1540357530223820882),(1558,106114214789273),(1559,576524531696156754),(1560,1089975025887764626),(1561,8929066404872709161106),(1562,9335137998015148269772),(1563,170436315250743),(1564,911198831170329072692273528880),(1565,63475173277808086433841299),(1566,1089993170380030154),(1567,1441281085924712504),(1568,188023401234511),(1569,22952960070),(1570,2434178864865653283477311055216692),(1571,927843788289327131),(1572,136902150979737),(1573,123323420685049545836060738),(1574,991324),(1575,76473450448206100000374941),(1576,73148646162831638923952332),(1577,7600923335263932358715),(1578,9335137998015349522633),(1579,129206710821018),(1580,125359158263965),(1581,10552654625477481431160),(1582,7674633752569162375303),(1583,106115221528733),(1584,927841588461174810),(1585,1414190210337841178),(1586,74357866968201516813566098),(1587,9076640358011872919699),(1588,70426164699198327459307665),(1589,1441220604597854256),(1590,1121529912375042229),(1591,1085492868750647441),(1592,106115422830749),(1593,16175136849),(1594,1026942225639629000),(1595,9076843046387410739406),(1596,55616380669045303061651592),(1597,1121521666105114777),(1598,188023401209878),(1599,1085492869086216396),(1600,9187586567821520969938),(1601,8523413698178970935465),(1602,76473450488743995547205838),(1603,68915893012529460500758681),(1604,1139539913106366621),(1605,15503540393),(1606,132506654998697),(1607,1094496768799236243),(1608,66496823744058005826723980),(1609,9187564041576107335884),(1610,851282596369686674),(1611,139104597278893),(1612,106115422871725),(1613,157233853972505),(1614,599229476797202399425694245004),(1615,1085481872359006368),(1616,999912930018443339),(1617,15637749902),(1618,1094477525197996179),(1619,8523395674984099995783),(1620,1112517216568729770),(1621,128104447082518),(1622,96218408689799),(1623,1058449279075868826),(1624,11141120022),(1625,1094503917571219669),(1626,1112517216568729742),(1627,8191286724913870004363),(1628,122060556288147),(1629,1053944579131539622),(1630,136351656640535),(1631,9076843046387410395305),(1632,135804250398874),(1633,1630361895557537869),(1634,1094478076094881962),(1635,1139516820744831129),(1636,106115020071065),(1637,1094478076094660755),(1638,76472675500278829288685715),(1639,8892393622248183161002),(1640,113811198886033),(1641,7121294492848293650486),(1642,1112498521582665895),(1643,626472924476872039954679980202),(1644,609139949910719278484588380214),(1645,8929066404873044705419),(1646,127005338452137),(1647,103366643761299),(1648,869296444452053046),(1649,69823878797958125796335758),(1650,93698208146201735961165839),(1651,9335079444071958773914),(1652,8892330556458291241158),(1653,76473745654671270527770769),(1654,12212194965348715659298),(1655,941365585442832528),(1656,98416425255046),(1657,74357904041848494076903570),(1658,564568062428483459448483029142),(1659,1080994218401956011),(1660,1040432681274695830),(1661,788210208669253766),(1662,4722659249284238778382),(1663,1135039063399309484),(1664,1026934528051200142),(1665,129207784562858),(1666,135255299653752),(1667,72543740526655808182812814),(1668,76473745663674070125183129),(1669,11437499272096421175334),(1670,29922832695026112912244742),(1671,1139543212178514109),(1672,1108012517093924999),(1673,8892384600202501546150),(1674,1612345298024603689),(1675,16174096465),(1676,8966158051953823932563),(1677,136355549028477),(1678,68727262249052),(1679,1121528814205796553),(1680,9335174031210683580598),(1681,129207784546474),(1682,623996741613367464854040150130),(1683,15772115115),(1684,1080966175620202523),(1685,62129655578703),(1686,125906296438807),(1687,72543150073191418664124443),(1688,1026919682832433320),(1689,837768498281513018),(1690,103366643802285),(1691,842269349062525062),(1692,103366643802282),(1693,1134986279256711183),(1694,864790096045736000),(1695,576511335140114449),(1696,9076622340865188372615),(1697,8634112156672665083962),(1698,8634112154473641828406),(1699,1135039612953886892),(1700,102816283992218),(1701,999910180568653971),(1702,56630150610961),(1703,129205234262191),(1704,1094503917571063974),(1705,8966176071297988091968),(1706,76473708765689471985025241),(1707,102816753819818),(1708,101716571013289),(1709,8486416610189168345102),(1710,601709891675816319241744605248),(1711,1139547061341700269),(1712,1139539913509036205),(1713,824254950485975175),(1714,9076631350813624942742),(1715,139104396075240),(1716,1135043461982617653),(1717,73146948904731627220058258),(1718,139104395960509),(1719,1139547611231781052),(1720,73450914353572713774268550),(1722,9335151511563211866284),(1723,1058470170803527855),(1724,9113745542284175786150),(1725,1089987120515678387),(1726,135255434240206),(1727,1058448729185837225),(1728,136902151053472),(1731,1108012517094187143),(1732,96218610016391),(1733,788221753809838223),(1734,8670811983992216232071),(1735,11745288327),(1736,127005942538415),(1739,1085496717980590253),(1740,1058467972987986059),(1741,193521630543951),(1742,1053944579802652841),(1743,13577348635934797389872),(1747,11745443855),(1748,1139547610761617589),(1749,136905372598441),(1750,11437526317883373985814),(1752,999920077649698973),(1753,1058470171273437386),(1754,1094503917571219657),(1755,517946946456313882),(1756,139104060145757),(1757,129206576603278),(1759,16913465473),(1761,1117024664621293736),(1764,139101174431917),(1765,11745411211),(1766,74357866968202067710476454),(1767,124807523049625),(1768,128104850071694),(1769,1121529913046352050),(1770,1135044011470176425),(1771,8634098642579275219111),(1772,136905708314776),(1773,6936818041062713122950),(1774,1121502422637977753),(1775,1103511113872875695),(1776,1080977172481056822),(1777,14564303000),(1778,106114214731921),(1780,14020088508102268911676),(1781,129204361732238),(1782,175926223011896),(1783,193138594659002634868287946758),(1784,76171477328801312108085426),(1785,609139646203506830684535799943),(1786,102265051635847),(1788,75264524642100620843090064),(1789,13208386729564038815782),(1790,1058471270650429582),(1791,7121285487297299619964),(1792,252231818252861462),(1795,1135020365459718225),(1796,927827294809628700),(1797,1067481767030939814),(1798,130305752514731),(1800,139104396075209),(1802,76171477306278366437277864),(1803,11745214503),(1804,11744370703),(1805,8892384588107134869543),(1807,1974501),(1808,1135033563760001095),(1809,74962293209725405503021223),(1810,16617236389687902204274627612919324678),(1811,75264635363083714307678375),(1812,72846340961487381637488806),(1813,75264635363083714307678358),(1815,9298276032309361516649),(1816,114363102445710),(1817,1058467972115931278),(1818,9150675058121249792105),(1819,8670996634326321660046),(1820,1116991675178483832),(1821,129204361732262),(1823,7674777876003038527624),(1824,6567734527056520831059),(1825,8412584596256037658792),(1828,1085496718383669419),(1829,1139543211641364653),(1830,9335169527061702738093),(1831,1135043461781430389),(1832,76171477310752275358351477),(1833,1062978719843836079),(1834,124806650757288),(1835,9335137998015013806255),(1836,74962256293718160435437736),(1837,8412557571359201657000),(1838,1026919682631073959),(1839,9298249016208954138736),(1841,9150404784419448447030),(1842,136902151209129),(1843,74659692756878335638036622),(1844,999920077112828061),(1845,1099011913835569335),(1846,68915671624569631903293594),(1848,66524816007216),(1849,102816082665638),(1850,9335174032859011391672),(1853,122059884806219),(1856,13208413754460270772262),(1857,71032730772026571004960902),(1858,102816082641051),(1859,1058472370229600456),(1860,1058472918575866025),(1861,75264635322574957832405161),(1862,11437499272096421175318),(1864,1121521114201645228),(1865,1139513522210095258),(1866,1040455773703233671),(1867,1053941280395296874),(1868,8228072111824878903446),(1869,8590147598),(1870,8412566580757211185309),(1871,886434588447054839993682411584),(1872,927840490828922958),(1874,9076626847213997572243),(1875,11744403495),(1876,991312),(1877,1139547611231748280),(1878,1116991675178483841),(1879,8633913992245572591751),(1880,579425458483194356601281904807),(1881,102264782405655),(1882,12215058455),(1883,10552465453950153457742),(1884,1035926881885814886),(1886,8523413698178970861711),(1887,102266795671575),(1888,28455182449),(1889,170428060852262),(1890,1288061932712206361),(1891,1819518574713471015),(1892,1121523315305357481),(1893,12550750363),(1895,75264635336085756714516649),(1897,174242352316368503129464844244816872292370),(1898,1504258905759932430),(1899,139104396075216),(1900,1067480117562171565),(1902,73450656103665879947215002),(1903,14942425704639981224002),(1904,127005338247303),(1905,1630397080600928330),(1906,19940793260981850140194676532354359330),(1907,15053106169082238533698),(1908,74355800923858063028699251),(1909,1324114368828596230),(1910,846779546430816403),(1911,614092617278932527195276755086),(1912,123617129618052973334986786),(1913,63145794043468081231188187460934246448),(1914,56825417187140972093513867),(1916,1058460275534323857),(1917,999913480378695695),(1918,1094496770007195795),(1919,8523395675534191108231),(1920,252569993078367505851036745734),(1921,8389263389),(1922,102816082436235),(1923,1914089222441812010),(1924,113811198918795),(1925,1058467972988395667),(1926,1396193953501822998),(1927,113811198886023),(1928,113811735830663),(1929,1058467972183089287),(1930,9335137998015148130492),(1931,14351864159359312551942),(1932,1121530463808970936),(1933,9187573052624927580329),(1934,563012083009732650),(1935,132506923409578),(1936,76473745663674068514472104),(1937,1292624905967648790),(1938,11745411087),(1939,2535548816574497813501294384840738),(1940,1121529912375124149),(1941,14351864157160289263626),(1942,68723436568605),(1943,12953493683),(1944,1139543212648358057),(1945,139104395567261),(1946,1049465169229766826),(1947,921139219441970303187357696050),(1948,75264709114055402792091801),(1949,1396207697464320050),(1950,1414163272303001629),(1951,139102986346675),(1953,12685107355),(1954,9335137971074227364009),(1957,9335174031210683621558),(1958,549957784193497929607120731413282958934050),(1959,950361788171845811),(1960,4362567736),(1961,74357904082392436937375878),(1963,1062978718233125037),(1964,1004403884255731881),(1967,1067481767030939687),(1968,65289410679054060817121425),(1970,132506654941329),(1971,576519582752784426),(1972,4722884455657577725994),(1973,139101174210705),(1974,1085494517682217105),(1976,22952960055),(1977,1360014),(1978,15772115086),(1979,319503),(1980,76171514199740671642132649),(1981,1089933787355365398),(1982,30790016974874),(1983,1058458625931321514),(1984,9298280541962947199145),(1986,9187586552976436035753),(1987,1121528813870096557),(1989,70374046375958),(1990,576522879072960529),(1991,19194306615),(1992,12987642848257789526144),(1993,9187527987483609186358),(1995,102816082665614),(1996,96218677125259),(1998,564568062428483461097750470806),(1999,1089970077414260850),(2000,9150404794861318774800),(2001,1359887),(2002,9076626847211648532614),(2003,76472675473257231524511897),(2004,134702188167317),(2005,9335079425928473149594),(2006,15052993575241854238749),(2008,1392782),(2009,206716776947813),(2012,1139543762806513837),(2013,1392655),(2014,720655664368648273),(2015,2535548816574497813508442351271970),(2016,1089956880120168541),(2017,1103507265045233832),(2018,1062944631224893501),(2020,1392806),(2021,1139543212647948381),(2022,1089997561311912007),(2023,13872528070709319573559),(2024,1693419987324641335),(2025,1612345298024783910),(2026,1094478076094881946),(2027,7600878256385228685326),(2029,74960116241692341310070841),(2030,8486321985117426696206),(2032,1080962878159519856),(2033,1135039612953886909),(2034,73753441132048326315131060),(2036,120959836307539),(2037,6715299420763318321166),(2039,157234122432526),(2040,8633945489401927565418),(2041,76473745663674071198998696),(2043,9335151511563211907253),(2044,1094498969231794357),(2045,16913399937),(2046,8228076619823156764810),(2047,1058457524204880006),(2048,9335147007963584495797),(2051,1035927981598785704),(2053,1135039057962598493),(2054,1121502421430018193),(2056,126456052400296),(2057,69520835506150896605200518),(2059,623995230898868870623886991514),(2061,8191345276107340619915),(2062,1089984369185931345),(2063,9187505475537685831852),(2064,76473745659151227903459503),(2066,609139647863817380111368634513),(2067,9298276038914215903288),(2069,1135039612953878697),(2070,5111783787408652625982233968566452),(2073,71636972226331059042861204),(2075,8670987639219748421766),(2077,74356575772678101706883206),(2078,1135020366265188480),(2079,1080949682140225564),(2080,563016481593237607),(2081,1099011915513651410),(2083,1504258905692315662),(2085,8929093420972244148338),(2087,73148203377913578566598734),(2089,139104395853997),(2090,76473708765689469635887285),(2091,157234122432537),(2093,70370489188366),(2094,123616354679158742884614178),(2095,74960485208106159719006360),(2096,842269349196734603),(2098,609136323207223064474328334504),(2101,842273747645841542),(2102,74355837817346210112127114),(2103,1040455772025577647),(2107,1139544861445783740),(2108,517946396499173405),(2109,128108541165738),(2110,9187505471138766872729),(2112,12416532649),(2113,8929070911222122463402),(2117,1139547611231568050),(2118,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c4cf83e51da9 0x4747f787430d8e 0x3b407886a50e7a 0x212445a811d02b2) (w 0x233c4454159904e 0x1dbc0ac88a115c6 0x12f422e8463116e 0x1d401f805500ae)) (q (w 0x1566ae85090ab6 0x315c25e8d5b116d 0x1d402a884b08d2 0x10202ac5091aa6) (w 0x209c03a88a101b2 0x154029884b025e 0x3a6a020cd531aba 0xf940dc4055822e))) (q (q (w 0x3c40aa8ed50096 0x28d4226874501da 0x1d43aa867f12ce 0x212445a80d90ab6) (w 0x142402084db116e 0x6444b4828e8083 0x222c294822b01e6 0x1744658c570be2)) (q (w 0x13bc540884b08d2 0x36402088bd0c5a 0x1e7457b40419aa6 0x5661968fd480bb) (w 0x11f20dcc32d1989 0xf3e30586271a12 0xf966598db50711 0x251a231ce230435)))) (q (q (q (w 0x1ed4304447d886e 0x37d462c89548d8f 0x1d0e1bf8dfd08ca 0x212c3aacf110001) (w 0x2bec40b48cf8022 0x2a064e087cc92d3 0xa9415381cb1cb5 0x3c5c57d4af78a06)) (q (w 0x33160038df29967 0x96a684cfc506b5 0x354e152829f0c5e 0x3fc26adc4db1e25) (w 0x357606c868f0d12 0x2b26b9c08b0001 0x360e5ee8b830b62 0x2f926c2c4070acd))) (q (q (w 0x6ac7774d938982 0x72c2ac4d119a22 0x1c841f845598a46 0x33121f8c75b1392) (w 0x30347784cc581f2 0x2f946c98ee70a72 0x1f1c3cd82ad086a 0x24f43dc863d0a6e)) (q (w 0x13742d68104855b 0x209a26ec93d0ece 0x16b43328325178a 0x16ac40e882d207e) (w 0x41722d6c1c30552 0x2f9633285b904c6 0x161c29c825f1e99 0x3b7c2d68be50afe))))) (q (q (q (q (w 0x18f40e185371dce 0x20a440e882d12a2 0x1e6c3fe84c10bea 0x1ea449e87c70f72) (w 0x20e229cc68d1362 0x14e641c8539160a 0x14e449e84dd0005 0xe41c85f50d1a)) (q (w 0x16a226ec2b31729 0x3a29cc1e713a2 0x34c22c3c33f0686 0x16a670f8e430d7e) (w 0x3cd22d6cc8706d1 0x1ed4302403b8076 0x2ab45e385cb1053 0x1e2c2bf822d0aca))) (q (q (w 0x2d8433f86af1d82 0x2f1c4144be58632 0x1c8415589709053 0x10fc3974c0d8cfe) (w 0x303405683eb178e 0x172c62285b6990f 0x8b42b28aad17ca 0x1abc760878b0d56)) (q (w 0xc645b084730cfe 0x8b62bf80ad07d6 0xfac11683ad170d 0xd643cf85b7055e) (w 0x19fc3908ec10d56 0x2b418c8b6108e6 0x2cfc21e422d8afe 0x104c00b848e86b3)))) (q (q (q (w 0x2c6c05a83cd0d46 0x1cbc1d583590baa 0x1d1447a88d310ce 0x3b043c58967167e) (w 0x16ac68d89330f4e 0x2b418c8b6108e6 0x1cf445881d30afe 0xf9c273853c816b)) (q (w 0x1e2c2d980b506ea 0x20a45e380ad1d82 0x22c42d58d1b0afe 0x894433822102f6) (w 0x321c53740b591ea 0x20a411a8aa3016a 0x234c433822d17ca 0x346c33f86af11ea))) (q (q (w 0xc645b084730b56 0x22c4485857f015a 0x22c42d58d1b181a 0x54c03c8f16816b) (w 0x5bc2b2407982ae 0x16c43d1422d82d6 0x10fc77343598b5e 0x24021d5cb071d52)) (q (w 0x37c5e2453d974a 0x1de23cfc1611796 0x21f43ec4779825a 0x28d43c58c088fb3) (w 0x10b4568487d8fae 0x9a40ff8473075a 0x2c9458185ff128e 0x234443187cb189a)))))) (q (q (q (q (q (w 0x205c46182c101b2 0x2b467e8889a94df 0x3dec08b83d90865 0x2f2e0458b8a970f) (w 0x2e1c21584430fee 0x220c5d289150d1a 0x1a2c46f468d81e6 0x2ef444d468d8d1a)) (q (w 0x3f3a346c90f0d1a 0x24f43dc88c30a5a 0x115c61e4b8781b2 0x2f965c3891509aa) (w 0x367c604c3570c85 0x226c31589151c6a 0x15cc50c857d17ca 0x243c18888831aee))) (q (q (w 0x230c3468a771202 0x36449e87b90f36 0xafc1f6858a97cb 0x30241af85b70b76) (w 0x23c443183150626 0xfb46a788ae87db 0xc442ad88830a5a 0x2de436e867a87db)) (q (w 0xbcc14784d507b2 0x1d465788af1432 0x3cc58f8215022e 0x1a0c5f2862b1136) (w 0x113438083ed122a 0x19fc38b879b0f72 0x220c06c88c3127a 0x240448786590622)))) (q (q (q (w 0xbcc14543ed8d1a 0x19fc38080e5169a 0x16ee6788a1e8b17 0x220c4a38f992039) (w 0x28ac441468d9236 0x2d4478287f68dbb 0x246c06e86dd11be 0x67c71446dd9106)) (q (w 0x284439b4a2b8a8a 0x220c6c7891b0dba 0x28462e2890e8dbb 0x2de634082dd1e71) (w 0xaa41598d911135 0xc6448d88830f96 0x55a5f2c8af122e 0x73c6054c0d81ba))) (q (q (w 0x47419088830432 0x22bc48b891b106e 0x22bc41b891b00be 0x311621a8f0280bf) (w 0x321e093812b0e6d 0x302a68dcd0f1515 0x226a6c9c8c30632 0x364c48d8011109a)) (q (w 0x3f2c2704d939236 0x3b5c0e4842b1f3e 0x384478a4d959ace 0x279e5fd89e69b3f) (w 0x3abc26a8c870971 0x220c2c7859d1c16 0x1fdc51f86e49b43 0x1cfc1c480cd0182))))) (q (q (q (q (w 0x12ec4b48479154e 0x23cc26a8c870cf2 0x1b9426d88de8dcb 0x166c4b386ad1b42) (w 0x220c2ce8e0b1d5e 0x163c4848567078e 0xbbc50c89e70afa 0x364c48b8c0b0622)) (q (w 0x205a372c7d70f16 0xaa47dc80df0b16 0x230c00883651136 0x245c60583110dca) (w 0x21e206fc91b1b26 0x1ab44b4458b8306 0xa8a372c10312ce 0x226a43cc2d70c56))) (q (q (w 0x54c06e8879163e 0x8f415f8b2492d3 0x245471a8b871812 0x205c0a980af12d2) (w 0x24b411586ad0dca 0x2df44b383150626 0x24044788c0b1362 0x230c06c80df121e)) (q (w 0x226c10d80110352 0x220c0aa8b1f00ea 0x37e457891b0d96 0x3cc40b8cf51135) (w 0x7645a680dd01ce 0x220c47981cf01be 0x35647cf40df9236 0x220a11ec8831aae)))) (q (q (q (w 0x37c48d86cb150a 0x25c5ac814681bf 0x45c48d80dd18f2 0x1cdc066815b01be) (w 0x25e44180870106 0x220c10c8075146a 0x246c5b246e59236 0x245c6ca81f292d3)) (q (w 0x8044878605014a 0x3c5c11987af0442 0x24a426d88df00fe 0x234443188af05e6) (w 0x230c44188f311e2 0x24f43b3815b2096 0x181606f80431236 0x3a740cf8dd516ad))) (q (q (w 0x79c185833d066a 0xacc11589150c0a 0xa3414782ab055e 0x64408b868111e6) (w 0x1bec51a88830436 0x230c37289691362 0x246c06f815b2096 0x51c01a8c588c0b)) (q (w 0x35459b8063009e 0x181444d8a311f3e 0x45c44188f312d2 0x13e372815b01be) (w 0x3e7c1388ef5166d 0x23cc518850b0546 0x18e0ad86811106 0x25c03180f31135))))))) (q (q (q (q (q (q (w 0x37c08b804f01ba 0x226c74c810a809f 0x13c44180dd01e6 0xb4c08540638fee) (w 0x52425f8694812f 0x42e08b827501aa 0x42c7cf81c50ab9 0x412c461804f00c6)) (q (w 0x37c48d888302b6 0x3cc658404f8fee 0x25c11e889b02ca 0x22bc08b891b11e6) (w 0xa3a031c0df023a 0xaac04bc191040a 0x1bec191807f039a 0x26c433f8a351956))) (q (q (w 0x1cdc51e889b01e6 0x1a044688d890066 0x220c782811b1236 0x1e7c46184db11be) (w 0x42e06f811d115e 0x1d403f80970435 0x3cc4d88a350df6 0x3e7c12e8b371136)) (q (w 0x3c1446f80630216 0x47408d88af09b6 0x23443fb804f106e 0x13e06f891b1106) (w 0x1d9c26d901d09c5 0x13c049891b127a 0x28d42058b66809f 0x136c46f80e7128e)))) (q (q (q (w 0x13e02788171236 0x2842031c4bf0d21 0x144421584350a56 0x6a448083931daa) (w 0x136c46f80f31136 0x1f5c51a8ac9133e 0x1d410b81911362 0x246c4418a9d040e)) (q (w 0x312c48b4097809e 0x2184345890f1e66 0x23c4468886302a2 0x237c08e88370242) (w 0x13c69a88af09b6 0x1d9c06f80971106 0x246c4b386ad127a 0x10340c78f668217))) (q (q (w 0x16143bb848f0726 0x3eec03f8909039e 0x270c0858a35059a 0x246c46888631362) (w 0x34d445784db11be 0x37c04b8883009e 0x33742a28e48809f 0x150422940978742)) (q (w 0x9b40df40df963a 0x46e02786828217 0x1f2a11ec0750429 0x2f1c1928b6104ca) (w 0xfec4b888ae84eb 0xc9615982cd9106 0x40ca206c5410d9d 0x5746164453890a))))) (q (q (q (q (w 0x181648d89468a17 0x32bc1868ee31211 0x1984734812d078e 0x20dc4578b07097e) (w 0x220c48b832b18d6 0x1f5c3c5893d0e2e 0x13c48d89290622 0x237c49587f68657)) (q (w 0x169421a844307ee 0x3e7c6d5890f07da 0x13c44187530cf6 0xcaa1f6c3110856) (w 0x2402367c04f1756 0x33e439687b5180a 0xafc44d817b0d4e 0x23c446888631ce2))) (q (q (w 0x98c4d8892d1106 0x1b9659282a91252 0xc344ef813120d9 0xfb433d8209078a) (w 0xc9c37289150ea6 0x1b7436788370986 0x24a418883551106 0xcac32c8b250552)) (q (w 0x13c58383eb097e 0x243a1f6c6051236 0x407430b89db1926 0x83c034867d0fee) (w 0x30c05c8a2d029a 0x1f34479818904b6 0x18ac53688f30546 0x21d47cf46179106)))) (q (q (q (w 0x40ec34646cf897e 0x19ec32d887f1c1a 0x2d3408b80850972 0x1b3c0c48dcd034e) (w 0x18ac536861701ba 0x181449e87671106 0x12fc59282a90622 0x24a41f68a19160e)) (q (w 0x185e195804f1236 0x1f2403a8b8b11bd 0x218c30b889b0772 0x181421588f111a2) (w 0x13c48d83ed115e 0x6140c487cc8773 0x3e40d38d53053e 0x11bc2464617800e))) (q (q (w 0x16467c80dd0996 0x205c0bd872b0c2e 0x39c416082bf1136 0xc5c18a83b9122a) (w 0x12fc1f583ed115e 0x23cc4788863160e 0x18144d889c31106 0x2c94154892904c6)) (q (w 0xcac32c804f1236 0xee6027885c8657 0xe2c28f8a1d1201 0x22c66884270322) (w 0x10d422188df0fee 0xfb6215804f1106 0x84c0128059200d 0x73c6c288de8cb7)))))) (q (q (q (q (q (w 0x144432d8219084e 0x72428b84f51202 0x1f5c3c5804f1106 0x171429585c30afa) (w 0x2b2448a83ed121e 0x1814215891b1362 0xe2c203904e89eb 0x101e1e3842b009e)) (q (w 0x196e4808bbd15a1 0x73c2b384070a22 0x13c44184f5042e 0x15f43eb878b125a) (w 0x14ac76b89090b86 0x24541f6890f0b8a 0x10ac48d89b11592 0x196a27ac11b0c0a))) (q (q (w 0x21c80e465b809e 0xacc44d80590eaa 0x86c32d85090bfe 0x171429584f50322) (w 0x245408d83ed121e 0x2b24496804f1106 0x1814215891b1362 0x237c32387f68237)) (q (w 0x13c44184350886 0x3ddc10a43ed8856 0x73c2b384070a22 0x15f44848901200e) (w 0x36ac2e18ed7163a 0x1e2c4d88ac91106 0x246c4b386ad0fae 0xee61dc86050856)))) (q (q (q (w 0x86c0c885110a79 0x237c3fb838b0116 0x243c21a844307da 0x2b2402788830772) (w 0xee6302891b1362 0xee429585b31421 0xcac302842b0236 0x5ec76f8b068237)) (q (w 0x1fdc1dcc21f0882 0x86c473808b04ba 0x218c0c881b5042e 0x245c48d88f111a2) (w 0x220c2e18dab0236 0x13d6302842b0656 0x109c03a885d0429 0x13c27a85110716))) (q (q (w 0x259c35689b11592 0x14ac58e89011236 0x856302842b0b8a 0x237c2158b1d1f99) (w 0x8a227ac605042a 0x1a5c35281ff0dd2 0x28d4025801d1a1a 0x97439b80ab02aa)) (q (w 0x86c20a88e7010e 0x6d47bb82171b96 0x13d4288850d0322 0x85446f901d086e) (w 0x170c2e289010a56 0x23444318dab163a 0x1f1c4d88ac911e2 0x1ab43eb899f127a))))) (q (q (q (q (w 0x1814215891b12ce 0x220c08d89170656 0x2c544b88122842b 0x234443182b301de) (w 0x18c463341238096 0x1645f281a90453 0x28d460681231136 0x1cdc20a80ab02aa)) (q (w 0x22c041808711be 0x24f438b804f1106 0x259c35687d7133e 0x245408d89171236) (w 0xee2091c075042a 0x24f438b8bbb128a 0x69c0d480588773 0xc445f1884c89eb))) (q (q (w 0x25dc4b8835b115e 0x64427a889b0566 0x26c437d81230436 0x1fdc49e87171106) (w 0x245c10a89150772 0x246c302832b0236 0x218c46888f1009e 0x55402281d48247)) (q (w 0x3ac32e8be30ace 0x18fc4bb828d01de 0x7fc37581c1036a 0x25c41ad88af0622) (w 0x218c19282b31212 0x1bec49688f111a2 0x1ab43eb878b1362 0x24f438b8bbb12ce)))) (q (q (q (w 0x3dc1148be483ab 0x237c39b805914de 0x372c10d808b010e 0x101c0ea889b09ea) (w 0x24541dc87f70246 0x234443185ab042a 0x246c027888311e2 0x245c19583550c0a)) (q (w 0x2f9441441238236 0x14e444d82ab115e 0x240448481a9059a 0x14740e785110ace) (w 0x86c10c83c70322 0x1fdc1c5808b084a 0x16c42d983ed11be 0x48c48784350886))) (q (q (w 0x218c195811b122e 0x2b24027888311e2 0x1e2c49e87171362 0x1814215891b0fae) (w 0x3064721805e8237 0x3cd4104901f06ca 0x17146d58b1d0b86 0x48e008888311e6)) (q (w 0x71c80680731c7d 0x335434141d58306 0x22c212821b03aa 0x10d41f688df03ab) (w 0x220c3fb8123121e 0x44302842b009e 0x48e32c811b1186 0xd94721833f00bd)))))))) (q (q (q (q (q (q (q (w 0x3cd410488e7203e 0x17146d58b1d0b86 0x19640918443121e 0x1814215888311e6) (w 0x17e08d88c30022 0xfb446f81d50fed 0x2d3c48784350886 0x13c441805f122e)) (q (w 0x230c00886050856 0xaa42ff405f8236 0x16747cf834106ca 0x170c02f89151236) (w 0x46c46185c50a56 0x3132091c6050856 0x46c461815f1f82 0x3e7a02fc05f122a))) (q (q (w 0x17c56e8369041a 0x170c80e8123122e 0x230c46f8435121e 0x17e302842b0236) (w 0x1d45e28983102d 0x171402f8dd10396 0x237c80e8435121e 0x246c4b386ad1106)) (q (w 0x230c008889b0856 0x220a02fc6050236 0x10ac48d804f1796 0x46c46180111136) (w 0x109a091c05f0c0a 0x8f40afc21b0a32 0x1fdc221890f0b8a 0x230c008805f0246)))) (q (q (q (w 0x1ab4302842b0236 0x246c027888312ce 0x17e733821a809f 0x15d208dc15f0b89) (w 0x2d1a091c5c10a2a 0x3645a687cb05e6 0x18e43e5415f86aa 0x26da0eac35501b2)) (q (w 0x176426f421583ce 0x14a42b884bb097e 0x37431880d918ae 0x212c05e80c10352) (w 0x440df89b703d2 0x8a60d4821b00ea 0x6fc11480230435 0x363c42542298352))) (q (q (w 0x8540d4863118ca 0xe2c507423d8022 0x72c10d89fb00ea 0x441218dcd05da) (w 0x8a410a81a90c62 0x3ec11e42cd8206 0x6a431882cd18ca 0x3ee31a8103042a)) (q (w 0x373416a8e3b1a79 0x8a40d486310486 0x4407d88c5042a 0x96c1658d90847b) (w 0x8a407d88c5047a 0x148207dc011042a 0x364410b826d05a6 0x6a445d80fb1012))))) (q (q (q (q (w 0x3ee00888730452 0x85c6c381cb03b5 0x6a431880111b22 0x8a40d485db09de) (w 0x3ee008887301f6 0x156483784190b85 0x76e3188d910352 0x1f5c4cf8bf10825)) (q (w 0x3642ac81db116e 0x1d4837838b0352 0x364407d84eb0c62 0x20220edc01110e6) (w 0x3640ed82d7179e 0x444398d9100ea 0x21cc07d81a91c16 0x21cc0d4821b0022))) (q (q (w 0x363c6ed41db8022 0x764180830715ee 0x26440d4863103b6 0x4443980fb09d6) (w 0x5fc07b8ad283b7 0x157210ac01103e6 0x6fc06e81a901b2 0x85c008887303b6)) (q (w 0x76e00888730352 0x9440df80dd0c89 0x76c047808d1096 0x17fa114c01110e6) (w 0x4446280d90a56 0x9c5dc423d8552 0x21cc0d4823d13f6 0x37e211ec0110452)))) (q (q (q (w 0x364411e8b1d1612 0x8a443981a90c62 0x19dc463423d8022 0x106c2ef82071e3a) (w 0x6840df84e51c16 0x73c4258d8f1b0e 0x18c445d82171b96 0x3ec45f88730352)) (q (w 0xb3600888c103b6 0x212c0c481a103e5 0x3ec10b8dcb059a 0x21cc0d481db14f6) (w 0x86c0088229047a 0x68600888730352 0x21cc0d081a91e49 0x417c10a41a18022))) (q (q (w 0x11340ab42298022 0x231c2bf85650f1a 0x81c4c78d6f1182 0x8a41658e9111ce) (w 0x1d40e78d91117e 0x3dc06e80fb1a32 0x94429484e5037e 0x85c6e581db1096)) (q (w 0x3b840d4821b0116 0x18c400888730342 0x231443d8e6a8453 0x30411482d51b3a) (w 0xaa44258251037e 0x6846c88dcb1dc2 0x21cc0d480fb03b6 0x2c5a07dc01101b2)))))) (q (q (q (q (q (w 0x135422e84b9078e 0x8a608b81a1810a 0xbe211ec5f516c1 0x1c043578d0b1d4e) (w 0x354402742cd846a 0x20645a7881485db 0x2a42192c68f0d26 0xcae11a83511746)) (q (w 0xc9634483251035 0xbac5cc8a2b0741 0x58a1f6c4eb1452 0x72c2e2809d025a) (w 0x44253827705d6 0x278464c901f06d2 0xccc69c830706ca 0x1d451b905a85d7))) (q (q (w 0x326480f82eb022e 0x3ad4199836513c2 0x10e449b42eb8022 0x446ba88990be6) (w 0x101e19983650552 0xb9c50783931fb9 0x2bbc44e87e5080e 0x8ac7f589e1203e)) (q (w 0x4419983650552 0x362478780271fae 0x27ac76e822b12ea 0xaa403a821305d6) (w 0x326469c81e51a9e 0x44199836513c2 0x13cc30984a6804f 0x27840b281c5060e)))) (q (q (q (w 0x9c10d41658666 0xd9464c8d3902ca 0x1ec44740278666 0x1ec47041658fca) (w 0x265401342e78ff2 0xccc1b286591932 0x17c0458162804f 0x9dc55f84a90276)) (q (w 0x1a0c31983ed14ae 0x19644ca836909b6 0x44810908303ce 0x17e199802706ca) (w 0x4ec0b18f6520a9 0xfb452b8277157e 0x1d8c32c899506d2 0x44810908303ce))) (q (q (w 0x4ee199802706ca 0xbae52b84a30efd 0x58c53d812d1ad5 0x7142e2821b013a) (w 0x1a0c1758d310396 0x1d8c02f813b0c66 0x4084841899503ce 0x1964008836506d2)) (q (w 0x17e013833313c2 0x9c02f81d90789 0x17e00080278022 0x138a09dc6931131) (w 0x1a4c6ae41cb8d1e 0xfb6344886c85d7 0x101e06c805f1ff5 0x13a20cc6891209))))) (q (q (q (q (w 0xcb41f644398fa2 0x362251c0d9065e 0x1a2444f4325864a 0x3f0a253c0d90022) (w 0x1a3c45844f38a0e 0x147634488b28a33 0x12c42788e8b1ca9 0x325412b80c70c16)) (q (w 0x28dc7fd8333068a 0x148613780d90022 0x13a29ec6891075 0xd0475645598be2) (w 0x3622aec0d9068a 0x1a4c45645d980be 0x17c634988348bb7 0x3f82302cdd3009d))) (q (q (w 0xd0430c46458d26 0x196e34988fe8c33 0x3c8232ec69311b9 0x19de4fc860b1d9e) (w 0xbea344c6131fed 0x2eda18dc31b0462 0xb6c322468d88ba 0x1b3e845804e8d27)) (q (w 0x36417082db07d9 0x364170869285b7 0x1a3e34788388d27 0x274a36ec9e7146d) (w 0x58a372ca371c3e 0xda43728f6509aa 0x1b742ce8ead0d7e 0x9dc33c8a3701b2)))) (q (q (q (w 0x1b742ce8ead06ca 0x382a0b1ca3701b2 0x36400080111d62 0x387c6cf8163004e) (w 0x1b742ce800101b2 0x17647a24027946e 0x451b8365004e 0x382c6b7402781b2)) (q (w 0x1d64700804f0322 0xaa42ed8ec5023a 0x3724171832501ca 0x473286190c8a) (w 0x440138b4f0276 0x369c577416381b2 0x19ec0278209046a 0x58c2f884d50f3a))) (q (q (w 0xb8c19284070bb6 0x18643228dc90552 0x473280110276 0x58e06c8027169e) (w 0x406c901f004d 0x9e06c836513c2 0x50404c83f500dd 0x8444bf85770cf6)) (q (w 0x26cc0ee85970432 0x3640008163004e 0x194473a8550804f 0x343c51b406f9442) (w 0x1bc6984099804e 0xd041a28ba10ae6 0xd8400086730ce2 0x506268802701b2))))))) (q (q (q (q (q (q (w 0xe4c17c870b081d 0x2ad432e865b046a 0x13c5d2813b0bb6 0x15c469084a107b2) (w 0x445a78141078e 0x36401383330622 0x61c7564141839e 0x9c1a083450132)) (q (w 0x37446b3409981b2 0xd041a28ead146e 0x58e00080d9004e 0x2620a0c1410131) (w 0x15d42808e5500de 0x19cc3388341068a 0x134401380d906c2 0x176c58685f080df))) (q (q (w 0x5841928099169e 0xc4403781cf0282 0x9c06c8333068e 0xd145a7869280df) (w 0x364037836b004e 0x2824033406f8132 0x4450689c10896 0x15842158a3701b2)) (q (w 0x3cc41b58a25013a 0x58c51b8ed71e8a 0x1bc4e08d310666 0x9c1a08001068a) (w 0x2b3c09d406781b2 0xd1c2f8811d0022 0x2d3c01383330bb6 0x3d2c66b409981b2)))) (q (q (q (w 0x2a8c17e804f039e 0x17c408e80990e22 0x2d3c80f813b0bb6 0x4403789c100ce) (w 0xccc1a383450622 0x19e00080d9004e 0x744058826514b5 0x174427d801f03a6)) (q (w 0x1594116836f0baa 0x1e2c3d48dfb0a26 0x27dc387870d129a 0x6cc1888aa313ea) (w 0x139c11a81910afa 0x382c0cf8a2505d6 0xccc51b858b0b82 0x1574000806701b2))) (q (q (w 0x47441c406f804e 0xd1c4a68dfb0c76 0x1b1a04cc0d9004e 0x13fc31b82650d4e) (w 0x17440b581d108e2 0x1c3c3d582f90baa 0x9c18886590132 0xf1c7f4409989ce)) (q (w 0x1e343d685630baa 0x1bc08b8099059a 0xbac188823509ce 0x64419b857d0366) (w 0x1704705819f144a 0x3641998a370b16 0x9c2ae800100ce 0xd1c08e868e80df))))) (q (q (q (q (w 0x17ba04cc0d9004e 0x1b1411589c31ee2 0x2640798b1f13ee 0x6446eb806f009e) (w 0x162c2e0866f1c16 0xc440008a370aba 0x9c1998341068a 0x36da037c06701b2)) (q (w 0x61c33b804f0622 0x2d3c29083450c8a 0x19c013834100de 0x2d3c2f8811d01b2) (w 0x364013834700de 0x28345a7813a80cf 0x19e03380d90022 0xccc0338b4f0bb5))) (q (q (w 0x55a037c0d9004e 0x2660c880f3137e 0xccc033806f0a31 0x13a013c0d9004e) (w 0x9c6df4067903e 0x4ee4ae804e80df 0x3a0a0a0cf87200d 0xb8404e81a51442)) (q (w 0x401c2e281831baa 0x1bc01380111e6a 0x410c8217004a 0x154c1b2402581b2) (w 0x1b1437d828d0552 0x2e7419280e502ae 0x94314854107fa 0x85c0c88e1f00de)))) (q (q (q (w 0x364000821900ea 0xb6a012c027094e 0xdac1b48d810282 0x1bc0138011004a) (w 0x9c7fd800101b2 0x5060138ffa804b 0xdac1b48207203d 0x36470f802500de)) (q (w 0x444c241638002 0xd942e0864903b2 0x8244c784f1040e 0x774037814101b2) (w 0x37ea0d9c0250002 0x2bbc4a680751c2e 0x147474682350dfa 0xaa40ee82eb03b2))) (q (q (w 0x263c20c85c10a56 0xb8c19280e50412 0x4012820706ca 0x9c03784a701b2) (w 0x8440d9804e8423 0x24941f641b38282 0x9c06c86271e52 0x299a108c06f0282)) (q (w 0x1c443568bd51c32 0x940e7823505f2 0x9c25380f30002 0xb367bc84a2845b) (w 0x844027822d0a3a 0x6cc16d83650622 0x406c8025004e 0xb320d9c06f0282)))))) (q (q (q (q (q (w 0x1bc0008025004e 0x82432683648423 0x9403780d9040e 0x2a7c1f642cd8366) (w 0xb6c0d283650a9a 0x28fc24c8475059a 0x189c0d9802701b2 0x2c2c59a41a580de)) (q (w 0xc44108851d023a 0x57407983650a7a 0xb340d284a705b6 0x1bc013814102c6) (w 0x9606c8025039e 0xc44108822d0a39 0x36416682db06ca 0x94027806f004e))) (q (q (w 0x1b2c012c0271ff6 0x55a037cb1f004f 0x945b240d980ea 0x1ab406c41418432) (w 0x8ac079828f0dfe 0x1d940978191061e 0x22747848219011e 0x50206cc2170336)) (q (w 0xc3c126889d01e6 0x23c0bf4141825e 0xc3471c8a9d1e12 0x2ed40a080d91842) (w 0x339451a40d98282 0x3cc012867f0e02 0x2b8c187822b113a 0x30c40d382168283)))) (q (q (q (w 0x58e18680070282 0x22744818b6f11c1 0x3640b18765049a 0x23dc0ef4163804a) (w 0x2c40e08a5a834b 0x37ec0fa8929003e 0x6446988b51129e 0x3e644d5896d0ff2)) (q (w 0x17440d289190bfa 0x26c456487a90baa 0x23143f1890b09ce 0xc3466d83110022) (w 0x8ac0b1803f1842 0x23dc43388f511a6 0x13c06c890311c2 0xc3c012814114ee))) (q (q (w 0x22744e68bd4803f 0x7c10b81910352 0x1d40f3830f0456 0x29ec5da4141950e) (w 0x58e0f3814101b2 0x14c0b18087142d 0x305444e40538282 0x3e720a0c0250022)) (q (w 0x227440c824d1a92 0x23dc06e80f301ce 0x9403a812f146a 0xaa414f889c82c7) (w 0x1ab4012835b17aa 0x259c18882130e2e 0x31c185830f127a 0x23140b18a4f1376))))) (q (q (q (q (w 0x1d4005812f0282 0x1d920a0c02500a6 0x11da0b1c0870106 0x39b47c841a58d0e) (w 0x33d474c81d90d7a 0x227440c8117034a 0x37407980e70e7e 0x259c5a887670d5a)) (q (w 0x14c47088f7127a 0x940a081630ff2 0x156012805480a7 0x37407981eb1139) (w 0x1fe4029805516a2 0x238403a814102c6 0x32940274053804a 0xb4c1648ac680ab))) (q (q (w 0x227440c824d053e 0x37447b80f301ce 0x1d9406c821303b2 0x14e029808d011e) (w 0x14c0a0c0251469 0x8f4460405380ea 0x24a20b1c8c7117e 0x9445688c112d6)) (q (w 0x6ce07d876e834b 0x3eb20e0c025160d 0x1fc0a881191f16 0x1dbc3034119804a) (w 0x222c35280fb0e9e 0x4645a68b1f01da 0x22d4424807d00fe 0x270c26188b71172)))) (q (q (q (w 0x944b386ad1362 0x22840f5888a8233 0x3fbc5ea80dd022e 0x1ab408c8a3502aa) (w 0x70401285c712ce 0x208cc82709b6 0x3c8c5ea41df86a6 0x84607980751d7a)) (q (w 0x84e10d844d1f1d 0x259a116c1ab0001 0x944af42cd804a 0xb86809800085b7) (w 0x2cca175c2010b11 0x944d04325804a 0xe0018834866f 0x306c1d783e916d9))) (q (q (w 0x11c03f86a50e7a 0x259c3a2840f0826 0x3a7c460435b804a 0x2ffc30a904286c3) (w 0x8d415586e286df 0xb4c7ac43e9837a 0x10dc4d28bc087db 0x316480d43f5804a)) (q (w 0x2ff2203c3db09b6 0x171c12d440f89de 0x1066317804e84b7 0x13a238c627009d) (w 0x9240274245848a 0x92e125804e8493 0x13a251c60f009d 0x184c02744a78c2a))))))))) (q (q (q (q (q (q (q (q (w 0x14662f5804e89f7 0x13a28ec5e9009d 0x17bc02745218bda 0x13be277804e8a7b) (w 0x13a2a8c5c70c41 0x171c275455392ea 0x15762ef804e89d7 0x13a2b0c5e7009d)) (q (w 0x941af45898bba 0x9662e3825886bf 0x137a271c02509c5 0x182c02744df804a) (w 0x176e308804e8bb3 0x190a2eec0250c81 0x9431e45df804a 0x17a6012863e8bcf))) (q (q (w 0x11aa232c465009d 0x11a4027446b8b8e 0x17962f2804e88d3 0x16e22f0c5e1009d) (w 0x942da45b9804a 0x17ae01286628b6b 0x16da2f6c0250cd1 0x9433245b7804a)) (q (w 0x138601284e08bdf 0x13a2f8c0250ccd 0x171c319460b8c5a 0x93e127804e8c1f) (w 0x13a12bc5c704ad 0x94c027460d8c1a 0x946128804e84a7 0x29da308c6c9009d)))) (q (q (q (w 0x9459046138b8e 0x1866546804e8c2b 0x13a310c76d009d 0x945a346278dae) (w 0x18be0128a788c5b 0x27ca319c025165d 0x171c5f04637804a 0x18f6498804e8c77)) (q (w 0x2c0a31fc0251279 0x945f44641804a 0x1916012867e8c87 0x24ca324c0251361) (w 0x943eb464d804a 0x19760128b7c8cb7 0x2d32331cab7009d 0x171c6284665804a))) (q (q (w 0x19a62e38c3c8ccf 0x13a338c965009d 0x323c027467798da 0x1a1e2e38bec8cff) (w 0x5e2347c5c70fa5 0x1efc02741798b8e 0x7860f0804e8d27 0x13a35ec025128d)) (q (w 0x2aac02740ff81fe 0x1b262e38cda8d8f 0x1ad2365ccd9009d 0x944a746b58b8e) (w 0x1b76665804e8daf 0x13a372c025185d 0x37c402746e993f2 0x1c2e5c7804e8dfb))))) (q (q (q (q (w 0x393a386c0251705 0x171c726470f8b8e 0x1cf62e38e5e8e6f 0x13a3a7c5c71ca1) (w 0x35bc0274759967a 0x1dfe01289528edb 0x13a3c6c5c71731 0x33cc027479f9d56)) (q (w 0x1dee3bd804e8f57 0x2d2a3dfc025135d 0x9449447cb804a 0x1f464f1804e8f9b) (w 0x13a3e9cc07009d 0x3d2c02747d79726 0x205e54b804e8fef 0x3da240fcefd009d))) (q (q (w 0x3c6c0274829804a 0x212e0128fb2906f 0x3e2a426c0251815 0x947c84863804a) (w 0x21d62e38ae090e7 0x13a43dcfe5009d 0x4004027487f9ff2 0x1276012849c9107)) (q (w 0x40b244dc5c7204d 0x410c02748af8b8e 0x22ee2e39054916b 0x3ee2461d017009d) (w 0x3fcc02748d18b8e 0x237e589804e91a7 0x29b22ffc0250bfd 0x9402848f18b8e)))) (q (q (q (w 0x232e465804e80a3 0x7b2423c025108d 0x9421941ed8b8e 0xffe2e383fe8867) (w 0x2c62479c5c712b1 0x9469f49018b8e 0xc0e181804e9213 0x2af2487cedd009d)) (q (w 0x2b8c02749158b8e 0x11de2e38476922f 0x2c9248dc5c72105 0x12c40274925804a) (w 0x24a6502804e8963 0x1e82498c5c72049 0x26f402747a1804a 0x24de0128cfc9267))) (q (q (w 0x3b4a1a8c02506a1 0x94083493d804a 0x251e0128b68820f 0x13a4a7c0251ecd) (w 0x2e1402746858d0a 0xfee01283fa92a7 0x1da23c8c5c70f21 0x171c1ee4769804a)) (q (w 0x25660128b6687bb 0x13a084c109009d 0x941914297852e 0x166601285988647) (w 0x13a163c5c7058d 0x171c16841eb83d6 0x25762e38c3285a3 0x2a424afc0252079)))))) (q (q (q (q (q (w 0xa740274965804a 0x259e4f4804e853b 0xf124b4c02514d5 0x320402743c58b8e) (w 0x25d62e38aea92db 0x13a4c2c0251661 0x94630479d8f3a 0x26865f7804e932b)) (q (w 0x13a20fc41f009d 0x2a9402749a5959a 0x26be0128f8c9357 0x2dca4d8c0251955) (w 0x171c5a249bd804a 0x27360128c4a937f 0x2bb24efc5c71939 0x30a402749e3804a))) (q (q (w 0xf3e1e7804e93d3 0x13a0acc159009d 0xf9402741b98372 0x106020804e87cb) (w 0x2a224f9c0251b05 0x171c66249f5804a 0x17602e804e93ef 0x34224fccd71009d)) (q (w 0x9415649fb804a 0x28162e38d7a855b 0xfc223ec02508f9 0x1d0c02743f1804a) (w 0xeae01283aa8e87 0x21f2504c5c71aa9 0x9413a487d804a 0xee601283b884eb)))) (q (q (q (w 0x13a0edc5c703b5 0x947794a0d9ea6 0x96012832a941f 0x13a195c5c70ec5) (w 0x304402745c78d12 0x1ac6358804e8d13 0x13a08cc119009d 0x103c027436f86de)) (q (w 0x103e7d087e8809f 0x1e6472a85030a45 0x25ac45647638d02 0x284624a8f6092d7) (w 0x292a50bc15b1445 0x18fc3e34a198306 0x79c4ae89f89447 0x19e42cd861c93f3))) (q (q (w 0x3c1a2cdc18d0cf6 0x17ba30ec65b09ce 0x34ac7c94a258632 0x14b46fd4a29911e) (w 0x28d603a8a52945b 0x228a1e1c43f0785 0x18b251bc8ad0d16 0x73c4a74a4b846a)) (q (w 0x295e345889894a7 0x73471f81b1006d 0x2a6441e864b0f66 0x13ac2d280730c76) (w 0x11fc1c483bf1426 0x199201bc89310b2 0x154463d811d1d6a 0x11fc33480370312))))) (q (q (q (q (w 0x136c3c883b310b2 0x1a2c4ed888f0fca 0x208c25f88930b56 0x17c44484e30856) (w 0x1a0c65485c4806f 0x38342b18d450002 0x1ce2be8897078e 0x1e2c0398ae90cd1)) (q (w 0x2d3c343805f0cb6 0x136c08e899480e7 0x126c6708073178a 0x22645a78b5b11a2) (w 0x12fc02f8889006e 0xde271842b1046 0x136c4478b430c3d 0x131c44688411122))) (q (q (w 0x11d4333407389c6 0xea421e41b1961e 0x1a9c2958fad0bce 0x159c2b181f70b8a) (w 0x2a3c18883c706ba 0xdfc23f84750cf2 0x2cfc31f87b90856 0xafc32d878b059a)) (q (w 0x31fc25f86910576 0x1c842268b3f00e6 0x15f444b8645059a 0x22745f5868716b6) (w 0x224c44688411122 0x222c2718823097e 0x35145584073806e 0xe241e3883d1a3e)))) (q (q (q (w 0x225c3c888930cd2 0xb3c6a241cd89d6 0x3d441e385630552 0x2b9c1888a8f0afa) (w 0x7341bf845708ea 0x31ec44b865b0f16 0x73644987910766 0x1eec44a8d450bf5)) (q (w 0x6c432483ff1592 0x223c31a88991122 0xb3e60f8c348363 0x10c439687850361) (w 0x223444881cd111e 0xdc44584c3098e 0x10ac44c8073059e 0x224c25f882309c6))) (q (q (w 0x225475a89468363 0xf244478c7b039b 0x13ac0d884db183e 0x224c44c8073059e) (w 0x1ce271842b097e 0x16c433d83110f99 0x35141e385630afa 0x29d41bf883d0cd2)) (q (w 0x1e4426d85ab1126 0x196c3c584eb112e 0x1a9c19387cc8363 0x282c15f82bb0786) (w 0x1e441d981b1113a 0x1b9c21f888f1f5a 0x138c01b888b00e6 0x224c44688411122))))))) (q (q (q (q (q (q (w 0xde41184c3097e 0x70401b863f0ecd 0x1ce08b8664806f 0x6c644f85a31045) (w 0x8f444c4037806e 0x10f64e18648864f 0xdc0968eb50ed1 0x227c1548b0488ff)) (q (w 0x3341e08ccd021a 0x36c423a846b092e 0x7043b484bf01ba 0xf0644e8037025a) (w 0xfe464844c388fe 0x2be42698ad908d6 0x130c63d84950926 0xdc449812d08fe))) (q (q (w 0x11fe25f81c087f3 0xd9c1548a930c81 0x2e345824367868e 0xdc4458367113e) (w 0x11bc59d44c3913a 0x1b3435387330e5e 0x1b9c2d9835d062a 0x2104448889912a2)) (q (w 0x1d9c38b8889111a 0xfac1668b3f0c7e 0xafc15d83ad0382 0xd72263c89d0c72) (w 0x10fc1e1872f0142 0xbe42e582288143 0x16ce0e88315109a 0x16cc36887610995)))) (q (q (q (w 0x28444c8a8b112e 0x17cc2fb85f5113e 0x177c2f382bb057e 0x4d444688411122) (w 0x1c5c44e8889006e 0x1abc32487a90f72 0xfac32d878b0c8a 0x18fc3b38adb0382)) (q (w 0xc5457e89248143 0x17e40ea86390e5e 0x171426341d58bee 0x14ac1d681d50c82) (w 0x70421583eb0142 0x18fc3b384c315b6 0x22344208891113a 0x28623f83f91112))) (q (q (w 0x1c5a0eac76709c5 0x8ac29044c38c7e 0x17ee27782968b67 0x50230fc45d0a39) (w 0xc647a8464b9d6a 0x1772343c889113e 0x275c2f747338be6 0x70c7df47618e32)) (q (w 0x16dc0e085b9075a 0x18fc3cd87cd124a 0x1e74687876c8b6f 0x274c2ce8bfa8edb) (w 0x10e46af47bb8316 0x37b41598c5a9427 0x1c842268a130232 0x7c472583110c8a))))) (q (q (q (q (w 0x16743dd867b068a 0xd162ce818b0eda 0x37ec7a882810ba1 0x22a445088ab1a86) (w 0xa0632487a91592 0x174c3b6c1171fd1 0xfcc14082351b6e 0x19243d485f320a6)) (q (w 0x152c559852b11a2 0x3e1c10386131506 0x392c2ce867b0622 0x1eec64b818b068a) (w 0x3d42140c59d0b82 0x357a1f9c8a10056 0x45c6db47bb8502 0x84454e4a1399ce))) (q (q (w 0x18ec23c8a1309b6 0xc440c589d3192e 0x1cdc3dd859d17f6 0xd1411a84eb0502) (w 0x234413f83f30002 0xa0439b833b0622 0x16745d743f3868a 0xa0439b83f30f76)) (q (w 0x1cda140c001068a 0x2fe43c943458696 0x1e1c4328f3687e7 0xabc36886a70f62) (w 0x76480346d18556 0x37b239bc0010306 0x238445b85e9125e 0x151c49445e98e82)))) (q (q (q (w 0x36c05d85588f27 0x2ee242827d1f52 0x37a06dc5f30b65 0x27140aa427d8c16) (w 0x1a943a5807d0c0e 0x3c439789dd0b0a 0x315444f448581da 0x121423684c10712)) (q (w 0x2d0c27183eb0856 0x2234420889109be 0x16ce2778c171126 0x163c33183f30711) (w 0xfce2778c170c16 0x1884295837f0e15 0x22d42f983f30bce 0x2724496848b08ba))) (q (q (w 0x22742d987670ed6 0x224c30584ef04fa 0x10b4242427d880a 0x224444e86bd1686) (w 0xb344cd888d1082 0x18342728ab887e7 0xfcc249847112da 0x2b2475a846d08ca)) (q (w 0x59420944858c92 0x16fc202842b08a2 0x1644272850d0a56 0x11bc6204413982e) (w 0x266c59f83f309be 0xaa44b843f3859a 0x31ec5ce86551116 0xfcc238854b1126)))))) (q (q (q (q (q (w 0x2b2424284130712 0x191432487450e42 0x3ad4449889f059a 0x1a2c44c827d112a) (w 0xe3c35e427d9112 0x9f6345889904fa 0x13cc0038d970359 0x119403388b50f56)) (q (w 0x295c60b85430712 0x13bc176863d0392 0xe2c1c988950c16 0x190a033c89304fa) (w 0x10ac35e41ad8f0a 0x2bec17a8b6084fb 0xf1c58d85670b92 0x2cec4218127096a))) (q (q (w 0x9f42bf85091dfe 0x225c1668b3f0d5a 0x1f9432687890766 0x10fc4ee86f50886) (w 0x224435e83eb0982 0x101c63d8805111a 0xe2423a8db11112 0x12fc26d80371126)) (q (w 0xf32176c4050382 0x351430e856303a6 0x36c444482ed112a 0x136c01b838908ea) (w 0x224c1d988970afe 0x1ce43268789097e 0xfac260843f13ba 0x224420286bd0382)))) (q (q (q (w 0x2e7c2b142ed911a 0x225c44a8d450c3a 0x277444c87390afe 0xdfc1d3883d17ee) (w 0x225c447888d1122 0x32cc4ee43f389d6 0x35142868391072e 0x171429585411f26)) (q (w 0x11d444c8db11112 0xecc1f9838905da 0x2104448888f09b6 0x12fc13e8037111a) (w 0x192456486bd07d6 0xb34356864d0f12 0x13044498c7b100a 0x2c740e642ed8382))) (q (q (w 0x22644498c7b04fa 0x73635e82ed086a 0x22445e1845f0e4d 0x30d427583c9111a) (w 0x101421a84311132 0x31ec1f58037026a 0x2c72176c89f1126 0x20f453a43c984fa)) (q (w 0x12fc1e483b309d6 0xbb4447889f1126 0x1af432489c3039a 0x224c1d943f38382) (w 0x270c0e682ed111e 0xbb60e086bd0c92 0x101e22f84730dc9 0x10fc1768d450e4e))))) (q (q (q (q (w 0xdc09a888d1122 0x73435e81c107d6 0xeb432742ed87e6 0x351420387270827) (w 0x22541768899186a 0x22440e6889f07e6 0xdc09a8893111a 0x2b2435e81c107d6)) (q (w 0x25a411d41cd8c92 0x179c12f84610f7a 0x2c1437886e50ba2 0x104c393872d1cc6) (w 0x224444a8d45080e 0xdc09a888d1082 0x24b435e81c107d6 0x275c32487a91592))) (q (q (w 0x97e44b889d0c9a 0x8f47df82630585 0x1cb438287850c86 0x2c142f383ad0386) (w 0x210444884c11cc6 0xbb644e83eb111a 0x10ac21a85c51131 0x307c47943f38a56)) (q (w 0x227473185e688a3 0x114444f83f307fa 0x192449681c1097e 0x1a2c44c86bd0856) (w 0x3b7c73181ac87e7 0x6b644e888d1122 0x1c9c2368f650711 0x14241f981cd035a)))) (q (q (q (w 0x4d4449888d1122 0xfac324892d006e 0x1f9434588990382 0x190a1f9c6bd086e) (w 0x1c9c239846f15e2 0x1af449689c307d6 0x142432c81c10c92 0xdc09a888d1122)) (q (w 0x24b40d644518b56 0x114444f81c10c92 0x114644e85090b56 0x225c17681030935) (w 0x223c44985090766 0x192449686bd0382 0x131c2f342ed839a 0x1c9c26d83c108e6))) (q (q (w 0x223c09a888d1122 0x10fc1f58649125a 0x56c1b3888b1416 0x1af422187e50936) (w 0x70425f889f006e 0x7341768899113a 0x1ecc1a488ba86cf 0x11041a287e51eda)) (q (w 0xd9c44f8451074e 0x223c35e81cd05da 0x10c435e42ed806e 0x31a21a2c2ed07e6) (w 0x251c2ab884301ba 0x225451f85c518ba 0x22643f28345014a 0x136c447868b086e)))))))) (q (q (q (q (q (q (w 0xdc44980a10002 0x73424d827d0d7a 0xbb41d9825e8143 0x56c3f28437111e) (w 0xdc449849b0142 0x378c050c1cd0d7a 0x97e5f580a0839b 0x1af43c88437111d)) (q (w 0x7340ad87e509a6 0x22620e6c0a1006e 0x1af4447843507fa 0xfe405084db05db) (w 0x170c44c41cd839a 0x117425d868b07ee 0x1f84615812d111e 0x1af425f89c30856))) (q (q (w 0x97c0e681c10c92 0x401a0e6c0a1006e 0x36ac1fe87cf03e6 0x22643f280a50b3e) (w 0x136c447868b086e 0x97e21583831126 0x3174093812b1085 0x10dc3f2815b0152)) (q (w 0x1af421581c1097e 0x1cbc07885848153 0x1304220848f02aa 0x227c3f2838b00ea) (w 0xb444958421084a 0x97c054888f07a2 0xdc44688411122 0x734444886f07c6)))) (q (q (q (w 0x2841c1837d0932 0x1ab432489c30382 0x2fac35e842b059a 0x374400640378142) (w 0x9c405c82588143 0x95a054c30b0292 0x295c447412b84de 0x97e3d48648839b)) (q (w 0x85c75e81dd09d5 0x9be0d48d310436 0x10ac50085c51225 0x25c27583a084e3) (w 0x125c1fe8388812f 0x1a046be826e868b 0x2c7422c834484df 0x3a448324345947e))) (q (q (w 0xd9e6be82d50596 0xb321bec2b31bd9 0x58c46243a1907e 0x285456588c68767) (w 0xfce5118de88783 0xc844b28a43105d 0x21d442a88a7046a 0x159c18881cf13e2)) (q (w 0x23ac1ed823d0afe 0xe141c0850102f2 0x1e2413f85ab10da 0x62c0c3818d0c9a) (w 0xe1c3408669078e 0xfe623f89c08643 0x137a1fec4d50699 0x1872210c37d133a))))) (q (q (q (q (w 0x2ec446b44518afe 0x116659683c71282 0x196c4cf83850a02 0x23bc0c3818d07f2) (w 0x10d44d388d688c3 0x23ac2738b1b078e 0x1a041c088ef08c2 0x19343c48eb910da)) (q (w 0x62c0c3818d07f2 0x10ac56284618856 0x121623886290d7a 0x3bc42b381f7141d) (w 0x1e244eb86ab0cbe 0x254452081c10756 0x23ac2bf864d0cb6 0x3ae44d383c71d0e))) (q (q (w 0x232442984f70702 0x61c1fc886d0d02 0x121447b818d0316 0x2b14477843511ae) (w 0xc8400043818856 0x182c3a781c1097e 0x23bc21a88d70702 0x61c1fc842b158a)) (q (w 0x121447b818d0316 0xc8635e80111126 0x3f6a1c0c3811125 0x21b42308b050c62) (w 0x10ac56288f707f2 0x11860c3818b031a 0x118430584190701 0x6341908d3d0d7a)))) (q (q (q (w 0xc86242818b030e 0x1621c0c2a90b31 0x3d3c51344619e22 0x1216190818d12ce) (w 0x2702249c2b31415 0x62c0c689e107fa 0x9d42978ee687fb 0x232442984f70afe)) (q (w 0x6340c38d3d044a 0x125e70f88ef0316 0x31ac24b845911d5 0x34f41c2850113e6) (w 0x23bc2d38745114e 0x61c1fe886d1c3e 0x1e6c1fec18d0316 0x61c75c863f0e2e))) (q (q (w 0x3f6a22cc18d0316 0x1c0414482a9164e 0x61c69e85070c8a 0x148c0c8818d0316) (w 0x224c28085030642 0x44c88893046a 0x116445385030a02 0x26441fe8eb88513)) (q (w 0x1c5c3cd84850002 0x61c28185010c7e 0xa26144818b031a 0xff670f868b11dd) (w 0x1f3413283c30d79 0x232442984f71ea2 0x21b426088ef1a7a 0x387c0c6818b030e)))))) (q (q (w 0x23ac5b084bf1382 0x23bc28285011ca6 0x270443682891c3e 0x6340c58187097e) (w 0x89c2dc44598002 0x136c46b44978886 0x23bc073868b0ed2 0x1324417812d1c3e)) (w 0xa2425f89c110da 0x12660c6818b030e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,9150666010240803037212),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1581239),(10,1080966727188471920),(15,74961887160650264221007992),(18,67103500078485134052352042),(19,287),(20,3408064),(21,9150449853955188408377),(27,119309226369078),(28,4612194984014454939677),(29,614091105863399064087991525544),(30,76171514118675878886400139),(32,1058451475145834560),(39,1121525515335147634),(40,9150666050929243381894),(41,1116995523670302840),(42,842266599142613106),(44,1035949972367917177),(45,1139547611097399374),(46,9335174032858944307314),(47,16980123835),(49,1139477232419872824),(51,71031254910872693613445143),(55,450586),(56,111611974123661),(57,1269782),(60,117578587792402862385053713),(66,1139532765609566362),(75,8892371088303369560179),(76,91812979466254),(77,65288783350142316842197135),(79,52896887902251792209158279),(80,8597209658031483486350),(81,1000285777286429109445917474850),(82,72846193135295276053045387),(84,544750443698991235197847158899),(86,563009333223759931),(90,614088988508747883508341940279),(93,9076901590429089308786),(103,16616688715104353277841031299877453839),(108,9150517408498885935224),(109,1108000964906729523),(111,9187586566722344992974),(112,62129386684433),(122,93702598165047054264844328),(125,15503646784),(126,12215058583),(127,1121520564580032626),(130,563016481593196636),(131,960738189015586725194300145681),(132,5111783787106199814656590187995250),(133,8523229028602338467990),(135,4624936607492623158634518515122312),(140,1004408280489803840),(141,72845971923012668978749582),(145,8892393622248183120039),(148,12282290311),(149,851282596369686643),(155,9150404801458388541468),(157,16711925874),(160,180238),(162,56825306493165181198278796),(172,869297544567668850),(175,292766415130648598),(177,623994323982949520452337795132),(178,927841588460568591),(179,2312442299146564760276648040136722),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,9298240006267967496307),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(203,1324087979945549830),(204,1324114368224616454),(208,503678055741797515926379177390889671024667),(210,8855301948774091194416),(214,62478746290120709115741044169283010614),(215,1035927981128999046),(216,138550680191030),(217,927847088636092480),(220,869297544567799922),(221,4612231017208580898872),(223,1040432131183337622),(224,92),(229,23623311440),(230,131955221250102),(234,3375184),(235,1819512526527094794),(237,127005874872384),(239,76170997470230225832083610),(240,9187577556224219463794),(241,139103993348301),(245,842273745968218226),(246,626472622171607639805522198643),(247,70730646949642642327437483),(248,1139543211641249949),(249,1053944578930204810),(258,282270278373146871828672757766),(264,69823805015482127754911794),(265,238056012824631),(266,5030616993865876554747850454548614),(270,11409866894),(276,61484137663793642080681188393480577051),(278,15503515783),(281,136123914217843328727649065152279419633670),(285,11289668611578937106450),(286,4612231017211802509372),(287,157235464822801),(288,1040455772562448559),(290,100617462112370),(292,102816485367922),(293,99517816004722),(295,102816619585650),(296,100617327632498),(297,102816350888050),(298,837769598330101906),(299,837769598330101875),(300,819754100241612915),(301,837768498751094899),(303,371),(304,2312442301262406305528384630046738),(307,129205167079578),(309,126034796609696959604080660),(311,571995703365172018647821254771),(312,9298280477634067218513),(314,8295815047059457006203898740146210),(316,1121528813870317752),(317,66498890031615083761713286),(318,209),(320,139104395567159),(322,132506654998729),(324,15369502906),(329,1121499123901980838),(331,1099002568859426930),(332,13893066891),(333,9113533846159560597658),(334,8338874180054748971122),(342,20771641892937597324560255385250226210),(350,15503532199),(355,70730646814484620961644594),(358,428),(359,626472924403062544564609556688),(360,139102114127987),(365,62129386946608),(368,8486430115496465662086),(371,1117005966950203407),(372,1116998273120755879),(373,277331515939561726011110653986),(374,9187518993484735758390),(385,6936818041062914310258),(397,11585073224685896048666),(400,2023653),(401,1072090530842261318589156352029),(402,5301813265),(403,594266229594006014790428229686),(405,626472622134709627167687671923),(411,56630218186766),(418,75264524642111066941800592),(423,5111711971772808855189187672096916),(424,517946396431958042),(425,623992811276126011666770133146),(428,544999334170435633),(429,2535588434585059065879507564249106),(430,175926223011888),(431,175926222979120),(432,886437612163876186140134916160),(433,869298093518225561),(435,75264709109539707261739180),(439,623996741871657937073822146674),(441,75264524660125465786835149),(444,12282306727),(445,14794739153262386675778),(446,1441218405574606903),(448,9076622275986216919066),(455,139104396075089),(460,12027736546106405347334),(462,8892330556458223648903),(464,5503500310),(465,76473745654660274002067534),(466,75264044855605821846126734),(469,15053106180628453032002),(471,1504253408134668358),(472,9298244509318241542319),(473,623996742056138868812214173756),(474,9076838540037326233735),(475,455612715245090992391564951686),(476,2535600812172100025198915136798737),(478,562982392370012182),(480,9298023806543120015419),(481,2292159898610926715681485860773922),(482,9334894774494520754291),(484,16712081639),(486,1486230763086635018),(487,76473745596116227423928434),(491,55616823408919120069157009),(494,72544293987523164351414387),(498,8671010171516301705330),(499,1630361895557636173),(500,52174531574135881825911143057186021425),(502,1004403333962997913),(504,12655029451044868857912),(505,563012083009683516),(506,50582836658193),(508,2072805),(509,11806974655902626881592),(510,1876047),(511,130307027738739),(515,63228496027733),(518,9298280541963685781675),(519,9150449851753615007760),(521,1612345298024800329),(524,16577388658),(525,70730573000523566361731244),(527,1139531664957284466),(528,544986136809275447),(529,1139547059998621724),(535,8855270421928506237040),(537,122059347935254),(540,15503966322),(541,226506979254320),(542,343),(548,1026937277300465809),(549,9335137998015148204239),(550,3547423),(552,4612203994514123972650),(553,606662256222175263997708968090),(555,139104932765884),(556,125906967044156),(560,8486502186835405824121),(561,74962293209725405503021198),(562,14295916658),(564,14161174642),(565,116562393710707),(568,16712130674),(571,70730351729650729193914483),(574,647185),(575,221),(577,995394484165582994),(578,125906565120114),(585,66528037314615),(587,1657386792527601681),(588,125906967044121),(590,37481165033591828967620674),(591,869290946961080462),(593,136905640812658),(595,134704470073458),(600,1139547610090717298),(609,321),(619,1139536064882999453),(620,139101979648157),(622,1396182409300860978),(623,2883676),(624,23623073872),(625,2883664),(628,194620672491619),(629,15705333875),(630,2015439),(631,129208120270962),(632,15705358563),(633,134702188298408),(634,999899734335611001),(637,139104664068210),(645,106114214764697),(652,1108019663919792242),(654,1108019663920054386),(656,1108019662846050418),(659,9187564038826791084185),(660,9076838540037661704326),(663,1657386792527913033),(668,9298240006267967332527),(669,13282160193960348811304),(670,1099002567986659442),(671,891425031574052344718489354278),(679,1085481323140030609),(680,1117027411990839411),(681,842271545871089778),(682,1080992019110232232),(684,1108009767241400434),(686,134705409581170),(688,124808731189362),(694,132503836221613),(695,20106845313730116569565395107298164752),(700,1504264403250921486),(706,15089733922307694616582),(707,8412584596254762442899),(708,134705409843314),(709,1053970418393014441),(710,13429788193594314162220),(717,9335137989766931775669),(720,68916999794653686249390248),(721,1024029),(722,1080994218401956012),(724,72844901917263208792785049),(726,8412584595155720601753),(730,1657386792527921232),(731,309519165960696298171212890146),(733,71031291772857638706036870),(739,9335133493863415980146),(747,508950193568399374),(748,139104933027954),(749,139104664330354),(750,206716307144760),(751,206716307046456),(752,134704335839346),(753,76473745654670720771915854),(754,135803847467122),(755,206716307144808),(756,614080526249628212967766605884),(757,1711436585663037532),(758,1711436585126035516),(759,1711436585663037500),(760,1711436585662906428),(765,9003069580891253350514),(767,8121024568),(770,1121520566123511922),(771,1540416897676902470),(772,13724936103172250435636),(773,16577781874),(774,136905641074802),(775,1117028512710443123),(776,9187451427393482580082),(777,15436898419),(778,5369282582),(779,5132014196879569847026981633466503),(780,1017928977057505394),(782,517973337956999210),(783,1108019663919267923),(785,102816284008587),(786,1135043461982617780),(787,14899667058),(790,30790016974870),(791,66524144877593),(793,5368922134),(795,573495),(797,9335169523761758765171),(799,413),(800,8121122872),(802,432),(803,8191291231262276444305),(804,420),(805,12215058446),(806,416),(813,424),(814,32438948806682),(817,139104060350578),(818,213014),(819,70730351792733013841379443),(821,4243066421366464372758),(824,76473450479735696176791666),(827,1121515066753458290),(831,999910180501217394),(834,9150697552483980566642),(835,9297996782740225589302),(836,1121515066619011186),(837,925775),(838,28791431190),(839,9335169526510537777267),(840,1139531660124495928),(841,999920074092601458),(842,753729),(843,14351864145614343323654),(844,8486502186836680622214),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,1139539912099848367),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1896072624640409638),(854,3514655),(855,3547451),(856,8228072115122340020338),(858,134705007009907),(860,3481873),(861,37783174906860530037088278),(862,80),(863,106115490029721),(864,3383583),(867,76472970805834187741020274),(868,6899902034917157068915),(869,609134810537117336373589590070),(870,14499591230488700059682),(871,1139547609016713330),(872,276899572657911084732245871725231149004965029429477410),(873,14499591248083033849922),(874,4125806661722910743014263376384913609589063714),(875,517972787932479526),(876,10884029392041627942946),(878,846779544618819698),(880,10884029409635961733186),(881,6368939089060312379133258705018920),(882,63779392733266),(883,23623245903),(884,1139547610090455154),(885,277328793864097631546246447120),(886,3186995),(889,3350835),(891,3383607),(893,3449143),(894,76171477328791963172225138),(896,3547447),(897,2028399433919380983149711151349784),(899,3350841),(900,3383611),(902,753744),(903,1135043460908097651),(905,1117025214578606253),(906,284756435243629658348332335110),(912,3547457),(913,3219821),(914,22951903287),(915,307039356319737415769300418588),(916,3285329),(917,3318109),(918,14942313105852063088706),(919,15052993570294320398402),(920,1035908187906162790),(921,206724628684856),(923,126456388042925),(926,9298239943588489093232),(927,157235464585233),(928,9150512907648506642489),(929,581900735095092085852793266290),(930,3514703),(932,1080944184179867760),(933,3187027),(936,1121530463808970968),(937,1139547609687875765),(938,13893034119),(940,1099002566443196530),(943,13355924648406880313355),(944,1445724207648178236),(945,69823694141348060060778662),(946,1116972981198831736),(948,14899429398),(950,120959835725851),(951,1035941176878358592),(953,136355885326525),(956,106115422896285),(957,9335174027361922908274),(958,128106058186921),(959,544992733207773209),(964,3416427),(965,3481963),(966,626472622134709627167352127603),(967,20605305834445075151186452002658992134),(969,9335174024612338540658),(971,307042983687456028022492430370),(972,1026919683100868776),(974,1139547609687761010),(975,1139547610493157490),(976,1441187618846343197),(977,66528238960720),(978,9298226470177633411228),(979,3416435),(980,3449203),(981,74357276780479199505956978),(985,819754099772031030),(987,8523413698178970935462),(990,2454431560583041301546289728946210),(991,32989308665882),(993,9731956871),(994,8633918497494601515146),(996,247611886577276428050749587490),(997,43435675926542),(998,4362567728),(1000,1139547609419415666),(1001,1139534962821079154),(1002,7302553858654636807934968194465862),(1003,1121520564311597170),(1004,8670996659617236730030),(1005,869297543762387097),(1008,126457797533901),(1009,129207784300683),(1015,810742502202146832),(1019,9335174026812368273522),(1022,702645112874147868),(1024,810742502202212376),(1025,76473745677191467822153941),(1035,1058472919582457970),(1039,999920076105867378),(1040,1121523315305160857),(1044,517972787932512298),(1051,9187537021625127215218),(1054,1121523315976560841),(1057,819735405792378934),(1059,1059751029318375721667851149338),(1061,25233924197),(1062,32989308600346),(1064,927821796849270862),(1068,9335151511563212128460),(1070,16711925943),(1072,15090724718074006716426),(1073,5302198294),(1076,13892706439),(1078,1135006073687965820),(1080,563016481592803357),(1081,1585405621125218448),(1082,6936818044912748806259),(1083,12550774955),(1084,1121496924475826326),(1085,73752813929218680074698866),(1086,67103057766451086044250134),(1087,1017936124017287282),(1088,131953946189936),(1089,9335133493863080435826),(1091,1135007172125237302),(1101,9298276037806315667512),(1111,5111783786803820583133962007117939),(1114,1099007517198532722),(1121,623994324019978161123094642802),(1125,124257096065138),(1126,564567458592767445992035500180),(1127,932345737978658880),(1128,1139543209829310579),(1129,76473745596115676929785970),(1135,76473745650164369412382834),(1139,130304208887976),(1144,74355800923858062693179507),(1145,1139547061341495411),(1149,139100771729565),(1152,8523413677836462268531),(1156,50582836690961),(1159,68915708536074926610923634),(1162,9298276019114752237646),(1163,842273747041992818),(1165,6936818046562150465651),(1166,71031291808897980798419078),(1167,196819561537571),(1168,16175046873),(1169,999912930287362190),(1170,4362534960),(1171,2629919),(1172,1139547610493419634),(1174,3449209),(1176,609136322395336623507230564467),(1177,1017936123883069554),(1178,999914579554689163),(1179,292766414593564686),(1180,1693419988130340967),(1181,2892063),(1182,17780452848009836217045239751548026898),(1183,23623344157),(1184,1504264404861575242),(1185,1107986125795041427),(1186,1441218405574451217),(1187,6912860182),(1188,1080990364070625361),(1189,594245071879327059109264850984),(1190,3481959),(1191,58830449360938),(1192,66528239034471),(1193,1004418178309595250),(1194,129207381934287),(1195,106114483200153),(1196,573462),(1197,1026940026280878283),(1198,6899902032168378056819),(1199,138552290803856),(1200,1058448728514674830),(1201,8228076619822955438215),(1202,63779392602162),(1203,135255299604594),(1204,14020088509751536082989),(1205,8855301948774091194429),(1206,9187586558474799693938),(1207,8228076619821613260947),(1208,1441220604597854264),(1209,226507516149825),(1210,999910178286616691),(1211,11437526296992653131814),(1212,2028448958170856148560897942634506),(1213,193521630543889),(1214,14020088512500382261301),(1215,129758144094347),(1216,1085496714558021771),(1217,157233853964302),(1218,5368922126),(1219,139104596893867),(1220,2629947),(1221,4611978784842518511658),(1222,103366643785875),(1223,136905372827879),(1225,1139543212648317130),(1226,113261912653850),(1227,3121505),(1228,157785422086166),(1229,3514721),(1231,3481935),(1232,75264303281175584350568562),(1233,2028471242300489109506482273075206),(1234,1139531664151781490),(1235,8486502187386772472008),(1236,3416379),(1237,626472923923406661850783613042),(1238,1134987379708313724),(1239,62126769537041),(1240,15637749782),(1241,139101174341792),(1242,139102114128026),(1243,127005875364010),(1244,1116992773347090489),(1245,8634076138875594662035),(1246,66528238559257),(1247,777502511240898437642916806682),(1248,16980418780),(1249,3449175),(1250,2810143),(1251,4697833494),(1252,3383639),(1253,252231819058167830),(1254,15054128499942016802882),(1255,96218878427275),(1256,1058470169796796589),(1257,139103523545288),(1258,23018995777),(1259,3416445),(1260,614054529363309102598229131288),(1261,23623245841),(1262,14315123807345938333762),(1263,544749838977813500052443857011),(1265,2351196),(1266,106115422945453),(1267,139104396083388),(1268,9187537018878160076914),(1269,1139516821147631770),(1270,74961887318285597900062784),(1271,129205167055014),(1274,6174662673),(1275,74355800919350063542624371),(1276,581888342461598770553766887558),(1277,96722773211589328304087096),(1278,3383631),(1279,62127709175822),(1281,616563963369134864528970277043),(1282,950359589014364275),(1283,277330306866150144393750085666),(1284,76473708761182573352919155),(1285,66528037314616),(1286,74357608916459112495104114),(1288,75263048690874751508447377),(1290,1135009371148263485),(1291,61963241226527355190780044),(1292,1135039612953501865),(1293,130303873360038),(1294,13208413754460270542886),(1295,1058448728716075162),(1296,16712130787),(1297,381),(1298,14020088509751603241019),(1300,616564567093990201930315251766),(1301,8892371099300633370793),(1302,108203325485551235583762470),(1303,1117025214578606248),(1304,100617059377294),(1305,1035930179346415643),(1306,999912930017943567),(1307,131955221282874),(1308,292766964349321230),(1309,136905708314808),(1310,9076640358562769608851),(1312,66528037625912),(1314,8523395675534191083655),(1315,8671005642625088069800),(1316,134705946730703),(1317,517946396499173398),(1318,1116998273120780461),(1319,8634076141075893010570),(1320,3039543),(1321,94015425626186),(1322,1135037413930401964),(1324,113811198910599),(1326,129204361502859),(1327,37480390175748646505087004),(1328,9150639008432972570679),(1329,828762947891413043),(1330,916142732571431030846963736626),(1332,1116998272919207993),(1336,1085492868750647503),(1337,14020088512500852293692),(1338,626472924366164552817562976456),(1341,113259563843727),(1342,129206509420686),(1343,1085497266394464400),(1344,1139531664017686696),(1345,1139543212648317098),(1347,129205167054990),(1349,1139544862318485724),(1351,9335079444071958790344),(1354,999920077649698963),(1357,1085495065290580110),(1358,103915594293390),(1360,788221204657979531),(1361,11585073225236054728730),(1364,9150666030035837517881),(1366,562985691509047338),(1367,1085497268072161425),(1370,131955220938833),(1373,136355549659256),(1376,1135043461982658740),(1377,11806479223652350386231),(1379,1026919682631098536),(1380,3449191),(1385,1116998273120706712),(1386,19194405007),(1387,8634112159971199967296),(1389,23622975553),(1390,12953493664),(1391,1121523315976634537),(1394,139104060407869),(1401,1139539913240846490),(1402,129206576603334),(1404,122059885224090),(1405,19193348121),(1407,129207784521915),(1408,4611978784842115661838),(1410,68727597850680),(1415,8634076146573720010956),(1416,30790016974862),(1421,13356005721448725102666),(1422,136905372786896),(1423,19193585690),(1425,869298094524833945),(1427,1121530463204991160),(1428,16174940265),(1429,15201202598604196814873),(1430,1058470170803470504),(1434,157234122432534),(1435,8228072115123816439946),(1436,129758144512187),(1439,3514711),(1440,100617059385513),(1441,193522167308361),(1444,35738087718941),(1447,139104932995265),(1449,13208413754460270772294),(1450,4698071066),(1453,1139547061341741273),(1454,136905372786769),(1455,563016481593065532),(1456,563013732679901244),(1457,11745214507),(1461,1080990368231456839),(1464,126456051843095),(1466,8523400165387373060246),(1467,7707909915617228704051703931387933),(1468,75264192587204191636070553),(1469,869297544769020057),(1471,999912930286379079),(1472,999913480378728583),(1476,616568497505077240885111349426),(1480,13356005721448724906026),(1482,170428060852274),(1483,1058470169931014317),(1485,9076838540037728886919),(1490,16711999710),(1491,8120926288),(1492,106115422724241),(1494,9298240006267967611082),(1496,9298240006267967496396),(1497,11409776786),(1498,96218677207186),(1499,28790374422),(1501,1441220608355999797),(1502,15503966391),(1503,277331515939597768003812868140),(1504,157235464552465),(1506,106115221364881),(1508,10589516580176808910873),(1510,13208413748962376736809),(1512,1080977173152145472),(1513,122060556288027),(1514,19193585678),(1515,199018785882147),(1516,10552240255271918862353),(1517,8670996641473952604320),(1518,68723839295536),(1519,1139543212648267957),(1523,106115489833105),(1529,114852565094406983399596124),(1530,13429734148749316948029),(1533,16175169737),(1536,1540414696304754695),(1537,1612416770911297606),(1543,122059347435547),(1545,56831271429371022594806211699009929250),(1547,132506923581645),(1548,106115221397649),(1550,1121523862846480534),(1552,102816485294234),(1553,1058466872805515403),(1554,1117025214511497389),(1555,1139516821147566234),(1557,1540357530223820882),(1558,106114214789273),(1563,170436315250743),(1564,911198831170329072692273528880),(1565,63475173277808086433841299),(1567,1441281085924712504),(1568,188023401234511),(1569,22952960070),(1570,68727060684829),(1571,927843788289327131),(1572,136902150979737),(1574,991324),(1575,76473450448206100000374941),(1577,7600923335263932358715),(1579,129206710821018),(1580,125359158263965),(1581,10552654625477481431160),(1583,106115221528733),(1585,1414190210337841178),(1589,1441220604597854256),(1591,1085492868750647441),(1592,106115422830749),(1593,16175136849),(1594,1026942225639629000),(1595,9076843046387410739406),(1597,1121521666105114777),(1598,188023401209878),(1601,8523413698178970935465),(1602,76473450488743995547205838),(1604,1139539913106366621),(1605,15503540393),(1606,132506654998697),(1608,66496823744058005826723980),(1609,9187564041576107335884),(1611,139104597278893),(1612,106115422871725),(1613,157233853972505),(1615,1085481872359006368),(1616,999912930018443339),(1617,15637749902),(1619,8523395674984099995783),(1620,1112517216568729770),(1622,96218408689799),(1626,1112517216568729742),(1627,8191286724913870004363),(1628,122060556288147),(1629,1053944579131539622),(1630,136351656640535),(1631,9076843046387410395305),(1632,135804250398874),(1633,1630361895557537869),(1635,1139516820744831129),(1636,106115020071065),(1639,8892393622248183161002),(1641,7121294492848293650486),(1646,127005338452137),(1647,103366643761299),(1648,869296444452053046),(1649,69823878797958125796335758),(1651,9335079444071958773914),(1652,8892330556458291241158),(1653,76473745654671270527770769),(1654,12212194965348715659298),(1655,941365585442832528),(1656,98416425255046),(1658,564568062428483459448483029142),(1659,1080994218401956011),(1660,1040432681274695830),(1661,788210208669253766),(1663,1135039063399309484),(1664,1026934528051200142),(1665,129207784562858),(1666,135255299653752),(1667,72543740526655808182812814),(1669,11437499272096421175334),(1672,74962477695182193261142151),(1673,8892384600202501546150),(1674,1612345298024603689),(1675,16174096465),(1677,9335151512113035116733),(1678,68727262249052),(1681,129207784546474),(1682,623996741613367464854040150130),(1683,15772115115),(1684,1080966175620202523),(1686,125906296438807),(1687,72543150073191418664124443),(1688,1026919682832433320),(1689,837768498281513018),(1690,103366643802285),(1691,842269349062525062),(1693,1134986279256711183),(1694,864790096045736000),(1696,9076622340865188372615),(1697,8634112156672665083962),(1698,8634112154473641828406),(1699,1135039612953886892),(1700,102816283992218),(1701,999910180568653971),(1702,56630150610961),(1703,129205234262191),(1708,101716571013289),(1709,129206576603271),(1711,1139547061341700269),(1712,1139539913509036205),(1713,824254950485975175),(1714,9076631350813624942742),(1715,139104396075240),(1716,1135043461982617653),(1718,139104395960509),(1721,13892722831),(1723,1058470170803527855),(1724,9113745542284175786150),(1727,1058448729185837225),(1728,136902151053472),(1732,96218610016391),(1733,788221753809838223),(1734,8670811983992216232071),(1736,127005942538415),(1739,1085496717980590253),(1740,1058467972987986059),(1741,193521630543951),(1743,1139543212648333500),(1747,11745443855),(1748,1139547610761617589),(1749,136905372598441),(1750,11437526317883373985814),(1752,999920077649698973),(1753,1058470171273437386),(1755,517946946456313882),(1756,139104060145757),(1757,129206576603278),(1761,1117024664621293736),(1764,139101174431917),(1765,11745411211),(1767,124807523049625),(1768,128104850071694),(1770,1135044011470176425),(1772,136905708314776),(1774,1121502422637977753),(1775,1103511113872875695),(1776,1080977172481056822),(1778,106114214731921),(1780,14020088508102268911676),(1781,129204361732238),(1782,175926223011896),(1783,193138594659002634868287946758),(1786,102265051635847),(1789,13208386729564038815782),(1790,1058471270650429582),(1791,7121285487297299619964),(1795,1135020365459718225),(1796,927827294809628700),(1798,130305752514731),(1800,139104396075209),(1802,76171477306278366437277864),(1803,11745214503),(1804,11744370703),(1805,8892384588107134869543),(1807,1974501),(1808,1135033563760001095),(1810,16617236389687902204274627612919324678),(1811,75264635363083714307678375),(1813,75264635363083714307678358),(1815,9298276032309361516649),(1816,114363102445710),(1817,1058467972115931278),(1819,8670996634326321660046),(1820,1116991675178483832),(1821,129204361732262),(1824,6567734527056520831059),(1825,8412584596256037658792),(1828,1085496718383669419),(1834,124806650757288),(1835,9335137998015013806255),(1836,74962256293718160435437736),(1837,8412557571359201657000),(1838,1026919682631073959),(1842,136902151209129),(1848,66524816007216),(1849,102816082665638),(1853,122059884806219),(1856,13208413754460270772262),(1858,102816082641051),(1859,1058472370229600456),(1860,1058472918575866025),(1862,11437499272096421175318),(1865,1139513522210095258),(1866,1040455773703233671),(1867,1053941280395296874),(1868,8228072111824878903446),(1872,927840490828922958),(1874,9076626847213997572243),(1876,991312),(1879,8633913992245572591751),(1881,102264782405655),(1882,12215058455),(1883,10552465453950153457742),(1884,1035926881885814886),(1887,102266795671575),(1889,170428060852262),(1891,1819518574713471015),(1892,1121523315305357481),(1893,12550750363),(1898,1504258905759932430),(1899,139104396075216),(1900,1067480117562171565),(1903,14942425704639981224002),(1904,127005338247303),(1906,19940793260981850140194676532354359330),(1907,15053106169082238533698),(1908,74355800923858063028699251),(1909,1324114368828596230),(1910,846779546430816403),(1912,123617129618052973334986786),(1916,1058460275534323857),(1917,999913480378695695),(1920,252569993078367505851036745734),(1921,8389263389),(1922,102816082436235),(1925,1058467972988395667),(1926,1396193953501822998),(1928,113811735830663),(1931,14351864159359312551942),(1932,1121530463808970936),(1935,132506923409578),(1938,11745411087),(1939,2535548816574497813501294384840738),(1941,14351864157160289263626),(1942,68723436568605),(1943,12953493683),(1944,1139543212648358057),(1946,1049465169229766826),(1947,921139219441970303187357696050),(1949,1396207697464320050),(1950,1414163272303001629),(1951,139102986346675),(1953,12685107355),(1954,9335137971074227364009),(1958,549957784193497929607120731413282958934050),(1960,4362567736),(1963,1062978718233125037),(1967,1067481767030939687),(1970,132506654941329),(1973,139101174210705),(1976,22952960055),(1977,1360014),(1978,15772115086),(1979,319503),(1982,30790016974874),(1983,1058458625931321514),(1984,9298280541962947199145),(1986,9187586552976436035753),(1991,19194306615),(1995,102816082665614),(2001,1359887),(2002,9076626847211648532614),(2003,76472675473257231524511897),(2005,9335079425928473149594),(2008,1392782),(2013,1392655),(2014,720655664368648273),(2020,1392806),(2024,1693419987324641335),(2025,1612345298024783910),(2027,7600878256385228685326),(2029,74960116241692341310070841),(2030,8486321985117426696206),(2032,1080962878159519856),(2033,1135039612953886909),(2039,157234122432526),(2046,8228076619823156764810),(2047,1058457524204880006),(2051,1035927981598785704),(2053,1135039057962598493),(2056,126456052400296),(2069,1135039612953878697),(2073,71636972226331059042861204),(2075,8670987639219748421766),(2079,1080949682140225564),(2080,563016481593237607),(2083,1504258905692315662),(2091,157234122432537),(2096,842269349196734603),(2101,842273747645841542),(2102,74355837817346210112127114),(2103,1040455772025577647),(2107,1139544861445783740),(2108,517946396499173405),(2109,128108541165738),(2110,9187505471138766872729),(2112,12416532649),(2118,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff626d83fd11ad 0x259c4498357186d 0x36c423587590b6e 0x56c0a480cd07fa) (w 0x125c3f78499101e 0x1c0422c83110cc2 0x4b431f86450f36 0x270443684c9105e)) (q (w 0xe1c2838501097e 0xc84464885309ee 0xa2470f88ef1a7a 0x7040c3818d0316) (w 0xc841718a3a8513 0xaa45ca43878512 0x8ac008889316f6 0x34121fec2890ef2))) (q (q (w 0x34b431682a9056e 0x1de411583fd101e 0x1c040e084c9105e 0x4444983210c8a) (w 0x61c1fc886d0512 0x37621fec18d0316 0x3b9a190c321070e 0x25a42f38ef10a6e)) (q (w 0x23dc3878b0517e6 0x232442984f70642 0x6340c5886d1126 0x1f1c3dc818707f2) (w 0x121447788a70c7e 0xe1e144801107fa 0x23ac1c285011761 0x2c121c2c3f9070e)))) (q (q (q (w 0x232442984f7055a 0x6340c5886d1126 0xc8438788f7030e 0x441fe848507f2) (w 0x23bc1c288d70512 0x285445041879c3e 0x328c6e1418b8782 0xa2665a8000831b)) (q (w 0x123202ec47100b9 0x3cfc12a42ad93aa 0x61c4ab8d308643 0x1b41078a7e870b) (w 0xe1e0c3838880db 0x274a1c4c18712b5 0x61c00743c1830e 0x260c38008801f))) (q (q (w 0x29d21fcc1871925 0x61c62c43fd830e 0x11ae0c38c7a88b3 0x3402242c18709ad) (w 0x61c3cc4499830e 0x131e0c386c68937 0x339a26bc187151d 0x61c53844f7830e)) (q (w 0x140e0c38c748a03 0x396a282c1871a61 0x61c7214507830e 0x14de0c3877a8a47) (w 0x2b1a2abc1871f55 0x61c6924599830e 0x16860c385a08b3f 0x2922d3c18711a5))))) (q (q (q (q (w 0x61c48740a5830e 0x16de0c38cea8b67 0x41f22dcc1871c6d 0x61c63745bf830e) (w 0x18860c390768b93 0x32087c187021d 0x61c5ed400d830e 0x190e0c388cc8c7b)) (q (w 0x112a224c1870891 0x61c2f1444b830e 0xe960c383a48bc7 0x397220dc1870835) (w 0x61c67a464f830e 0x19a60c389aa8cc3 0x338a355c187189d 0x61c1b946c7830e))) (q (q (w 0x1bd60c38dfc86e7 0xf921e7c187079d 0x61c6cf43e5830e 0x16b60c385ac8e17) (w 0x118a2c3c1870b0d 0x61c5bc4463830e 0x1ce60c387d88e1f 0x1d0a3a7c1871a35)) (q (w 0x61c5044743830e 0x185e0c386168eb3 0xb3a1b7c18706dd 0x61c05042cf830e) (w 0x61e0c383448143 0x2d3c6ea840d035d 0x286470a43458022 0x1f342398ee48ed7)))) (q (q (q (w 0xfce5b083f31ea2 0x11a434989530291 0x33241c2477b824e 0x392465f43858a16) (w 0x142e340854519ba 0x151622c81270291 0x1e461be83110e15 0xe1a3ccc5231a9d)) (q (w 0x2b2432447b18c1a 0x97e12f85d48f77 0x3d5a266c4cd07f9 0x10f424547cf8b26) (w 0x3cf21b6c37106da 0x13cc43c4371862e 0x11347928156887b 0x247409781708fb3))) (q (q (w 0x462407c1a70fc6 0x127a417c18b1ea2 0x3fbc670816100ea 0x19944ca844d1d6a) (w 0x208c08e886f0c8a 0x20fe26d80111112 0x3bb2429c38b0c6d 0x2b5c4a74855866a)) (q (w 0x17242e148658ab6 0x54c4938dec90db 0x223600a88ac90df 0x356a30dc61b070d) (w 0x224e5d883d91b66 0x229e20889fd03a9 0x4ce25c8cb90265 0x291a45dcf3f04b1)))))) (q (q (q (q (q (w 0xa9475a48c98306 0x1844466c68101ba 0xb560c18eb505aa 0x2b7a2f5c9970bd5) (w 0x2b0c456461189de 0x244c46088991222 0x14ce29985e691a7 0x13c41df85031efd)) (q (w 0x1e7c3e88987079e 0x140e2ec879d052e 0xdbe1b784fb1169 0x176610c88e70b85) (w 0x5a40b78fd310ad 0x15d4819882e82d3 0x7745cb82a90172 0x13cc32a855302fe))) (q (q (w 0xe1c3028547076a 0x128425584af0c1a 0x26840f087e307aa 0x5be34087f709de) (w 0x9441c3860d0a41 0x5c45178bfb0c26 0xf5425581a9034e 0x26043e78d971c76)) (q (w 0xed62c981830d02 0x136c302cab50d79 0x170c76c87628c1b 0x2dd467c81bf0592) (w 0x37407987e50352 0x3d4232ac0010cca 0x1fa418b83818702 0xe4c5aa87e50022)))) (q (q (q (w 0x1f9c08e86550fe2 0x1af42158e09086e 0x183630684db0d02 0x137a1c0c6810701) (w 0x1ab44cd8fef1c4a 0x4445b8c53108e 0x3cc07880ed111e 0x213c46a868101ba)) (q (w 0x136c623882b1146 0x311c220866506da 0x110626d860d0fd6 0x4445b8c53108d) (w 0x266c06e80f3111e 0x311c22084e30c66 0x136c340860d1146 0x2f047f78eb28883))) (q (q (w 0x136c75b8bd900f6 0x415a306c0270882 0x1f743f387df004e 0x3122013c4410c1a) (w 0x4741c0460d82c2 0x3eec7f74381862e 0xb3442686ad039e 0x25e232ac317023a)) (q (w 0x139c529479f86da 0x3ba23e7c6dd19be 0x1d454347dd9d4a 0x12fc26f47df97aa) (w 0x23044b58f508fef 0x18342208682908f 0x369c7f746298c52 0x77438b86c111af))))) (q (q (q (q (w 0x9dc0e2864f0f42 0x230415182a70552 0x13c429080010022 0x30c05e88cb0832) (w 0x20d409788ad018a 0x33c7f740bd824e 0x1ab411881f7037a 0x1efc4268847034a)) (q (w 0x23b442f82cd0cca 0xdb44b58835115a 0x2ac00880bd0187 0x2f6093812f022e) (w 0x2f444c811700dd 0x3cc07d8898817b 0x20d405e86650caa 0x45c0978127115a))) (q (q (w 0x31600a87c4817b 0x2cd2067c0f30ed1 0x2144b541a593c6 0x226446088d30842) (w 0x244426f87710e42 0x2f423f84b684ef 0x99a3e2c469054f 0xc0c00048478aa6)) (q (w 0x15c42b489068607 0x17c425f84bb078e 0x18fc32d87c70f16 0x1b3c48981cf09ca) (w 0x1b74188829d00aa 0x154c29085f3017a 0x1f1434080070016 0x253c48348eb88d2)))) (q (q (q (w 0x1dcc25d83c70ae2 0x148427281cf11d6 0x154c14e80550dba 0x11a405e800b000e) (w 0x12ea3b9c7c50d02 0x253c1e388eb8fee 0x1d9c27280bd039e 0x11a434085590c7e)) (q (w 0x1052477c9070f8a 0x15a40e9879f1f76 0x131426084bb078e 0x1b3c48981c1097e) (w 0x2f4476885f0156 0x13943b988ad11ba 0x196c3c582cd0e8a 0x1a042ac890709b6))) (q (q (w 0x23be47784690f8a 0x1a5c32c8d690d3d 0xf8c0e981d10f1e 0x15a42b18c010706) (w 0x2ac00583c707c2 0x1e2c1668b3f0e8a 0x70c475836d0cb6 0x23bc48885e70c82)) (q (w 0x2f4476885f120e 0x13943b988ad11ba 0x1ee43b385210be6 0x11a434085590c7e) (w 0x22620e1c7c509b6 0x18dc06e82a9053e 0x2cfc4888c7d0c82 0x2fd42f843e3859a))))))) (q (q (q (q (q (q (w 0x1e143918edf1a3a 0x10b421887d50f06 0x18d4367891306b6 0x2dac289819107c6) (w 0x70c2ad84ef11fe 0x18fc32d87c7129a 0x156429084e50be6 0x11a4476885f0156)) (q (w 0x1f1426d88dd0d02 0x251c47f41c386da 0x1bec14781910a52 0xd6e07988dd0c92) (w 0x12840a6820f0ae9 0xd6a1f1cb9703ba 0x1f1426d86810aba 0x94444c80070456))) (q (q (w 0x8cc0a0435b8386 0x317c2b488c103a6 0x1d8c1e3890703ea 0xe5425d84ef0a92) (w 0x251c31b845911fe 0x20d40c881b7077e 0x2cd414786530ca2 0x1ab43c586fb0552)) (q (w 0xb3432d86490c5a 0x217c1ad851d09ca 0x1a0423480bd11da 0x1dcc45684db11ba) (w 0x2264079824b0456 0xdb43e281c304a2 0x2cd46e7883486b7 0x18b435688151552)))) (q (q (q (w 0x226407982cd0c5e 0x1e1c29d462f9222 0x179c778838d056a 0x1ee40fa848f0bba) (w 0x1bfc37b8fe1167e 0x644000828f033e 0x18bc43d85290be6 0xd6c488894711fe)) (q (w 0x944125889901e6 0x217c00381c30456 0x136c46e868111da 0x70e3b988ad0f8a) (w 0x244a125c12b06c9 0x17c1adc8350b46 0xadc40a824b16f6 0x9fc0e182a91552))) (q (q (w 0x3cc115862d1222 0xe36079862c8497 0x37441b283a50255 0xe9613f8bd500ea) (w 0x117c1f586e10331 0x138c0db83950726 0xa3c247872509be 0x1b0437d89c30ece)) (q (w 0x23b443183a50d8a 0xdb415480f30456 0x145410843958002 0x15247f08f971262) (w 0x251c35e88ff156a 0x40798681048e 0x92c0e184db11ba 0x1ac0a242118456))))) (q (q (q (q (w 0x2ad44898f2d106a 0x22b409586bd0c42 0xac440a846b0422 0x19441df83951182) (w 0x92c1c682a90ca6 0x8ac0e180bd04fe 0x136c46e86810172 0x416b8e2a828b)) (q (w 0x256420586bc8423 0x39c1c6c1410497 0x56c4ef4395902a 0x20d455a84bf00d2) (w 0x3f841c086bd0382 0x22b41ca80011d32 0x4483582431182 0x136c46e81451132))) (q (q (w 0x1c0058cf10386 0x43c01a8458828b 0x43e034815b13be 0x22b44b58d290f7d) (w 0x24c402843a58022 0xa5414882d7085e 0x56c1a784d30c86 0x2c67880b90386)) (q (w 0x2141218011000e 0x3b52121c0c7017a 0x23fc1668745156a 0x6a410d429191ba) (w 0x29ec03d8291052b 0x8ac1d282430fea 0x2422121c00111ba 0x237469484b7097e)))) (q (q (q (w 0x88c79342918fea 0x28e443183f5043e 0x2304079807b0632 0xa44042815d1226) (w 0x217c00387f5076e 0x237445680bd11da 0x20d2148c36d1132 0xede0ad834f877a)) (q (w 0x43401a8545069d 0x33c405c822b076e 0x9da086c0070016 0x284425f864302c2) (w 0x244c27b8af9096e 0x2f414880f3021a 0x1c0058cf10172 0x4ac44c88ad018e))) (q (q (w 0x95c136825d030a 0xa9a086c2430386 0x226a095c145018e 0x1df429241459552) (w 0x90e0cf821b083a 0xf1c12187cf11fd 0x19445544243920e 0x3cc7a889b10552)) (q (w 0x230400080151132 0xc4434089eb0aae 0x1ac235426d8616 0x540a38115028a) (w 0x4066815b0552 0x3f841ca8f510066 0x2ad43bc88551182 0x70435e84bf2016)))))) (q (q (q (q (q (w 0x136c46e8d490386 0x9b405e830b0622 0x99a0a2c12b017a 0x12420a3c0bd0256) (w 0x1262136c6d7050e 0x17541368b6b1f1e 0x1e9c1e384bd08ba 0x19344a786ad167e)) (q (w 0x2e9447f84e7059a 0x51c48380c51132 0x73c0a281c30016 0x51605e812b061e) (w 0x316005824d0189 0x1f72061cd290185 0xaa431585f31c4e 0xc647a880510be2))) (q (q (w 0x406180851226 0x2ac003863f0f8e 0x70c05e84bf09b6 0x51e45680111182) (w 0x41bc0d4841d0435 0x12dc06281470002 0x315c27584db097a 0x23fa0a3c1c3017a)) (q (w 0x129424c426d8a4a 0x6441dd826c84ef 0x1754147842709ce 0xe843d386fb0716) (w 0x136c079864d0c92 0x1bd4275890708ba 0x97a136c1c3017a 0x22645de88ff09ce)))) (q (q (q (w 0x241c22e84db04da 0xe1c0e180bd0dea 0x20a212fc46707a2 0x136c5de88ff16c6) (w 0x70c05e86f5120e 0x752136c075078e 0x3dc421389c90856 0x73c41488ff0736)) (q (w 0x226411a88ad061e 0xf441c3825f04da 0x31c23384db078e 0x2f403a86f5120e) (w 0x1d413b84b90386 0x2f5212fc0bd09b6 0x97c7b8875b089a 0x21e439e891084db))) (q (q (w 0x39c0aa88150452 0x504356878b0f4e 0x196c32686e50186 0x23fc00884e7059a) (w 0x20d44f18fee8453 0xf645d684bf09aa 0x184c11489071e16 0x2ac0df8015111a)) (q (w 0x31c22e84db0386 0x2262114c25f0182 0x8a6000822904da 0x50212fc9a90c99) (w 0x192437d828f0032 0xabc155869f1e2e 0x22b446088ed10be 0x74411a8a4b06da))))) (q (q (q (q (w 0xbe44568c57120e 0x8d406e825f05f6 0x244c46083190386 0x136c05e8229010a) (w 0x39435d425f915a 0x4ac139825684db 0xac413642578386 0x97c06480cd102a)) (q (w 0x95c45681c31182 0x8a4042891304fe 0x70a12fc4db017a 0x205407288ad1496) (w 0x9fc12b80c9019a 0x3602136c0bd0452 0x317c7f08e65027e 0x9b415482b71222))) (q (q (w 0x32406980cd102a 0x9fc12b8229017a 0x9fc07e40c984be 0x30b42c340d38192) (w 0xaa4069815d1646 0x1cf42ee40d384be 0x34c52540fd9222 0x22b40e180c901ba)) (q (w 0x1ab40e788d68193 0x22b411a82cd0cba 0x70c0648d29106a 0x51c44c40c98002) (w 0x13ca064c2290192 0x13ac09586b50486 0x12f454a81c318ae 0x326405e822909b6)))) (q (q (q (w 0x2d7c48840d38192 0x1ad418884bf028a 0x70c26d8229152a 0x34c18589eb1226) (w 0x2302069c0c9017a 0x2aa209fc0d31ea2 0xc4435a813f028a 0x136c54a81c30616)) (q (w 0x2f41148c57018a 0x23fa062c0d30192 0xe1c0e7883d1052 0x1ad42408551061a) (w 0x241c062812b048e 0x2a540e18c5709d6 0x32425e83c715f2 0x405e822909b6))) (q (q (w 0x2f54079824a818b 0x1ab400080151132 0x5606288dd059a 0x403a819f0435) (w 0x241c1f18b2c8193 0x19343d385d109ce 0x13cc13788ff0c26 0xe540008e99074a)) (q (w 0x8ac0e188dd017a 0x1c0058cf10172 0x31409585f304e6 0xe52069c01504ae) (w 0x31446e80d3021a 0x139c48340d3802a 0x25940668e40821b 0x5405e80ab0186)))))))) (q (q (q (q (q (q (q (w 0x237205ec0d30386 0xe3446e40c3872a 0x142095c0f3018a 0x3dc00081bf10f2) (w 0x1c061812b1132 0x1a42095c0d3018a 0xb5c48880fd0fee 0x447fe88c10552)) (q (w 0x4ac06180d30016 0x18fc3dc8767018a 0x3cc1c640c38386 0x2374061889901a7) (w 0x249c5ea40c3818a 0x37433240fd86fa 0x4fe1b6869c8257 0x1a920a2c36d0d45))) (q (q (w 0xdb4430414786da 0x8a61b687268387 0x1cb2121c36d06f5 0xdb44ee425786da) (w 0x9b61b6872e84bf 0x1a5a139c36d0da5 0xdb434d427786da 0xa461b68c12850f)) (q (w 0x1ef2153c36d0b09 0xdb45df42b186da 0xdee1b68ede869f 0x3caa1cac36d1dcd) (w 0xdb478b43a586da 0x8161b68204876f 0x1e3a1ddc36d0939 0xdb449e43bd86da)))) (q (q (q (w 0x8ce1b68232877f 0x37ba1f1c36d0f91 0xdb4191441d86da 0xf0e1b683c28647) (w 0xeaa217c36d1399 0xdb403c43ab86da 0xdb61b683b880f3 0x1d221dccd370001)) (q (w 0x36c3164481811a 0x4466940db8c82 0x127626d8e328923 0x25b2252c4710d09) (w 0x182c50644bd88e2 0x13ce7578cba89a7 0x21321b3c62b06cd 0x60c0d7453b823a))) (q (q (w 0x22846db888a835f 0x147c55084988a8b 0x140468699196e 0x23627684db07b6) (w 0xf6e0798999163d 0x13b644c897b0fc9 0x22fc4558ac31215 0x50228fc90d112e)) (q (w 0x234000455781e6 0x136c7859036811b 0x32e40468177011a 0x195441d458589b6) (w 0x31022c3c011118e 0x270c218842d14be 0x4d432481c10d7a 0x161e47188f90b0e))))) (q (q (q (q (w 0x2e4128810f0935 0x26b47fe8b3701ee 0x381c4898f81014a 0x44b188e3086a) (w 0x1d9c56d460b85ae 0x39c4a346218c7e 0x1884305881b0c57 0x4446386551076)) (q (w 0x123a305c2ef11c6 0x2cac0ab89c90816 0x10ac07389191792 0x18844a382708c43) (w 0x231c47184351226 0x9c640d80e70022 0x1dc4226824b02ad 0x206c073827115b6))) (q (q (w 0x92e00888c711c6 0x4138c2d71b21 0x182e30589048c43 0x28f40b8803d0c45) (w 0xb5c4b186810526 0x3644305403d8002 0x416b803d1166 0x238c069889e8527)) (q (w 0xa4c125460b89b6 0x238a149c4db0c16 0x18be26d860b8d16 0x141c389820d1a69) (w 0xaa42c382a31166 0x241431789130d02 0xa4c000824b1d32 0x3c147d2450789b6)))) (q (q (q (w 0x141c4b188b301ee 0x14ac2ef82a90b0e 0x72c2158e070b8a 0x246434087670f72) (w 0x244c14980010496 0x18fc26d89050c5e 0x3e46e589ac8a0f 0x7fc503458781ee)) (q (w 0x3d44492843104d2 0x7fe35e86410bfe 0x6a42c38cf90552 0x92c31785070a12) (w 0x21ac00888c70002 0xa4c48c84db11c6 0xacc43581fe8497 0x246426d88e3113e))) (q (q (w 0x16ac284824b0526 0xda46ff87a48a0f 0x381c2e18bc502c2 0x161e1c286bd0856) (w 0x1dfc3e081910425 0x10ac2e2852b0bbe 0x161c40d82b70d7a 0x246426d8507118e)) (q (w 0x84e125889f0526 0x4109868b1225 0x1712109c4db11c6 0x403a821b1806) (w 0x11344a6891317aa 0x1d6c3ab842b086a 0x24147108c7d0c2a 0x92c44f80f30426)))))) (q (q (q (q (q (w 0x97a109c4db11c6 0x1eec6fd424b84ee 0x7960f280008527 0xcda283c0f31a99) (w 0xcde21b80931a76 0x18b416685cd176d 0x161e15b80e9137a 0x17fe1d483eb1345)) (q (w 0x138c0e080430036 0x18fc3b38983163e 0x2cfc074848d0d5a 0x17341454615859a) (w 0x269a145c2b30bba 0x362400045cd99d2 0x1a160e7821c8c5f 0x249419482bf0d3d))) (q (q (w 0x18fc38b8bbb0f9a 0xe4c51981548d2f 0x3fbc4154415882a 0x298a20ac4151146) (w 0x1a6e6f682fb0552 0x1d7a30fc5f30c3d 0x8bc13543cb8796 0xc4c15d86030196)) (q (w 0x1b6c14382730d9a 0xe9434f40cb832e 0x23b44568313032f 0xa0c332422f90be) (w 0x9dc34f426b8f7e 0x356c1ec858484e7 0xa1e72a8b2c8507 0x6be0f981af0435)))) (q (q (q (w 0x1f2a301c1910dad 0x423444c469d8726 0x42e0858cf88d47 0x1a96551898906f9) (w 0xd9410b82a91e75 0x2a8c17f8311039e 0xbfe11a86ff0e22 0x1ad61a484850b35)) (q (w 0x1b363408d650549 0x1c0411a8f77051d 0x6d437546cf8c8a 0x39c44bb8313062a) (w 0xc41d46d386fa 0x1b6e1bd817a8007 0x1b860bb81750df9 0x1d2237ec4490849))) (q (q (w 0x65420e47238186 0x9b6353826c8e4f 0x2052364c6c90001 0x1aa4324472d8d16) (w 0x180630086da8d53 0x3a5a0ebc14503ad 0xbfc00046db95ba 0x225c4558b1f0d5a)) (q (w 0x2d3c2d242ff8022 0x35c10784010aa2 0x5240a5867b0cf2 0x20cc0ae83471f4e) (w 0x22ac17f8117023a 0x13540d2883281af 0x22ac07980d7097e 0x3c3206bc011112e))))) (q (q (q (q (w 0x3cc26f87710e02 0x2f5403a8011112e 0x225c455823513c6 0x6c4d141a58022) (w 0x1c94107c4e30752 0x2c4402180f30cd6 0x1bfc4cd8b3f1efa 0x23a442d8235172a)) (q (w 0x131400888971156 0xbfe06b890d034a 0x102c2158e3111b5 0x1d9c24784e30716) (w 0x1d436286c11386 0x1c94107848e8803 0x4841668b3f1336 0x216c0798401163e))) (q (q (w 0x4444b88ab11d2 0x35c48681a5098a 0x123c1d484e2841f 0x842474401872a) (w 0x1546008889701e6 0x2a8c18f831d0d4d 0x6dc2008551054e 0x1bec4e18767051e)) (q (w 0x1b0c36286c11352 0x69417f820f17aa 0x22ac11a80d7121a 0x225c07988e910b6) (w 0x1fdc05440d78022 0x440ae8331025a 0x24fc41941a581ae 0x2c7c3608767034a)))) (q (q (q (w 0x17c4868011112e 0xcc405441a581ae 0x12fc264883302ba 0x24340d281170382) (w 0x2a600880d700be 0x5741b189571d2d 0x20cc0ae814901aa 0x3a5a06bc4bf0992)) (q (w 0xd0c19f81a5985a 0x1324419815d01ae 0x4444b80f300e6 0x5744d981a480e7) (w 0x1cc48680a9083e 0xaa439940d7897e 0x3a5c4858dc9192e 0x12fc054841f0b4e))) (q (q (w 0x20cc59a86c5125a 0x243402f88ab01ae 0x4444b80f300e6 0x17144ed8906834b) (w 0x4cc2c58219082e 0x353446d808d03de 0x1fcc220843911fa 0x6940c182df178a)) (q (w 0x1b043b384bf0152 0x22ac06b8833166a 0x3cc039890d00be 0x1ce0008011112e) (w 0x5846f2849f0db5 0x136c46d83f50fe6 0x1cc008889701e6 0x2f5408b80750ed2))))))) (q (q (q (q (q (q (w 0x137c3b8844d163e 0x4444b80f300e6 0x1fc15340738002 0x216c30a89588153) (w 0x1cc40980e911d2 0x7ba039c011112e 0xee79a858b0076 0xf3206bc6150c6d)) (q (w 0x12c4a740e986ea 0x8d414740498092 0x35fc7c283868267 0x20d2c6810d42) (w 0x16cc00041b79932 0xb7e2158daa841f 0x3d4217fc6cf0281 0x151c1e0431d8552))) (q (q (w 0x70202ec05d1252 0xe34470406380c6 0xd0e0318212867f 0xcfc0d982c1160a) (w 0x4426d80e712b2 0xd8e1c6888e8367 0x6cc75a833f0b0e 0x395c00041b389b6)) (q (w 0x36445698cba867f 0x251c48180110352 0x13bc3db437581ce 0x41ba81a907eb) (w 0x23840d989471206 0xa521bac0e709b6 0x251c481800100a6 0x136c47080e706ea)))) (q (q (q (w 0x190432f8f50852b 0x105e16083758382 0x107e45b862b1179 0xd0e16084170685) (w 0xa541a180fb083d 0x1c9a14ac4db0022 0x36a1a1c121023e 0x36e34082cd0d1a)) (q (w 0xfee1fd89270fbd 0xa5475a84db06c5 0x23d443380d686c7 0x35c15b80da81af) (w 0xd8c14a81b31d6a 0x6ce4a3889481af 0x1bec4e1828b0919 0xe34405428b925a))) (q (q (w 0xd8e06b829589b6 0x1a2c40a838f1d51 0x35c26d880b1032 0x105e1548062871f) (w 0x1ee42158b290bcd 0x205420fc63f1d52 0x35c40c85f50d16 0x22d42558b2c8a8f)) (q (w 0x1aa20d1c4ef0346 0x18e40d188110726 0x1a2c40a841f0be6 0x23341518191048a) (w 0x151c40c86810552 0x202c06e8eb50426 0x84c1ba80d709b6 0x202440c8363071e))))) (q (q (q (q (w 0x136c40541a381ae 0xdd675a838c86c7 0x35c1b181a30022 0x16740e48a808347) (w 0xa9415185c30b8a 0x3ad4154842b097e 0x1af40e0881501ba 0x1a04345838d00c6)) (q (w 0x20241b180d71032 0x151c1b141c981ae 0x35c0e4881b01ae 0xe3e0e982768547) (w 0x63c024c04902a9 0x3b41c9840b0f3e 0x1dd43a6838d0c0e 0x2cfc260837b0486))) (q (q (w 0x70421684310d5a 0x1ffc40686bd059a 0x72440d82a31026 0x35c1b181a301ae) (w 0x35c75a8294831f 0x17fa06bc18f0022 0x70435e88d5109e 0x504021801b071a)) (q (w 0xb3459f848d0cca 0x136c0c7c9590037 0x2e220e4c0e70347 0x168425187d7048a) (w 0xe1a121c68106ce 0x31dc30842959406 0xa8e340854909de 0xd8e3ec81910519)))) (q (q (q (w 0x5ba1b3c3d30f61 0xf9425e8559052a 0x13bc59683d50956 0x5be26d86810546) (w 0x233414acc031839 0x19244a38ac901ba 0x251c75a80d70596 0x35c23f879c8547)) (q (w 0x181c3a5825e8597 0x267c1d784c10862 0x196c0e086bd1386 0x119429043d38c92) (w 0xf9600888c887ab 0x202c39683c901ad 0x1a721e4c1c909b6 0x1c5403e81550096))) (q (q (w 0x267c1d784311882 0x1af4078844d1386 0x1914324865b0382 0x202c218c393128e) (w 0x20341e4881109b6 0xdd225ec1c90ffe 0x72440580d70486 0xa8a121c189030a)) (q (w 0x202c12188110726 0x206a121c1c909b6 0x10ac25f8815059e 0x70434583d305aa) (w 0x203406b89470d7a 0x90c40081c90726 0xa8e0e484db1016 0xa8c16583d31035)))))) (q (q (q (q (q (w 0x20441c984bd101a 0x72426d880b0792 0x206c6d586688547 0xf4c21584bf102a) (w 0x13c435e81c10d16 0x20441c9880d01ae 0x90c1e482a30392 0x72425e84db1016)) (q (w 0x7260d487d881af 0x3745ba810b04dd 0x191406b80010392 0x9dc01f827a8217) (w 0x11b43d9825f0b36 0x3b842e183870b3a 0x1f941098f650d1e 0x16ac04b8437035a))) (q (q (w 0x2104448888f1686 0xfac44e81cd006e 0x3b4078842b097e 0x63c35e81c101e6) (w 0x1ee43b385090002 0x72626d810b0c7e 0x90e0f38fbb02ad 0x1b7a085c4db0215)) (q (w 0x66600c8199028a 0x222c0e68b5d15b5 0x1d9c0e4818f01e6 0x42e26d810b0c7e) (w 0x3a340e4c35707d1 0x5ec18a810684df 0x55c078814504ee 0x1dc4390844d128a)))) (q (q (q (w 0xc940e5811f0242 0x22440b287e5086e 0xab2151c88f1082 0x84a156c6330eda) (w 0xa2c35d871b0f22 0x3ba41698d328597 0x3962167c0d70d02 0x49442a42d59202)) (q (w 0x34cc0cd82ce824b 0x358c04889608337 0x66c0f3880f0cc2 0x66e3f180d7166e) (w 0x22a444485070fcd 0x2a1c53d895c859f 0xd5e0f38d77095e 0x184c1ab82cf1145))) (q (q (w 0x3a620cdc6130336 0x2cdc67d85b901ee 0x1a044fb809101ae 0x10c2167c7e301ae) (w 0x2f545b883579122 0x5a416686ad0282 0x63a1bac6491592 0xdd444743c982a2)) (q (w 0x1ab44ca83c917aa 0xbbc16783c9859a 0x42c3098c250336 0x10c20cdc6050002) (w 0xb3e45188a5108a 0xba41eb43e99152 0xd4c4fc9007017e 0x3a14043880f143e))))) (q (q (q (q (w 0x79c72b8a8713de 0xba661287e301ae 0x35c59b83ed0a09 0x4ca1ebc7e306a7) (w 0xd5c44a413381e6 0x86c0b481910266 0x192403a87011592 0x42c00083750c8a)) (q (w 0x1d0407982ca86af 0xd5c45b88e1111e 0x309417483d707d2 0x408586130336) (w 0x12bc6c685ba8597 0x27446bb880f0cc2 0x41f487e301ae 0x1d047eb42e98c26))) (q (q (w 0x1d4115801513fe 0x12bc5438a1f12ba 0xfa40f38d77078e 0xb2c17486130002) (w 0xa420cdc10b0336 0x366c21a8393075e 0x3a6464b8ea08523 0x3dc25f85f3122a)) (q (w 0x214459b84df1272 0x434588d911c2 0x1a044fb872301ae 0x35c00086130fc6) (w 0x23fc476843085d3 0x192456481690d16 0x223c24988dc86af 0xba41ab88b711c2)))) (q (q (q (w 0xbbc31f87670f72 0x66e08582cb0336 0x186a165cd9707ad 0xba638786530a96) (w 0x8fe44a823f0fe1 0xdd63f28165208d 0x1ab43a2823f01a6 0x1b3c5ea423f859a)) (q (w 0xb34356889516e2 0x14142df82e8875f 0x1a04293846b2022 0x305c16580d70002) (w 0x184c000819b1b2e 0x358424d42cb8216 0x2cdc7fe88f1115e 0x184c06b868105ae))) (q (q (w 0xf5e165860485d3 0x30c7f08d890e91 0x2e540e483e2897b 0x230447686a31132) (w 0x1d9c1d781690522 0xb3459f87450c7e 0x1914380864d1352 0xebe08586491592)) (q (w 0x2c7c5ea83430265 0xebc46c884f111e 0x156c1eb8093146e 0x191438082cd0d5a) (w 0x1f8c0cd82cb05d2 0xba6000810b0c26 0x287c40181a50935 0x12bc250875308d6))))))))) (q (q (q (q (q (q (q (q (w 0x27446bb85391a46 0x66c16582e903ce 0x184c06b80010d02 0xb4c478419b8216) (w 0x66a0d2c0d70d02 0x2943f8419b89b6 0xe0421b8b371062 0x236445484e31d72)) (q (w 0xb2e06b8001117a 0x29417390470ff1 0xb4e06b835318b6 0x5a4169884b0861) (w 0x1d14356863f0f72 0xb4e3248ac9059a 0x63c07680f104ed 0x104c203825f007e))) (q (q (w 0x139c6618b3709be 0x213c46d86bd1d42 0x69416582d311aa 0x18fc3b380d70002) (w 0x1924564864d0f12 0x1fc2165c10b0336 0xe0441880a508fa 0x22f446c88a90e62)) (q (w 0xa5436642d381ae 0x1924564818f01ba 0xf9c203824a852b 0xfc0c781c101da) (w 0x213c46d885109ce 0xe4c1c8839711aa 0x16844a182d3052a 0x1a044fb82cb05ae)))) (q (q (q (w 0x1e2406b8001034a 0xa56085819b0c9a 0x84c48185f5083d 0xb2e08582951abe) (w 0xe4c76a8d170a21 0x22dc48a8a2485d3 0x1d416582cf05d2 0x286c10481910432)) (q (w 0x357c38982130afa 0xb343a2863f0f8e 0xa5408586491592 0x12fc4fa42098002) (w 0x43c03687f1029a 0x25bc4188ffd019a 0xb4c1c0800b01ee 0x27dc45e88d91152))) (q (q (w 0x40c4810b0d02 0x82406b82d70ada 0x14ac54d400b852a 0xe4c174851100ea) (w 0x43e63986bc80db 0x1b446d8dfb0a56 0xb5c77481910016 0x1a0414a81890412)) (q (w 0xb343a280d70002 0x2e0cd86491592 0xe4c2868e1b0dad 0x2e26d800a8413) (w 0x433080dd031d 0xb5c836429581ae 0x83401e87128597 0xa5406b8d350676))))) (q (q (q (q (w 0x42c00584db0002 0x2104218888e8017 0xf6079889101e6 0xb3e085818f16e2) (w 0x1b32005c4db0016 0x1a2c47f42e98322 0x5a4218434391b2 0x28b21a9c6491592)) (q (w 0x236c46e8ea105d2 0x18fc3dc884b06a6 0xba61a186491592 0xba455d843d0421) (w 0x66c005818f01ba 0x35c00081a50216 0x101c12b8ec6834b 0x28b421f8a4112a2))) (q (q (w 0xd4c46d88dd09ce 0x2b2431f87b91096 0x1af41f583430c92 0x139c46d42578382) (w 0x96c05e85d10dce 0x38ac43c85f30456 0x37412b8abb05ae 0x18fc3b3818f0686)) (q (w 0x66c005864d0f4e 0x62406b80010216 0xb2a05ec1a503ea 0x37455a8abb20c2) (w 0x7d40c786bd04ae 0x434080bd052a 0x42c0cd800b01ae 0xf40c7400b89b6)))) (q (q (q (w 0x63c01e8342817b 0x136c00582ce807b 0x2f740e489708017 0x19344d4863f0e2e) (w 0x8340ee8cce8217 0x58416c83690a0a 0x66e28580d7178a 0x142c0cd87990881)) (q (w 0x66e00580d7070a 0xc0e69079146d 0xdac28282a91366 0x37940b0860d15ba) (w 0x2c00880d70882 0x193c294400389b6 0x373c61681a58012 0x1a04664895702ba))) (q (q (w 0x3a243cc420d81ae 0x66c26d820d0006 0x76448d419b8016 0x2c00889e5065e) (w 0x141413e8c9e84af 0x11045e2816105b2 0x25c005820d01ae 0x95c2d4425b89b6)) (q (w 0x2c06b809704b6 0xcb435f409789b6 0x69212dc00b01ae 0x96c64181a58d02) (w 0x83404b800304ae 0x66c00584eb09b6 0xb8c1b240038002 0x14144738207145e)))))) (q (q (q (q (q (w 0x35c00080112022 0x35c6f2816115ba 0xc26d80110792 0x4426d803d0016) (w 0xa82001c0030016 0x1a040d482c9048a 0x3c62005c00301ae 0xc06b82dd0946)) (q (w 0x66e1f680d6812f 0xd8a06dc0f301b5 0x17ec44142458e02 0xc4d2834909f6) (w 0xea401089a284af 0x123c392828d0396 0x131409086f71336 0x21bc38b871f07e2))) (q (q (w 0xacc18c8ac30842 0x22441dd889c84b7 0x11ac3c94295912a 0x35c3ce84d9090a) (w 0xc641f942a18006 0x13ec14b86788597 0x5ca167c00310fe 0x12ac23488171d2a)) (q (w 0xc277836f0fc6 0x2a041ea42d98002 0x17141e084fb0b92 0x62400186811a8e) (w 0xac32a813685d3 0xcbe00181191ea2 0x145416783498316 0x6247b28cbb05d2)))) (q (q (q (w 0x110416c80010016 0xc4419742cf81ae 0xba4441834885d3 0x2c00182d9059e) (w 0x34bc03742cf8002 0x100a174c52b1452 0x11a40ba806504fa 0x147428c82970956)) (q (w 0x15f465d84f30a2a 0xb742358b2705d2 0x13c34484a3012e 0x1a040c4800b059e) (w 0x110428484db0002 0x26a027c00301ae 0x2b040b88559017e 0x37ac5268d610176))) (q (q (w 0x1f8c3db8d110956 0x6941208d9710f6 0xc34084ef165a 0x35c22084db0002) (w 0x85412881be80cb 0x106c6e589b702fe 0x6a40018d91195a 0x2ee331886c8137)) (q (w 0x14140bac0030b3a 0x39540d241bf8002 0x1ab42498c5a834b 0x73419782cd12d6) (w 0x856001811909b6 0x19404d8349037e 0x13c06b84410002 0xc0ba810880cb))))) (q (q (q (q (w 0x42606b800104e2 0x1743ce84d108d5 0x226202ec00301ae 0x222441188970072) (w 0x20b41194039911e 0x311403f816d040a 0x3ddc6238d29051e 0x3cc5ea8b1f0086)) (q (w 0xb3435684db0006 0xaac15786450e02 0x174109882f0072 0x1940b782710212) (w 0x402781a503ea 0x46406b844109b6 0x134c65d40398006 0xc0c1819f1b12))) (q (q (w 0x110401c84db0002 0x13544d2403981ae 0x2224151889c809f 0x6c31b405d9116) (w 0x174032c0f30037 0x2c12e84db02db 0x1dec0c041758002 0x2947b2845909e6)) (q (w 0x3540c4817502b6 0xc06b80010072 0x3b0c373874082eb 0x44698cbb0322) (w 0x1c84166899b039a 0x95c26d86450e02 0x2c0c482d902ea 0x254a005c0390002)))) (q (q (q (w 0x1ac50b814f095a 0x11ac22c860502b6 0x2c3448097092a 0x35c01c80d509b6) (w 0x114c312400b8006 0x35842ba84af0942 0x774120887b172e 0x400184ef165a)) (q (w 0x22c2035c4db034a 0x9f42e140979602 0x18140008ed901ab 0x136c0d280010136) (w 0x26e01c800b00d6 0x1d426d85570399 0x7c433d88e70432 0x53e00084d50696))) (q (q (w 0x1164270842b0509 0xb9c5ea4175897e 0x1ab40b68bbb113a 0x5b63228721059a) (w 0x5b445b847d0fd1 0x5fc0938c9082db 0x1a40528ee102ea 0xb340b6899b02b6)) (q (w 0x4109803909b6 0x124c05a40a581ae 0x5fe5e886bc816b 0x191439088d3016a) (w 0x53c10980a5039a 0x1ac26d81a50136 0x35a035c0390016 0x17ac0ba409b8c42))))))) (q (q (q (q (q (q (w 0x24402b84bb097e 0x2ed40d585f30b12 0x29ec2be8a1b0ea2 0x2a6c2e08187081a) (w 0x434080df0a82 0xa84001821309b6 0xc000816f0c0a 0x136c00581a50072)) (q (w 0xb2c44c40a580d6 0x22444208889112e 0xd47de40b59116 0x56c25f845909c2) (w 0x1d454e814a806b 0xd458f8bd5022e 0xb34356899b016a 0x2940ad80690212))) (q (q (w 0x35c000816f0c6a 0xc04d82a10426 0x136c00581a50072 0x135433a400b80d6) (w 0x136c00183f4806b 0x60c65d8001033e 0x2e0058001033e 0x1f4c4b18a5d02ed)) (q (w 0xc34082c91286 0x156201cc0d70002 0x395424d82870956 0x1052034c0030d02) (w 0x27ec38b86c113fa 0x19ec7fe820b0552 0x5dc1e384a104a2 0x29742bb8075010e)))) (q (q (q (w 0x7746b085971bd6 0x110408c803900d2 0x136c06b80010006 0x322403440398016) (w 0xc01c84d5134a 0x1ae55a82ac8073 0x22dc3f48d4d1179 0xe2035c06b0137)) (q (w 0x2cda01cc0010336 0x29606b800114ba 0x1b84128831d1ff9 0x1a46f58a5d010e) (w 0x110408c818b014a 0xc01c80d70002 0x3740d140b58d02 0xc06b86b101bf))) (q (q (w 0x1a461286048213 0x42600584db0212 0x94407b81271875 0x297404f86e108d2) (w 0x4240ad80a500d2 0xe406b8001016a 0x40cd86810006 0x4e409e81108073)) (q (w 0x19c404884bb0046 0x1c2c4bf8cef0142 0x163c76b8e111ace 0x35c0008b5b1e8a) (w 0x2694644806909b6 0x8e001802709aa 0x19e0798067111d 0xd746f68227081d))))) (q (q (q (q (w 0x55c0e582e6813f 0x1c5c38f86c11336 0x29404f809a814b 0x30c066814d0622) (w 0x1ac2578fff00e2 0x2c00180d700ce 0x136c55a80270072 0x1eac2b8821680e3)) (q (w 0x1ac003819d0956 0x4340806700e2 0x322403480390016 0xc01384d5134a) (w 0x2ea011c4db0046 0x2013c0030b1e 0x9c10a406b9192 0x13c038c0390046))) (q (q (w 0xe4035800300d2 0x14b42f4404f8016 0x45204dc8d911c2 0x86c05381c50712) (w 0x17cc04d85d700ea 0x136c0018663006a 0x35c0ad80330002 0x15ac43d4033878e)) (q (w 0xca01ac0030cde 0x1ac25e84db00ce 0xd418880270016 0x56c0a484690976) (w 0x29740be8127019a 0x40118d890006 0x13c0c284d501ae 0x2382011c0710072)))) (q (q (q (w 0x235442788a304b6 0xd60d9888e8067 0x84c26d838d0065 0xcc3b786368067) (w 0x136c0018067006a 0x8e01180390016 0x125423585950a6d 0xce00180d70fa2)) (q (w 0x7a43288f1f0aa9 0x2cdc251849508d6 0xc34081850cee 0xe606b82d70002) (w 0x5c4108855d0fc5 0xa940348251076a 0xc3408e9910f2 0x35c00082d712c6))) (q (q (w 0x8c005803901be 0xb9416e80688047 0xce06b806b0066 0x136c0118067031d) (w 0xf4c10940238006 0x1fbc1c98d5f0073 0xc21b87f10fda 0x13e26d86bd156a)) (q (w 0x357c109836d17b9 0x228c47087eb1d42 0x13c45b88d5109e 0x2c26d86bd156a) (w 0x63c06e8e990d62 0x136c06b80010006 0x344c0d382d2809f 0x4271842b0686)))))) (q (q (q (q (q (w 0x266c00184f11196 0x2c26d8023059a 0x28bc7af806c80d7 0x105c69e40718836) (w 0xc2cf85a11c72 0xf4c1c082288137 0x10b45e888ad08de 0x1a2c620884b1686)) (q (w 0x1c455d86bd0382 0x266c59f87450726 0x2b2431f87b9059a 0x1ac403584db0c92) (w 0x68c06e8e990006 0x35c000800b0046 0x17646c58d1280e3 0xeec15f8600813f))) (q (q (w 0x23744a88a0b087e 0x1af426f842b013e 0x22dc46a884f11c2 0x1ac04d81f500e2) (w 0x232c26d82cd1336 0x474c804f09e2 0x8c0d180dd0d62 0x13e00180d70016)) (q (w 0xf4c5a1842d14bd 0x195435e81c11856 0x2244444889d0726 0x3cc5b8888b111e) (w 0xb340c78b3f1336 0x13c00584db0006 0x28c44e7800c809f 0x237c01c400d8106)))) (q (q (q (w 0x644289806d09f2 0x3a6443c82a50936 0x1ac1c9894701ba 0x35c16b80010d02) (w 0x1d1400184f10fae 0x8c3248ac9059a 0x17ba01cc04f0016 0xb1429f855f04ca)) (q (w 0xc641658aad0446 0x140c1098bdd12e2 0x8ac0c887050f0a 0x21e415281450936) (w 0x37407680f11d32 0xfc00687eb0346 0x236445188db10a2 0xe445b88d5109e))) (q (q (w 0x192439087c71592 0x40c34086450c7e 0x1f5c13f863509b6 0x2c01184f11196) (w 0x13c16b89630006 0xf4a006c0d70002 0x18dc01cc88f1122 0x12c4109818f0912)) (q (w 0x13c40018c2b08ba 0x8c00682cd167e 0x2e027800b09b6 0x5cc30c84ad122d) (w 0x7aa006c00302ee 0x350400680f7025e 0xc340824f0c46 0x1662006c0d70002))))) (q (q (q (q (w 0x15436e8e7312a6 0x210c28a8469025e 0x323477085c50d96 0x10ac21b840f1e0a) (w 0x73435e868b03fe 0x3cc4458841113a 0x40018681071a 0x2c006850909b6)) (q (w 0x223c3a080da8047 0x136c001802311c2 0x3d2011c00b001a 0x154c6a4403f8db2) (w 0x41847cb80871d0a 0x13e000800303b2 0x35c34488210f65 0x11f43f240558006))) (q (q (w 0xbb4235406b81e6 0x3cc035804f00aa 0x3426d80d7071a 0x6a011c0230016) (w 0x223c00dc0f309b6 0x2c00684db0046 0x31f44e282428047 0x9c10940558002)) (q (w 0xc0e683d300d6 0x72a013c89109b6 0x1f944fe84370ece 0x12b4290406b86ea) (w 0x1a041248ddf1842 0x1b600081e70006 0x22541c9802700a9 0x3c143654027801a)))) (q (q (q (w 0x13c449987b31b12 0x2254035804f004e 0x40018681113a 0x8c005800d09b6) (w 0x187c2ee401b8036 0x13c43ad87c1091a 0x1d0407983fb048a 0x6c45b88e1111e)) (q (w 0x136c00080030d02 0x6e005800d0046 0x1f944fe843703a9 0xe4109402786ea) (w 0x3426d80030066 0x73416f87b28067 0x13c27880ff0d7a 0x22541c980270066))) (q (q (w 0x3401184db0006 0x136c032801b0016 0x6c032888e8037 0x2e005800d09b6) (w 0x1d410b8099107d 0x1414154849f040e 0x5841b48add06d6 0x35c00084411bca)) (q (w 0x5842d6400d8016 0x6e00580d70002 0x834006805f12be 0x1eca011c00b09b6) (w 0x255c0ae8c2d00ca 0x4426d80d71992 0x44a006c00d0016 0x308c2418cff1242)))))))) (q (q (q (q (q (w 0x4043f1897f0ac2 0x6740e38a1f0122 0x1f6c53d89ef1d0a 0x79c0348a871ab2) (w 0x4426d800300da 0x40058c9900be 0x9e006801b01ae 0x167c4cd87db10e5)) (q (w 0x9c2788933059a 0x326401184db0006 0x17c00d80d70002 0x257a001c00b001a) (w 0x17c00d80031bba 0x2c26d80d7001a 0x2e38086448007 0x189a006c84b11e9))) (q (q (w 0xc5de401b8006 0x9e11a86d28047 0x227448c83191545 0xc21c4033918a) (w 0x13e0da803e8073 0x40202ac3190d49 0x45408880310182 0x223c56188e280d3)) (q (w 0x1ae45b88a311c2 0x22c40158b051165 0x1c6001868280db 0x41c4a283150145) (w 0x223a041c277028a 0x110c4b940878926 0x26603a89848123 0x22b4458802b1415)))) (q (q (q (w 0x27e04784808137 0x28e21684c509c1 0x29615c86a7085d 0x13da053c23113b2) (w 0x38441c3874f08f2 0x2d600188f30e16 0x22cc412818b10e1 0x2f7c25f84e08177)) (q (w 0xa0438f8d331336 0x10dc03687911e62 0x228c45888890fce 0x163c53f40c18046) (w 0x7ec03040cd91e6 0xbe404a80a30d66 0x1c2435c899b074a 0x1c5c38e871f0242))) (q (q (w 0xc6463580971472 0x246411a8437126e 0x219c44e87f905ce 0x2f74738889e80c3) (w 0x2382030c061012b 0x1e2030c061012a 0x1a7c35680d7874a 0x87c0e482ab0e22)) (q (w 0x3bc0eb40db8446 0x47c06d86bb1316 0x8d410f80970242 0x22743fc82e71232) (w 0x3d204bc8f510ce 0x36e36f8f4d14a2 0x227c11a82b31621 0x17415d81ba81bf))))) (q (q (q (q (w 0x17606083190046 0xc6402e82b30375 0x334030809701be 0x1762ad80230182) (w 0xacc02a81510d75 0x25c02e81651a76 0x8c06080cd00c2 0x42c47140558ab6)) (q (w 0x156c02a88d5111e 0x15606680c10046 0xf045ef8f311a65 0x1b42c78281155e) (w 0x17602a80231112 0x22741408f311c71 0x10ac29587a280c3 0x17cc0308ed71ace))) (q (q (w 0x2abc1e08a8b17be 0x156c08540618b1e 0x25e44e891911ea 0x266c5398b430359) (w 0x1c6c38f89d7125a 0x288c2f740c18e32 0x25c40de86eb0402 0x17d40608bbb18d6)) (q (w 0x2244420889f0632 0x1bdc5ca40c18a12 0x8d4066c35f0e2e 0x2c68540df8566) (w 0xc5418986eb036a 0x21ac15980930b56 0x51406d400b91f2 0xbe400e81b503ee)))) (q (q (q (w 0x1bdc38489771d1a 0x47c005837d0e2e 0x8d42ad85090242 0x2e47c886b0566) (w 0x5544df807d03ad 0x1bfc37c86ad1352 0x3bc37581b51a16 0x272c18a831301d6)) (q (w 0x23e406f800b0d4a 0x24c2d5855b10d6 0x6ea005c2b3046a 0xacc005801d8632) (w 0x17403080970182 0x16ac01180550126 0x1d0400e88e28017 0x17403080970016))) (q (w 0x28dc005c02300aa 0x1b541898f5080ab 0x89435787a70392 0xf8c32280290442) (w 0x219c44e8911046a 0x5d91ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,223),(4,98967590600839),(5,5030634339837465044400026361421889),(6,25234964581),(7,98967590600851),(8,1581239),(10,131953945895024),(13,1499250),(14,4612231017208580890680),(15,74961887160650264221007992),(17,1892535),(18,67103500078485134052352042),(19,435612939698094220827694869587867243659280),(20,3408064),(21,9150449853955188408377),(25,6369300612286909530330409959120922),(26,1035941176207130646),(27,119309226369078),(28,1892466),(29,41210956509473238913642897794074591407),(30,1080990368232030323),(31,51509653890049997393332488773183012898),(32,1058451475145834560),(36,1288088323876831243),(39,421967084667289578646179748032664289206306),(40,9150666050929243381894),(41,1116995523670302840),(42,5030619483347145399964714836435002),(44,1035949972367917177),(45,1139547611097399374),(46,2765619107595204974906601219731380815004180539),(47,16980123835),(49,139096341618744),(50,1687607),(51,8670897558433523712023),(52,534853874597490512673882931345),(53,792357796619792005222221922382),(54,76171477085575593195364410),(55,450586),(56,246),(57,15705055338),(60,14352854951277334020113),(65,53171574250566331846787305714336481286),(66,1139532765609566362),(67,7600878280028554117185),(70,1695883),(72,1855549574513958929),(74,9297978734806611484720),(76,9597222938),(77,74962256118055784667422778),(79,8855369496720516964464),(80,1049437680969285774),(81,193522435743821),(82,58488567363348641406917406917713477657),(83,2157939308590392984203591067218047580891899805517633355810),(84,15089792469102850433039),(86,563009333223759931),(90,9335169526511543992435),(93,76169411023201243193303098),(94,113261912416359),(97,16107331696),(98,131955288072304),(100,15503532047),(101,312047499297970129331924029042210458677167662586478598),(102,292764765796057136),(103,14899429431),(105,647223),(106,1974508),(107,117578587760875465970163722),(108,9150517408498885935224),(112,62129386684433),(116,1486230763019509770),(125,15503646784),(126,544971293066715150),(130,563016481593196636),(131,960738189015586725194300145681),(133,37783175091530655351660599),(134,8855491060922825105507),(135,1974504),(141,72845971923012668978749582),(145,8892393622248183120039),(146,102816485187731),(148,12282290311),(149,1237018),(153,1396179110363324454),(155,9150404801458388541468),(157,16711925874),(159,1787947744971800582),(160,180238),(162,1823976541990764550),(163,1841990940500246534),(172,869297544567668850),(175,292766415130648598),(177,623994323982949520452337795132),(178,927841588460568591),(179,2312442299146564760276648040136722),(180,196828017057827),(182,74961001739458772418560125),(185,94018043199622),(187,124804368777350),(188,9298240006267967496307),(189,14905419600110310195234),(190,92918531571846),(191,131955221332032),(197,1135012671697158205),(198,1117024664621293710),(199,1687574),(203,247604632505755320172889169930),(204,30829084315358019092340746),(208,503678055741797515926379177390889671024667),(214,62478746290120709115741044169283010614),(215,4746653355894328169277149863297158),(216,138550680191030),(219,12953542829),(220,869297544567799922),(224,92),(225,1842129480039120906),(229,23623311440),(230,131955221250102),(235,32038157726939636452900870),(237,127005874872384),(239,76170997470230225832083610),(240,9187577556224219463794),(241,139103993348301),(242,12550758539),(246,626472622171607639805522198643),(247,70730646949642642327437483),(248,1139543211641249949),(249,1053944578930204810),(260,59487841451501625258065984730795098191),(263,846779545558401138),(270,11409866894),(276,37480390175749196260900892),(278,15503515783),(279,39880612679051971493057484462653366282),(281,16616668450029234759063359578326515718),(285,11289668611578937106450),(286,4612231017211802509372),(287,1035941176207867983),(292,102816485367922),(293,247613398103517339262421909510),(297,102816350888050),(298,837769598330101906),(300,819754100241612915),(303,1747451636638908488),(304,2312442301262406305528384630046738),(307,129205167079578),(309,270248417060904986),(310,247613398103517349159771635746),(311,52178486666293329288804682820804288534),(313,247603725516224686323537100806),(314,8295815047059457006203898740146210),(315,1751918947952836614),(316,1121528813870317752),(317,66498890031615083761713286),(318,209),(320,139104395567159),(321,129207381917903),(324,135805324288142),(325,15532703508844635414550),(328,7140255032421808387260991660482594),(329,517972787999858726),(330,74961887138104224779214902),(332,13893066891),(333,9113533846159560597658),(334,8338874180054748971122),(339,1842004685469474822),(344,299613227610234533879222730786),(350,15503532199),(355,70730646814484620961644594),(358,428),(360,139102114127987),(362,614090803558139171936910303347),(365,62129386946608),(368,8486430115496465662086),(373,277331515939561726011110653986),(383,63225878470678),(385,846779544820039794),(397,11585073224685896048666),(400,9335043395481851289746),(401,130870426123698279314546717),(402,5301813265),(403,594266229594006014790428229686),(405,626472622134709627167687671923),(411,1134975282731147281),(415,1139543212648317115),(417,131956832059494),(418,75264524655602621283098758),(423,33853944816845430664527916),(424,517946396431958042),(425,1035891143126843471),(427,131956831313999),(428,544999334170435633),(429,138554572505200),(431,175926222979120),(432,886437612163876186140134916160),(435,75264672234066509316030578),(438,309521583517102053306459766801),(440,1414166021082071069),(441,9187564045425069121741),(444,12282306727),(445,1824026575273435208),(446,1441218405574606903),(450,106114617417881),(451,14228750536),(454,647190),(455,117571983826490480880926726),(458,1837537374155546696),(460,12027736546106405347334),(462,8892330556458223648903),(464,5503500310),(465,76473745654660274002067534),(469,1837537375564996708),(472,9298244509318241542319),(473,623996742056138868812214173756),(475,1751932692922064902),(476,102815814008966),(477,4575337528514627559524),(478,2515296122368783587787465577086982),(479,2170465433734650055646644197867538),(480,16980353224),(481,279804675123404139547209375778),(482,9334894774494520754291),(485,13355924648407215857675),(486,1486230763086635018),(487,9335174019113974956146),(489,563012632295628870),(493,45084674809882),(494,72544293987523164351414387),(497,30226060368695790540292130),(498,1058472369222705325),(499,1630361895557636173),(500,1035941176476065850),(508,1121528812595175628),(510,76473745650166570851860680),(511,130307027738739),(512,123323421648819866093461526),(515,63228496027733),(522,827030392925166587313289510926),(524,16577388658),(525,8633913996644156039340),(526,23575307942155871548686342),(529,1139547059998621724),(535,1837662170403078223),(536,517970588707971106),(537,122059347935254),(540,15503966322),(541,226506979254320),(548,116562259992721),(549,1139543212648177871),(550,3547423),(552,4612203994514123972650),(555,139104932765884),(560,8486502186835405824121),(561,9150670557824788324494),(562,14295916658),(564,14161174642),(568,16712130674),(571,70730351729650729193914483),(574,647185),(575,221),(584,869298643206905910),(585,66528037314615),(587,1657386792527601681),(588,113813010727054),(589,98968060395688),(590,129206509445262),(591,869290946961080462),(594,1112491924042965106),(595,134704470073458),(600,1139547610090717298),(609,321),(611,9335052412577918435442),(614,76473745650166570382098632),(619,1139532765609935048),(622,1396182409300860978),(623,2883676),(628,194620672491619),(629,15705333875),(630,12987588791867315814454),(631,129208120270962),(632,15705358563),(633,1053944579131539591),(634,999899734335611001),(637,139104664068210),(640,132505379938511),(642,98967791960232),(655,792357796619918106011788296298),(657,869298644482121896),(663,1657386792527913033),(665,1693419988130259017),(668,9298240006267967332527),(669,32989308600349),(670,1099002567986659442),(674,58035302350015978734583834),(679,1085481323140030609),(681,842271545871089778),(695,20106845313730116569565395107298164752),(700,1504264403250921486),(706,1058466872604311686),(710,13429788193594314162220),(716,98967590625448),(717,9335137989766931775669),(721,1024029),(730,1657386792527921232),(731,9335174030111238922385),(739,9335133493863415980146),(740,132505379938449),(742,72846267133968794548519110),(749,139104664330354),(750,206716307144760),(751,206716307046456),(752,134704335839346),(753,9335174030111171772494),(754,135803847467122),(755,206716307144808),(758,1711436585126035516),(759,1711436585663037500),(760,1711436585662906428),(769,752164366870962246),(770,16107815056),(772,13724936103172250435636),(773,138552290541681),(774,136902150922385),(775,1117028512710443123),(777,15436898419),(779,626464157661498782072014315655),(782,517973337956999210),(788,9187518986336634896537),(790,30790016974870),(791,11342585991),(793,5368922134),(797,9335169523761758765171),(798,1058452027854938272),(799,413),(800,8121122872),(801,66800678634040638034854036),(802,432),(803,8191291231262276444305),(804,420),(805,12215058446),(806,416),(813,424),(814,32438948806682),(818,213014),(819,70730351792733013841379443),(831,999910180501217394),(834,11141234731),(835,9297996782740225589302),(837,925775),(839,9335169526510537777267),(840,1139531660124495928),(841,999920074092601458),(842,753729),(843,117270416733627992190091298),(844,8486502186836680622214),(845,6491148554827686996453195635974170),(846,56630151036942),(847,14315123789751604543522),(849,8855274924974552252467),(851,15089887040847405711394),(853,9335137985368885264541),(854,3514655),(855,3547451),(858,1139543210299138205),(862,80),(864,3383583),(867,8523395677733214363790),(868,842273196212314227),(872,276899572657911084732245871725231149004965029429477410),(881,6368939089060312379133258705018920),(882,63779392733266),(884,1139547610090455154),(885,277328793864097631546246447120),(886,3186995),(889,3350835),(890,129206509060238),(893,3449143),(894,8191309245661054115982),(896,3547447),(897,2028399433919380983149711151349784),(899,3350841),(900,3383611),(901,139104396075196),(902,753744),(905,1117025214578606253),(906,284756435243629658348332335110),(912,3547457),(914,22951903287),(916,3285329),(917,3318109),(923,126456388042925),(924,1058470171139063982),(927,157235464585233),(928,9150512907648506642489),(929,71032251147682251260616818),(930,3514703),(932,1080944184179867760),(936,1121530463808970968),(938,13893034119),(940,9335169526511544508531),(944,1445724207648178236),(946,1116972981198831736),(948,14899429398),(949,76171477306278366437384364),(951,1035941176878358592),(956,106115422896285),(964,3416427),(965,3481963),(966,626472622134709627167352127603),(968,96723400707168341942870071),(971,307042983687456028022492430370),(976,1441187618846343197),(980,3449203),(985,819754099772031030),(991,32989308665882),(993,9731956871),(998,4362567728),(1002,7302553858654636807934968194465862),(1006,74355800923858062089019507),(1008,126457797533901),(1022,702645112874147868),(1031,8670987630975894544551),(1039,999920076105867378),(1044,517972787932512298),(1051,9187537021625127215218),(1054,1121523315976560841),(1057,819735405792378934),(1059,8670811972445465002098),(1062,32989308600346),(1065,1630263),(1068,9335151511563212128460),(1070,16711925943),(1074,69520318695538267999698986),(1076,13892706439),(1078,132506990575761),(1080,563016481592803357),(1081,1585405621125218448),(1082,6936818044912748806259),(1083,12550774955),(1086,67103057766451086044250134),(1088,131953946189936),(1091,1135007172125237302),(1097,9298240006267967496327),(1107,43985767317518),(1117,9335043393282626437235),(1121,623994324019978161123094642802),(1125,124257096065138),(1127,932345737978658880),(1128,1139543209829310579),(1145,1139547061341495411),(1149,139100771729565),(1162,9298276019114752237646),(1163,842273747041992818),(1165,6936818046562150465651),(1167,196819561537571),(1169,999912930287362190),(1178,999914579554689163),(1180,1693419988130340967),(1181,2892063),(1183,23623344157),(1184,1504264404861575242),(1186,1441218405574451217),(1187,6912860182),(1188,1080990364070625361),(1189,594245071879327059109264850984),(1190,3481959),(1191,58830449360938),(1192,66528239034471),(1194,129207381934287),(1196,573462),(1198,6899902032168378056819),(1204,14020088509751536082989),(1208,1441220604597854264),(1210,999910178286616691),(1211,11437526296992653131814),(1213,193521630543889),(1214,14020088512500382261301),(1215,129758144094347),(1217,157233853964302),(1222,103366643785875),(1223,136905372827879),(1225,1139543212648317130),(1226,113261912653850),(1229,3514721),(1239,62126769537041),(1241,139101174341792),(1242,139102114128026),(1244,1116992773347090489),(1245,8634076138875594662035),(1247,777502511240898437642916806682),(1251,4697833494),(1259,3416445),(1260,614054529363309102598229131288),(1261,23623245841),(1267,139104396083388),(1268,9187537018878160076914),(1270,74961887318285597900062784),(1275,74355800919350063542624371),(1282,950359589014364275),(1285,66528037314616),(1294,13208413754460270542886),(1296,16712130787),(1298,14020088509751603241019),(1301,8892371099300633370793),(1302,108203325485551235583762470),(1303,1117025214578606248),(1305,1035930179346415643),(1306,999912930017943567),(1307,131955221282874),(1312,66528037625912),(1314,8523395675534191083655),(1316,134705946730703),(1319,8634076141075893010570),(1322,1135037413930401964),(1324,113811198910599),(1328,9150639008432972570679),(1330,916142732571431030846963736626),(1332,1116998272919207993),(1341,113259563843727),(1342,129206509420686),(1343,1085497266394464400),(1345,1139543212648317098),(1349,1139544862318485724),(1354,999920077649698963),(1358,103915594293390),(1361,11585073225236054728730),(1364,9150666030035837517881),(1366,562985691509047338),(1370,131955220938833),(1373,136355549659256),(1377,11806479223652350386231),(1380,3449191),(1386,19194405007),(1387,8634112159971199967296),(1390,12953493664),(1394,139104060407869),(1401,1139539913240846490),(1402,129206576603334),(1404,122059885224090),(1405,19193348121),(1407,129207784521915),(1415,8634076146573720010956),(1421,13356005721448725102666),(1422,136905372786896),(1423,19193585690),(1425,869298094524833945),(1434,157234122432534),(1436,129758144512187),(1439,3514711),(1440,100617059385513),(1441,193522167308361),(1444,35738087718941),(1447,139104932995265),(1449,13208413754460270772294),(1450,4698071066),(1455,563016481593065532),(1457,11745214507),(1464,126456051843095),(1467,7707909915617228704051703931387933),(1471,999912930286379079),(1472,999913480378728583),(1480,13356005721448724906026),(1482,170428060852274),(1485,9076838540037728886919),(1490,16711999710),(1491,8120926288),(1492,106115422724241),(1494,9298240006267967611082),(1497,11409776786),(1501,1441220608355999797),(1506,106115221364881),(1510,13208413748962376736809),(1513,122060556288027),(1514,19193585678),(1515,199018785882147),(1518,68723839295536),(1519,1139543212648267957),(1523,106115489833105),(1543,122059347435547),(1548,106115221397649),(1552,102816485294234),(1555,1139516821147566234),(1557,1540357530223820882),(1558,106114214789273),(1564,911198831170329072692273528880),(1567,1441281085924712504),(1568,188023401234511),(1569,22952960070),(1570,68727060684829),(1571,927843788289327131),(1574,991324),(1577,7600923335263932358715),(1579,129206710821018),(1585,1414190210337841178),(1589,1441220604597854256),(1592,106115422830749),(1602,76473450488743995547205838),(1605,15503540393),(1606,132506654998697),(1613,157233853972505),(1616,999912930018443339),(1619,8523395674984099995783),(1620,1112517216568729770),(1622,96218408689799),(1628,122060556288147),(1629,1053944579131539622),(1630,136351656640535),(1632,135804250398874),(1633,1630361895557537869),(1635,1139516820744831129),(1647,103366643761299),(1648,869296444452053046),(1654,12212194965348715659298),(1659,1080994218401956011),(1665,129207784562858),(1667,72543740526655808182812814),(1669,11437499272096421175334),(1674,1612345298024603689),(1683,15772115115),(1684,1080966175620202523),(1693,1134986279256711183),(1697,8634112156672665083962),(1698,8634112154473641828406),(1701,999910180568653971),(1709,129206576603271),(1715,139104396075240),(1718,139104395960509),(1721,13892722831),(1724,9113745542284175786150),(1732,96218610016391),(1739,1085496717980590253),(1740,1058467972987986059),(1741,193521630543951),(1748,1139547610761617589),(1750,11437526317883373985814),(1752,999920077649698973),(1755,517946946456313882),(1756,139104060145757),(1757,129206576603278),(1761,1117024664621293736),(1765,11745411211),(1770,1135044011470176425),(1776,1080977172481056822),(1778,106114214731921),(1780,14020088508102268911676),(1782,175926223011896),(1786,102265051635847),(1798,130305752514731),(1800,139104396075209),(1802,76171477306278366437277864),(1803,11745214503),(1804,11744370703),(1815,9298276032309361516649),(1816,114363102445710),(1820,1116991675178483832),(1821,129204361732262),(1834,124806650757288),(1848,66524816007216),(1853,122059884806219),(1856,13208413754460270772262),(1859,1058472370229600456),(1865,1139513522210095258),(1882,12215058455),(1883,10552465453950153457742),(1887,102266795671575),(1892,1121523315305357481),(1893,12550750363),(1899,139104396075216),(1909,1324114368828596230),(1916,1058460275534323857),(1917,999913480378695695),(1920,252569993078367505851036745734),(1921,8389263389),(1925,1058467972988395667),(1928,113811735830663),(1943,12953493683),(1946,1049465169229766826),(1947,921139219441970303187357696050),(1953,12685107355),(1960,4362567736),(1973,139101174210705),(1977,1360014),(1978,15772115086),(1979,319503),(1982,30790016974874),(2001,1359887),(2002,9076626847211648532614),(2008,1392782),(2013,1392655),(2020,1392806),(2024,1693419987324641335),(2025,1612345298024783910),(2029,74960116241692341310070841),(2030,8486321985117426696206),(2033,1135039612953886909),(2039,157234122432526),(2056,126456052400296),(2069,1135039612953878697),(2079,1080949682140225564),(2080,563016481593237607),(2101,842273747645841542),(2109,128108541165738),(2112,12416532649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb43808eeb12ed 0x1ddc36f84e90baa 0x1d2400982a7028a 0x21426a8d9908ba) (w 0x45c090811f1a52 0xc061885f0ab6 0x226455480cd1efa 0x156c32c805d0d46)) (q (w 0x2c011868b0a12 0x27dc405405d80aa 0xaa416087dd1f4a 0x23740d48a0b1b96) (w 0x21c030c63111c2 0x17446e88e10002 0x42c48c405d8016 0x244a043c8f5113a))) (q (q (w 0x156c0438aa9003a 0x15400580230d16 0x42c447401d80ba 0x2354471800100c2) (w 0x2c2ad805d003a 0xb54000400b80aa 0xc4c112803e803b 0x2c01c403f862a)) (q (w 0x1f403f82328017 0xf8c0a08221044a 0x1760018ca680ab 0x2030c0f30515) (w 0xf6423f858500ba 0x163c31d400b8016 0x76c032888a80bb 0xe32060c00b012f)))) (q (q (q (w 0x22dc06080fb00ce 0x2dfc5aa40c18016 0x3cc21981170c66 0xf6400580231116) (w 0x227a005c0030182 0x474551803316be 0x19147a886af026e 0x20e411a83708183)) (q (w 0x221a066c8b1113a 0x62c05d80c106fa 0x1abc066863f0e2e 0x102c7f740bb8c8a) (w 0x122c3a0802b026e 0x2c3c22e86bd0d22 0x11fc06680bb11e6 0x1abc1668b3f0d5a))) (q (q (w 0xc00580230c8a 0x1bac049816c8177 0x2ab40de82ab03a2 0x246411a83e312e2) (w 0x23d443388b1113a 0x1c5c28f806b0b56 0x24e011800b0c7e 0x227c43588f9004d)) (q (w 0x2244420856e804f 0x2b0c4b88bbb12d2 0x1a2060c0270bea 0x3f6c646845502b6) (w 0xc447a882a91372 0x11d423c86b50cf2 0x2c3c333837f08f6 0x36e00188f303e2))))) (q (q (q (q (w 0x1c5c35e84370181 0x192437d863f0f8e 0x147c049806d012a 0x1c5c05d80db00d6) (w 0x2c2d580230c7e 0x13ac00e409388fe 0x15205dc0930016 0x22c444e891101e6)) (q (w 0x30647a886711c2 0x342c18a8313009d 0x2aa43518e7106fa 0x1c5c42f88ed1132) (w 0x13e32486fb0c7e 0xfa06dc5090d16 0x223c7a8835f046a 0x36c46a884f0e82))) (q (q (w 0x192437d863f0e2e 0xdf2027c509009e 0x13c51b403f807e 0x13e04980bb0182) (w 0x24e2608201069d 0xbe2027c04f012d 0xabc119831503a2 0x2f545ca81210032)) (q (w 0x1bec3578133163e 0x192432282350d5a 0x242c011889d059a 0x2c47a88671162) (w 0x166c5cd827a8033 0x7cc7ed83871952 0x170c2e2859d0a86 0xdc04684eb191a)))) (q (q (q (w 0x12fc000869111e6 0x10ac31f876709be 0x25e32480610d7a 0x17d40d683ad0bcd) (w 0x137c0308097113e 0x19242d585090d7a 0x8c31f87b90ece 0x66027800b0032)) (q (w 0x8a41c5845f0915 0x10ac21f800d084e 0x1d9c35e84df0876 0xb3459f863f0f72) (w 0x6400e40978006 0x1da2005c00b09d6 0x3cc58f801d822e 0xc16686ad113a))) (q (q (w 0x31ac5a480968177 0x1c5c363846d0786 0x1af431f87b9001a 0xaec3f28d730006) (w 0x210444c8a0b0122 0x2ec31f864900c2 0x13c00c800b0136 0x10ac4298efa8017)) (q (w 0x191422686bd17aa 0xc005888b009e 0xc21c800b03b6 0xc5c13587a08017) (w 0x6631f8717023a 0x3cc00ec01d0cc9 0x3bc0ab404f8006 0x76001801c80c3)))))) (q (q (q (q (q (w 0x19e42ce84fb1fb5 0x176c35540978cf6 0xc4418b86791046 0x50405486648137) (w 0x3bc07581468153 0x10dc45340c18152 0x13d465687e700f6 0x228c458888900b2)) (q (w 0x1d423140db8006 0xb343568745082a 0x163c2b983c70016 0x37e005861303da) (w 0x11540938d8902e5 0x11e42cc85c3010a 0x1745458bdf06fe 0x2a0c47980df09aa))) (q (q (w 0x7b42c7897f1b2e 0x37e001800b0c26 0x213207ac3170a75 0x11e41888085022e) (w 0x135402e8a8b0cf6 0x36c06f80f51046 0x2a0c2b981cf078e 0x2c309858f03da)) (q (w 0x20b4218405d8006 0x240a06dca33023a 0x2b240b488f50862 0x13d410d40df8c92) (w 0x55403a80df01ef 0xb34356816901b6 0x36e00186491592 0x16427a80f90d35)))) (q (q (q (w 0x23846298c471d6e 0x1ab431f871701b6 0x2c32286af059a 0x2c1f480010006) (w 0xdfc35a841a81b7 0xc26a81f10cce 0x23cc02e80db0002 0x7dc39f856e81b7)) (q (w 0x4743d0831b01ea 0x18fc38b88231692 0x191435782cd0d5a 0x210444e8891111e) (w 0xafc17b83be81bf 0xc442be8f510c3a 0x8c42f986790cea 0x11742ea85cf0472))) (q (q (w 0x351406f84d5161e 0x224444e8841112e 0x1ea41f480db112a 0x2c479805d0c92) (w 0xd3202ec0030b56 0x17242548df504f6 0x3b5c05a870b14fe 0x1e4206dc7590b1e)) (q (w 0x37e02e88b10986 0x17414081e301b5 0x163c2b981ed12fe 0x9206dc00b0c26) (w 0x36c26a8a8b0be6 0x184c54181cf01be 0x96001805d0016 0x22c406dc02b00c5))))) (q (q (q (q (w 0x3ac13940df84fe 0xc540c981950796 0x25dc273815f0626 0x2074416813706fa) (w 0x9fc06688311066 0x192437d863f0e2e 0x6411a86450d5e 0x2984273890281f7)) (q (w 0x19e41888f5106fa 0x11742ea85d30be6 0x1ea431f8717161e 0x20aa07fc0030c92) (w 0x6407f84d501f6 0x1e2447980df046a 0x2c02e80250052 0x184c1ec89928033))) (q (q (w 0x162012c0190016 0xc458805d8eaa 0x6400588b101b6 0x15f45a08a2e81bf) (w 0x253c2b181cf110a 0x108c25c40fb9216 0x3fe0018117023a 0x1cec1c580e90fa9)) (q (w 0x9dc09f84290f02 0x3c40768075008e 0xf1c07f866502aa 0x219c47a84050b56) (w 0x192456482cd0d5a 0x2b947a840e98006 0x227406686d109aa 0x158c07d81d10afa)))) (q (q (q (w 0x1abc3c480e9129e 0x19140148ac90f52 0x240c48584e70c92 0x196400588f510ce) (w 0x17444b40e98b56 0x20a41cc405d8006 0x132c0e8848b06ee 0x1d7434f873508ba)) (q (w 0x4741db82a7096e 0x3ee00184bf022e 0x1e5c34f838f0acd 0x3b407d83bf062a) (w 0x7415d82bf01e2 0x137c1f5800d00c6 0x16ac32c8bd70d7a 0x18fc3dc8767080a))) (q (q (w 0x17602e82cd167e 0x2e0465c80591085 0x1af426f842b097e 0x1d9c046805d078e) (w 0x137202ec0030c7e 0x1e2402e80fb846a 0x2c32480290df6 0xc230405d81d2)) (q (w 0x9402e80de81d3 0xa4447040198032 0x1d9c488890310ce 0xb3459f87450c7e) (w 0x1767888050804b 0x3fc0e78351113a 0x9439c83d90af6 0xc2ad86131162))))))) (q (q (q (q (q (q (w 0x40600c8a3681bf 0x16d43f3842b1df1 0x15f431f879b0122 0x40439c83d90ae6) (w 0x184c45688a90a5a 0x406005801901be 0x2c084c35711b9 0xaa430b880a8227)) (q (w 0x63c52084bf01ce 0x1641ab84df11b2 0xc4c78041158006 0x25dc110822501de) (w 0x8d4738805506fa 0x23644728857112a 0x192437d863f0e2e 0x1a2c3a08a0a80ab))) (q (q (w 0x37c0898001022a 0x2c31f87670032 0x135c1c58c42822b 0x31404f849d14fa) (w 0x356a04fc00307b2 0x466001805904fa 0xd4404581170de9 0x40fa093c8950fe2)) (q (w 0x36ec141808b09aa 0x49c29685b50856 0x3d404f80910232 0x15cc2bd857d039e) (w 0x2cfc08a873907b2 0x40431f82cd0f36 0x2c00c80df0c26 0x37e7bb8154813f)))) (q (q (q (w 0x8a207ac75500a1 0x3449c81350bee 0x37d41f5843f0686 0x42423b84df0d7a) (w 0x14400280071576 0x18fc3dc87670cb2 0xc00c800b013e 0xf2c18a822e800b)) (q (w 0x139c0af8f51179a 0x23fc4838aa91132 0x1e243248ac911ba 0x32a080c00b0052) (w 0xf9c11082250042 0x366c16d8b530796 0x35145168b43086a 0x1d9c44b888f1122))) (q (q (w 0x14b448f87890c7e 0x15424986491592 0x1451b8abb0202 0x2c00c809f0052) (w 0xc00580f4800b 0x22b424988888043 0xf4442c40559162 0x17542f9845d0966)) (q (w 0x139c11a84d50ba2 0x240c485889d019a 0x191435786490f52 0xacc01f40cb8006) (w 0x215c44a82351ce2 0x18fc38b88ff11ca 0x385a01fc6490df6 0x1d240008d0b011e))))) (q (q (q (q (w 0x1bec0628aa91132 0x191a062c08d0c92 0xe2c13e80010006 0x2443f28d4516a6) (w 0x1924564803f0c7e 0x32c06284930016 0x27c002802100aa 0xfa2002c00b0032)) (q (w 0x6447e940198016 0x3741c64021853e 0x17f4371405591c2 0x2b24010822b0ba2) (w 0x191435786490f52 0x27e17585ee8043 0x2d02062c6e30b96 0x8c471c8aad039e))) (q (q (w 0x15401080c504ba 0x16ac2ad86131b2e 0x23d432286af0f8e 0x2384051890310ce) (w 0x6f415483190ece 0x2f7431f871712e2 0x1a9a010c9190002 0x17bc15382bf18c6)) (q (w 0x10bc18c89711776 0x239442b89050bea 0x32b419b87fa80ab 0x316001805909ea) (w 0x16400980550002 0x1d9c3e386450d5e 0x156001863f0e2e 0x2f742f880930bdd)))) (q (q (q (w 0x1542fa80a30632 0x1d9c2d5855b1686 0xbaa02ac63f0f8e 0x17c42f782bf098a) (w 0xc644b88bdd1776 0x15442788e3122a 0x1c5c2d5855b0042 0x1cfa010c63f0f8e)) (q (w 0x6d4375869f076e 0x25dc1898315032a 0x23e4435823506fa 0xbaa02ac905113e) (w 0x2eec2f78841057e 0x2b0c051831912e2 0x21c04a80550bea 0x16ac00c802100d6))) (q (q (w 0x18fc3e387670e2e 0x192437d82cd0d5a 0x66005855b000a 0x2b478884bf0b09) (w 0x15cc085857d113a 0x22c448c873907b2 0x1b2010c55b11ea 0xedc34f40558232)) (q (w 0x251410f831301de 0x9c1be826f137e 0x9e47c886b113e 0x73c01385f51449) (w 0x15cc2bd80950afa 0x8402a83d90232 0x1f1c38b855b0c26 0x1abc32486fb0c7e)))))) (q (q (q (q (q (w 0x16ac002800b0c8a 0x303c2f640198032 0x1c6438489d705fa 0x22a2010c0030e2e) (w 0x22c445688b32082 0x1a2c0bc88e2804f 0x9202ac6131226 0x42c000889d00ba)) (q (w 0x1af2012c00311ea 0x2f743e385ef0b62 0x16444981130c7e 0x942fa83190c26) (w 0x64005802700aa 0x17600180050ab6 0x3d4401f89511551 0x9402e85f50632))) (q (q (w 0x14005802700aa 0x111200cc0190ab6 0x414386858106da 0x1ca41bd842f0d2e) (w 0x1bbc37886f30dda 0x8ec13f806c804b 0x14cc2e880b7004a 0x266c3dc87a91776)) (q (w 0x18fc32485ab0e42 0x19142fa82cd0dca 0x22cc4548d43004e 0x229442288b11156) (w 0x3a406288e2804b 0x227a013c001120a 0x1914380802701f6 0x1400c80251232)))) (q (q (q (w 0x29c2e840278016 0xfe43388f512d2 0x1560e885830ac9 0xfc05285fd13b1) (w 0x100201fc86711ea 0x8c44ec86a701ce 0x219c47a85d10be2 0x38c03c405d84fe)) (q (w 0x1a7c37583bf076e 0x2ac02e85fd13b2 0x219c47a8f110eca 0x9fc0de86490f52) (w 0x9fc01f88e1011a 0x3d440de86490f52 0x1baa01fcbdd0632 0xaac090869f01ae))) (q (q (w 0x401f889d0066 0x1abc3c481bd00aa 0x1ab459f899b0f8e 0x19140148bdd1ea2) (w 0x242c166863f09ce 0x16ac47a88671206 0x6401280270632 0x27a019c00b000a)) (q (w 0x1f1c26282bb057e 0x18fc5ee86951ea2 0x3a4000403f8632 0xfe42d803e80bb) (w 0xc27a87131975 0x1f1c2f7857d0002 0x9b2035c3190c7e 0x225444888410a66))))) (q (q (q (q (w 0xacc15d82bf12d2 0x1ee43e384c50982 0x18fc34a8f51007e 0x17d403585f50632) (w 0x942d580270066 0x9e00580050032 0x22401880f9005d 0x1a2c16088e31036)) (q (w 0x38bc48c80590bbe 0x3f4444f402f8006 0x1fec0c8838b005e 0x38bc0488a2d16a6) (w 0x2464486891309ce 0x2b2431f87b9120a 0x14bc1ca402f8c92 0x24446f482750afe))) (q (q (w 0x23d443389031216 0xc631f87c70f36 0x252a019c359120d 0xcc11e88ff0a66) (w 0x17bc26284c10402 0xc42fa8bbb0d2a 0xc645ee8971037a 0x1c5c3dc87c7005e)) (q (w 0x2c01280270c7e 0x512002c019000a 0x5544a78017008e 0x8e417982f10cca) (w 0x1a9c0bd87b51e6e 0xb343568313062a 0x2d200cc6490f52 0x37b2012c84d022e)))) (q (q (q (w 0x92013c57d0ec2 0x2a0c0e7870b0622 0x2c00288a10c26 0x187417a8afa804b) (w 0xbc1018796805f 0x21244048c4d07ce 0xb3435688c51142 0x2b2468a80290f12)) (q (w 0x2c00288bd0c92 0x65c381402f84c6 0x13417a81f90cca 0x2b2468a85630c3a) (w 0x2e9a018c2630c92 0x80c3cb8cc307de 0x98c01781030062 0x231445088b91092))) (q (q (w 0x2b2468a80290f12 0x2c00288bd0c92 0x3a41a988b6805f 0x4018c8bd1172) (w 0x14462800b14d2 0xfe0018bd28067 0xfc2a2861700b1 0x41e381c1097e)) (q (w 0xaa401487890ac6 0x11e00188bf15ae 0x318c43283c7007d 0xb1a035c8a103fa) (w 0x1ac3cb85f90462 0x11c0e084bf07ce 0x22fc68a802f0066 0x2284424802515ae)))))))) (q (q (q (q (q (q (q (w 0x16ac46388bd118a 0x191435786491592 0x2c00280290f12 0x2bc11883be805f) (w 0x177a019c6650f7e 0x2c40a2817b0a6a 0xb1c2ea80170bf2 0x7e4178866502aa)) (q (w 0x158c30e804d05ea 0x22f445088b91092 0xb34356863f0f72 0xa43c486490f52) (w 0x702023c8bf15ae 0x11c2be804d9b72 0x1512023c8c70622 0x70425f803f0062))) (q (q (w 0x1e242b18001078e 0xc645f8ad70052 0x1ac08e84d5104d 0x18ea01fc8a118c6) (w 0x228408e84cb08da 0xef2035c4bf118e 0x1efc0aa80170472 0x1cac0358665109a)) (q (w 0x7041f3858d0f2a 0x11c018857d007e 0x1ab42d588c51142 0x1e2432286af059a) (w 0x2c56b802f0052 0x144638025117e 0x1bd40458738804b 0xf642b9402f822e)))) (q (q (q (w 0xbc06f8a1c8063 0x110c57a87e90716 0xc42be85b50856 0x14b4309868b116e) (w 0x1e6c45e88c51182 0x2b2416686ad0c7e 0x1400580250c92 0xfe7d18154805f)) (q (w 0x45c08e81a1104d 0x1e2432487a91142 0x2192014c0030052 0x1a1400180751942) (w 0x55403a838b0ede 0x64416686ad0052 0x1924564852d0a1e 0xd8445f88bd15ae))) (q (q (w 0x1924564802f15ae 0x231446380251182 0x2992012c00b000a 0x4142f784bf05e6) (w 0xa600181170bea 0x30400989ed1115 0xc445b842f028e 0x48408f80290afa)) (q (w 0x228445c88490c26 0x1f1c3b38025118a 0x1432487a90c7e 0x179a014c0030016) (w 0x1314260831f0562 0x212408285ef12fa 0x1f1c3dc85f51142 0x8e40a3402f8c7e))))) (q (q (q (q (w 0x22dc32e842f00fa 0x15f42ba8031039e 0x19940aa8017005e 0x22e442486130052) (w 0x231401288bd1142 0xb34356863f0ece 0xac2014c00b000a 0x160426f85e70982)) (q (w 0x1d9c45e8849005e 0x1f1c2fa89690f72 0x22fc45082310c7e 0x942fa8029058e) (w 0x160058005118a 0x22c4002801b01b5 0x140421340259166 0x1d41c588e10006))) (q (q (w 0x3cc5ea89470742 0x1ab4481801b113a 0x1c9444e4029859a 0x2343b280011e22) (w 0x1d141e3894111c2 0xa448882cd167e 0x214349845d08ca 0x246407f883909aa)) (q (w 0xc08e81171206 0xbcc0a88fdc8053 0x2254159837d02be 0x1112017c63f0e2e) (w 0x122c18a8391020e 0x11743a3869f1882 0xafc25b8841076e 0xfac07980f10576)))) (q (q (q (w 0x1da4031800d097e 0x6c01786bd09be 0x1ee43b38717022e 0x16ac1668b3f0c7e) (w 0xbe002800b0006 0x1174620805d11c5 0x12fc07984b7113e 0x1d9c08b84df0ed2)) (q (w 0x24141668b3f0c7e 0x94014802f0006 0xa92017c00b000a 0xc6001841909ea) (w 0x401882951551 0x8a423986410552 0x12dc22e848b0752 0x12fc1f580dd01e6))) (q (q (w 0x1af426f800d0ed2 0x18fc3dc8767023a 0x9401482cd167e 0xbc0058005022e) (w 0x3844263400d8006 0x20a012c00315e6 0xc07b402980ee 0xc6002801a805f)) (q (w 0x1f45a1846f0495 0x11e26f87411856 0xc4404d854f012d 0x11c6dd8897077e) (w 0x12fc1f582bb057e 0x1af426f80630856 0x224442080290fca 0x2cfc3b38b1f01da)))))) (q (q (q (q (q (w 0x1ab40aa801700ea 0x1c5c75f8cbd059a 0xc400686650c7e 0x2262014c00b000a) (w 0x2c7c5b888910776 0x1ab40028cbd0052 0x2c0188665059a 0x3cc44f4029801a)) (q (w 0x3401886650052 0x19c2258dba801b 0x12fc21582828053 0x3d42023c4df0396) (w 0x51a031c89d04d6 0xc02c842f0026 0x1ae07681668027 0x1b627f84fd0bdd))) (q (q (w 0xca40598dad04c1 0x19247a8862d0df6 0x1400680f300f3 0x22a44588845114a) (w 0xc401588890016 0xae018888900de 0x122a041c0310175 0x70c22e83950752)) (q (w 0x1da425f8151096e 0x2b0c42084df0d7a 0x1c5c08b81210106 0xb3459f86ad0ece) (w 0xc6431f87c700da 0xc00680310056 0x199415d806a8107 0x18c13587bf109a)))) (q (q (q (w 0x6f43e3806d0106 0xc645ee863f1ea2 0x1400680310056 0x11a40478764801b) (w 0xae0468c570dea 0xc0a981170865 0x4c060888a8063 0x94009c8c7085e)) (q (w 0x212408b8121023e 0x18fc3b388a11172 0x30421788c6804b 0x1f4017888b0052) (w 0x9433281550002 0x18fc16687670d5a 0x231445088b91092 0x1400680410016))) (q (q (w 0x340bf800d116e 0xf643a18698804b 0x222a014c0030082 0x2554467845d07b6) (w 0x14042248d071e16 0x36ec08b838b0052 0x2341ec86f514fa 0x1401280030082)) (q (w 0x3102012c00b001a 0x4c001808508ba 0x474090811f104e 0x228445c8849022e) (w 0x2cfc31f8767117a 0x6c4454013859a 0x144628013163e 0x2c00682cd0d5a))))) (q (q (q (q (w 0x222c46588ce8027 0x22dc046801d01e6 0x2c27880050026 0x2e94002c00d004a) (w 0xc5d2400b8006 0x4e03f8060801b 0x14012c00310b9 0xbe25f84b48053)) (q (w 0x263a030cbad0971 0xc6415485f3004e 0xdc44f82790ea2 0x163c2db8ed6804f) (w 0x1ae05e88a880c7 0x225444b8d450411 0x2b2411f806301a6 0x2f446c40638c92))) (q (q (w 0x1b4031800080db 0x18e00280290016 0x1b606980bd1129 0x2ab403a81910d09) (w 0x238c11a8bd50266 0x18c035806d111e 0xb3432486ad0df6 0xf2031c0290016)) (q (w 0x2e03180290016 0x1e82031c0030275 0x13441e788230552 0x11a4190406b89aa) (w 0x222403584b10dd2 0x1ac1e9889e80d7 0x13c431f87171122 0x223c1c9894700ce)))) (q (q (q (w 0x331c282406b912a 0x1b60b08c2d1366 0x442158b1d1bc1 0x10bc03688b28107) (w 0x8dc15b8147100e 0x86c0c8828f051a 0x1ec03f80010fce 0x1d9c37d807500fa)) (q (w 0x229431f86490282 0x3cc17f88b1108a 0x47c15a819880db 0x1994316828f0086) (w 0x192437d80f30282 0x2384451884f046a 0x3401c850900da 0x338423d80688087))) (q (q (w 0x3b5c0b08667161e 0x227c3f2868f11a2 0x6b42158437097e 0x3ad435e84df0b56) (w 0x1ee401b8509039a 0x223c31f87671686 0xc0218011113a 0x208c7b5889e80d3)) (q (w 0x2a459a8165085e 0x1d9c35680690282 0x2244447863f059a 0x4402188411112) (w 0x1a404186bc80d3 0x1af2021c0390086 0x1a60018141146a 0x24ec018406d90a6))))))) (q (q (q (q (q (q (w 0x3cc03680428063 0x58403b87e480db 0xaa41d681110e2a 0x121c2f985dd0bce) (w 0xe1c245846701a2 0x210c1e8838b0736 0x1d45228425084e 0x4401b88411122)) (q (w 0x1ee001842b011a 0x3fbc41183850001 0x137c25f83eb00f6 0x3740788eb50d7a) (w 0x222431f87b90ece 0x10c1668b3f0d5a 0x1ee0368011113a 0x1a64ac838b00d1))) (q (q (w 0x2c8a03dc04300f6 0x3ad417186290922 0x1b401b807b1d92 0x10e402180690022) (w 0xc402340438006 0xc030403187b2 0x1ba4234825480c3 0x1a61dd889d0962)) (q (w 0x17546f4845d005d 0x2c6c17b82f5078e 0x45c44a8d4508a2 0x70c1d5402f8006) (w 0x4ec44e801d02a2 0x22440398121005e 0x18fc3e388991082 0x19243d482cd0d5a)))) (q (q (q (w 0x227c021864d0f12 0x1142036c0030022 0x2254000807316c6 0x1d402180111132) (w 0x6f438382c280f7 0x30e4520897d0756 0x1ec57d813b113a 0x227c2bf806d02aa)) (q (w 0x224444a807306aa 0x18fc3e3879b1132 0x10c00882cd0d5a 0x276c3f2406d8006) (w 0x474411834717ce 0x1ee008863f0ece 0x21342be83110099 0x2d4c304404d8c3a))) (q (q (w 0x174422f848904d2 0x107203fc2fb0baa 0xa4c0da843101c2 0x1fc118869f0a62) (w 0x74c0e882770f5e 0x1ea456480ed009a 0x196432286af0c92 0xb343568155002e)) (q (w 0x10c44a8d450cca 0x13600888411122 0x1ec02685c700d1 0x1cc278806d0cb2) (w 0x22644488043112a 0x45c067804d8022 0x25ec04040698006 0x51c35b83951b36))))) (q (q (q (q (w 0x1a458f406d827e 0x13602682cd0d5a 0x2252034c3c71051 0x10c008807b809e) (w 0x1841ec8011017a 0x1340218613022e 0x227402381cc80c3 0x4ec31f8767009e)) (q (w 0xc026801100c2 0x2f5470c813280c3 0x192437d82cd0d5a 0x223c0b2841080ff) (w 0x1f941e383d90886 0xd1c26a8be70972 0x4403f88991046 0xb343a2811d022e))) (q (q (w 0x206001804d00c2 0x4ec02782951131 0x4403086590102 0x75a030c0030086) (w 0x3ac0b5804503f2 0x20600b8db706a2 0x20430981790399 0x199416686ad02aa)) (q (w 0x1342ad80610086 0x116c6dd40838022 0x3ad4447860d093a 0x1a0c0f182910c1e) (w 0x225442088990106 0x2cfc0aa80750102 0x19943b386ad0e8a 0x44309863f059a)))) (q (q (q (w 0x184026855b0086 0x11c44e40818006 0x19943b380f300ce 0x44040813b0c7e) (w 0x4001804d00c2 0x1f9423e888e809b 0xb4650894e80c3 0x86410d81af039e)) (q (w 0x234073814100ea 0x208c1c2880500c2 0x10c0088d45023a 0x9f408d402d8006) (w 0xb40aa807502ca 0x4403f82cd0d5a 0xb6001804d00e6 0xaa41b28a9d03dd))) (q (q (w 0x86410d8191051a 0x1bec032814100ea 0xc07980430c92 0xe1475a801c80c3) (w 0x19e008811d1046 0x4409d803b021d 0xc9444780430006 0xb403087e500ce)) (q (w 0x20e2016c04d0022 0x2a743fe84f3068a 0xaa41b28c19178a 0x86c10c8191051a) (w 0x19240a086fb00ea 0x113c045811a8077 0x3cc01d40618006 0x1eca01dc06f023a)))))) (q (q (q (q (q (w 0x5846f28add093e 0x1ab40aa8eb500ea 0x19c3328011059a 0x4026802d0076) (w 0x1d437a818e805b 0x45c01680f30282 0xae018802a8077 0x17142e68e0d1e69)) (q (w 0xec03740318b86 0x10cc1ec888e8077 0x10c44a8eb50862 0xe1408b88411122) (w 0xc008811d1046 0x3ad4015803480cf 0x208c1c280670276 0x10c0088117023a))) (q (q (w 0xae001803b005a 0x4475a83850361 0x10ac04c80a0806b 0xd46b38ed70682) (w 0x4475a8ce106ca 0x223a01ac04307ca 0x251c1c5842b0062 0xac01a89c70c66)) (q (w 0x10c008803b112a 0x4001804d005a 0xb6188884c8057 0x7401580111d7d) (w 0x55402585788057 0x252435e403180fa 0x117473d894e806b 0xc32487a90baa)))) (q (q (q (w 0x10e00184b88077 0x2be2025c0030849 0xc5c0404d8006 0x1be001866680cf) (w 0x2a5203ec0030cfd 0xc65c407f8006 0x20e001839c8103 0x24d2043c0031245)) (q (w 0xc52240898006 0x23e0018db08117 0x352a048c003149d 0xc40f40938006) (w 0x25e00188c2812b 0x14202cc00300b1 0xc1ff40518006 0x21600180848133))) (q (q (w 0x321204dc00308ed 0xc4dd409f8006 0x28e00189748143 0x21f2052c00306e5) (w 0xc27a40a78006 0xe00186fc8153 0x2056c19d0001 0x148c00040af9952)) (q (w 0x2ce41b80008163 0x205ac63d0001 0x129400040b78762 0x2f652c80008177) (w 0x2060ca2b0001 0x7c00040c58a72 0x14e0298000803f 0x2065c0d90001))))) (q (q (q (q (w 0x2a400040cd9c76 0x33e5cd80008153 0x2068c80f0001 0x18400040d3995a) (w 0x18601580048003 0xf644498bad0b09 0x164422385c281af 0x7841b389e881b3)) (q (w 0x3761bf84cc81b7 0xff206fc10d11fd 0x122070c2d10782 0x126322844d00ee) (w 0x1de28087e107f1 0x1bd422b81170059 0x125c3f28d730006 0x15cc2bd857d039e))) (q (q (w 0x1e6c44c80d707b2 0xac44588890c7e 0xe3098061009e 0xc016c02500c1) (w 0x16bc00c87cc8007 0xf1c14985630a62 0x1e247b980870322 0x101c12f40198c9a)) (q (w 0x13b407883b707ce 0x1d46b9814102aa 0x3741c383a70032 0xac445863505a2) (w 0x226444888411112 0x266c356804f112e 0x19643268789059a 0x13c44a8d4500c2)))) (q (q (q (w 0x345401940198006 0x227c3438319005e 0x2104015888b0032 0x351444b88991122) (w 0x222444a863f0f8e 0x19243d48ac9009e 0xb4001864d0f12 0x184006806100c6)) (q (w 0x3a1c2de86568007 0x25c41bf8a490552 0x73c2be802107f2 0xc641ec8d030ae6) (w 0x101406c85e3113e 0x222c4448003000a 0x13c01b86130056 0x66015800500c6))) (q (q (w 0x13bc059883d01b5 0x101405285e3004e 0x2224015888b0006 0xac0028019009e) (w 0xf341188cec8033 0x18742b482f90b02 0x73c808402180aa 0xc640de8dd50042)) (q (w 0x1a1c357878918d6 0x19340248717113e 0x351431f805b0c8a 0x2104444888b006e) (w 0x13c44a88971122 0x1f94031802b000a 0xc20280050002 0x600c804f0056))))))))) (q (q (q (q (q (q (q (w 0x1401b805b004d 0xac4458003080a 0xe4000804f1112 0x603080250002) (w 0x13c01580251115 0xa4005806a8007 0xc000804f0056 0x34030400180c2)) (q (w 0x168c47140018002 0xbbc00040039056 0x22dc7658c26800b 0x349c2bd83d9018a) (w 0x1d434e400b8002 0x184c2bd83c71eea 0x184c00580011a4e 0xccc48d83648017))) (q (q (w 0x184c062800b117a 0x22ea005c0011a4e 0x17c00040198952 0x23141dd88bc8043) (w 0x196401088b91182 0x99c1ef8096804f 0x3f2476580ad108e 0x349c0db81b91caa)) (q (w 0x22f2014c001018a 0x10410e81911d02 0x139401488c1118a 0x196c4a68027018a) (w 0x2e000800b1a4e 0x2314013c0a91f91 0x4693800b0022 0x4634587408017)))) (q (q (q (w 0x469380470195 0xd5461f8aa90022 0x431f87670e2e 0xc247a1830e8023) (w 0x2e008800a8053 0x1f457f886902ed 0x349c14c83d91f62 0x3447e440118002)) (q (w 0x40058d270c26 0x42005c00b0036 0x41ec8aff0c26 0x400c895c8023) (w 0x31c339807e8033 0xa4000801919be 0x184c59c80c50af6 0x2c03180011a4e))) (q (q (w 0x1c2005c00b004a 0x31c400040198c1e 0xd4273803a8053 0x4b43bc8ba90456) (w 0x1d424c402b8002 0x227c58f8bd5022e 0xb64148451078e 0x15fc781842b014d)) (q (w 0xb44828b711062 0x1cc322844d0056 0xbe000805f0016 0x20a421583c700cd) (w 0x23fc48987491e06 0xac0178835002a 0x17c046800b00e6 0x3eec5ea402f8002))))) (q (q (q (q (w 0x227c49f88228067 0x73c0148033006b 0x18fc3b3805f005e 0xbe0008645089a) (w 0xae0e7802b00e5 0xda469d81611035 0x45c18281551936 0x12fc4a783c70086)) (q (w 0x238c4828d9b09ce 0x113431f8767113e 0xde00081cf0c8a 0x114446c8c451061) (w 0xde0e780370077 0x102430689831029 0x20d44a78f03156a 0x226446e891301be))) (q (q (w 0x73c010802b006e 0x2c0398645089a 0x182a015c02f0032 0x281404840378076) (w 0x4610830f0d92 0x34ec306881a8077 0x10644f88e301ca 0x20b4023c0eb00d9)) (q (w 0x11a024c0171046 0x124622888f11aa 0x3c0c4184017802e 0x15fc00b852f087e) (w 0x1d9c01b816b008a 0x1fd200bc63f0f36 0x39439f88150c1a 0x10400b889911ba)))) (q (q (q (w 0xec08b81550cca 0xbc01580290042 0x2c322844d00e6 0x13c44b40178032) (w 0x35cc5ea84ec8053 0x10c04384bf00ea 0xbe414807a8057 0xf1c0438ad50055)) (q (w 0x113431f8767005e 0xf1c24c402b8c8a 0x73c0158028805f 0xae00c800b01c2) (w 0x15fc03a802f0acd 0xb444a890517aa 0x196c3c58645089a 0x23fc03480a2805f))) (q (q (w 0x4b40178001002a 0x199200ac001039e 0xbc016811716e2 0xd6c0e78645089a) (w 0xac0058029002a 0xa61238000802b 0x2015c2490001 0xcd4000402d865a)) (q (w 0xde6938000805f 0x201dc5530001 0x4bc00040418262 0x11e0968000808b) (w 0x2024c3070001 0xc2400040558662 0x17e186800080b7 0x2030c30b0001)))))) (q (q (q (q (q (w 0xc3c0004067867a 0x1ae43b800080d3 0x2036c1e50001 0x934000407384a6) (w 0x1f6180800080f7 0x2043c33b0001 0xc1400040978672 0x1fe03f80008147)) (q (w 0x2044c0890001 0x36a400040a58d92 0x23e0478000814f 0x2054c0b10001) (w 0x3a4c00040938126 0x2ce4c680008163 0x206bcecb0001 0xc0c0004095812a))) (q (q (w 0x36e107800081b3 0x206ec9170001 0x99c00040df90ea 0x286050800081c3) (w 0x205ac0b50001 0xcfc00040e39102 0x2de05b800081cb 0x205dc0bb0001)) (q (w 0xa6c00040e7836e 0x3ae1ee800081d3 0x2076c8fb0001 0x1419140ef9e86) (w 0x3d64ae800081e3 0x207bc29d0001 0x56400040f9878a 0x316062800081f7)))) (q (q (q (w 0x207fc1df0001 0x3084000401f803e 0x14e02980008203 0x2065c0cb0001) (w 0x1cdc00041038772 0x3460688000820b 0x2083d06b0001 0x3dd40004109824a)) (q (w 0x1600280788003 0x1f9200ac0150079 0x1e64458899135e 0x3ec403a8d7317aa) (w 0x3ac05380df0622 0xf4322844d05a2 0x50c321864a807b 0x23c026908100ea))) (q (q (w 0x2fc05c849b1f62 0x1a407a8097140a 0x136023810100be 0x225c41184c916ed) (w 0x134019888b113e 0x1914226863f0f8e 0x6400b8015007a 0x178433e40158016)) (q (w 0x13544da808519ee 0x5e023806701da 0xf632c804f0529 0x230455480f11069) (w 0x5c010803d1132 0x5e00580150c8a 0x15406c80bd01b5 0x11a407b403d808e))))) (q (q (q (q (w 0x166405e81030076 0x136036806b01f6 0x13408b8b1f0069 0x2e4448c4035807a) (w 0x2e4444b403d9216 0x1e2c00e80f3113e 0x3cc002401d8cb6 0x24444898aa9163e)) (q (w 0x217c47688c111fe 0x16322844d1132 0x741e3827d0095 0x2ec0b98869000a) (w 0x1d9c226803500e2 0x2c278863f0c8a 0x5c03681cf002a 0x732002c01500c6))) (q (q (w 0x16002801780ca 0x23442188691f61 0x137c25f80950066 0x18fc3228767089a) (w 0x1600b8005002a 0x142001c68b0005 0x1b404d40158eaa 0xce0288007002f)) (q (w 0x28c095832b053d 0x1ac01981170092 0xa01ac0510252 0x38c01a8033008e) (w 0x1400580150036 0x2e02e80ca8007 0x4a410e87c30c09 0x14001800b00a2)))) (q (q (q (w 0x10a001c005004a 0xdc47983e11ada 0x2cfc615400580da 0x1f841c34015859a) (w 0xce43485010106 0x11a42328173002a 0x1b400180f708ba 0xd601b84f10032)) (q (w 0x2423284a70a79 0x27a004c0bd0066 0x3852021c9e70cda 0x14f402188730c5e) (w 0x11c0518c2b08ba 0xb3459f863f0ece 0xd402281730012 0x414278801900da))) (q (q (w 0x52004c0370006 0x36c05e809108ba 0x12403e80190076 0x2601b806d0012) (w 0x27426780b501fd 0x31c03f85c50b92 0x600080f514f6 0x5602d80ef00d1)) (q (w 0x15c04485e500e1 0x3f247d880ad02fa 0x5401580730936 0x2608280090032) (w 0x35c01b800101c1 0xdc00880e520f6 0x1c42388a21020a 0xfe2000c0090006))))))) (q (q (q (q (q (q (w 0x2d3c4da83a31982 0x352008c40500e2 0x1dc1c1801594aa 0x2400081050022) (w 0x115c00a40118006 0x28c0b980330706 0x240018001020a 0x35c0088045011a)) (q (w 0xfdc03740118022 0x15346b685c10102 0x1c423880b1001e 0x2641c3401580c2) (w 0x2dc170854b10da 0x119c00a80071baa 0x29404d8091018e 0xc082807108e2))) (q (q (w 0x1e00080110012 0x210c1c9860301a5 0x2c7c5b88897111e 0x191422689950cca) (w 0x1c08b8041008a 0x44004807108e2 0x184c06840018002 0x35c01b80dd1f92)) (q (w 0x1640294007806e 0x3c1bc80099ee6 0x5cc03581070162 0x2343aa80250016) (w 0x943aa80088023 0x241bc8e148013 0x1c005806b0022 0x260008003004a)))) (q (q (q (w 0x141f080930135 0x3f22005c8f300da 0x94038800b01d2 0xde414f4011800e) (w 0x1ec0508e150ed6 0x1c035806d0136 0x7a003c011004a 0x6c0128007004e)) (q (w 0xe00080030012 0x2ecc0818129007d 0x114322844d022e 0x1e2000c0010006) (w 0x1d46b9814101e6 0x3c04380b28007 0x2603e878c800f 0x227444b8327113d))) (q (q (w 0x16640648bd48023 0x1ac010802d0022 0xaf47b940158622 0xecc1be803c8033) (w 0x642cc80b10022 0x540018499078e 0x196c35687210f16 0x1ac0e782cd0c8a)) (q (w 0x18418880e10002 0x63429240038186 0x8b41cf88691c62 0x427580030206) (w 0xe000803901c2 0xb343568fa317a9 0x38400180168033 0x18400a80008037))))) (q (q (q (q (w 0x5607082cd0d5a 0x166415e80190399 0xc03580010162 0xc400982728033) (w 0xaac11088f510ce 0xdf43a08aa9037a 0xecc0088f510f9a 0x1d1435683110032)) (q (w 0xc3228721059a 0x5400d80ab01c2 0x1a4000803900c2 0x6146e18d788007) (w 0x8b41cf88690116 0xdc000810304b2 0x13ac0008103019e 0xdc0044013806e))) (q (q (w 0x1ac00180130052 0x30c1e3801c8013 0x2401b81cf0126 0x26001807d0026) (w 0x4e01b806d0136 0x2400980c70121 0x2601b800300da 0xe2009c037002d)) (q (w 0x3a004c0010012 0x322c08080f501ce 0x1a007c0090002 0x3d408080011916) (w 0x146c03840078012 0x2400380c51f92 0x40424d40078002 0xdf4008401581f2)))) (q (q (q (w 0x3ec4188805302c6 0x3c001801500be 0x1c32287210012 0xe400480011916) (w 0x3cbc03040038002 0x8481585990152 0xdc03580030002 0x33c1448524800f)) (q (w 0x26116839f10d2 0x231c4138767127d 0x14c5ea80fd0d82 0x3f8c28b8f7300ea) (w 0x424007c31100e2 0xdc27580c10b32 0x21c4411401180d6 0x4400bc89d113e))) (q (q (w 0x13ac06085990212 0x1c188806b006e 0xdc27580090206 0x2c403080010006) (w 0x13ac00080c10b32 0xa40358003006e 0x3042cc80090206 0x13ac03580030002)) (q (w 0x3c00b4011806e 0x40ac2cc802f0622 0x4002806b006e 0x18400380110006) (w 0xdc0058002800b 0xa400940078022 0x14003902b0b32 0x1ac00180010022)))))) (q (q (w 0x540344005806e 0x3342c98122800f 0x322c07081010936 0x2e00280010006) (w 0x17c03880af1fc5 0x40018c8b000e 0x401c800b000a 0x2406989948007)) (q (w 0x40228103045a 0xdc2758003022e 0xa002c0010072 0x4011800501ae) (w 0x1001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h23 h31 h43 h44 h48 h55 h59 h61 h79 h88 h95 h97 h107 h109 h112 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3921,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z2978⟩,⟨⟨(R Z323 u23 23),(R Z4030 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1343,(R u98 Z2160 98),(R u127 Z3258 127)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4155,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1478,(R u98 (R u82 Z2577 82) 98),Z3579⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),Z2761,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3943 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,(R Z2005 u119 119),Z3015⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,(R Z1389 u95 95),(R u109 Z2304 109),Z3324⟩,⟨(R u15 Z632 15),Z1510,(R Z2641 u119 119),Z3619⟩,⟨Z951,(R (R Z1794 u97 97) u107 107),Z2799,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3983,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1262,(R u48 Z2029 48),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1413,(R u48 Z2341 48),Z3460⟩,⟨Z712,Z1539,Z2678,Z3682⟩,⟨(R u18 Z983 18),(R u98 Z1840 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3864⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4010,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1293 18),(R u43 Z2080 43),Z3197⟩,⟨⟨(R u43 Z516 43),Z4112,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1438,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3506⟩,⟨Z820,Z1644,Z2719,Z3746⟩,⟨Z1058,(R Z1901 u97 97),Z2948,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z1962,Z2991⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2185 43),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z598,Z4159,Z598,Z598⟩,(R (R Z1495 u95 95) u125 125),Z2594,Z3589⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u23 23),(R Z2010 u119 119),(R u127 Z3049 127)⟩,⟨⟨(R Z405 u88 88),Z4059,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1394,(R u109 Z2311 109),Z3333⟩,⟨Z652,Z1515,(R Z2646 u119 119),Z3635⟩,⟨Z961,(R u34 Z1800 34),Z2805,Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3987,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,Z2041,Z3112⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,Z1423,(R u48 Z2345 48),Z3465⟩,⟨Z720,Z1545,Z2682,Z3692⟩,⟨(R u82 Z1000 82),Z1855,Z2920,Z3874⟩⟩,⟨⟨⟨Z287,Z4014,Z287,Z287⟩,(R u18 Z1306 18),(R u109 Z2109 109),(R Z3201 u61 61)⟩,⟨⟨(R u43 Z522 43),Z4143,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1442,Z2511,Z3545⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3759⟩,⟨Z1065,(R u34 Z1911 34),(R Z2959 u125 125),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3934,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1126 u88 88),(R (R Z1982 u47 47) u55 55),Z2997⟩,⟨⟨(R Z348 u79 79),Z4042,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1369,(R (R (R u43 Z2196 43) u47 47) u59 59),(R u63 Z3271 63)⟩,⟨⟨Z614,Z4163,Z614,Z614⟩,Z1500,(R (R Z2619 u55 55) u59 59),Z3595⟩,⟨Z917,(R u43 Z1754 43),Z2782,Z3811⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,Z1242,(R u48 Z2016 48),(R u127 Z3062 127)⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1400,(R u109 Z2320 109),Z3341⟩,⟨(R u109 Z664 109),Z1529,Z2654,Z3642⟩,⟨Z969,(R u98 Z1826 98),Z2875,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1277,Z2053,(R Z3119 u128 128)⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,Z1427,(R u109 Z2363 109),Z3491⟩,⟨(R u15 Z735 15),Z1551,Z2693,Z3716⟩,⟨Z1032,(R u109 Z1880 109),(R (R Z2934 u59 59) u61 61),Z3881⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4018 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1322 82),(R u34 Z2125 34),Z3222⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4147,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1452,(R Z2537 u97 97),Z3560⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),Z2745,Z3764⟩,⟨Z1072,(R u34 Z1924 34),(R Z2964 u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z1991,Z3004⟩,⟨⟨Z381,Z4046,Z381,Z381⟩,Z1381,(R (R Z2271 u107 107) u112 112),Z3318⟩,⟨⟨(R u15 Z619 15),Z4167,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1504,Z2630,Z3615⟩,⟨(R Z940 u23 23),Z1769,Z2789,Z3823⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3959,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1254,Z2021,Z3086⟩,⟨⟨(R u65 Z440 65),Z4071,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1406,(R (R u109 Z2326 109) u125 125),Z3395⟩,⟨Z700,Z1534,Z2665,Z3661⟩,⟨(R u18 Z973 18),(R u98 Z1836 98),(R Z2883 u55 55),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1285,(R Z2062 u112 112),Z3177⟩,⟨⟨(R Z506 u66 66),Z4108,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1432,Z2375,Z3498⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1628 u31 31),Z2699,Z3722⟩,⟨Z1051,(R u109 Z1892 109),Z2941,Z3885⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4026 u23 23),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1331 82),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3574⟩,⟨(R u18 Z891 18),(R u34 Z1723 34),(R Z2751 u125 125),Z3784⟩,⟨(R u18 Z1081 18),(R u98 Z1938 98),Z2969,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3922 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z1955,Z2981⟩,⟨⟨Z329,(R Z4031 u23 23),Z329,Z329⟩,Z1344,(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,Z1479,(R u98 (R u82 Z2583 82) 98),Z3582⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2762,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,(R Z2007 u119 119),Z3016⟩,⟨⟨(R Z402 u88 88),Z4053,(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1390 u95 95),(R u109 Z2306 109),Z3325⟩,⟨(R Z643 u45 45),Z1512,(R Z2642 u119 119),Z3620⟩,⟨Z952,(R (R Z1796 u97 97) u107 107),Z2800,Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1264,(R u48 Z2031 48),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1415,(R u48 Z2342 48),Z3462⟩,⟨Z713,Z1540,Z2679,Z3684⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3866⟩⟩,⟨⟨⟨Z275,Z4011,Z275,Z275⟩,(R u18 Z1299 18),(R Z2089 u45 45),(R Z3198 u61 61)⟩,⟨⟨(R u15 Z517 15),Z4113,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1439,(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3521⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1653 u88 88) u95 95),(R (R Z2721 u55 55) u61 61),Z3747⟩,⟨Z1059,Z1905,Z2953,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),Z1965,Z2992⟩,⟨⟨Z336,Z4035,Z336,Z336⟩,(R (R Z1364 u31 31) u59 59),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),(R u63 Z3268 63)⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,(R (R Z1496 u95 95) u125 125),Z2597,Z3591⟩,⟨(R u82 Z912 82),Z1746,Z2778,Z3806⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2011,(R u127 Z3051 127)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,Z1395,(R u109 Z2313 109),Z3335⟩,⟨(R u109 Z653 109),Z1516,Z2647,Z3637⟩,⟨Z962,(R u34 Z1802 34),Z2859,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3988,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1271,Z2043,Z3113⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1424,(R Z2354 u45 45),Z3467⟩,⟨Z721,Z1546,Z2690,Z3697⟩,⟨(R u82 Z1011 82),Z1868,Z2921,Z3875⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,Z1311,(R (R Z2114 u97 97) u107 107),Z3203⟩,⟨⟨(R u15 Z524 15),Z4144,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1444,Z2512,Z3546⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2732,Z3760⟩,⟨Z1069,(R u34 Z1916 34),(R Z2960 u125 125),Z3906⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z1167,(R (R Z1983 u47 47) u55 55),Z2998⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,Z1370,Z2265,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z615,Z4164,Z615,Z615⟩,Z1501,(R (R Z2620 u55 55) u59 59),Z3596⟩,⟨Z926,(R u43 Z1763 43),Z2783,Z3813⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,Z1247,Z2017,(R Z3068 u107 107)⟩,⟨⟨(R u1 Z423 1),Z4064,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1401,(R (R u109 Z2323 109) u125 125),Z3372⟩,⟨(R Z665 u79 79),Z1530,Z2655,Z3644⟩,⟨Z970,(R u98 Z1827 98),Z2878,Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4002,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,Z2056,(R Z3120 u128 128)⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,Z1428,(R u109 Z2364 109),Z3493⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1552,Z2695,Z3718⟩,⟨Z1043,Z1881,(R (R Z2935 u59 59) u61 61),Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4019 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1323 82),(R u34 Z2134 34),Z3223⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4148,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1453,(R Z2538 u97 97),Z3561⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3765⟩,⟨Z1074,(R u98 Z1932 98),Z2965,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z1993,Z3007⟩,⟨⟨Z384,Z4047,Z384,Z384⟩,Z1382,(R (R Z2272 u107 107) u112 112),Z3319⟩,⟨(R u15 Z620 15),Z1506,Z2635,Z3616⟩,⟨Z948,Z1778,Z2793,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3960,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1256,(R u48 Z2025 48),Z3089⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1407,(R (R u109 Z2327 109) u125 125),Z3437⟩,⟨Z701,Z1535,Z2670,Z3665⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),(R Z2884 u55 55),Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1286,(R Z2063 u112 112),Z3194⟩,⟨⟨(R Z510 u66 66),Z4109,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1433,(R u127 (R u109 Z2422 109) 127),Z3500⟩,⟨Z814,(R (R Z1629 u16 16) u31 31),Z2700,Z3724⟩,⟨Z1052,(R u109 Z1893 109),Z2942,Z3886⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4027 u23 23),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1332 82),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4152,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3575⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3787⟩,⟨(R u18 Z1082 18),(R u98 Z1942 98),Z2971,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1095 18),Z1958,Z2989⟩,⟨⟨Z330,(R Z4032 u23 23),Z330,Z330⟩,Z1349,(R u98 Z2163 98),(R u63 Z3265 63)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4157,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1481,(R u98 (R u82 Z2586 82) 98),Z3586⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2767,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R Z2008 u119 119),Z3017⟩,⟨⟨(R Z403 u88 88),Z4057,(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1392 u95 95),(R u109 Z2307 109),Z3327⟩,⟨Z650,Z1513,(R Z2643 u119 119),Z3632⟩,⟨Z953,(R (R Z1798 u97 97) u107 107),Z2802,Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1265,Z2034,Z3105⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1418,(R u48 Z2343 48),Z3463⟩,⟨Z718,Z1541,Z2680,Z3686⟩,⟨(R u82 Z998 82),Z1850,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3868⟩⟩,⟨⟨⟨Z277,Z4012,Z277,Z277⟩,(R u18 Z1303 18),(R u109 Z2096 109),(R Z3199 u61 61)⟩,⟨⟨(R u15 Z518 15),Z4141,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1440,Z2488,Z3524⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3756⟩,⟨Z1063,(R u34 Z1906 34),Z2954,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z1971,Z2994⟩,⟨⟨Z342,Z4036,Z342,Z342⟩,(R (R Z1366 u31 31) u59 59),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),(R u63 Z3269 63)⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3593⟩,⟨(R u82 Z914 82),(R u43 Z1751 43),Z2779,Z3809⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1236,(R u48 Z2013 48),(R u127 Z3055 127)⟩,⟨⟨(R u1 Z411 1),Z4061,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1398,(R u109 Z2315 109),Z3337⟩,⟨(R u109 Z654 109),Z1527,Z2652,Z3639⟩,⟨Z964,(R u34 Z1811 34),Z2871,Z3841⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,Z2044,Z3117⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,Z1425,(R u109 Z2361 109),Z3488⟩,⟨Z722,Z1547,Z2691,Z3703⟩,⟨(R Z1021 u88 88),(R Z1874 u45 45),Z2922,Z3878⟩⟩,⟨⟨⟨Z293,Z4016,Z293,Z293⟩,(R u82 Z1316 82),Z2117,Z3220⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4145,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1446,Z2513,Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),Z2733,Z3762⟩,⟨Z1070,(R u34 Z1917 34),(R Z2961 u125 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3936,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1176 u88 88) u95 95),(R (R Z1984 u47 47) u55 55),Z3001⟩,⟨⟨(R Z377 u16 16),Z4044,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1371,Z2269,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z617,Z4165,Z617,Z617⟩,Z1502,Z2624,Z3613⟩,⟨Z937,(R u43 Z1764 43),Z2787,Z3816⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,Z1248,(R u48 Z2019 48),Z3071⟩,⟨⟨(R u1 Z424 1),Z4065,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1403,(R u109 Z2324 109),Z3375⟩,⟨Z671,Z1532,Z2656,Z3651⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R Z2880 u55 55),Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1282,(R Z2059 u112 112),(R Z3122 u128 128)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,Z1429,(R u109 Z2365 109),Z3495⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1606,Z2696,Z3719⟩,⟨(R Z1044 u23 23),(R u109 Z1886 109),(R (R Z2938 u59 59) u61 61),Z3883⟩⟩,⟨⟨⟨Z300,(R Z4020 u23 23),Z300,Z300⟩,(R u82 Z1325 82),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u43 Z532 43),Z4149,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1455,(R Z2539 u97 97),Z3564⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3773⟩,⟨Z1076,(R u98 Z1936 98),Z2966,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),Z1997,Z3010⟩,⟨⟨Z388,Z4048,Z388,Z388⟩,Z1387,(R (R Z2274 u107 107) u112 112),Z3321⟩,⟨(R u15 Z621 15),Z1507,Z2636,Z3617⟩,⟨Z949,Z1779,Z2794,Z3828⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3981 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1259,(R u48 Z2026 48),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1411,(R (R u109 Z2328 109) u125 125),Z3445⟩,⟨Z703,Z1536,Z2671,Z3670⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z2897,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,Z2064,Z3195⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,Z1436,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3503⟩,⟨Z815,(R (R Z1630 u16 16) u31 31),Z2706,Z3742⟩,⟨Z1053,Z1894,Z2946,Z3895⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4028 u23 23),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1334 82),(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4153,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3577⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),Z2753,Z3789⟩,⟨(R u18 Z1083 18),(R u98 Z1943 98),Z2972,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z1959,Z2990⟩,⟨⟨Z332,(R Z4033 u23 23),Z332,Z332⟩,Z1355,Z2166,(R u63 Z3266 63)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4158,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1490,(R u98 (R u82 Z2587 82) 98),Z3587⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),Z2768,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R Z2009 u119 119),(R u127 Z3045 127)⟩,⟨⟨(R Z404 u88 88),Z4058,(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1393 u95 95),(R u109 Z2309 109),Z3328⟩,⟨(R u109 Z651 109),Z1514,(R Z2645 u119 119),Z3633⟩,⟨Z960,Z1799,Z2804,Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1267,Z2040,Z3111⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1421,(R u48 Z2344 48),Z3464⟩,⟨Z719,Z1542,Z2681,Z3689⟩,⟨(R u82 Z999 82),Z1852,Z2912,Z3873⟩⟩,⟨⟨⟨Z281,Z4013,Z281,Z281⟩,(R u18 Z1305 18),(R u109 Z2097 109),(R Z3200 u61 61)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4142,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1441,Z2499,Z3525⟩,⟨Z830,(R (R Z1655 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3758⟩,⟨Z1064,(R u34 Z1910 34),Z2958,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),(R (R Z1979 u47 47) u55 55),Z2995⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,(R (R Z1367 u31 31) u59 59),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z613,Z4162,Z613,Z613⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3594⟩,⟨(R u82 (R Z916 u66 66) 82),Z1752,Z2781,Z3810⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,Z1241,Z2014,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1399,(R u109 Z2317 109),Z3339⟩,⟨(R u109 Z663 109),Z1528,Z2653,Z3641⟩,⟨Z967,(R Z1824 u44 44),Z2872,Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1274,Z2047,(R Z3118 u128 128)⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1426,(R u109 Z2362 109),Z3489⟩,⟨Z723,Z1548,Z2692,Z3706⟩,⟨Z1023,(R Z1877 u45 45),(R (R Z2933 u59 59) u61 61),Z3880⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4017 u23 23),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1319 82),(R u34 Z2122 34),Z3221⟩,⟨⟨(R u15 Z529 15),Z4146,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1447,Z2525,Z3559⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),Z2736,Z3763⟩,⟨Z1071,(R u34 Z1922 34),(R Z2963 u125 125),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z1988,Z3003⟩,⟨⟨Z380,Z4045,Z380,Z380⟩,Z1375,(R (R Z2270 u107 107) u112 112),Z3317⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,Z1503,Z2629,Z3614⟩,⟨(R Z938 u23 23),(R u43 Z1766 43),Z2788,Z3817⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,Z1251,(R u48 Z2020 48),Z3084⟩,⟨⟨(R u1 Z426 1),Z4067,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,(R (R u109 Z2325 109) u125 125),Z3385⟩,⟨(R Z695 u16 16),Z1533,Z2664,Z3654⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),(R Z2881 u55 55),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4005,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1283,(R Z2061 u112 112),(R Z3123 u128 128)⟩,⟨⟨Z498,Z4107,Z498,Z498⟩,Z1430,Z2374,Z3496⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1617,Z2697,Z3721⟩,⟨(R Z1046 u23 23),(R u109 Z1887 109),Z2940,Z3884⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4022 u23 23),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1329 82),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z541,Z4150,Z541,Z541⟩,Z1464,Z2541,Z3572⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),Z3774⟩,⟨(R u18 Z1077 18),(R u98 Z1937 98),Z2968,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,Z2002,Z3013⟩,⟨⟨(R Z400 u88 88),Z4049,(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1388 u95 95),(R u109 Z2303 109),Z3323⟩,⟨(R u15 Z630 15),Z1509,Z2640,Z3618⟩,⟨Z950,Z1791,Z2795,Z3829⟩⟩,⟨⟨⟨Z194,(R Z3982 u23 23),Z194,Z194⟩,Z1260,(R u48 Z2028 48),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1412,Z2329,Z3458⟩,⟨Z709,Z1538,Z2673,Z3680⟩,⟨(R u18 Z982 18),(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z3863⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4009,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1290 18),(R u43 Z2067 43),Z3196⟩,⟨⟨(R u15 Z513 15),Z4111,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1437,(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3505⟩,⟨Z817,(R (R Z1631 u16 16) u31 31),Z2707,Z3745⟩,⟨Z1057,(R u109 Z1898 109),Z2947,Z3896⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4029 u23 23),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1341,(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4154,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3578⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),Z2755,Z3791⟩,⟨(R u18 Z1087 18),(R u98 Z1948 98),Z2977,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
