import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1053954476615417994) (lf 1121530463204868280) (lf 141841429446674)) (node (lf 972878684850651272) (lf 22951944262) (lf 3473751) (lf 972878684850651272)) (node (lf 131954281685166) (lf 106994141370980030466244642) (lf 15704653930) (lf 131954281685166)) (node (lf 12685107357) (lf 138554573168874) (lf 16107700336) (lf 12685107357))) (node (node (lf 11476770955) (lf 8707854109071898132620) (lf 1958111) (lf 11476770955)) (node (lf 990895282651824268) (lf 136903762043081) (lf 3342691) (lf 990895282651824268)) (node (lf 2007219) (lf 128108608413863) (lf 16644243576) (lf 2007219)) (node (lf 680003) (lf 132507192107241) (lf 131956831289446) (lf 680003))) (node (node (lf 114361021636744) (lf 50033618231379) (lf 3178789) (lf 114361021636744)) (node (lf 7046832169) (lf 122610245066907) (lf 3506545) (lf 7046832169)) (node (lf 100617260679318) (lf 136905372803303) (lf 1425443) (lf 100617260679318)) (node (lf 1630279) (lf 134706483716275) (lf 1630279) (lf 1630279))) (node (node (lf 100615582834835) (lf 8929206034056162730178) (lf 3178821) (lf 100615582834835)) (node (lf 7315234859) (lf 121510733389981) (lf 3473789) (lf 7315234859)) (node (lf 1414163272303001642) (lf 1071986469458493610) (lf 13087719478) (lf 1414163272303001642)) (node (lf 15638012103) (lf 16980549875) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1204363) (lf 6241755211) (lf 14020102025498824900668) (lf 1204363)) (node (lf 120407060603019) (lf 122610110881943) (lf 3440987) (lf 120407060603019)) (node (lf 12550856883) (lf 133056612294850) (lf 1278104) (lf 12550856883)) (node (lf 16980123837) (lf 16175194347) (lf 14362894422) (lf 16980123837))) (node (node (lf 13624500363) (lf 183623811153990) (lf 1056893) (lf 13624500363)) (node (lf 811043) (lf 136903761928345) (lf 3506535) (lf 811043)) (node (lf 2007229) (lf 1044962122311188646) (lf 12215091254) (lf 2007229)) (node (lf 1728707) (lf 132507057660081) (lf 136355146301546) (lf 1728707))) (node (node (lf 10403094675) (lf 63227757748243) (lf 3326245) (lf 10403094675)) (node (lf 1342104577746755618) (lf 999920078253801626) (lf 3277173) (lf 1342104577746755618)) (node (lf 171531867463720) (lf 136355080093896) (lf 1425475) (lf 171531867463720)) (node (lf 6912925767) (lf 134156727894194) (lf 6912925767) (lf 6912925767))) (node (node (lf 118209782161559) (lf 6241820755) (lf 3293509) (lf 118209782161559)) (node (lf 131403519221931) (lf 1135028616763703500) (lf 3441023) (lf 131403519221931)) (node (lf 103916399648939) (lf 68727060930667) (lf 126456320278586) (lf 103916399648939)) (node (lf 15638143177) (lf 2039929) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 13355786375) (lf 14832738507) (lf 139104664527037) (lf 13355786375)) (node (lf 981886983818403978) (lf 118211661586583) (lf 3342685) (lf 981886983818403978)) (node (lf 16308986035) (lf 958565) (lf 1573016) (lf 16308986035)) (node (lf 106115490054320) (lf 16040943791) (lf 16107724912) (lf 106115490054320))) (node (node (lf 112159850864778) (lf 663625) (lf 3162371) (lf 112159850864778)) (node (lf 1324114368224616482) (lf 51133398278219) (lf 3391851) (lf 1324114368224616482)) (node (lf 31339772796967) (lf 66528037642343) (lf 14362574934) (lf 31339772796967)) (node (lf 11953940565911115726914) (lf 1085498367650955440) (lf 138554572243056) (lf 11953940565911115726914))) (node (node (lf 12013756563) (lf 120410953392339) (lf 3326251) (lf 12013756563)) (node (lf 129204361715851) (lf 6241869901) (lf 3424633) (lf 129204361715851)) (node (lf 106115288719513) (lf 1630362445917470762) (lf 1425509) (lf 106115288719513)) (node (lf 963880284776317062) (lf 68727597867123) (lf 963880284776317062) (lf 963880284776317062))) (node (node (lf 84122774184073) (lf 16443416787) (lf 3359055) (lf 84122774184073)) (node (lf 130853696299178) (lf 14967070935) (lf 1245328) (lf 130853696299178)) (node (lf 103366643826842) (lf 68727060930637) (lf 138550948364346) (lf 103366643826842)) (node (lf 7181279307) (lf 1693423836756508728) (lf 7181279307) (lf 7181279307)))) (node (node (node (lf 84122371432583) (lf 14027432077) (lf 139104597278908) (lf 84122371432583)) (node (lf 990878240020267148) (lf 999917878962077846) (lf 3514795) (lf 990878240020267148)) (node (lf 133603213598867) (lf 1612345848116297766) (lf 14630977626) (lf 133603213598867)) (node (lf 12953518256) (lf 13577380161132188991568) (lf 131956025983066) (lf 12953518256))) (node (node (lf 114910844559497) (lf 132505178579089) (lf 3449251) (lf 114910844559497)) (node (lf 100067236438150) (lf 190221619183690) (lf 3285391) (lf 100067236438150)) (node (lf 100617327796375) (lf 66528037642313) (lf 15704752234) (lf 100617327796375)) (node (lf 1679561) (lf 1666395641519816786) (lf 1679561) (lf 1679561))) (node (node (lf 86321931657363) (lf 133605361377491) (lf 3391803) (lf 86321931657363)) (node (lf 128655344099466) (lf 12839492372788973043788) (lf 3219847) (lf 128655344099466)) (node (lf 16711622809) (lf 130307900137643) (lf 16241770610) (lf 16711622809)) (node (lf 7047028807) (lf 139104933028083) (lf 7047028807) (lf 7047028807))) (node (node (lf 828746454143238280) (lf 9003002018649834406036) (lf 3293523) (lf 828746454143238280)) (node (lf 106114751783057) (lf 1859683) (lf 1573008) (lf 106114751783057)) (node (lf 68723570860077) (lf 139104396091627) (lf 14631305306) (lf 68723570860077)) (node (lf 120410282221707) (lf 136905574121688) (lf 120410282221707) (lf 120410282221707))))) (node (node (node (node (lf 1138823) (lf 1053962173196812426) (lf 2072701) (lf 1138823)) (node (lf 102814874558611) (lf 188022327492678) (lf 3490135) (lf 102814874558611)) (node (lf 1466419) (lf 133606435250403) (lf 16107307120) (lf 1466419)) (node (lf 16980091067) (lf 131957302051020) (lf 16241918066) (lf 16980091067))) (node (node (lf 13624254603) (lf 5436432455) (lf 1949918) (lf 13624254603)) (node (lf 319523) (lf 119311441666201) (lf 3359079) (lf 319523)) (node (lf 1548473) (lf 1071984270166999238) (lf 16912679036) (lf 1548473)) (node (lf 811075) (lf 132507192074417) (lf 136354877866086) (lf 811075))) (node (node (lf 936845489248239752) (lf 63228026200147) (lf 3227941) (lf 936845489248239752)) (node (lf 7046897705) (lf 999920078253867210) (lf 3391859) (lf 7046897705)) (node (lf 1515577) (lf 132506789404873) (lf 1572899) (lf 1515577)) (node (lf 5839069255) (lf 134706483585203) (lf 5839069255) (lf 5839069255))) (node (node (lf 118207768879251) (lf 8043744303020015894674) (lf 3195205) (lf 118207768879251)) (node (lf 4094042157) (lf 139103053766813) (lf 3359103) (lf 4094042157)) (node (lf 172627352576050) (lf 1062978719843958954) (lf 12886425658) (lf 172627352576050)) (node (lf 13490512009) (lf 16443662549) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 1597579) (lf 6241787981) (lf 14020102025498824769596) (lf 1597579)) (node (lf 120409073885339) (lf 119311441649815) (lf 3473755) (lf 120409073885339)) (node (lf 12282388627) (lf 827491) (lf 1425560) (lf 12282388627)) (node (lf 139101174472861) (lf 16175194343) (lf 14631329882) (lf 139101174472861))) (node (node (lf 909820593553113227) (lf 1712209) (lf 8658034801) (lf 909820593553113227)) (node (lf 1315106069726691362) (lf 977398781112287384) (lf 3211625) (lf 1315106069726691362)) (node (lf 2007189) (lf 1071984270166769830) (lf 12483526714) (lf 2007189)) (node (lf 1859779) (lf 1085498367919587536) (lf 138554169589866) (lf 1859779))) (node (node (lf 10403111059) (lf 63228026183699) (lf 3260711) (lf 10403111059)) (node (lf 1342130966025822242) (lf 999919527894007962) (lf 3309941) (lf 1342130966025822242)) (node (lf 12953526455) (lf 136355549880520) (lf 1597614) (lf 12953526455)) (node (lf 12027736550504451858498) (lf 134156727763122) (lf 12027736550504451858498) (lf 12027736550504451858498))) (node (node (lf 118209782145171) (lf 7852433491) (lf 3342661) (lf 118209782145171)) (node (lf 131403519221927) (lf 995415378645057692) (lf 3473791) (lf 131403519221927)) (node (lf 103916399583387) (lf 62129722712141) (lf 128655343566906) (lf 103916399583387)) (node (lf 14564270217) (lf 1693423836756607080) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 13355901063) (lf 15906480331) (lf 139104664395965) (lf 13355901063)) (node (lf 981886983751221386) (lf 999917878962176198) (lf 3318163) (lf 981886983751221386)) (node (lf 16308920467) (lf 1892455) (lf 1245251) (lf 16308920467)) (node (lf 106115490054320) (lf 16040911023) (lf 16644595832) (lf 106115490054320))) (node (node (lf 112160656171146) (lf 925777) (lf 3293443) (lf 112160656171146)) (node (lf 100617059360903) (lf 1558296054712647754) (lf 3457387) (lf 100617059360903)) (node (lf 170428060852274) (lf 62129454243913) (lf 14631010394) (lf 170428060852274)) (node (lf 1646787) (lf 1085497268139327664) (lf 138555109113976) (lf 1646787))) (node (node (lf 14161240211) (lf 133605092925651) (lf 3424567) (lf 14161240211)) (node (lf 129205167022219) (lf 8389369947) (lf 3449251) (lf 129205167022219)) (node (lf 136901614297241) (lf 1630362445917274154) (lf 15436464230) (lf 136901614297241)) (node (lf 1035937878814244998) (lf 66528306159701) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 119307280507029) (lf 14832836821) (lf 3457359) (lf 119307280507029)) (node (lf 130853696299174) (lf 14967062742) (lf 1278096) (lf 130853696299174)) (node (lf 103366643761306) (lf 68727060930605) (lf 1572931) (lf 103366643761306)) (node (lf 7181393995) (lf 136905641238745) (lf 7181393995) (lf 7181393995)))) (node (node (node (lf 110510650499207) (lf 15906611405) (lf 139104060407996) (lf 110510650499207)) (node (lf 990895282651873428) (lf 999917328870719638) (lf 3539297) (lf 990895282651873428)) (node (lf 1515699) (lf 1612345848116068390) (lf 15704719466) (lf 1515699)) (node (lf 106115490054320) (lf 13577380161132188991536) (lf 136354072559706) (lf 106115490054320))) (node (node (lf 96766755176584) (lf 132505178546321) (lf 3482023) (lf 96766755176584)) (node (lf 126456052375686) (lf 122610379350227) (lf 3375473) (lf 126456052375686)) (node (lf 101167352135846) (lf 66528037642281) (lf 16107405424) (lf 101167352135846)) (node (lf 1745097) (lf 1666395641519816754) (lf 1745097) (lf 1745097))) (node (node (lf 117108257235091) (lf 120410953375891) (lf 3522875) (lf 117108257235091)) (node (lf 1053944579064422538) (lf 139103053766869) (lf 3375485) (lf 1053944579064422538)) (node (lf 136902151184537) (lf 131407411962059) (lf 16644423800) (lf 136902151184537)) (node (lf 7047094345) (lf 136905641320661) (lf 7047094345) (lf 7047094345))) (node (node (lf 972861642219094152) (lf 1761367) (lf 3359063) (lf 972861642219094152)) (node (lf 132504104607919) (lf 63229100089443) (lf 1597584) (lf 132504104607919)) (node (lf 12953559227) (lf 132507057873101) (lf 1572965) (lf 12953559227)) (node (lf 129206375243915) (lf 136905574121656) (lf 129206375243915) (lf 129206375243915))))) (node (node (node (node (lf 1204359) (lf 1679437) (lf 68727329366109) (lf 1204359)) (node (lf 120407060603027) (lf 122610110882003) (lf 3359067) (lf 120407060603027)) (node (lf 32439284424723) (lf 128658297348290) (lf 16241524850) (lf 32439284424723)) (node (lf 139100906021021) (lf 138554371817676) (lf 16644571256) (lf 139100906021021))) (node (node (lf 11476885643) (lf 663627) (lf 8658067577) (lf 11476885643)) (node (lf 352291) (lf 136903762043033) (lf 3424615) (lf 352291)) (node (lf 1515669) (lf 1071984270166999206) (lf 1277987) (lf 1515669)) (node (lf 1630403) (lf 132507057856721) (lf 138553901154406) (lf 1630403))) (node (node (lf 1204243) (lf 63228026216531) (lf 3260709) (lf 1204243)) (node (lf 1400875) (lf 8191345281055680184474) (lf 3424627) (lf 1400875)) (node (lf 66524279136297) (lf 136905372803273) (lf 12483674170) (lf 66524279136297)) (node (lf 6912811079) (lf 133605898215603) (lf 6912811079) (lf 6912811079))) (node (node (lf 100615582834823) (lf 8929206032956583854226) (lf 3227973) (lf 100615582834823)) (node (lf 7315267629) (lf 139103053717661) (lf 3383707) (lf 7315267629)) (node (lf 172627352576042) (lf 1071985919098699946) (lf 13087752250) (lf 172627352576042)) (node (lf 14564335817) (lf 139104933028053) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1597587) (lf 7315628109) (lf 14020102025498287898684) (lf 1597587)) (node (lf 981870491076804746) (lf 122609976631495) (lf 3490139) (lf 981870491076804746)) (node (lf 16308953267) (lf 860261) (lf 12215058486) (lf 16308953267)) (node (lf 16980091037) (lf 16175194287) (lf 15436636262) (lf 16980091037))) (node (node (lf 86321394720907) (lf 663629) (lf 1056889) (lf 86321394720907)) (node (lf 1368103) (lf 1117012018828214424) (lf 3342697) (lf 1368103)) (node (lf 1098981675520901268) (lf 1071983720075411622) (lf 1573020) (lf 1098981675520901268)) (node (lf 630857) (lf 1085498367919587504) (lf 133057014022256) (lf 630857))) (node (node (lf 12013723795) (lf 102157552558725185994768402) (lf 3309863) (lf 12013723795)) (node (lf 102816082649227) (lf 1810525) (lf 3252619) (lf 102816082649227)) (node (lf 12416639129) (lf 1925227) (lf 14362722390) (lf 12416639129)) (node (lf 127008023060679) (lf 133605831098546) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 118209782145159) (lf 14564368595) (lf 3211591) (lf 118209782145159)) (node (lf 131403384971431) (lf 1135028616763703452) (lf 3506559) (lf 131403384971431)) (node (lf 102816351084699) (lf 62129722712109) (lf 131953878499386) (lf 102816351084699)) (node (lf 1663051) (lf 13872528070710125199416) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13356032135) (lf 14832771277) (lf 139104597410012) (lf 13356032135)) (node (lf 121506572230797) (lf 8191327264458147414166) (lf 3375457) (lf 121506572230797)) (node (lf 102816619585683) (lf 57731273482311) (lf 1597592) (lf 102816619585683)) (node (lf 12953551032) (lf 1974385) (lf 16913031292) (lf 12953551032))) (node (node (lf 114908697043081) (lf 7583965261) (lf 3326211) (lf 114908697043081)) (node (lf 127005875364007) (lf 190221686366290) (lf 3506539) (lf 127005875364007)) (node (lf 170428060852262) (lf 66527500755017) (lf 1278053) (lf 170428060852262)) (node (lf 1679555) (lf 1990771) (lf 1679555) (lf 1679555))) (node (node (lf 14161436819) (lf 118211795902611) (lf 3522871) (lf 14161436819)) (node (lf 102266259726474) (lf 8389369941) (lf 3506553) (lf 102266259726474)) (node (lf 12953526425) (lf 1630361895557480490) (lf 15704899690) (lf 12953526425)) (node (lf 1646665) (lf 68727597867093) (lf 1646665) (lf 1646665))) (node (node (lf 119307280507017) (lf 16443449557) (lf 3490127) (lf 119307280507017)) (node (lf 130853629149350) (lf 761937) (lf 1425552) (lf 130853629149350)) (node (lf 102816283967642) (lf 110016824868412175078228012) (lf 1597632) (lf 102816283967642)) (node (lf 12175328519691929477186) (lf 136905641238713) (lf 12175328519691929477186) (lf 12175328519691929477186)))) (node (node (node (lf 110511187435657) (lf 14832738445) (lf 1139544861982818492) (lf 110511187435657)) (node (lf 990895282651873420) (lf 136903762043093) (lf 3162467) (lf 990895282651873420)) (node (lf 1548467) (lf 1612345298024710182) (lf 16107372656) (lf 1548467)) (node (lf 581699) (lf 13577380161132188794928) (lf 138553095848026) (lf 581699))) (node (node (lf 114358941221000) (lf 131955422757064) (lf 3547567) (lf 114358941221000)) (node (lf 3825541159) (lf 122610379350171) (lf 3457393) (lf 3825541159)) (node (lf 101167352135830) (lf 108807456308923179341512744) (lf 16644276344) (lf 101167352135830)) (node (lf 1745101) (lf 1666395090623021106) (lf 1745101) (lf 1745101))) (node (node (lf 10537345173) (lf 133605092909203) (lf 3350935) (lf 10537345173)) (node (lf 3288703019) (lf 121510733455517) (lf 3391869) (lf 3288703019)) (node (lf 1531963) (lf 1071986469458690250) (lf 16912859260) (lf 1531963)) (node (lf 14027399367) (lf 16712114419) (lf 14027399367) (lf 14027399367))) (node (node (lf 972878684850667668) (lf 188022327492678) (lf 3408215) (lf 972878684850667668)) (node (lf 132503030849681) (lf 106993846205060452603936802) (lf 14630912090) (lf 132503030849681)) (node (lf 106115557187741) (lf 139104127639757) (lf 15436611686) (lf 106115557187741)) (node (lf 129207314768011) (lf 136905573990584) (lf 129207314768011) (lf 129207314768011))))) (node (node (node (node (lf 1597575) (lf 5436448843) (lf 14020102025498824900700) (lf 1597575)) (node (lf 102814874558603) (lf 122610110881991) (lf 3391835) (lf 102814874558603)) (node (lf 63225878470707) (lf 133056343859394) (lf 16912613500) (lf 63225878470707)) (node (lf 12953559197) (lf 138554573168844) (lf 16913006716) (lf 12953559197))) (node (node (lf 13624369291) (lf 614471) (lf 8658067569) (lf 13624369291)) (node (lf 417827) (lf 136903762026649) (lf 3457383) (lf 417827)) (node (lf 2007225) (lf 8781695141208057757862) (lf 1425564) (lf 2007225)) (node (lf 1663171) (lf 132507057856689) (lf 131957099724906) (lf 1663171))) (node (node (lf 5570453523) (lf 50033618214931) (lf 3309861) (lf 5570453523)) (node (lf 58827831877675) (lf 999920078253867162) (lf 3178869) (lf 58827831877675)) (node (lf 171527639580712) (lf 131957033582792) (lf 1573038) (lf 171527639580712)) (node (lf 56630687899719) (lf 134156727894226) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 118207768879239) (lf 1744981) (lf 3260741) (lf 118207768879239)) (node (lf 97318524510375) (lf 139103053652125) (lf 3408255) (lf 97318524510375)) (node (lf 172627285393450) (lf 1941613) (lf 119859250413626) (lf 172627285393450)) (node (lf 15638077641) (lf 16980582645) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 106662426919046) (lf 14027432139) (lf 139104664527069) (lf 106662426919046)) (node (lf 981886983818403986) (lf 122609976631447) (lf 3244381) (lf 981886983818403986)) (node (lf 12550824083) (lf 893029) (lf 12483493946) (lf 12550824083)) (node (lf 106115557171377) (lf 16040943847) (lf 15705071722) (lf 106115557171377))) (node (node (lf 112710479126669) (lf 7583965261) (lf 1056881) (lf 112710479126669)) (node (lf 56628540153895) (lf 1794139) (lf 3359083) (lf 56628540153895)) (node (lf 1499191) (lf 1908841) (lf 1278019) (lf 1499191)) (node (lf 696397) (lf 1085498367919390896) (lf 136355548954736) (lf 696397))) (node (node (lf 14161207443) (lf 102158438002440724053245970) (lf 3244331) (lf 14161207443)) (node (lf 129205167055019) (lf 6241869909) (lf 3375481) (lf 129205167055019)) (node (lf 16711622839) (lf 1630362445917470794) (lf 14631157850) (lf 16711622839)) (node (lf 127008023044231) (lf 2007157) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 819738705199775878) (lf 14832804051) (lf 3244363) (lf 819738705199775878)) (node (lf 96768768688294) (lf 1135028616763637916) (lf 3539327) (lf 96768768688294)) (node (lf 103366643826858) (lf 68726792478765) (lf 136351925076026) (lf 103366643826858)) (node (lf 6107537483) (lf 1693423836756607032) (lf 6107537483) (lf 6107537483)))) (node (node (node (lf 891803995751907463) (lf 15906513101) (lf 139104597409980) (lf 891803995751907463)) (node (lf 846763051944411276) (lf 999917878962176150) (lf 3490145) (lf 846763051944411276)) (node (lf 133603213631667) (lf 1612345848116297798) (lf 14362542166) (lf 133603213631667)) (node (lf 12953551024) (lf 62129722695761) (lf 126458467762266) (lf 12953551024))) (node (node (lf 114910844559501) (lf 7583965257) (lf 3350935) (lf 114910844559501)) (node (lf 127005338427527) (lf 190221686366282) (lf 3244397) (lf 127005338427527)) (node (lf 170427993702438) (lf 66527500754985) (lf 15436316774) (lf 170427993702438)) (node (lf 1745091) (lf 64329148555347) (lf 1745091) (lf 1745091))) (node (node (lf 7748434236364146507923) (lf 133605361361107) (lf 3277113) (lf 7748434236364146507923)) (node (lf 128654538793098) (lf 8389369933) (lf 3187075) (lf 128654538793098)) (node (lf 16711688377) (lf 131407546245347) (lf 16107552880) (lf 16711688377)) (node (lf 5436416071) (lf 13724936101522781798484) (lf 5436416071) (lf 5436416071))) (node (node (lf 119307280490633) (lf 16443482325) (lf 3162451) (lf 119307280490633)) (node (lf 1450033) (lf 193522637176912) (lf 12483428410) (lf 1450033)) (node (lf 1548349) (lf 110016824881924623227781164) (lf 14362869846) (lf 1548349)) (node (lf 129207314784459) (lf 136904835801273) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 10403029131) (lf 15906480269) (lf 3129472) (lf 10403029131)) (node (lf 8117414155484147122316) (lf 119311441764505) (lf 3309923) (lf 8117414155484147122316)) (node (lf 1466517) (lf 128108608643271) (lf 16241590386) (lf 1466517)) (node (lf 614467) (lf 13577380161131920359472) (lf 16643981413) (lf 614467))) (node (node (lf 114361021636748) (lf 1728595) (lf 3383707) (lf 114361021636748)) (node (lf 3825606697) (lf 122610245066955) (lf 3482023) (lf 3825606697)) (node (lf 101167352037526) (lf 108807751456828358694338600) (lf 16912711804) (lf 101167352037526)) (node (lf 116561924391106) (lf 134706483716307) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 117108525703317) (lf 133605361344659) (lf 3547567) (lf 117108525703317)) (node (lf 4094009387) (lf 139103053766861) (lf 3416479) (lf 4094009387)) (node (lf 33539064487979) (lf 1071986469458690218) (lf 12886392886) (lf 33539064487979)) (node (lf 14564270279) (lf 139104664576213) (lf 14564270279) (lf 14564270279))) (node (node (lf 972878684850667656) (lf 22951944274) (lf 3424599) (lf 972878684850667656)) (node (lf 132504104607889) (lf 106994141352965631956762658) (lf 15436218470) (lf 132504104607889)) (node (lf 139101174472891) (lf 139104396091597) (lf 15705047146) (lf 139101174472891)) (node (lf 981896882577490058) (lf 136904768684216) (lf 981896882577490058) (lf 981896882577490058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a2dac2330451 0xc622dbc19d0346 0x6fa2dcc0a30152 0x139425145bb83ca) (w 0x134626984d08b7b 0x6fa2dfc3030645 0xcc41f545c18546 0x10fc271841e8b87)) (q (w 0x171627284ce887f 0x12542e3c4e509c5 0x16f426745c9883e 0x16f619885c3062e) (w 0x2ac2348493088d 0x10ec25345cb8362 0x171e2e384ce8b9b 0x17462e185cf883e))) (q (q (w 0x12ea2e9c20f0b75 0xe7c27185d589ca 0x133425b45d7883e 0xdd60d8837508ca) (w 0x176603280b3027d 0x13ba2edc4ed083d 0x3a2eec41f087a 0x79414c41198232)) (q (w 0x175425145df83ba 0xde41d545d58732 0x178e15283fe8bc3 0xd722f2c3d90795) (w 0x126424b45e786f2 0x11d624c84748bd3 0x3a21cc43908a5 0x1212229c0850112)))) (q (q (q (w 0x137c22c448589ca 0x1594229856688b3 0x17ae2c5800e88a7 0x114c0458083010e) (w 0x17b62ca800e88a7 0x3a2f7c575001d 0x13a420f45658aca 0x17762ee84548be3)) (q (w 0x23a2e0c29f0b81 0x58a047c0910012 0x134c23f40918206 0x17ce2b0800e88ff) (w 0x6fa2fac0b50281 0x137c26e42df85be 0x17e615283fc8bef 0x11222fdc4610361))) (q (q (w 0xff221bc0ab086e 0x33c1b0444987ba 0x17fe07d81928bfb 0xd7a300c3d90791) (w 0x2d407946038606 0x181e27284708c0b 0x16c2243c4df090d 0x1612304c55d01f6)) (q (w 0x47409d460b885a 0x1832075c0eb0c1b 0xe4c195460d816a 0x2d407a460f816a) (w 0x15e412285828c23 0x18562a5800e8c27 0x185e14f8255052d 0x16ba276c49909d9))))) (q (q (q (q (w 0xec230cc42f085a 0x12f230dc1e503d2 0x1394257443b8876 0x131626984c4895f) (w 0x5c230ec0210075 0x10c230fc11b0246 0x4220843189ae 0xf4c1f746218156)) (q (w 0x130e26f84c28c47 0x105221ec43d08b5 0x31407a445b879e 0x189e1bc84148c4b) (w 0x12ca16fc2db05bd 0x4a420a4629897e 0x62420c462b8836 0x12c626f84b08c5b))) (q (q (w 0xb2a317c3670755 0x11da318c1a70352 0x18ce230847789ae 0x103231ac17f0831) (w 0x964165463786d2 0x129626984a48c73 0x3c2269c273037d 0x1714238463b804a)) (q (w 0x18f61a483aa8b8b 0xffa31fc3610afd 0xfe21ffc3f9024e 0x34407a4641868e) (w 0x191631483528c87 0x65a323c515001d 0x1182324c1990246 0x10c60d880010862)))) (q (q (q (w 0x118608d811d0329 0x192e1c983910609 0x1052082c1050c41 0x10a42c3462184ea) (w 0x193e0ef81d08c9b 0xbb617681bd05dd 0x4f2177c4990981 0x45c0b886518246)) (q (w 0x195613b83c68ca7 0x180a32bc4190ab9 0x8441634603871e 0x45c1e646598596) (w 0x1976085813c8cb7 0xfbe20f85c707dd 0x121c27345c787a2 0x198620f82b30cbf))) (q (q (w 0x802331c1ef0861 0x199616382c3004e 0xe12333c12307f9 0xa2c13c46698436) (w 0xf3c1f542918522 0x19ae19183c7065e 0xec2336c369069d 0x904218466f8682)) (q (w 0x13ac20f4671848e 0x129c339c4bf09d7 0x19a633483aa894f 0xacc25984bf0915) (w 0x5ba245c1f306aa 0xada259c1210252 0xbbc24b467585a6 0xccc11b839885df)))))) (q (q (q (q (q (w 0xf1c09083cc8cef 0x3fc0c483868cf3 0x4ca33dc1950332 0x46c1e545dd8bba) (w 0xde42ae467d824e 0x1a0608d83fc8cff 0x10ac212867f0aad 0x1a0e34083ca8cff)) (q (w 0xe62342c3db053a 0x55433d46878466 0x6f427a85470a16 0x1a26153850a8cf7) (w 0xc5a015c02d0055 0x107a180c49f0602 0x137426f84e789ce 0x149a346c4090d17))) (q (q (w 0x13b4241468f813e 0x1a4614084ed883e 0x1a562a686938392 0xb4c2ae81850a4d) (w 0x195e16986570d2f 0x195a34cc68b080d 0x11ac0d84657859a 0x137c23e828088d7)) (q (w 0x1574169840709ba 0xc5a23ec3cf07be 0x155c19884a7894e 0x8cc2ea831689bb) (w 0x126424144df8662 0x175621e84ee8907 0x6620b3c41f02ce 0x117c22a469b82aa)))) (q (q (q (w 0xa4c009829688ab 0xe6417782f688bf 0x1a76217855685df 0xa4a34fc4290ab9) (w 0x13d2350c45f03a6 0x1a8e1ce80f7007e 0xf1c352c3cf0d31 0xfea353c55d084e)) (q (w 0xbbc19786a98236 0x19cc25e46ab8aae 0xcc4339c399097b 0x8cc35586ad8ab6) (w 0x155c21386a70782 0xd9c2ae82d30aa6 0x19ec0df837d06f6 0x1a941e543c18a96))) (q (q (w 0x109c1b382d30782 0xdf42ae837b0aae 0xf062a5867b037e 0xcbc27484a5062d) (w 0x109c34844e9883e 0x15340e4854d0aae 0x153c16182f10d4b 0x157410d82130782)) (q (w 0x6fc1bd855306fa 0xbba1e0c54b0cf6 0xc0c33c467b8466 0x1aaa1e0c3c10d4f) (w 0xf242ab842f0786 0x8cc1ee842306ae 0xb4c2ab83c106ce 0x19021abc37d0aba))))) (q (q (q (q (w 0xd5c0df826d04e2 0x19ca1abc3c10a96 0xcc41b3842f0466 0x154c2ab83570ab6) (w 0xf0e1c4842286af 0x12ec351435786ae 0x8cc13e847b09ca 0x8fc1b386ab8392)) (q (w 0x10a42ab85530782 0x87c1bd837d0aba 0x152c12b81bf042e 0xd5c2a782590a9a) (w 0x173c1f843578782 0xf3c32086ac8b9f 0x1574169868b080e 0x153c0df823306fa))) (q (q (w 0x152c1788253050a 0xd5c2a983c106ce 0x1aaa1abc557085e 0x8fc1b38217043e) (w 0x155c21785530782 0xe1a1abc3570a9a 0x124c26546ab8806 0x1ab60d883d708d2)) (q (w 0x19dc1cc83eb046a 0xcc421784bb099e 0x19042ad86ab087e 0x6fc133826d04e2) (w 0x15442a4842f06ae 0xf041b383b50a96 0xc5a1abc5570aa6 0x3fc34d46ab8662)))) (q (q (q (w 0x1abe2a384f50a16 0x8fc0e484ed04f9 0xdec0df82530a9a 0x154c1e0854b06ae) (w 0x1ac60ab83fc89db 0x13b433f855b0a8e 0xdec0df826d04e2 0xd5e1e0854b06ae)) (q (w 0xd5c276c38f0845 0x1ad606a83648d67 0xa34191832f0cf5 0x199e33384188cf7) (w 0xf640df826d04de 0x11940d846b786fa 0x98c0de838688cb 0xf741e480550cf6))) (q (q (w 0xd5c1c7830306ce 0xb4c15786b30aae 0x152c1e086b70aba 0x47c08e868e8cf7) (w 0xd5c18183dd0792 0x95c15d81bf043e 0x1acc33d854f0582 0x74233dc3c10a96)) (q (w 0x561918325002a 0xe62347c34b0645 0x12ec00a8233065e 0x153413e847b09ca) (w 0xd9c2a586b3051a 0x7042ab83c1047e 0xc0c1c7867b0d1e 0x7fc35a467b86ae))))))) (q (q (q (q (q (q (w 0x1ae605c832c8d67 0x444359800303a2 0xf241c78303021a 0x6fc12b825304e2) (w 0xf042a5867b06f6 0x1a7a0e8c3570606 0x74433f855b0d6e 0xbda0e8c3c10a96)) (q (w 0xd5e16982578b92 0xf6420a82cd04ad 0x8cc0e883570aba 0xf6420a43c18aae) (w 0x3c031850a8b93 0x8cc12b467b8a96 0x7dc16182cd0cff 0x152c0df83c10a9e))) (q (q (w 0xb9c29343c18aae 0xd5c2ae85c90d3f 0xf04178854f0466 0x155c2a581bf03a2) (w 0xccc249830086af 0x91c00086710866 0x1394254847b04fa 0xbdc24b84950932)) (q (w 0x19fa180c2330392 0xc042a74333885e 0x15742e482cd05be 0x10bc1ab86a485bf) (w 0x153416f85530aae 0x15042a4842f06ae 0x7441a683b50aa2 0x152c0df82050aa6)))) (q (q (q (w 0x1a415642df8aae 0x6c21abc2930536 0x124c0e283c188d2 0x2ac17c8447062e) (w 0xf3c1ea80bf078e 0x13042e183f1073e 0x125c24c84d50952 0x10ac17782f706e6)) (q (w 0xb0a1f8c2330662 0xb34169854f03ee 0x15442a0854907e2 0x152c0df82050aa6) (w 0x11a616f855b0aae 0x129a260c2f9078d 0x156c198842b0392 0x19e417c85530aae))) (q (q (w 0xbdc1668414894f 0x128c1e784e5092a 0xcc421583170b7a 0x128e2ab82330aa6) (w 0xbdc2e182cd08b5 0x116e2158495099e 0x10ac0e88233087e 0x154c2ab82df0ab6)) (q (w 0xfc2234c4690aba 0x15442a0854905a6 0x3941ba44d58ab6 0xdd622d855c81cb) (w 0x1394271842b083d 0x154c2ab823306ea 0x814178854f09aa 0xdd62a985570ab6))))) (q (q (q (q (w 0x11a41ba84a70a99 0x7442a581bf05be 0xdd611c83ae85bf 0xb7a22dc11d082d) (w 0x90433142df8d5e 0x8a413e8335048e 0x12a4238847b062e 0x125c24a849909ca)) (q (w 0x91e0e4842d05ee 0x1a8218bc6330361 0x16d2234c54b053a 0x12540f784e508e2) (w 0x157416982f70602 0x72411982730b92 0xe242ab869d0c82 0xed42a885410a92))) (q (q (w 0xf6c2a981d1069a 0x151c07f84f488e3 0x123624c848c88f7 0x11a42a684710845) (w 0x9cc161446985be 0x11c61c4835b0c82 0x108a24bc5d5083d 0xf1c234854f08e2)) (q (w 0xb7a234c2df07b6 0xbcc23444718d0a 0x1572238c471055e 0xf6c1e5842908b6) (w 0x1a2427483f88933 0x153c178854d0392 0xbe4234849908e2 0x154c0e883db078e)))) (q (q (q (w 0x17442ab43db85be 0xb4c1b8830087f3 0xc041e185568603 0x1a842a681c908fa) (w 0x152c2a885410a92 0x9d42a9834d076a 0xc0616f83df0aba 0x18f21fcc3f90aa5)) (q (w 0x17142e144698712 0x120414044718b6a 0x8ac1148473097e 0x11c42ab83890c7a) (w 0x7b4350854d0392 0x152c180854f0586 0x154c1ed855b03a2 0xb7c13b8275079e))) (q (q (w 0xbbe1b882ee8603 0xcc42a782d307e2 0xd6c2ab82c30466 0x15442a085490712) (w 0x154c1ed855b0846 0x9cc20a855d078e 0xd6e0e8830105be 0x154c2a681c909b9)) (q (w 0xe241e382f90ab6 0xc041ed854b0d42 0x17c13c430186b6 0xc06180842284f3) (w 0xd7c1ae802903fd 0x11c624b816286b7 0xcc41f8823305dd 0x137c20285bc85df)))))) (q (q (q (q (q (w 0x15721f8c1c905de 0x15242ab83f10946 0xbe421685510a82 0xfc62a981c9078e) (w 0xb3416984150ab9 0x15042a4824708e7 0x1abc1f842478aa2 0x7441ed854d0ab6)) (q (w 0xbba1f8c2df07c6 0x15442a0854905a6 0x149a177c5570aa6 0xbbc2ae841505ca) (w 0x11f62ad86af085a 0xf7c2ae86af05dd 0xfc4178854f08fa 0xf6c2ad842d0602))) (q (q (w 0xad216fc1d105be 0x5c2177c41f0cbe 0x724114430182fa 0x5419783ea87b7) (w 0x3a1f8c55b0a96 0x1a9c16f447d809a 0x12061a083aa85bf 0x98a183c1ab060d)) (q (w 0x6a413242638352 0x7fe0d381fe84cb 0x74a130c1a904c1 0x69c10041d3834a) (w 0x80e0d382028403 0x18e224cc1a70ba5 0x69432744a385e2 0x32e05280ca894f)))) (q (q (q (w 0xcf2254c42b0b85 0xc441eb433d861a 0x6760ce81ca87af 0xcfa0e5c19f03e9) (w 0xc3c1bb41f5861a 0x9360d0824c867f 0x322127c1a1049d 0x28c05840c9814a)) (q (w 0x2c605482fe8147 0x185a17ec0a905f9 0x63c30642ff80c6 0x67e0cf866286ef) (w 0x225fc1a10ce1 0x10d400044338866 0x10d622080aa8003 0x2aa220c4430155))) (q (q (w 0x111c0554443888a 0x111623181b08157 0x107a0d8c4670361 0x135c24e441f89de) (w 0x111626c8444888f 0x1192220c4cd0881 0x12e42254463899a 0x110e25c84428897)) (q (w 0x11e20d8c4b90361 0x124c21944658926 0xf0624983c08867 0x2228c45d08a1) (w 0x68c058400188ba 0x68e0d182fc8163 0x68a058c30b0161 0x6ac18241a38616))))) (q (q (q (q (w 0xc2e0d5800e85fb 0x3a22ec58d001d 0x163c00744678b22 0x3ae0c780ea88f3) (w 0x63e27384870571 0x139a1edc1f307b5 0x7cc3304493890e 0x12e610d83ae893b)) (q (w 0x133613180550791 0x172a26ac1950a8d 0x64a26bc335066e 0x9406b43f587ea) (w 0x137625e839c89b3 0xf3226fc26f0ca9 0x108a271c3c904e2 0x7cc0c744e58716))) (q (q (w 0x13a60e0868e831f 0xd3a260c23f0981 0x5540ca44ef85f2 0x16f611f83ca8b1f) (w 0x13640b745c38206 0xd0433444d982e2 0x13761b484dc8b8b 0x67a2e4c1cf0c29)) (q (w 0x1a2c205419f8496 0x17560a181948ba7 0xce419d80e30b95 0x136c1cc839d0812) (w 0x4256460d8976 0x117c02586148c2f 0x61c0ca445f852e 0xdcc1b885ca8c67)))) (q (q (q (w 0x18e61b483988b97 0xe0a320c1230831 0x6fc1ef847303a2 0x8cc2ac82570a96) (w 0x12fc0c7464f8aae 0xfc20c7c5410aa2 0x63c2aa8303071e 0x17c426883eb0672)) (q (w 0x19562ac855b0a9a 0xce4222846d0339 0x134423a83eb0b6a 0x105232fc5f10bb6) (w 0xb3c32f466387c2 0x8142ab85490aa2 0x9ec2ad83f90626 0xada32fc54f03e6))) (q (q (w 0x19a617b8495090a 0x155c11981f30cbe 0x172232fc54f0c9e 0x9741ae868f03f6) (w 0x74416f8303071e 0xfe432a865f0aaa 0x8142ab85590ab6 0x1a8a102c54f0c9e)) (q (w 0x11cc1b3821f042e 0x10fc2f484bb05ee 0x87e2ab82330bb6 0x87a1fcc21106b9) (w 0x153c3278205079e 0xdfc1668662840b 0x8ac23d83b2843f 0x17a41bf821f05ee)))))))) (q (q (q (q (q (q (q (w 0x71c13e421f8bb6 0x111c11f83c10162 0xbe421a83c70156 0x15141a9834f018e) (w 0xb44239865706ce 0x15642a085490aa2 0xc14189833c818f 0x8fc22283c70956)) (q (w 0xbdc15981db045a 0x6fc13383df018e 0xfac19780c3043e 0x134424384b10bd2) (w 0x139c2ed83ef08fe 0x152c2aa81f30be2 0x15642a785490aa2 0x3541af40c7872a))) (q (q (w 0x11cc20d83bf0d2e 0x7b433041db859a 0x18f41158246843f 0xbe418183bf0aa6) (w 0xe2416f81d10ab6 0x7ec0ed821e848f 0x8fc123835b06ba 0x31c0e882df0712)) (q (w 0x15642a7855b0a96 0x24427140c78a9a 0x5dc1a781bf05f2 0x10641b3837f0a8a) (w 0x152c16684730cae 0xcfa21ac1f3079e 0x3861aa834f01c2 0xf1c23182f9096e)))) (q (q (q (w 0x8fc1208231045a 0x17a421a82b305ee 0x176c21e84870962 0x15440f9841f09ce) (w 0xf3c1ca855d0a92 0x189c1fc835a8483 0x15540e88389048e 0x153406383cf0482)) (q (w 0x15642ae854f0a96 0x91e0c58546818f 0xb341bf833f8836 0xd9c27743f98a4e) (w 0xf7c1298473078e 0xfe62a583f9037e 0xecc21ac0ff0a8d 0xbe41ef83c689df))) (q (q (w 0xd9c1bf834f037e 0x8fc11584f509de 0xcbc1fc82b305ee 0x121c25885e907d6) (w 0x17c427385db09a2 0x11ca1fcc1f30a96 0x1062277c37f07c2 0x13bc0df83df048e)) (q (w 0x91e2a582cd0a4e 0x10561bf869f0829 0xada18bc317049d 0xd9c1a784b5091a) (w 0xfe61fc855889df 0x76c1df81fb06b9 0x85431341db88e6 0xe2418183bf0c7a))))) (q (q (q (q (w 0x11cc10f835c88e7 0x8fc12981bf03b6 0x15540e882df0712 0x15642ad854b07f2) (w 0x7cc277845a83b7 0xf1c1e5855505f2 0x10540df825305be 0x31c0ed83cf048e)) (q (w 0x15742a7854b040a 0x11fc13f40c78ab2 0x153412285f103b7 0x87e166862a840b) (w 0x5921fcc19d0b69 0x2ac2a2817701ba 0x15441e786570832 0xee220ac2cd0a82))) (q (q (w 0x7cc0d184150562 0xf04236849f07f2 0xcc419d8339088a 0x15242a88399073a) (w 0x10f411982cf05a2 0x11d42f884c5083e 0x68e21f84bb0bb6 0x68c1fcc3670c55)) (q (w 0x68e166827b0ab6 0x70411482310861 0xedc1f5832f0646 0x154c1c582b90496) (w 0x15441b3834f05f6 0xc240f985410a92 0x15542a583b5069a 0x12c423a821f06f2)))) (q (q (q (w 0x139c2ed84d1090e 0xb3c168855b0be2 0x68e10281a30aae 0xfbc1f580c30679) (w 0x134417d83b7040b 0x12dc070821f8be2 0x90c22284630956 0x139c25881f3093a)) (q (w 0xe2423d83ae81c3 0x8b4070855506f2 0x17a417b822b0462 0x15742a485510bb6) (w 0x68c2ad867f0aae 0xbec1a741a38aba 0xd9c1bc855503e6 0x153c0d180c68497))) (q (q (w 0xb9417381be818f 0xf7c12982788347 0xe2421a83ae882b 0x8b407084f50aaa) (w 0x17a417b822b0462 0xe542a485510bb6 0x10d613986208863 0xbdc118822d01c1)) (q (w 0x11ce1e8869881c3 0xcec1cf80bf07d9 0xa36146868e87db 0x65a23dc2d30cfd) (w 0xe7407b85470316 0x13ac21d862b06ce 0x19fc29382cd0466 0x99223dc47b0aba)))))) (q (q (q (q (q (w 0x12de14c8293009e 0x7341c583430645 0x15741bc843089df 0x101c197862e8863) (w 0x134421883d107d6 0x8ac27385f70be2 0xe242ed85e905ee 0x30c1b780aa8863)) (q (w 0x171c1e083eb080e 0x1274070824307a2 0x8c411684310aaa 0x17a426885f705ee) (w 0x15442ed85f109ce 0x155c2ad85410a92 0x4840b840e188f6 0x101e07f8196845b))) (q (q (w 0x13bc06344318316 0xde412583090aa6 0x15741da82af0a96 0x9fa125c55d0c56) (w 0x92c2a68545848a 0x176c27384830962 0x155c07082d3059a 0x73419140e188f6)) (q (w 0x1552125c303071e 0xc0c277447b83e6 0x7840ee83aa8b93 0xebc0f383ac8c43) (w 0x18be2e481d08c4f 0x2c41278465093d 0x6760ce8228849f 0x155a232c38f0b7d)))) (q (q (q (w 0x15522dfc67f0d5e 0xc0c1ae464f88ca 0x106a32bc38f0cab 0x92c0e8465f831a) (w 0x11b40ce81f30aaa 0xe641978339088a 0x9ec2a4855106ce 0x13a42da41d18aa6)) (q (w 0xd741ad81ed0372 0x67423d838f0606 0x156c2a5855303a2 0x155c119827b055e) (w 0x15242a8844508da 0x6741eb84a8833b 0x31c0ea81b10992 0x13ac26884750876))) (q (q (w 0x15442ab85f10bb6 0xb44157855b0a92 0x15642df82d3059e 0x94c1e340c781c2) (w 0xbe42778246833b 0x18bc2aa81f3069e 0x197c169855d06ce 0x149c16684e70962)) (q (w 0x3842ac82d30aba 0x6720e8c5bf018e 0xf5c1f5419d87be 0x92e1eb83ee848f) (w 0x3fc0cdc18b0335 0x13d412581430a8e 0x6fc0ea81b10992 0xde41bf8305033a))))) (q (q (q (q (w 0x15642a485510a96 0x157429382cf05a2 0x31c0e8833f05a6 0x157429382cd0ab6) (w 0x31e07085bf05a6 0x74613e82b10b69 0x15642a9818f0c9d 0x1324123832f0392)) (q (w 0x7440e081c30362 0x176c23f84d108ea 0xb442a485510be2 0xfc20c7c2cf05a6) (w 0x127c1e081d50482 0x7cc1a782f90162 0x15441b383790aaa 0x157416782d10a92))) (q (q (w 0x154c1c5855905a6 0x31c2a6818f0aae 0x13442ad80e10b7e 0x197c27384b10be2) (w 0xb4c2ae8527059a 0x8c425f40e18b7e 0x11d413e82b10452 0x7242f885db08fe)) (q (w 0x1544063854d01c2 0x31e2df82d10a82 0xf22070c0690531 0x824114418f87c2) (w 0x30c12541d18416 0x12ac2658247067a 0x17c426884450782 0xd0c0e083228417)))) (q (q (q (w 0x99c13481bf04fa 0x92e0e182808483 0xe542a485510416 0xabe20185f108fe) (w 0xabc158c26904fd 0x2157c5f108fe 0x118c0e1827d0492 0x616c848f0922)) (q (w 0xabc1da83090482 0x15042a485510a96 0x17c423f85530716 0x9061bf83790806) (w 0xc8c263832f048d 0xbe42a980b1088e 0x92430b821e84fb 0xd3c0e0827d04fe))) (q (q (w 0x6b40d7820903a2 0x100c1bc85550482 0xe2c1ca85410a92 0x17c4268847f0aa6) (w 0xd9c23a84e70962 0x89c1a741ad8bb6 0x8fc33583030aaa 0x139c25885f109a2)) (q (w 0x6be13f81c10ab2 0x70c1e0849f0162 0xe2c2a485510502 0xd9c2f8847f0aa6) (w 0x50c0bb84d48387 0x70c1e885c70812 0x6b42ae82d705aa 0x1a542a680c70ab6))))))) (q (q (q (q (q (q (w 0x6b61b384e70bee 0x8120e1c2130401 0x6ba102c5f109a2 0x2c41408205080a) (w 0xf0410584ab093e 0xe2c1ca8551088a 0x17c423f824b0aa6 0x9f40d7420b8a92)) (q (w 0xb5c10681d10382 0x11fc2a9838b0416 0x176c23a85f109a2 0x11142558204835f) (w 0xb5c1e8824b03a3 0x15440d7862b0aba 0x1534166855b0a92 0x17c423f8695072a))) (q (q (w 0x197c2ae41af835a 0x6b40d782d50a4e 0x38c20441ad859a 0xf040558373073a) (w 0xf441f683eb0672 0x139c2fb85f109a2 0xfaa0d7c4eb0876 0x1192102c399080a)) (q (w 0x6bc2ac82810382 0x11fc2a085490aa2 0x1832105c5530be2 0x374055421f87a2) (w 0xe7410f80b106a2 0x1544105855506d2 0x12c421f85410a92 0x155c275843b09ce)))) (q (q (q (w 0xce41e08331093e 0xb54102832f0676 0x13442a4855105ae 0x8cc275843b0be2) (w 0x66c2a342058aae 0x8340cdc39d01ee 0x50c29380010417 0x8cc2a085490aa2)) (q (w 0x1544000421f8aba 0x1062000c5410a92 0x90629383cf031a 0x11fc10f83ef059a) (w 0x1574275843b0be2 0x19ac11f827e84fb 0x156414083030382 0x134423f838f04fa))) (q (q (w 0x6b410285570be2 0x9f6063855b0a9a 0x8241a783b704fd 0x87c1f78001041a) (w 0x139c25885f108fe 0xb62000c4eb0876 0x82c10fc463091e 0x15440a1820b8a4e)) (q (w 0x1ab2157c55d0a92 0xf1a167c5490aa2 0xbe4168c27f047e 0xb3c1068209069e) (w 0x92c15783ef079e 0x9f42aa80010ab2 0x12c42f8847f0aa6 0x8cc275843b09ce))))) (q (q (q (q (w 0x15340d682050aae 0xa02000c0c70ab6 0x11fc2a680010392 0x17c423f82b10be2) (w 0x11c12640018a9a 0xb7a0d6c3bb0772 0xd72102c2590b92 0x108a0fbc37b03ee)) (q (w 0x18cc2a3424b85e2 0xa6a126c5c70286 0xab40e7827d80ce 0x7e4042845f0c2a) (w 0xb0c16381b9037a 0x156412c82050cca 0xb342ad854b049a 0x31c2a7800105e2))) (q (q (w 0x3fc0cc41bd8a4e 0xbec0e58228840b 0x11dc17a81ad062a 0xcd423185fb08de) (w 0x15242a883d107d6 0x11d42f884d1098a 0x6b616a82d70bb6 0x8a40e0827d0a15)) (q (w 0x9c042861505ea 0x96416182c703da 0x72e29382f1059a 0x8c411981ad03a1) (w 0xb5416b85490aa2 0x6b42a941d187a2 0x156413d855b037a 0x42ed84750396)))) (q (q (q (w 0x155a0d6c0c70a9e 0x15640e881ad035e 0x154416b82d50396 0x153c2ad85410a92) (w 0x11d4000827b018e 0x7c410f41ad8bb6 0xbec1dc834f07a6 0x6fc0ea84ef0aa6)) (q (w 0xc24332823f04a2 0xd9c1bc837f0aaa 0x15242a8854b0c56 0x417882cd0ab6) (w 0x139c25885f1098a 0x31c2a781ad0aba 0xce410541af876a 0x15441f783eb0286))) (q (q (w 0x10ec2f884d10a92 0xb34120855d09d6 0x66a0dec2330aba 0x18ac293814306ce) (w 0x155c11981bd0c46 0x1344166855b035e 0x1574275843b0be2 0x17820cdc0c7035a)) (q (w 0x19c28541ad8712 0x8a40e0829b0cf6 0xb1c0f6802705ea 0x66c2ac82590586) (w 0xbc416685db08ea 0x6063854f0002 0xe641cf820d01c9 0x8241a740c78662)))))) (q (q (q (q (q (w 0x42df40e5841a 0x66e21b84ac8003 0x6be19681e10649 0xd6a0dec08b02e1) (w 0x72e18186550422 0x7460ba811d02e5 0x6b20eac6210525 0x7540d6c1e503d2)) (q (w 0x105a0eac38906f2 0x21c0b941f1877e 0xd6a069c0d30413 0xdc41cc41f183e2) (w 0x73425b420b845e 0x45c09d41cd8376 0xb8416e81be841b 0x110422780ca843f))) (q (q (w 0x50408d813e845f 0x9361c585c48483 0x946150829d037d 0x5213ec34107fd) (w 0x6fa00ac32303be 0xfea14ec2a9054e 0x56c31942a782ae 0x42a385270a16)) (q (w 0xaa60ad81988003 0xabe13982150b75 0xac614c8321027d 0xc8a161c38f060d) (w 0x90c0cf42cf865e 0x90e08b8170833f 0x18e216cc2850785 0x4441e542df8466)))) (q (q (q (w 0x10da190c3dd060b 0x48c20b433581c6 0xcfe26683c6867b 0x10721adc3e5037d) (w 0x16c02b43718242 0xede0dd82ea872b 0x2be19b80af0631 0x6fa19bc21109a5)) (q (w 0x6b61bc81ad086a 0x9921dcc3c10995 0x133c1f543bf84da 0xf7e1bf862a87af) (w 0xff208cc11902e1 0xf9c20c43e587ce 0x86c20b43ed8312 0x7a41f981bf0312))) (q (q (w 0xa9a1f8c2730a96 0xfb41f883ab081e 0x155c216855b0a8e 0xa9e214855d085e) (w 0x106c20c837f06b5 0xd162a583450312 0xd6e0ab83e70801 0x6241f6c3e7082d)) (q (w 0xe9c0ab819287e3 0xa9c1ad818907e2 0x155c216855b0a8e 0xa9e214855d085e) (w 0xfea1adc1890835 0xdfc0df815704ea 0x794157834506b6 0x10b42ad85470a96))))) (q (q (q (q (w 0x10a42ae842f0aae 0x9dc0df41e5854e 0xd140c48215082e 0x79e2a581e7074a) (w 0x55c20084110325 0x7940f383f10752 0x10b42ad8547054e 0x10a42ae842f0aae)) (q (w 0x6241fa841683cb 0xfea0f3c3a10746 0x7940f3815707ce 0x151c2ad85570aba) (w 0x796216842f0852 0x105a0f3c3e10831 0x79400042a787c2 0x6fc10d83aa8003))) (q (q (w 0xd16216855a83cb 0x1a3a1adc3d50b95 0x3340b943a18606 0xe9618183648747) (w 0x172a1d4c0c501e1 0x5ca19dc3390676 0xbe416743f18116 0x9d413683c6859f)) (q (w 0xfd607e80f084eb 0x5ba200c11d0831 0xee412344118222 0xee60c3858e848f) (w 0x12604e80490141 0x6fa20ec3870ca9 0xf741e4443583d2 0x130433644418222)))) (q (q (q (w 0x111e10d863c888b 0x74a1b7c36f0811 0x77e14d829703be 0xbaa0e8c0cd03a1) (w 0x113e20c84170436 0xeea22fc121082d 0x10d41fd446385f6 0xdf422d44358236)) (q (w 0x116c0d4843488b7 0x9d41ec83c9078e 0x116e1ec83c90d02 0x84e1af821306c9) (w 0x21a3c1e9068d 0x11b621184658722 0x11be1e483470d51 0x35400184a70d71))) (q (q (w 0x4c008807888ef 0x34400780b7065a 0xaac088811f08ee 0xd9400a81b907ee) (w 0xa1419f82bf083a 0x6a422d84ed071e 0x9d41e483c700aa 0x7dc21a401188de)) (q (w 0xf0c1c48285067e 0xf1c0d482750022 0x461e486810792 0xd7a00ac42f0d0d) (w 0x50202ac213070e 0xf22109c0b300ca 0xe440784275824e 0xe1610b83848557))))))))) (q (q (q (q (q (q (q (q (w 0x5ba1c3c3030659 0xf221e1c11b0246 0x7cc11443f78c96 0x10d612e81de883b) (w 0x80616586590401 0xcaa22dc0b30281 0x5ec0ca446f871e 0x11ee10d838288ef)) (q (w 0xf0c20c8417019e 0x33c1b2448f824e 0x127e1e785bc8923 0x11ee20b847b0831) (w 0x123e0bd848f0329 0xff2255c0b701e5 0xb221a3c3fb068e 0xcc41cd44ad8112))) (q (q (w 0x130600e807a897f 0x64a263c18507e1 0xe2c1d644c982fe 0xe2c1a443ad8682) (w 0xada1a4c3af0766 0x8ec0df44cb83e6 0x12dc00281d2899b 0xda433944d184ca)) (q (w 0x43400844d5884e 0xb3420d40118792 0x13be013809289d3 0x13d6214842d0b65) (w 0x3ae0ca80eb0845 0x1842293c1210275 0x12ec1cc45418726 0x152e02982968a93)))) (q (q (q (w 0x1a822a6c3930845 0x108a0f0c29303c2 0x5f40ca454f8722 0x174040415b82b6) (w 0xc260d583088aa3 0x7da2a9c1ab0c95 0xe442fe41f78712 0x12061c584808aab)) (q (w 0x18da19bc1a7066d 0x1b422d455b884e 0x105614f841488b7 0xb7a0d0c1a1062d) (w 0x10ac2e842df885e 0x157621285c6862f 0xd6a19dc30d0675 0xc3426b435b861e))) (q (q (w 0xd7c01481fe89af 0x10bc33b41ff86ba 0x105617284148b6b 0x72a2ddc4270415) (w 0xe3c1d041cb871e 0x7c60d481f08743 0x902063c42b018d 0xe3421145bd8166)) (q (w 0x3c606c80f08b7f 0x16922e2c1c90635 0x74c14c45c78392 0x172e02983cc8b93) (w 0x6be19281af0695 0xc9619781c10c1d 0xd7c1ae802901a9 0x66e0cd81f481ab))))) (q (q (q (q (w 0x2820fac34107f5 0x7cc31f435f80ba 0x7cc15c45d183da 0x17ee0f983548bc3) (w 0x4f22fec04b02e1 0x45c13a460d80d2 0x16c41e885ac8c1f 0xaae06782aa8c23)) (q (w 0xfd230bc08b0591 0x4240ba43f5871a 0xd8416183628c43 0x188e08b816e8587) (w 0xbf42a981cf0655 0x18de1c883648c5f 0x4ea165c1ed0595 0x127c2054639816a))) (q (q (w 0x123426d840b856a 0x4ca24fc5db087e 0x60c0b8463d820e 0x9401484a28c7f) (w 0x193e21084aa8c97 0x64c20b83a707f5 0x6fa1d3c18907ce 0x5fc0b746558472)) (q (w 0xe9e0ab83a68cb3 0x3c232fc0bb01e5 0x109c27540f18006 0x63e088818e8cc3) (w 0x198e0318067001d 0xc0ac814f00dd 0xf9c30540038012 0x87404d406f8c9a)))) (q (q (q (w 0x406080803e8ccb 0x19e2335c0f9032d 0x11aa338c1ab0352 0xd9216bc2d705aa) (w 0x43c0b8436583fa 0x189631283508ce7 0xd4233bc02d012d 0x125c0b2467b8c52)) (q (w 0xda433d866082cb 0x19ee00e81be892f 0x98e1e684e304c5 0x102e2fb84870815) (w 0x138e29883b90a2d 0x17fa33fc3dd0d61 0x79a340c11d0236 0x17409641e7831a))) (q (q (w 0x1a160838470825b 0x106200ac3670029 0x138c2bb4687824e 0x186c10d81be89c7) (w 0x55c0ca43af875e 0xebe13983ae8d13 0xca623783090651 0x24604882d30815)) (q (w 0x125a11cc2390999 0x49c19e440b85f6 0xd0c11d83b0867b 0xec61f3847a8477) (w 0xd5627384b106a9 0x48c09d446f85f6 0xb3415b44cd823a 0x82606682088d17)))))) (q (q (q (q (q (w 0x174a34ac2330a05 0x5641fe45d385a6 0xd640e1469787ce 0x60411641c38052) (w 0xd660818470845b 0xc46188830d07d5 0xc8e0d581a50645 0x1362116c22d07f9)) (q (w 0xbc01e44d98222 0x1a7e115803c8d3b 0x13ba351c02f0131 0x262277c2210092) (w 0x1e216ec2dd00be 0x63404d46a580ba 0x1e40f581a28d53 0xb401e46ad80fa))) (q (q (w 0x13be277809c8d5f 0xe7a358c1f30a71 0x8c417b46b38466 0xadc0cf82b48463) (w 0x11260ac8448833f 0xdd6210837b06e9 0x17ba35bc11102e1 0x62423d46bb810e)) (q (w 0x47409483c88d7b 0xa3c142807c8793 0x10bc21485b08d7f 0x1b0e0bd858e8d83) (w 0x11ea362c1890b1d 0x62c0ca46c787c2 0x1ac036830a8d93 0x1b2e19885ce80db)))) (q (q (q (w 0xccc21f84050a91 0x15261198331062e 0xa2e009828b094d 0x1972253c3b909e5) (w 0xdcc2da465d80c2 0x51c22b84430362 0x133c25485cf07aa 0x10fc25d83310416)) (q (w 0x169c3088462828f 0xda434c41b18b5a 0xdce1c783a48417 0x17f211dc38b0475) (w 0xe4c302404d809a 0x110e21584be874b 0x8c2231c42101e5 0xc340cd4231885a))) (q (q (w 0x29e05381048337 0xbda082c4290ba5 0xc44123430d885a 0x12a621384dc848f) (w 0x1682048c4290121 0x110a0d8c5af0362 0x5f41f844438876 0x15140e4859687e3)) (q (w 0x52c31944bf8502 0x407d864889bb 0x16d626e85088b5b 0x6622e9c0f90c91) (w 0x42da815101d6 0x546084813a81d7 0x226ec4dd0a79 0x3b425945b58b7e))))) (q (q (q (q (w 0x154c1fb860f041a 0x412076c671022e 0xa042bb420d87a2 0x2fc22143f780d2) (w 0x51c365866106d2 0x150c2be85870afe 0x42a785730af6 0x3ac2c080eb025e)) (q (w 0x14b404186ba825f 0x5c408a800e828f 0x110e02c8078822b 0x16400e81a30d51) (w 0xe4406883648967 0x47c33b852c86cb 0x184c13f4553823a 0xb1e17182c68bfb))) (q (q (w 0x14b413f85fd047e 0x39406346058aee 0xf1c11a82f905ee 0x71c11f826b048e) (w 0xc4419883f704fe 0x1712063c3b5079e 0x1814063813f015a 0x12ec24a85110806)) (q (w 0x176c241843f099e 0x12942db84e70962 0x1b2c0a183310be2 0x1b2a072c577062e) (w 0x154c0e3c13d0286 0x13e428880e500d2 0x1442072c5ef0afa 0x3ac288814d0cba)))) (q (q (q (w 0x39609780eb01ca 0x144420180c70bf9 0x10fc26784bb092a 0x139c25885db0906) (w 0xcc42f884a50b6e 0x282063c577062e 0x4f408e811f0d5a 0x31c29685110016)) (q (w 0x15e2063c6cb0286 0x8fc09ec57f0bc2 0x70417c829b0c6e 0x4fc056831b0632) (w 0x1b2c28880690286 0x17c424684a5018e 0x2242be83310bb6 0x9c00f80250a5a))) (q (q (w 0x12c0e3857c818f 0x39406385ef00a2 0x31e000812f01d6 0x1602072c05d0131) (w 0x3ac2c280eb018e 0x6ec13685c8818f 0x334000412f84ca 0x4be09781de838f)) (q (w 0x100208ac3a30229 0x1442e542358242 0x22404285ee848f 0x9b617d85fa84d7) (w 0x135a18cc4df05d1 0xf5417b8675040e 0xfbc2e78495090e 0x81e169843f09ce))))))) (q (q (q (q (q (q (w 0xb7401f801d0ca9 0x2c1fa802d0c3a 0x694149431b81fa 0xde40ff43a38352) (w 0x10ac21285b087eb 0x16ac265859c87ef 0x100e24984ca8803 0x135e21284270b5d)) (q (w 0x22a9c1870d11 0x109c201459d81fa 0x160411986688b57 0x16de2bc857f03e6) (w 0x127a2e2c4cb0b31 0x6ec174435986b2 0x100c2bf41bb8372 0x15e432682cd0807))) (q (q (w 0xc0c10d8318893f 0x89415b43198396 0x32c0b345c9890e 0x684235804708a2) (w 0x3f41ba82e904ce 0x7bc11f86a10002 0x5e415b82b50462 0x176c1ac84870bd2)) (q (w 0xed4166827b09ce 0x11e18c834d0376 0xba4065c2770d05 0x1a8400080fd06ea) (w 0x139c24382b5047e 0x161418c81bb059a 0x15ec2b984f9008e 0x12e2023c49f0c9a)))) (q (q (q (w 0x11c2bc41a1842a 0x132c2038500808f 0x139c1ac848702ee 0x86c23441ef859a) (w 0x129c2784267842a 0xd640bb8407069b 0xdd62148047059a 0xbb40c3840709f9)) (q (w 0x85407f803e893f 0x11841e5421d843a 0x11c1ba849e88c3 0xdd62498400808f) (w 0xdd2200c0470b0d 0x812249c4f5059a 0x9dc1e585070236 0xc6413382e904de))) (q (q (w 0x100402381bb0926 0xba410e85068927 0x32e13780ca843b 0x11c2008493043a) (w 0x8762d585c4808f 0x121c10e83330b4d 0xb3426b821d89ce 0xccc2cc4401808e)) (q (w 0x11c16684010927 0x127e19985808803 0x132e02384b9859a 0x65c280c0f90001) (w 0x8fc33e81948b4f 0xb341ac82b502ee 0x132c26b84e7090e 0x15242cb45c5808e))))) (q (q (q (q (w 0x166426b84010632 0x11e2e2859b008e 0xd3c16f81c1059d 0x181c257843b083a) (w 0xda411984db09c2 0x242167c1f30ab6 0x19fc265409188b2 0xfdc2d94047808e)) (q (w 0xbb41dc852287ef 0x16da023c0470996 0xc6432682cd09ca 0x15e432684028803) (w 0xd6632683588807 0x88c2af81310639 0x40c15b82f70c1a 0x50c24385e9094a))) (q (q (w 0x139c2ed85f102ce 0x150c2b9857d040e 0x314326835902f2 0xe241ae836105f2) (w 0x15242c041318b0a 0x19342c281310afa 0x84410d82cd0263 0x100c2bc8273055a)) (q (w 0x9cc17481bb059a 0xeba103c401008e 0xa9428842238712 0x81e0238207063b) (w 0x7be103842903dd 0x7bc10ec4290439 0x3fc1a441ef859a 0x7bc199859909fa)))) (q (q (q (w 0x86c10a81bb059a 0x81c023827305d2 0xb342da821c83df 0x11c0f782a50a32) (w 0xbdc2e484e683df 0x11a424985db0bd2 0xccc28e420789ea 0xb3415285b5043b)) (q (w 0x85410d8319040e 0x11c13981bb05d2 0x13e20f7c1ef059a 0x16dc1d7820781fa) (w 0x13d41578421059a 0xd6602381ef0002 0xd6418c81310af1 0xbb416682ad0772))) (q (q (w 0xba410d81bb066e 0xf1a098c04704e6 0x9341d582fd07e6 0x9cc174821b043a) (w 0xb342108285055e 0x11c0f78131054a 0x11c18e813083df 0xab607d8000849b)) (q (w 0x7bc126821d0446 0xb341578131054a 0x11a42d84131808e 0x13d41ba83190666) (w 0x4c40dd82af059a 0x11c13982e90436 0x7bc152852283df 0x8ea023c0470262)))))) (q (q (q (q (q (w 0x634363413181fa 0x13e4000852d0262 0x108407e862683df 0x164031807a8447) (w 0x8fc1f083c68477 0xbf42738487056a 0x11c16681a303de 0x7be2bc852d0c16)) (q (w 0xc0c10d819d05d5 0x6e41db419d8396 0x99c13782ea849b 0xde40e5824d0d42) (w 0xc76199853a8397 0x11c0f782cd0396 0x7540c681f08397 0xb9c1bc8389037e))) (q (q (w 0x7bc0e584b905ca 0xde411141cb808e 0xb940df8001093e 0x72c27c852d05ce) (w 0x72e02382cd03de 0x14420eac42f0b01 0x72e02381cb0d2e 0x14220f7c2ad0341)) (q (w 0x7c60e580470d8a 0x13c2111c0fb032d 0x62c1dc83378cd6 0x72c0f88001008e) (w 0x9340ce82668397 0xb9c2e08510833b 0x7c629681cb008e 0x8fc2038413078d)))) (q (q (q (w 0x139c24382b509e6 0x7c427282fd059a 0x9362df8345008e 0x108400080fb075d) (w 0xbac10a81f1049a 0xb3418e81cb04e6 0x99e20384f0849b 0x16d421082ad0c35)) (q (w 0x93402381f10346 0xb9c2e0821d0396 0x11c0e582cd049a 0xbac0ce831c83e3) (w 0x72c1398047059a 0x170410e419d83e2 0x7c40ce82e7035a 0x6760e58047059a))) (q (q (w 0x170428c41ad8a66 0x11c0e581ad05ce 0x474300419d833a 0xf64227848105fa) (w 0xbac10d8215008e 0x6b60e5819d04e6 0x75417b82330a39 0x58c2e182b483e3)) (q (w 0x1254242849b087a 0x8fc35882b282c7 0x42a682fd078e 0x6b40f88495090a) (w 0x72c0ce83d9054a 0x7c20d6c2cd008e 0xf1c0b182fd0902 0x85415281ad050a))))) (q (q (q (q (w 0x113c0bb82eb0436 0x72c0ce83d904e6 0x1af20d6c2cd008e 0x11c1ec81ad074e) (w 0xa9428c41ad833a 0x72c0ce81ad049b 0x67415080470346 0xb641e541ad8396)) (q (w 0x7c2156c3d9023a 0xa941ec82ad02c6 0x113c126818902ee 0x11c0d683d904e6) (w 0x68c0e5819d059a 0x11c0e5819d0542 0x6d40db82e8808f 0x11e338804682c7))) (q (q (w 0x127425883cf0889 0x6760f984e70416 0x4620d6c4d707ed 0x11c2b141198412) (w 0x7c6041800e8397 0x60408c424d810e 0x13e407e84ab049a 0x4176838b0396)) (q (w 0xba410a8446849b 0xbf426f838d0376 0x13da150c001049a 0x11c17481a101fa) (w 0xe3412682fd09be 0xa8412682fd0882 0x1a041e5424d8002 0x684174826f04ee)))) (q (q (q (w 0x407d838d0343 0x17a4186424d849a 0x18ba150c233096a 0xc2a156c0b70696) (w 0x82408c82b38106 0xab62b18181055a 0x1534156828d0cf1 0x9340dd80010726)) (q (w 0x322146c04705da 0x15fa064c4a108a2 0xbe40b780c50916 0xc8411f83c50302) (w 0xcb20b7c563059a 0xab61c981cf016e 0x46610481f10231 0x11c2b1816f0881))) (q (q (w 0xaca0b7c2ed051a 0x5bc2bc41f1810e 0x2c406f80c882df 0xb3c150866d06a6) (w 0x15b42b781f306d2 0xed4166856b0ae2 0xcaa058c3930626 0x4640e780b70696)) (q (w 0x41c980b102fa 0x5bc023824d0376 0x934166849305da 0x5dc33584f68163) (w 0x15b40008393059e 0x1a22064c56b0ae2 0xb3406481bb82fa 0x3240dd85668193)))))))) (q (q (q (q (q (q (q (w 0xbb4023816f0162 0x6b417740b1849a 0x19e411f824d059a 0xb3424980b105fa) (w 0xb340ce40c9849a 0x15c42b684270ad6 0xbf412680470882 0xcca058c0c90162)) (q (w 0x2c41268599059a 0x72c07d81a08163 0x15a2064c0b10722 0x3242b683190a92) (w 0x15c42b784250162 0x1552064c001008e 0xc120b7c21b0422 0x5bc174826f04ee))) (q (q (w 0x32600080c90162 0xc820cec46d0161 0x40b782e904de 0x11c05880c90ac6) (w 0xba412880ca8163 0xccc2b640cb8192 0x11c16680cb03de 0x6ec058819d0842)) (q (w 0x2c606482ed0162 0x13da064c0470a55 0x11c064818b0b4e 0x1b1a023c0b10396) (w 0x2dc156862f0686 0x32600081850232 0x68c06482fd031d 0x326023852d0162)))) (q (q (q (w 0x40c280cf0821 0x2c429680470192 0x65c07d84d88193 0x3240bf86c702fe) (w 0x1962065c0b1008e 0x32c00080cf0222 0x11e06480470162 0x188a058c2850bc9)) (q (w 0x1b22064c243004a 0xbac21683ef0286 0xf3c1ec85930aea 0x6dc0da8163078e) (w 0x11e02381ab0352 0x32e0a7852707f9 0x18820b1c2cd0ab5 0xe2c337416f8116))) (q (q (w 0x6762168256831f 0x141434d80f90ab1 0x2820d0c5830a3e 0x85c1614037806e) (w 0x28403b803c835b 0x58e0bb8162836f 0x182a0ddc0b50659 0x14b20e5c64d07da)) (q (w 0x72e0e5864d031a 0x73e30581590a21 0x73c1fe829d0a21 0x15d41bf860b00de) (w 0x1be32681cb03aa 0xc8a0e5c3e70ccd 0x16220e7c3410716 0x134413041d58746))))) (q (q (q (q (w 0x846241828283df 0x86e094811d0795 0x102121c17d0cd5 0x1914275424d8032) (w 0xda4213868c84a3 0x98611984a884af 0x176a090c12108f5 0x7cc128426f88ea)) (q (w 0x9140ed848884a3 0xa0e355857c83b7 0x1942146c26f07b5 0x164408a42a18212) (w 0x119a08ac2a10166 0xa8629d8083010e 0x50208ac0b3022a 0x1472084c1150212))) (q (q (w 0x4ee09d8115829a 0x5d409d80b30541 0x108407585808277 0x42409d813901ea) (w 0x3d608a815081d7 0x2cc23380610a39 0x3ac08480cd01ea 0x3ae03784e6819b)) (q (w 0x134a07ac10702cd 0x42603c807d03d6 0x124208ac2af075d 0xe4c30a41398722) (w 0x50615e82f28277 0x3aa0a8c1770209 0x3342ab4167890e 0x5d610781ac819b)))) (q (q (q (w 0xefc1fe827104c9 0x7ae01d84f8835b 0x92e210824b008d 0x137c1e382bb067d) (w 0xa8607c84f284e3 0x140c1988695073d 0x186427f84eb0876 0x3e407d80f709ba)) (q (w 0x6540948377068e 0x40a585ad0332 0x75c0ec83988297 0x76625e839a83af) (w 0x3c18581a90cb5 0xb1c296404d809a 0x6f60c281bc855b 0x1972138c24b04e1))) (q (q (w 0x32402642b3829a 0x3261d186a0809b 0x8ba0f0c3a303c1 0x109c105422f814a) (w 0xaf621785488417 0xfd2161c42b0d95 0x109423942c78712 0xb66044831a859f)) (q (w 0x63e1d68385031d 0xba601785c100f5 0x14b2175c17906dd 0x7c05042ed8136) (w 0xbb400fc093011e 0xbb604e852c811f 0x8ea182c0630885 0x244287430d8b82)))))) (q (q (q (q (q (w 0x5461e781508633 0x464050801905d1 0x174000824b0302 0x8d405881ca8233) (w 0x18240c940b18496 0x2c433f82850436 0x16ca058c42f0852 0x55c05841cb8c5a)) (q (w 0x10b4214824b0396 0xf741f085b28163 0x2c6214842d0162 0x18b400085d30a0d) (w 0x4a40ca41cb8496 0x8720e5c1cb024e 0xc6210ec2d3080e 0x139c10e817702f6))) (q (q (w 0x2c417884f10a32 0x174c27940b18396 0x2c40e5c0010772 0x1e414480808163) (w 0xa14147807e8103 0x204095811f0796 0x15e03180568103 0x26a095c0b10a59)) (q (w 0x474089801f803e 0x92c0958111023e 0x19ec040411f85e2 0x2841f18127005e) (w 0x13e408f821b0796 0x2c4288867100ba 0x7a040c24b0256 0x1afc08c811f8246)))) (q (q (q (w 0x19c4040828f04ba 0x4ac27c851100ba 0x20612582f10162 0x3a058c0b30001) (w 0x2ce0a682b30bb2 0x46613982af03c9 0x42095c2330b01 0x190c007401187ba)) (q (w 0x7960cb8510829b 0x794288817d0a11 0x79407c851083cb 0xe2c08c827c83cb) (w 0x54c15841198682 0xbec355421d80d2 0x49403d42358392 0x49c320407b80fe))) (q (q (w 0x92e251804680ff 0x97600280810869 0x17ba123c303048d 0xe1a139c06300ce) (w 0x5ec35b427d871e 0xa260bd8410850b 0x76e12281db0569 0xb3a147c2d30339)) (q (w 0x120c13f42b185a6 0x14c02786528567 0x45e08b865b04c6 0x16f2131c0b7035d) (w 0xe5c16742e980ca 0xc6621f849505ee 0x10dc23b81790a55 0x14d41cb84090a5a))))) (q (q (q (q (w 0x5e606181430a4a 0xcec20483350739 0x30c19c82d702f2 0x14bc292853507d6) (w 0x133c25d82d507a2 0x30e215843f09b6 0x14f4061855d0a79 0x10fc18c83d68187)) (q (w 0x14f41e8842b0186 0x5e61c981ba8187 0x3ec02a8289060d 0x15606783910556) (w 0xd420bdc17b0bfd 0xc02052c0a50152 0x5dc2ea40a98116 0xa2617186168377))) (q (q (w 0x1442076c0ed0845 0x150406885ef00c2 0x1612030c5f50296 0xca4197814f0b9e) (w 0x50c030801304fa 0x52c03785f50c72 0x52c2a3810b016a 0xe4c05a8575029a)) (q (w 0x52c2a3851105d2 0x2d414580ca8027 0x151c009830902f2 0x81c0d740618296) (w 0x2d4079824100c2 0x151c00983090726 0xc9414040138296 0x32e0a584f880c3)))) (q (q (q (w 0xa4325824b011d 0x1b40268541004a 0x17d4266845b00d6 0x53c05a81af024a) (w 0xe4c009810d0c72 0x32c0a5854701fa 0x173c24180608053 0x161401485770bb6)) (q (w 0x43431c8143029e 0x4c0a5854700de 0x4e0a58547074a 0x314164816302e5) (w 0xda4336835103da 0x1361e882568053 0xada030c26f0839 0x1472035c22905ea))) (q (q (w 0x10b42178521074e 0x62c34386c880db 0x49c0ca408f85c6 0x14440c38511016b) (w 0x3ce12c84608197 0x42e0c880f90a15 0x684291855d0286 0x14840798511011e)) (q (w 0x144434485110196 0x14242788511030e 0x10a403685228197 0x24604881a080db) (w 0x5dc0c586850a46 0x32c28c84e7066e 0x52c036850d0a12 0x1a7a079c50b0a22))))))) (q (q (q (q (q (q (w 0x254323839d0036 0x34c04183670346 0x3dc30f833d0c6a 0x65c05a847b0a3a) (w 0x14242788407032a 0x11ea00dc06d0a2a 0x69c09c406d824e 0x3ec24740958356)) (q (w 0x187c0a0807e816b 0xf0c067806d0b7e 0x40bf80b50326 0x34e13a81a0816b) (w 0x1632092c3cd0341 0x10bc2c841398646 0x53611f82b28283 0x10640f4837d09a5))) (q (q (w 0x6241f383fb082e 0x5220a7c06f02ae 0x88c037414988ae 0xec20b1c6190002) (w 0x5ce0378163074e 0x64e037815702c5 0x5cc0b1814f07c9 0x58c1d381930282)) (q (w 0x506037818900de 0x504360414f89ea 0x53c0ab81988283 0x504000806f01f6) (w 0x68207dc41f00df 0x794278414184ba 0x14b40c0812c829f 0x446088815907ba)))) (q (q (q (w 0x444154815b0541 0x1422088c001029e 0x53e288812d8aa6 0x56e0a784a709f1) (w 0x7620b1c0f90551 0x15fc2c3858106d2 0xf741fd832f00de 0x58c07b80fd02b2)) (q (w 0x5ce000814f02b6 0x17c423f83dd05a1 0x63e037818f05fa 0x66a0c9c4210751) (w 0x1a44060831503ae 0x82c17a84a909aa 0xbe416883cf05d6 0x17dc25d8193092e))) (q (q (w 0xda4075843f0906 0x158c0c785810bb6 0x5cc2bf85430b0e 0x44404084e307d2) (w 0x40a7815b02c6 0x1bc2eb40c180de 0x30e061853a8223 0x6820a7c2830b01)) (q (w 0xc0c008415b8c06 0x58e12c81a08023 0x682086c10d0341 0xf740d041138226) (w 0x63e1f081a082e7 0x6820c9c3cb0341 0xed4132419b8606 0x6be03783ea8357))))) (q (q (q (q (w 0x6820ebc2530341 0x1bc1ce41d984be 0x7a6037839883cb 0xe6a103c06f0819) (w 0x1bc17b420b80de 0x8a61da83068447 0x1772120c6790341 0x1bc348425380de)) (q (w 0x9661da84b684af 0xfba12ec06f087d 0x10540d0425f80de 0x9be03785f084cb) (w 0x176a13ac06f09cd 0x1bc275427d80de 0xa0e037849c8503 0x732145c6570341))) (q (q (w 0xe840d041cd876a 0xaa622081a08543 0x11c2155c6710341 0xdcc0d042b380de) (w 0xb46037846e8593 0x59216ac06f0621 0xf240d0416580de 0xba6037868485af)) (q (w 0x6c2175c6c70341 0x1bc2e741b1876a 0x31e03780c685ef 0x682097c3b5025d) (w 0x1adc0d04047808e 0xbbe03782ee8603 0x3d20f7c3b503dd 0x1bc34940f580de)))) (q (q (q (w 0xc1e03783548607 0x682128c06f04a1 0x1bc146421b8436 0x9c613881a0851b) (w 0x5d20d6c3b50359 0xed41df4175876a 0x92e12581a08613 0x6820f3c1e70341)) (q (w 0x1bc35940818102 0xa1614281a08623 0x682123c2470341 0x3b40d04117822e) (w 0x186037806081db 0x682037c2a70341 0x3040d042a78892 0xc5635381a08183))) (q (q (w 0x9d2008c0110341 0x41c12941a1890e 0x124049809c8633 0x17a4118819e8093) (w 0x9ba049c27d091a 0x157204ec54508fe 0x62c2c7419f8286 0x157c1dc85288463)) (q (w 0xc7608181928637 0x1432138c19b04e1 0xbe4312431b8636 0x17ba190c263016e) (w 0xc96003800b001a 0x17ba194c34d09f1 0x138a19ac0070016 0xcf40378305013a)))))) (q (q (q (q (q (w 0x15fa037c18d003a 0x3418642838506 0x9140898192860b 0xde42078283047e) (w 0xb8c2bc82cd00de 0x68c00e830509c6 0xb9c28884f9001a 0x340aa810880df)) (q (w 0x16404b804b0213 0x62c21884f10062 0x12e00482e700de 0x8e40df801d0085) (w 0x76c0c9404381fe 0x11f4031804f0a62 0x13e004800d000a 0x14cc027805b0211))) (q (q (w 0xcc021827705b6 0xce004800d059a 0x6e41bf82150691 0x1422021c0ff074e) (w 0x14b427980430066 0x1a6c28440338096 0x10e29684f301fe 0x62c133404b8462)) (q (w 0x102025c04b0086 0x167427c8511003a 0x6fc27c823909f2 0xb941738033066a) (w 0x2019c04b0086 0x1424288818b066e 0x104362852c8083 0x10e1e7831c8083)))) (q (q (q (w 0x10840d9834b0271 0x13e108827c8097 0x8e01180270131 0x14b2013c23f009d) (w 0x1c435740238046 0x76410d809a809f 0xee4289405b810a 0x1ae2037c52f0ae6)) (q (w 0x8404b40ff871e 0x6043394021804a 0x44e0c083008213 0xe5209cc08105e5) (w 0x204276418b84aa 0x3c0ec82408103 0x66c131804b06ca 0x1602025c4210626))) (q (q (w 0x1bc21941db81f2 0x8c603783c08423 0xd6a120c06f08d5 0x1bc053424580de) (w 0x97c021825280df 0x29e1c982628087 0x157a0f1c1e30079 0x101a12ac56305d2)) (q (w 0x161a102c2050246 0x97e29f85230772 0x76a131c05d012d 0x63401b41db81fa) (w 0xb42f740378a5a 0x14b4288803f049a 0x33c07f424d89f2 0x99e1b4825081ff))))) (w 0x3d213bc2ab001d 0x141c565018a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,136901614035083),(8,136904970133618),(9,1892535),(10,202326045237352),(13,13577943155071444803736),(15,66498963705999737037684882),(16,846770748727132299),(17,990903531337842827),(19,14160683078),(20,63145672581771598898732953907856498786),(21,7453250304037310570635),(25,16980517085),(27,76472675599375614619058321),(32,2072732),(33,945822449852153911),(35,121510666362994),(36,66498963705999737037619338),(37,614090803705735662868104601714),(38,4612231017211802509372),(39,62869935586733627999920267),(42,9298217485518836818095),(43,64987511238522682488291475),(45,8117553767072192946290),(48,58829979648070),(53,1558429095619543110),(54,1139542662825083065),(55,3689614557359917858856),(61,118757524684936),(63,16980345017),(64,129208120172658),(71,139102919336093),(72,15385147570105457541179),(73,4464630034776615247906),(74,129205704024239),(78,7718264919),(81,161635054714919),(82,199018853261347),(83,9150666051479267565703),(84,986394433817034909),(85,1819509227992186914),(87,13208413748962376736809),(88,12282290311),(89,873798944769122442),(90,139102583791803),(96,1135044011000324210),(97,1117024659453223027),(99,9150666050929243381894),(100,8486502191785355919560),(101,14698602648),(102,131953946189936),(105,124257230536818),(106,8781713157805590397102),(112,8191327264457341984921),(114,990878240020308108),(117,3408064),(118,999901933895802994),(120,8781704123664945242247),(121,14429651003),(122,63225878470698),(125,432),(127,581901642269031610896916766854),(128,8855374009667872235660),(130,68727262109756),(132,102814874550419),(133,869298094524792977),(134,12282388594),(136,62129386946608),(137,102814874550386),(138,8892402621749917139120),(139,8338910223695779127410),(140,9187564043225978699970),(143,66498963696991988027130002),(144,1139542662825083059),(146,124258908258418),(149,16107700305),(150,16711688344),(151,569519521498012310903213572211),(152,1085494517279613073),(156,14967062642),(157,1076487314333581446),(158,1558374128561946706),(160,1035946121862733938),(163,105565666893958),(164,219910379085864),(165,1581239),(166,28791431255),(167,108207716328598167253434438),(168,134702859001947),(173,1062978720179241074),(177,120410953375858),(178,4027015210),(179,2842816),(183,986391135013650589),(185,16712114290),(186,1058460825155879027),(188,1040455772025577647),(189,1085473625619234991),(197,64987621918987124745617555),(199,16980549746),(201,134154512908402),(205,129208120270962),(206,8120926288),(207,101713215168627),(208,347),(209,1139532215182966941),(213,981901281160478835),(214,9187460449436949430387),(215,206716307144808),(216,7505115550093174195750185911320626),(219,544759209185973712303393218700),(221,12952510521),(222,1139531114798792861),(225,15906463915),(227,12550758539),(229,1581209),(230,69823657419017042332819571),(231,136905372786883),(232,102816082509963),(233,126457260597382),(234,122060287795286),(235,118211795902578),(236,120410684416114),(237,97318524297328),(239,8486502191235264069766),(240,8597218688323234226386),(241,936859236767506572),(242,1657386792527724592),(243,139102986150002),(244,1657386792527921232),(245,105564928573576),(247,569519521498016848592064020595),(248,1022419930287661190),(250,1121530463808970936),(251,1085496717980950733),(255,8781713157805590659276),(256,8634076146023963771018),(257,128657491845258),(258,16174817425),(259,1711436585126035516),(260,846779546028187787),(261,1657386792527921200),(262,563016481593057340),(264,27179368466),(265,824256600088977543),(269,14094409842),(270,616564568016507608981965299865),(271,995415927595483293),(273,23623073872),(276,15436898419),(278,9187451429043555246234),(279,477436539035803688),(280,1824012830304206920),(282,108203325485551235583762519),(284,1085484072456175761),(285,7969961800084342595720),(288,1837523629186318408),(289,869297544165040273),(290,309521584144435491191459741730),(291,1058472916428152946),(293,995413728706117746),(294,114362095632530),(295,34458149440711615975153682),(296,59380809293866),(297,3758546994),(298,864793395251273788),(299,712774),(300,67103426741923787801411699),(302,413),(303,2064508),(304,68727060914224),(305,846763051944452236),(306,9335020892325443477618),(307,563012083009675306),(309,986393882047766662),(310,13355960682153648021546),(311,420),(312,9003069580891253350514),(313,968379483269816458),(314,416),(315,80273610948722),(316,73752592536779443454320793),(318,428),(320,424),(321,56221360056154886182428727),(322,106115422699634),(324,9335052420824390131869),(325,1062978720179503218),(326,481941791085092944),(327,68727597654096),(328,73752592532275843088703636),(334,1121515617918664857),(336,74962256311735308865028210),(339,136903694426226),(340,136904365793394),(341,1597554),(342,9335052420824927043738),(343,121510599205058),(344,563016481593196635),(345,4027015218),(350,68727597834343),(353,66528037625912),(355,9335137998015014060236),(356,1058472919582457970),(357,999919527893614667),(359,563016481593196636),(360,517972787932512298),(362,25233924197),(363,15168151666),(364,72845861093901949281116299),(366,8080633257327412322444),(367,1657393389933256808),(372,63225945612343),(373,1139542662825082994),(374,990897483755503756),(375,6174761042),(379,8121024568),(382,15705358563),(383,999917329071677587),(385,843863),(387,58830449360938),(388,981904029939548275),(389,124804368777350),(392,202317723664432),(394,129208120131698),(395,66528239034471),(396,63225878478903),(397,1490998),(400,7342846367325721109569821410689131),(401,130857454854339),(402,1597632),(404,144),(409,925788),(410,13087801490),(411,106115489980568),(427,614085362801592058547415859383),(431,990895282651865228),(434,1058470171944280203),(440,1139540462862303411),(472,1139547611030438076),(476,12953297049),(481,12550873258),(495,139104395952333),(504,986394433816969373),(508,16980344941),(511,16712007896),(517,4612203994514123972650),(539,1842027226129039394),(540,3449143),(542,3547451),(549,3285287),(553,707150362641645626),(554,3547447),(558,1035908187906162790),(559,139104060145843),(561,122607359090854),(562,1958123),(563,1080944184179867760),(570,3514703),(571,12953542840),(572,1053922586415644778),(577,3514711),(582,3514715),(588,119311240405195),(591,16107700316),(594,3449191),(595,12953264272),(596,563012083009585200),(598,8191345281055142944907),(600,3416427),(601,626456298573625006223850086537),(607,1540357531028578391),(608,7969898747490334834833),(609,3416435),(610,3449203),(611,1139531114798727325),(612,1139516821147680944),(625,1753174),(628,139104060145757),(631,4787193425973211725245750300614796),(640,12953460881),(677,8191327264454456033427),(678,15503966383),(679,15772401839),(680,972878685119127688),(686,68727597850680),(718,16174686353),(723,12953550993),(725,563012083009683547),(732,196819561537571),(733,1657393389933232205),(735,16175055023),(736,977399330331181209),(739,1135033558256771143),(742,3481959),(744,8781713134162331525195),(745,12953444497),(751,999917328803635350),(752,190222692999250),(753,1121523864993988761),(755,9335137999664885547210),(756,3514721),(757,981864992377716826),(758,1134987379708313724),(759,105562915291270),(761,819735405792378934),(762,1040432131183337622),(763,3416445),(764,1121530462063755417),(779,8191345281055143190685),(783,12550873242),(788,3481963),(789,16980476124),(792,122060489121946),(795,1058470170803429546),(797,1071953480082743435),(798,1396179110363332663),(799,139100771729562),(807,1040454121281675399),(812,1139516821147631786),(814,101167351931027),(815,8781686107067412504710),(817,968380582781444234),(818,7564011833272860573837),(826,190223900958794),(837,190230343409738),(839,74962256325246109491986630),(846,936861432972189832),(849,8117490716677812420753),(850,828748653367836808),(853,13208413754460270772294),(855,936835043887767688),(858,71939757254709658328088714),(860,71939609680754869359984774),(865,12953542809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2441957,get4 s2441957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2441957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5e406d838f0d69 0x69418582830ac2 0x36e13b800f034e 0x3c0d281790001) (w 0x3fc1d841798616 0x73e0c181a5039e 0x179c05c834b064d 0x1a3a05cc0cf071e)) (q (w 0xd9c12840cf8616 0x944019862a84a3 0xe4c23c80c5019e 0x5e40e780b901ae) (w 0x3c0d981a5034e 0x57422980db0616 0x17ba067c0db0c7e 0x1a3c2df82f1016a))) (q (q (w 0xe4c0d281b30616 0x18fc067808d02bb 0x5e40e780b901ae 0x3c0d981a5034e) (w 0x117a046c0db0616 0x5742f580c504a2 0x2e423c80d7011a 0x6cc1858183039e)) (q (w 0x5e400781a7034a 0x5ec2ba408d81b6 0xb7c09a85910286 0x97413784bb0872) (w 0xcb423c832f015a 0xc2c07f86b90646 0x17cc06d800f034a 0x4ec04685ed02f2)))) (q (q (q (w 0x11e41338466811b 0x17ac0008095071a 0x15d2056c4210c62 0xe0c20d8047016a) (w 0x5a40da80950b7e 0x2b42ca84210c62 0x6a4062812502da 0x2b6000800f0616)) (q (w 0x162c318808b0081 0x102c183859503e6 0xe3423c846705f6 0x3140568001012a) (w 0x1084046845d001e 0x1041c880d88083 0x3e432f40418002 0x23402083350296))) (q (q (w 0x3c27d800f0002 0x2360bb82e88083 0x1b0c087814702e1 0x39c0f54005800a) (w 0xa1c2e08017005e 0x6403c807b0786 0x17bc19a805d00ce 0x419486c30a5a)) (q (w 0x1b0c2964005800a 0x1600080050412 0x5e0cb80f9094d 0x1e6033801900f5) (w 0x8400f85d10d15 0x13a412f40218012 0x3142e88675056e 0x84059831b01ea))))) (q (q (q (q (w 0x12ec24681e506ce 0x8cc2ba825d04fa 0x3dc07e858100ba 0xbc42bc81390842) (w 0x5c2b184f90a5a 0x1f2010c0050002 0x97c017807f0b82 0x1416682d30092)) (q (w 0x17427c82f10af2 0x5c13985750a5a 0x9e40df407b8002 0x170403e84c1024e) (w 0x7c04d802f00a6 0x13e400282f10092 0x9cc2ba852d00ba 0x97a002c001002e))) (q (q (w 0x5640d185850aba 0x13e403e84c10286 0x15d4139852d00ba 0x400b82f10272) (w 0x45424f4049800a 0x15d403d80050092 0x8400080170842 0x7402f81be800b)) (q (w 0x7ac04b82ed042a 0x24016863b049a 0x13e401080050016 0x421080170a5a) (w 0xb4c0c68586800b 0xb431d80e48017 0x161200bc52d09f2 0x48c2fc825f041a)))) (q (q (q (w 0x15e40bb8129031a 0x4e400281cb0a5a 0xba4287400585e2 0xcdc12181770043) (w 0x13c417885090272 0x14288814b0636 0x6ec12940058002 0x42a024c10705d2)) (q (w 0x1424278807b830e 0x32c023807e812b 0x46c0c9407f812a 0x8fc17740ad824e) (w 0x148c1698095015a 0x1fe065851900fe 0x860bb817d0041 0x8427885010321))) (q (q (w 0x2560a5831b0a12 0x157425d801b0a45 0x50c079850f04ba 0x148403f8021012a) (w 0x52c18d8509025a 0x86061853e8037 0x1fe2808187032d 0x9d40b180910a65)) (q (w 0x14fc29580210326 0x4a408e85f902ee 0x81400d81550312 0x6c0aa819500fe) (w 0x129c00d815508ee 0x1fe288801b8036 0x6c03f807909f1 0x13e400c869c80f3)))))) (q (q (q (q (q (w 0x1c00d85c10a5a 0x24600d851100f2 0x144204ac01b09f1 0x6600d80950032) (w 0x48c29686a50a21 0x6c28880670032 0xabc2e0821906be 0x244288852d00f2)) (q (w 0xb12003c01b000e 0x66002825b010a 0x1400c84ad0bdd 0x6600d852d000e) (w 0x3140b0817704c5 0x41c07d843d0056 0x1c2f7802d0ac6 0x6c27c85110a5a))) (q (q (w 0x1a42ef803c8057 0xb4002802b0636 0x144419a821f003a 0x22400c824b09f2) (w 0x6c29680070bde 0x87c2e084c08057 0x34033c06300b2 0x144400c82e10056)) (q (w 0x6600d84f90a5a 0x96c04282ad04bd 0xae00d852d000a 0x17bc171805d0045) (w 0x1444003802b0b0e 0xae00c801b0a5a 0x8e407b84a90b01 0x7401e803b0456)))) (q (q (q (w 0x7e416e857f037e 0x14b4288802d03fa 0x1e60d3801b09f2 0x26a033c2e100cd) (w 0x96c02b8067023a 0x1c03c85ef00b2 0x6c27c852d0a22 0x64015826b034e)) (q (w 0x66003801b0a5a 0xae11d80530965 0xa4a02bc0610afd 0x382033c00503ae) (w 0xc2a84079800a 0x56c2bf40038072 0xae407781f30176 0x8f404c8217004a))) (q (q (w 0xc01d801d00e2 0x13e4296802d0a22 0x8542a580988007 0x8ec2608035037e) (w 0xd602c8063000a 0x15a01cc01304a9 0x7040e98039048e 0x642bc822b000e)) (q (w 0x2840bb80990546 0xc942e08219055e 0x6c296851100b2 0x86404c80530536) (w 0x16401a85c1055e 0x14b4288800500c6 0xd600d832509f2 0x5dc01cc05d003d))))) (q (q (q (q (w 0x14184835704aa 0xa9415180190a5a 0x144201dc01b0a22 0x4f201cc52d0072) (w 0x1ba042c2a102ce 0x59408880bf01ba 0xcc4161831b0566 0x1be2c2857d018e)) (q (w 0xb4c2c3803703d5 0xa6c03a80730666 0x5dc0378085047e 0x8ac002803b0072) (w 0x642bd85790ac6 0x17bc01682390b02 0x13e42968007006a 0x144415282af0546))) (q (q (w 0x15a01bc01b064a 0xee2bc80398516 0x15fc00080d102e9 0x7040e9803b00c2) (w 0x12642e08217006e 0x15e4288822b0546 0xd42f783250032 0x4da01bc01b000e)) (q (w 0x18422a822f017a 0x3d418c80df01f6 0x1a418d8255020e 0x15ec00281ab052e) (w 0x85c01c801b0032 0x7740e981bf041e 0x158c288822b0382 0xd419280190af2)))) (q (q (q (w 0xe601b801b000e 0x66c06881ed0c6d 0x123409e82b90002 0x17bc00c857904fa) (w 0x8fc00d8007006a 0xe400280370526 0x161417c814e8077 0x7b411380030c6e)) (q (w 0x4f415c800101a2 0x9f4137848d094a 0xa64149823f0076 0x642bc8005008e) (w 0x17bc19284f90472 0xe403c8007006a 0x96400d8511006e 0x6400280370072))) (q (q (w 0x17a416682228007 0xa5c0348254806b 0x144400282b5047e 0x7c0bb800b0036) (w 0x6c29680190af2 0x2c01a827c8017 0xa7c00282ff0342 0x6c296851100be)) (q (w 0x161c0a882788017 0x9940eb82ff003e 0xa7c02f800b008e 0x144429685790006) (w 0x8ac00c801b000a 0xeec0af81048007 0x12c42bf82fb04da 0x16141e880eb0986))))))) (q (q (q (q (q (q (w 0x3f406a400b8036 0xcbc2c083b30712 0x8a400181af062e 0x2c1b383d109f2) (w 0x133c2c385850562 0x642bc857d04ba 0x902005c01b0ac6 0x2bc1dd83d3086e)) (q (w 0x71403c831b020e 0xdac1b686ab0382 0x129419885b905f6 0xa5201ac30f04de) (w 0x17bc33181d30056 0xd740ff81fb0372 0x13e42968007000a 0xd3a015c01b064a))) (q (q (w 0xd617d81f3006a 0x15fc23280150055 0x15e41148331006a 0x12c412e84bb0b0a) (w 0x2c2be80eb0986 0x6403f801b0ac6 0xd3a00ac01b0b02 0x15fc17d81f307f2)) (q (w 0x8a401983df058e 0x15f407584b10af2 0xd9c0c684ee8057 0x15fc17d81f3069e) (w 0x14b427c802f0af2 0xcc1be862a8067 0x5415185c10346 0x3ac258800b0056)))) (q (q (q (w 0x6c29683250afa 0x2e03f80030032 0x160200ac0630281 0xdf41bd8587057a) (w 0xae2c281fb0442 0x170401585e10afd 0x15f413e848d064a 0xae00d84f9005a)) (q (w 0xac14c81e303a5 0xc00281df047e 0xb400c8579008e 0x1c03f80150bde) (w 0x6c27c800b0a5a 0x8fc16982ee8057 0xce00d85870af2 0x63401980750191))) (q (q (w 0x13c050803d003a 0x13e42f7802d0056 0x14b40018007000a 0x5400c80470036) (w 0x178a005c07f0016 0xc640a181ad03c2 0x1409780690636 0x7ba00ac2a5000e)) (q (w 0x16417f81df0982 0x1c002801500c6 0x144415284f90a5a 0x14c35140158036) (w 0x16417f8297037e 0x158a015c00500c6 0x64005801b002a 0x6c28882a5054e))))) (q (q (q (q (w 0x48c04b400b8016 0x1414b807d00a6 0x45200ac05900c6 0xe4c199858101fa) (w 0xce000801b059a 0x340df802f002a 0x56002800b05fe 0x93a01ac2a30981)) (q (w 0xadc15c834f04d2 0x9f4075848d0962 0x80c0f9822106ce 0x2418982470afe) (w 0x402004c579008a 0x17d4158858706fe 0x5dc1b382e90636 0x123403540378036))) (q (q (w 0x8840f6827d08ea 0xa6c0e08009006e 0x1442b185790b0a 0x26405082a500a6) (w 0x6fc00a802f0056 0x6400d827b006a 0xbfc031800d0006 0x13e402c80050016)) (q (w 0x2600d852d0036 0x15ec2a180930b09 0xc7c1b1400d8036 0x7a414981ed06ce) (w 0x12ec11f857f056e 0xbbc2d580c5091a 0xc6c07a827d04ba 0x4ac1ff832f043a)))) (q (q (q (w 0x161c00681190b02 0xb3402381cd0346 0x14b4002827b03aa 0x6c00c85790ac6) (w 0x1c414b400d8016 0x5602f81ab0d5e 0x6ac02f811f00f9 0x640028069052e)) (q (w 0x3400d80090a5a 0x54046801e8057 0x158c0018019000a 0x14b400380090bde) (w 0xc6c006801b09f2 0xa4403340158056 0x8842ce83808057 0x1f401581bf006b))) (q (q (w 0x740c681290246 0x9401e803f0592 0xc04c8023003e 0x64002827b03aa) (w 0x242f7802d0016 0x6c27c852d000e 0x14b402e8015001a 0x6dc296400d8036)) (q (w 0xcc27c401589f2 0xc00a801b064a 0x242f7802d0016 0x3427c852d000e) (w 0x8c01a40158036 0x14b401680470102 0xac200ec01b09f2 0x8c110401f86ce)))))) (q (q (q (q (q (w 0xcc27c852d005a 0x6342c3801d003e 0x5401e803f00ee 0x17bc0df8585005a) (w 0x14b427c8579064a 0x3414f82a3054a 0x64003801b0012 0x6c288800b0006)) (q (w 0x1740c080968007 0x144429680870013 0x22005c0030036 0x1c00585ef0106) (w 0x6c29685110006 0x6fc087818a8017 0x20c03180590982 0xb401785ef0b82))) (q (q (w 0x14b427c83250016 0xc003801b0a22 0xbd407182068007 0x8c40f4820b0156) (w 0x1e1ea85bb048a 0x8dc0ce840503d1 0x133c0a281af000e 0x97417b85f70976)) (q (w 0xee42bf400784ea 0xbca005c5390a36 0x187c116400d800a 0x6602a8000802b) (w 0x6e13e814d0085 0x1ea00ec08f0a11 0x14242788523033e 0x145c04e8519003a)))) (q (q (q (w 0x762888521000a 0x9fc0ca823f0435 0x9f400d84830286 0x7428685170a42) (w 0x4b400285110296 0x844226401b8a22 0x18f409b81450146 0x7607d8455020e)) (q (w 0x7e05b8109001d 0x3dc0ed832f0621 0x74400f84630656 0x92400e85630116) (w 0x157c12b827f0382 0x421085430026 0xc9427c852d0626 0x9f4241825d0976))) (q (q (w 0x161400282f309c6 0x28c2258148803b 0x41c31e8137017a 0xfa407d84550626) (w 0x24332829c803f 0x22c00a805d0302 0xbcc00d801f0ac6 0x4c18d801d000a)) (q (w 0x138a004c52d064a 0x15f400280138606 0x6a004c009000b 0x400485d3094e) (w 0x560e5801a8013 0x6c0ac817303e9 0x9c4175401d8012 0x240f3818d031e))))) (q (q (q (q (w 0x1e1988006803f 0x168c2d482330519 0x44a011c59b0b5e 0x3f432740258012) (w 0x76416480db014e 0x66c18a8365057e 0xae00680010012 0x12c04f81f70061)) (q (w 0xb5c1b282c10576 0x240cd83150056 0x6c02e800d0002 0x3c402d800e8057) (w 0xb6409880fd043e 0x174006842109f2 0x6c00082ab0a5a 0x16c2f7400f8012))) (q (q (w 0x3dc1668321002e 0x1604130833306d2 0x97c13a84b10afe 0x1084015800f003e) (w 0x174000800d0012 0x302007c52d0036 0x3c008801d003e 0x15f2004c0090a5a)) (q (w 0x12007c4e30606 0x22c01240058012 0x54002800d0a5a 0x2616a859e800b) (w 0x16fa006c0050a9d 0xa3a008c001000a 0x153200ac675044a 0x200bc001000a)))) (q (q (q (w 0x14211401b801a 0x4e0018012803b 0x5c007c003001d 0x66407c8328803f) (w 0x14ac1dc850e804b 0xb60ab80248057 0x50c099810301a5 0xbf40a5831b004a)) (q (w 0xc6c024826f0872 0x3400b80010296 0xc1a006c02b0002 0x13141de823f0596) (w 0x802012c00504de 0x1430b402b800a 0xa60028028805f 0xa22018c00501d9))) (q (q (w 0x3a40004005800a 0xd610980008067 0x2018c0310001 0xc2714001805a) (w 0x36006801e805b 0x7e03280b1027d 0xde13e8483097d 0x1b426480330039)) (q (w 0x196200ec00d02fe 0x340bf801d0242 0xb8c0e18370803b 0x340c28005037a) (w 0xce00d801d0a5a 0xe600684c70a59 0x7600d801d0066 0xd4c16681ed005d)))))))) (q (q (q (q (q (w 0x168c2d28369059e 0x40c0d8802505f6 0xa04314808b0152 0x96006826f098a) (w 0x16bc2d1840b0b65 0x2c0128020805f 0x8d42c04025818a 0x15fc017802d0afa)) (q (w 0xa042e680c5004a 0xbe1f8800c804b 0x6c00e80250042 0xb411a857c803b) (w 0x16142bf82810b9a 0x400d801d0b02 0x86045800c803b 0x32012c1710019))) (q (q (w 0x5ac0064033838e 0xf6154800c8077 0x3201fc1f10019 0x334006404382de) (w 0x11e0de800c808b 0x32024c2850019 0x45c00640198032 0x13e05a800c8097)) (q (w 0x32014c0290019 0x44c00640318062 0x161c002800c80a3 0x15f4168840b03da) (w 0x3142c0800b0a5a 0xa2002c01d0036 0x15f42c3802105f6 0xe42c0800b0a5a)))) (q (q (q (w 0x136c314801d000a 0x1600d825d0502 0xec01085a709e5 0xaa006c0050092) (w 0x15f401081c9004e 0xb4019800d0a5a 0x14d4003400d8036 0x14fc29e85370a4a)) (q (w 0xc027802f0a76 0xf418d800d001e 0x1600d82fd000a 0x161c0bb804d0061) (w 0x840228047004a 0x360a585850a5a 0x161400682350219 0xa042e6800b008a))) (q (q (w 0x140a5857d005a 0xcc020400d8036 0x54c021865d003e 0x52c288852d001a) (w 0xb2002c011000a 0x62006c005006e 0x66001800f009e 0x29400380150b2d)) (q (w 0x123412b85c706d2 0xb4140862904fa 0x1c00985a0800f 0x6400580230012) (w 0x13c016825d099e 0x14001831b001e 0x1c000800e800f 0xfc02840018022))))) (q (w 0x1444296804b006a 0x52c006810d0006 0xb80050002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u13 := (R u16 (R u15 (R u7 Z726 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z729 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z733 7) 15) 16)
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1901 u103 103),(R Z3123 u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z617 u80 80),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3721,(R Z617 u80 80)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2513,(R Z3913 u8 8),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u90 Z1532 90),(R (R Z2801 u86 86) u114 114),(R Z4075 u32 32),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z226 65),Z1955,(R u127 Z3260 127),(R u65 Z226 65)⟩,⟨(R Z723 u80 80),Z2257,Z3774,(R Z723 u80 80)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2630,(R Z3938 u12 12),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2886,Z4154,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z2065,Z3488,(R (R Z404 u71 71) u80 80)⟩,⟨(R u18 Z983 18),Z2315,Z3831,(R u18 Z983 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2678,(R Z3981 u23 23),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1746,Z2947,Z1746,Z1746⟩⟩,⟨⟨Z541,Z2111,Z3632,Z541⟩,⟨(R u18 Z1083 18),Z2364,Z3877,(R u18 Z1083 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2750 u125 125),Z4037,(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z1828 98),(R u90 Z2998 90),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1910 34),(R Z3199 u61 61),(R u65 Z28 65)⟩,⟨Z653,Z2203,Z3737,Z653⟩,⟨(R u90 Z1262 90),(R (R Z2539 u81 81) u114 114),(R (R Z3918 u12 12) u14 14),(R u90 Z1262 90)⟩,⟨(R u90 Z1539 90),(R u127 Z2834 127),Z4082,(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u48 Z3267 48) 63),(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2269,Z3791,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2644 u123 123),(R Z3944 u14 14),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2901,Z4160,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z437 65),Z2080,Z3496,(R u65 Z437 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z2326 u125 125),Z3847,(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R (R Z1420 u12 12) u26 26) u32 32),(R (R Z2697 u84 84) u114 114),(R Z4020 u23 23),(R (R (R Z1420 u12 12) u26 26) u32 32)⟩,⟨(R u39 Z1763 39),(R (R Z2960 u123 123) u125 125),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨Z548,(R u34 Z2122 34),Z3639,Z548⟩,⟨Z1159,(R Z2376 u112 112),Z3883,Z1159⟩,⟨Z1478,Z2755,Z4059,Z1478⟩,⟨(R u98 Z1839 98),Z3071,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1936 98),Z3221,(R u65 Z118 65)⟩,⟨(R Z668 u79 79),Z2211,Z3749,(R Z668 u79 79)⟩,⟨(R u90 Z1268 90),(R u34 (R u18 Z2561 18) 34),(R (R Z3925 u12 12) u32 32),(R u90 Z1268 90)⟩,⟨(R (R Z1653 u80 80) u95 95),(R u127 Z2847 127),Z4096,(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u48 (R u39 Z2016 39) 48),Z3317,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z940 u3 3) u23 23),Z2281,Z3803,(R (R Z940 u3 3) u23 23)⟩,⟨Z1343,Z2652,(R Z3950 u14 14),Z1343⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z2910 u128 128),Z4164,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2091,Z3525,(R u65 Z449 65)⟩,⟨Z1065,(R u48 Z2331 48),Z3860,Z1065⟩,⟨Z1426,(R (R Z2722 u55 55) u61 61),(R Z4026 u23 23),Z1426⟩,⟨(R Z1794 u103 103),Z2966,(R Z1794 u103 103),(R Z1794 u103 103)⟩⟩,⟨⟨Z593,(R u98 Z2151 98),Z3680,Z593⟩,⟨(R (R Z1179 u71 71) u95 95),(R u127 Z2420 127),(R (R Z3895 u8 8) u12 12),(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2767,Z4064,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u39 Z1855 39),(R (R Z3096 u44 44) u59 59),(R u39 Z1855 39),(R u39 Z1855 39)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1944 98),(R (R Z3226 u125 125) u128 128),Z172⟩,⟨(R Z719 u80 80),(R Z2221 u123 123),Z3763,(R Z719 u80 80)⟩,⟨Z1280,(R (R Z2616 u55 55) u59 59),(R Z3930 u12 12),Z1280⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2880 u55 55),Z4129,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z398,Z2053,Z3333,Z398⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z2302 u13 13) u47 47) u61 61),Z3823,(R (R Z964 u81 81) u84 84)⟩,⟨Z1381,Z2664,(R Z3956 u14 14),Z1381⟩,⟨(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z486,Z2102,Z3591,Z486⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2354 u14 14),Z3868,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1436 90),Z2736,(R Z4031 u23 23),(R u90 Z1436 90)⟩,⟨(R u34 Z1802 34),Z2992,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R Z612 u80 80),Z2166,Z3704,(R Z612 u80 80)⟩,⟨Z1216,Z2488,(R (R Z3903 u8 8) u32 32),Z1216⟩,⟨Z1509,Z2781,(R Z4069 u32 32),Z1509⟩,⟨Z1887,(R (R Z3118 u123 123) u128 128),Z1887,Z1887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1904 u103 103),Z3177,(R u65 Z24 65)⟩,⟨Z650,(R (R (R Z2196 u11 11) u47 47) u59 59),Z3722,Z650⟩,⟨Z1235,Z2525,(R Z3914 u8 8),Z1235⟩,⟨(R u90 Z1533 90),(R (R Z2802 u86 86) u114 114),(R Z4076 u32 32),(R u90 Z1533 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u39 Z1959 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z227 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2258,Z3784,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2641 u123 123),(R Z3939 u12 12),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2892,Z4156,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z405 u80 80),Z2070,Z3491,(R Z405 u80 80)⟩,⟨(R u18 Z985 18),(R Z2323 u125 125),Z3835,(R u18 Z985 18)⟩,⟨Z1394,Z2679,(R Z3987 u32 32),Z1394⟩,⟨(R u39 Z1751 39),Z2948,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨Z542,Z2112,Z3633,Z542⟩,⟨(R u18 Z1087 18),Z2365,Z3880,(R u18 Z1087 18)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R Z2751 u125 125),(R Z4050 u32 32),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1829 98),(R u90 Z3001 90),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 Z1916 34),(R Z3200 u61 61),(R u65 Z30 65)⟩,⟨Z654,Z2205,Z3738,Z654⟩,⟨(R u90 Z1264 90),(R u34 (R u18 Z2551 18) 34),(R (R Z3922 u12 12) u23 23),(R u90 Z1264 90)⟩,⟨Z1542,(R u127 Z2837 127),Z4084,Z1542⟩⟩,⟨⟨(R Z244 u71 71),Z2011,(R u63 Z3269 63),(R Z244 u71 71)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R Z2271 u112 112),Z3794,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2645 u123 123),(R Z3945 u14 14),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z2906 u128 128),Z4161,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2083,Z3503,(R u65 Z443 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z2328 u125 125),Z3848,(R (R Z1046 u5 5) u23 23)⟩,⟨(R u90 Z1421 90),(R (R Z2699 u84 84) u114 114),(R Z4021 u23 23),(R u90 Z1421 90)⟩,⟨(R Z1770 u3 3),(R (R Z2961 u123 123) u125 125),(R Z1770 u3 3),(R Z1770 u3 3)⟩⟩,⟨⟨Z554,(R u34 Z2125 34),Z3641,Z554⟩,⟨Z1162,(R Z2377 u112 112),Z3884,Z1162⟩,⟨Z1481,Z2756,Z4060,Z1481⟩,⟨(R u98 Z1840 98),(R (R Z3092 u44 44) u59 59),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1937 98),Z3222,(R u65 Z129 65)⟩,⟨(R Z670 u79 79),(R Z2217 u123 123),Z3756,(R Z670 u79 79)⟩,⟨(R u90 Z1271 90),Z2594,(R Z3926 u12 12),(R u90 Z1271 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u127 Z2850 127),Z4100,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u48 (R u39 Z2019 39) 48),Z3325,(R (R Z298 u66 66) u86 86)⟩,⟨Z960,(R (R Z2297 u47 47) u61 61),Z3806,Z960⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z2653,(R Z3951 u14 14),(R (R (R Z1364 u11 11) u31 31) u59 59)⟩,⟨(R u98 Z1730 98),(R Z2911 u128 128),Z4167,(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2093,Z3575,(R u65 Z450 65)⟩,⟨Z1069,(R u48 Z2332 48),Z3861,Z1069⟩,⟨Z1430,(R (R Z2724 u55 55) u61 61),(R Z4028 u23 23),Z1430⟩,⟨(R Z1795 u103 103),Z2968,(R Z1795 u103 103),(R Z1795 u103 103)⟩⟩,⟨⟨Z595,(R u98 Z2154 98),Z3684,Z595⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3896 u8 8) u14 14),(R (R Z1180 u71 71) u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2768,(R Z4065 u32 32),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u39 Z1866 39),Z3111,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩⟩,⟨⟨⟨Z174,(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),Z174⟩,⟨(R Z720 u80 80),(R Z2222 u123 123),Z3764,(R Z720 u80 80)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2619 u55 55) u59 59),(R Z3935 u12 12),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z2881 u55 55),Z4131,(R (R Z1658 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z2056,Z3335,(R (R Z400 u71 71) u80 80)⟩,⟨(R (R Z967 u81 81) u84 84),Z2303,Z3826,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2665,(R Z3957 u14 14),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z489,Z2103,Z3596,Z489⟩,⟨(R Z1075 u81 81),Z2361,Z3873,(R Z1075 u81 81)⟩,⟨Z1439,Z2738,(R Z4032 u23 23),Z1439⟩,⟨(R u34 Z1811 34),Z2994,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R Z613 u80 80),Z2170,Z3716,(R Z613 u80 80)⟩,⟨Z1217,Z2499,(R Z3905 u8 8),Z1217⟩,⟨(R u90 Z1527 90),Z2782,(R Z4071 u32 32),(R u90 Z1527 90)⟩,⟨Z1888,(R (R Z3119 u123 123) u128 128),Z1888,Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1905,Z3194,(R u65 Z25 65)⟩,⟨Z651,Z2197,Z3733,Z651⟩,⟨Z1247,(R (R Z2537 u81 81) u114 114),(R Z3915 u8 8),Z1247⟩,⟨Z1536,(R (R Z2804 u86 86) u114 114),(R Z4077 u32 32),Z1536⟩⟩,⟨⟨(R u65 Z237 65),(R u39 (R u7 Z1962 7) 39),(R u63 Z3265 63),(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2259,Z3787,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z2642 u123 123),(R Z3941 u14 14),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2897,Z4157,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z406,Z2076,Z3493,Z406⟩,⟨Z1023,Z2324,Z3837,Z1023⟩,⟨Z1403,Z2690,(R Z4018 u23 23),Z1403⟩,⟨(R u39 Z1752 39),Z2958,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨Z546,Z2115,Z3635,Z546⟩,⟨(R u18 Z1089 18),Z2374,Z3881,(R u18 Z1089 18)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R Z2752 u125 125),Z4052,(R (R (R Z1471 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1836 98),Z3003,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 Z1922 34),(R Z3201 u61 61),(R u65 Z32 65)⟩,⟨(R Z666 u79 79),Z2207,Z3739,(R Z666 u79 79)⟩,⟨(R u90 Z1265 90),(R u34 (R u18 Z2557 18) 34),(R Z3923 u12 12),(R u90 Z1265 90)⟩,⟨(R u90 Z1545 90),(R u127 Z2841 127),Z4092,(R u90 Z1545 90)⟩⟩,⟨⟨Z275,(R u48 (R u39 Z2013 39) 48),(R u63 (R u48 Z3270 48) 63),Z275⟩,⟨Z917,(R Z2275 u112 112),Z3800,Z917⟩,⟨(R u90 Z1337 90),(R Z2646 u123 123),(R (R Z3946 u14 14) u32 32),(R u90 Z1337 90)⟩,⟨(R u34 Z1719 34),(R Z2907 u128 128),Z4162,(R u34 Z1719 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2086,Z3505,(R u65 Z446 65)⟩,⟨Z1063,Z2329,Z3854,Z1063⟩,⟨(R u90 Z1423 90),Z2700,(R Z4023 u23 23),(R u90 Z1423 90)⟩,⟨Z1780,(R (R Z2964 u123 123) u125 125),Z1780,Z1780⟩⟩,⟨⟨Z558,(R u98 Z2145 98),Z3644,Z558⟩,⟨Z1168,(R Z2378 u112 112),Z3885,Z1168⟩,⟨Z1490,Z2757,Z4061,Z1490⟩,⟨Z1852,(R Z3093 u59 59),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128),(R u65 Z130 65)⟩,⟨Z706,Z2218,Z3758,Z706⟩,⟨Z1273,Z2597,(R Z3927 u12 12),Z1273⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z2859,Z4102,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z392,(R u48 Z2025 48),Z3327,Z392⟩,⟨Z961,(R (R (R Z2299 u13 13) u47 47) u61 61),Z3808,Z961⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z2655,(R Z3953 u14 14),(R (R (R Z1366 u11 11) u31 31) u59 59)⟩,⟨(R u98 Z1731 98),Z2912,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2094,Z3579,(R u65 Z452 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 Z2341 48),Z3863,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u90 Z1432 90),(R (R Z2726 u55 55) u61 61),(R Z4029 u23 23),(R u90 Z1432 90)⟩,⟨Z1799,Z2977,Z1799,Z1799⟩⟩,⟨⟨Z600,(R u98 Z2157 98),Z3686,Z600⟩,⟨(R (R Z1181 u71 71) u95 95),(R u48 (R u16 Z2450 16) 48),(R (R Z3900 u8 8) u23 23),(R (R Z1181 u71 71) u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2778,(R Z4066 u32 32),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z1877 u5 5),Z3112,(R Z1877 u5 5),(R Z1877 u5 5)⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z1949 98),(R Z3228 u125 125),Z185⟩,⟨(R Z721 u80 80),Z2252,Z3765,(R Z721 u80 80)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2620 u55 55) u59 59),(R Z3936 u12 12),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),Z4132,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R Z2058 u103 103) u112 112),Z3339,(R (R Z401 u71 71) u80 80)⟩,⟨(R u18 Z972 18),Z2306,Z3829,(R u18 Z972 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2670,(R Z3959 u14 14),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u90 Z497 90),Z2106,Z3613,(R u90 Z497 90)⟩,⟨(R u18 Z1077 18),Z2362,Z3874,(R u18 Z1077 18)⟩,⟨Z1447,(R Z2747 u125 125),(R Z4033 u23 23),Z1447⟩,⟨(R u98 Z1826 98),(R u90 Z2995 90),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3718,(R Z614 u80 80)⟩,⟨Z1218,Z2511,(R Z3908 u8 8),Z1218⟩,⟨Z1529,Z2787,(R Z4073 u32 32),Z1529⟩,⟨Z1898,(R (R Z3120 u123 123) u128 128),Z1898,Z1898⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u34 Z1906 34),(R Z3198 u61 61),(R u65 Z27 65)⟩,⟨Z652,Z2201,Z3735,Z652⟩,⟨Z1248,(R (R Z2538 u81 81) u114 114),(R Z3917 u8 8),Z1248⟩,⟨(R u90 Z1538 90),(R (R Z2805 u86 86) u114 114),(R Z4078 u32 32),(R u90 Z1538 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u39 (R u7 Z1971 7) 39),(R u63 Z3266 63),(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2265,Z3789,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2643,(R (R Z3943 u14 14) u23 23),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2898,Z4158,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2077,Z3495,(R u1 Z426 1)⟩,⟨Z1032,(R Z2325 u125 125),Z3842,Z1032⟩,⟨(R (R (R Z1415 u12 12) u26 26) u32 32),(R (R Z2696 u84 84) u114 114),(R (R Z4019 u23 23) u32 32),(R (R (R Z1415 u12 12) u26 26) u32 32)⟩,⟨Z1754,(R (R Z2959 u123 123) u125 125),Z1754,Z1754⟩⟩,⟨⟨Z547,Z2117,Z3637,Z547⟩,⟨Z1156,Z2375,Z3882,Z1156⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z2753,Z4055,(R (R (R Z1473 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1837 98),(R u90 Z3004 90),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1932 98),Z3220,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z667 u79 79),Z2209,Z3745,(R Z667 u79 79)⟩,⟨(R u90 Z1267 90),(R u34 (R u18 Z2560 18) 34),(R Z3924 u12 12),(R u90 Z1267 90)⟩,⟨Z1643,(R u127 Z2843 127),Z4094,Z1643⟩⟩,⟨⟨Z288,(R u39 Z2014 39),(R u63 (R u48 Z3272 48) 63),Z288⟩,⟨Z926,Z2276,Z3801,Z926⟩,⟨Z1341,Z2647,(R Z3947 u14 14),Z1341⟩,⟨(R u34 Z1723 34),(R Z2909 u128 128),Z4163,(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2088,Z3521,(R u65 Z447 65)⟩,⟨Z1064,(R u48 Z2330 48),Z3858,Z1064⟩,⟨(R u90 Z1424 90),(R (R Z2721 u55 55) u61 61),(R Z4024 u23 23),(R u90 Z1424 90)⟩,⟨Z1792,Z2965,Z1792,Z1792⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z2148 98),Z3665,(R Z559 u79 79)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2379 u112 112),Z3886,(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2762,Z4063,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u39 Z1854 39),(R (R Z3094 u44 44) u59 59),(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u98 Z1943 98),(R (R Z3225 u125 125) u128 128),(R Z139 u71 71)⟩,⟨(R Z718 u80 80),(R Z2219 u123 123),Z3762,(R Z718 u80 80)⟩,⟨Z1274,(R (R Z2615 u55 55) u59 59),(R Z3929 u12 12),Z1274⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z2871,Z4127,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z395,(R u48 Z2028 48),Z3328,Z395⟩,⟨Z962,(R (R (R Z2300 u13 13) u47 47) u61 61),Z3813,Z962⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),Z2656,(R Z3955 u14 14),(R (R (R Z1367 u11 11) u31 31) u59 59)⟩,⟨(R u98 Z1732 98),Z2920,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z455,Z2096,Z3585,Z455⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 Z2343 48),Z3866,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1433 90),Z2727,(R Z4030 u23 23),(R u90 Z1433 90)⟩,⟨(R u34 Z1800 34),(R Z2990 u26 26),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨Z606,(R u98 Z2160 98),Z3697,Z606⟩,⟨Z1182,(R u48 (R (R Z2456 u44 44) u47 47) 48),(R Z3902 u8 8),Z1182⟩,⟨Z1500,Z2779,(R Z4068 u32 32),Z1500⟩,⟨Z1886,Z3117,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u98 Z1950 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z225 65)⟩,⟨Z722,Z2253,Z3773,Z722⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2623,(R Z3937 u12 12),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z4149,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z2064,Z3341,(R (R Z403 u71 71) u80 80)⟩,⟨(R u18 Z981 18),Z2313,Z3830,(R u18 Z981 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2671,(R Z3960 u14 14),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2946,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z498,Z2109,Z3620,Z498⟩,⟨(R u18 Z1081 18),Z2363,Z3875,(R u18 Z1081 18)⟩,⟨Z1452,(R Z2748 u125 125),(R Z4035 u32 32),Z1452⟩,⟨(R u98 Z1827 98),Z2997,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3719,(R Z616 u80 80)⟩,⟨Z1228,Z2512,(R Z3912 u8 8),Z1228⟩,⟨Z1530,Z2793,(R Z4074 u32 32),Z1530⟩,⟨(R Z1900 u103 103),(R (R Z3122 u123 123) u128 128),(R Z1900 u103 103),(R Z1900 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
