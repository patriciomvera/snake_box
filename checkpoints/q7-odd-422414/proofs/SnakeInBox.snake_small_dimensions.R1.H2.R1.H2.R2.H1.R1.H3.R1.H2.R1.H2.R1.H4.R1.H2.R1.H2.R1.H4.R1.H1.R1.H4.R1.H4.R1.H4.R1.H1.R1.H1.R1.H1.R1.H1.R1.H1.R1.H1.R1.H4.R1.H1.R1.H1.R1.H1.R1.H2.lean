import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 14564368533) (lf 8658067569)) (node (node (lf 96216999387275) (lf 131957099724906) (lf 96216999387275) (lf 96216999387275)) (lf 101167352037526) (lf 105180088500219139439820828) (lf 3473723)) (node (lf 5972893719) (lf 11953940565911115726914) (lf 136905372803273) (lf 3539307)) (node (lf 4362280977) (lf 14027432077) (lf 1666395090623021106) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 15704342592) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 14430134471) (lf 3449251)) (node (lf 936845489248256136) (lf 94298575369917379513745432) (lf 1843297) (lf 3293515)) (node (lf 6107144219) (lf 126458200129735) (lf 129758144512202) (lf 3309941)) (node (lf 88858040197222780681601030) (lf 7583965257) (lf 68727597867093) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3227941)) (node (lf 12013756563) (lf 102816351084699) (lf 827491) (lf 3490135)) (node (lf 1286173) (lf 15638077641) (lf 139104127639757) (lf 3408255)) (node (lf 1400875) (lf 1080987069898653840) (lf 66528305946681) (lf 16107044899))) (node (node (node (lf 9731940491) (lf 128657893703776) (lf 9731940491) (lf 9731940491)) (lf 1499191) (lf 9150593986187708924056) (lf 3522863)) (node (lf 5838659603) (lf 16980091067) (lf 127558852821158) (lf 3309923)) (node (lf 188431) (lf 13691871370) (lf 132507057856721) (lf 9664503824)) (node (lf 129204361715851) (lf 117661972979858) (lf 68727329366109) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 9003002018649834406036) (lf 8658034785)) (node (node (lf 95667176464518) (lf 133057014022256) (lf 95667176464518) (lf 95667176464518)) (lf 31339772813337) (lf 139103322218701) (lf 3277117)) (node (lf 101715094446217) (lf 14228750536) (lf 136355549880520) (lf 3285391)) (node (lf 319523) (lf 8707854109071898132620) (lf 133605898215603) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 16912449600) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 1777753) (lf 3383707)) (node (lf 3422740499) (lf 16644513944) (lf 15101305041) (lf 3408207)) (node (lf 3959644171) (lf 1646665) (lf 129207784521898) (lf 3424633)) (node (lf 127005338427527) (lf 7583965201) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 123709622509721) (lf 3162407)) (node (lf 86321931657363) (lf 102816283967642) (lf 1892455) (lf 3440987)) (node (lf 121506572230805) (lf 15638012041) (lf 16980517101) (lf 3539327)) (node (lf 58827831861259) (lf 63227757764691) (lf 13872528070710125068344) (lf 100067235512366))) (node (node (node (lf 10537279629) (lf 138553498501216) (lf 10537279629) (lf 10537279629)) (lf 30239992635415) (lf 1558296054712647706) (lf 3277107)) (node (lf 84023517546404981246148614) (lf 35738222010417) (lf 66528037642343) (lf 3424615)) (node (lf 237585) (lf 6241755211) (lf 132506990739664) (lf 133050571571216)) (node (lf 1548459) (lf 5973385299) (lf 14020102025498824900668) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 47834326425623) (lf 8657838145)) (node (node (lf 114908697059465) (lf 138554706460786) (lf 114908697059465) (lf 114908697059465)) (lf 66524816023607) (lf 139103053652125) (lf 3547567)) (node (lf 828746454143238280) (lf 56630687899719) (lf 58830516477995) (lf 3482023)) (node (lf 1315106070263562274) (lf 183623811153990) (lf 1099011914909499570) (lf 95667980976156))) (node (node (node (lf 110510650499207) (lf 15704342595) (lf 110510650499207) (lf 110510650499207)) (lf 131953275027600) (lf 53332287348761) (lf 3408159)) (node (lf 5570453523) (lf 33539064422427) (lf 63229100089443) (lf 3539279)) (node (lf 50031738707979) (lf 5973352521) (lf 68726792478797) (lf 3219847)) (node (lf 126455515504774) (lf 132505178579089) (lf 139104933028053) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 15435874394) (lf 11476787339) (lf 11476787339)) (lf 133053122240658) (lf 136904298930389) (lf 3244331)) (node (lf 116558434312338) (lf 68723839311931) (lf 1612345848116297798) (lf 3178845)) (node (lf 846763051944411276) (lf 7181279307) (lf 1974385) (lf 95667175669776)) (node (lf 12550791339) (lf 63227757748243) (lf 136905641107641) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 1396146124410372118) (lf 53332555817045) (lf 3424567)) (node (lf 118207768879239) (lf 4362543153) (lf 66527500754985) (lf 3228009)) (node (lf 532505) (lf 7315628109) (lf 1990771) (lf 10200834072)) (node (lf 1450125) (lf 7852466261) (lf 139104664527037) (lf 12214640694)))) (node (node (node (node (lf 4765048839) (lf 737344) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1540278906820018198) (lf 3227907)) (node (lf 792713258540826760) (lf 66524816023605) (lf 1135030266232406172) (lf 3293509)) (node (lf 972878684850667656) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 3424627)) (node (lf 56628540153895) (lf 1712209) (lf 66528306159701) (lf 10469531676))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 66526963769429) (lf 3522847)) (node (lf 14161191059) (lf 1414163272302936090) (lf 133606435250403) (lf 3359063)) (node (lf 85772310036618) (lf 14564270279) (lf 13429788193594314358860) (lf 3473789)) (node (lf 7046766631) (lf 132506252353681) (lf 138555110105300) (lf 737315))) (node (node (node (lf 13624500363) (lf 16643981402) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 123709622395033) (lf 3408175)) (node (lf 5838675991) (lf 68723839311901) (lf 128108608643239) (lf 3408225)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 13577380161132188991568) (lf 9664225296)) (node (lf 15772115115) (lf 133605092925651) (lf 136905573990584) (lf 126455514972206))) (node (node (node (lf 122891) (lf 131956831289446) (lf 122891) (lf 122891)) (lf 100617327796375) (lf 68725718605909) (lf 3211577)) (node (lf 963853893275631750) (lf 614467) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 794689) (lf 15906480331) (lf 63228563054643) (lf 10201071640)) (node (lf 1941645) (lf 16443416787) (lf 139104597278908) (lf 133053121708086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482986042) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417102) (lf 16443482325) (lf 8658067553)) (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 100617260679318) (lf 105181121531399715324264476) (lf 3506491)) (node (lf 5973155865) (lf 1679561) (lf 136355549880550) (lf 3244397)) (node (lf 6510092313) (lf 15906611405) (lf 134706483716307) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 16107044928) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 14430134423) (lf 3482023)) (node (lf 936845489248239752) (lf 136901614297241) (lf 6510321753) (lf 3342667)) (node (lf 50031738724379) (lf 117661167575174) (lf 129758144512170) (lf 3342709)) (node (lf 88859811120682653817520134) (lf 5436416017) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 128657222615126) (lf 5033385995) (lf 5033385995)) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3260709)) (node (lf 14161240211) (lf 103366643826858) (lf 860261) (lf 3178841)) (node (lf 6241624093) (lf 14027399305) (lf 16980484331) (lf 3441023)) (node (lf 32438747488267) (lf 1080987069898621072) (lf 66527500640313) (lf 16241279011))) (node (node (node (lf 10537246859) (lf 131956428636256) (lf 10537246859) (lf 10537246859)) (lf 31339772796967) (lf 51133398278219) (lf 3211569)) (node (lf 3691175943) (lf 139100906021021) (lf 127558852591782) (lf 3342691)) (node (lf 1812127759) (lf 15705137290) (lf 132507057856689) (lf 126453501706256)) (node (lf 129205167022219) (lf 133055135768722) (lf 68727329366077) (lf 138550143057966)))) (node (node (node (node (lf 9799024774) (lf 128655343566906) (lf 9799024774) (lf 9799024774)) (lf 97318524477583) (lf 1761367) (lf 8658034753)) (node (node (lf 95667109314694) (lf 136355548954736) (lf 95667109314694) (lf 95667109314694)) (lf 66524279136309) (lf 123709890863261) (lf 3350935)) (node (lf 119307280490633) (lf 1630279) (lf 1925227) (lf 3375473)) (node (lf 352291) (lf 5436432455) (lf 134156727894226) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 66526426882133) (lf 3244301)) (node (lf 5570224147) (lf 1531963) (lf 15101272273) (lf 3440975)) (node (lf 6107127819) (lf 5436416071) (lf 1941613) (lf 3449251)) (node (lf 127005875298439) (lf 101553901350691461164236816) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (lf 133602945163411) (lf 136903762043081) (lf 3211559)) (node (lf 117108257235091) (lf 1548349) (lf 57731273482311) (lf 3473755)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 16175177933) (lf 83572547584016)) (node (lf 10994520702000933650442) (lf 63228026200147) (lf 13872528070709319761976) (lf 102266258800686))) (node (node (node (lf 112710479126669) (lf 15435874405) (lf 112710479126669) (lf 112710479126669)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3309875)) (node (lf 100615582834835) (lf 4362575929) (lf 62129454243913) (lf 3457383)) (node (lf 532509) (lf 7315497035) (lf 132506990739632) (lf 136349106503696)) (node (lf 1400973) (lf 6241820755) (lf 14020102025498824769596) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 1540279456911474758) (lf 3162371)) (node (node (lf 114908697043081) (lf 138555109113976) (lf 114908697043081) (lf 114908697043081)) (lf 31339772715033) (lf 1135030266232471756) (lf 3178821)) (node (lf 972861642219094152) (lf 6912925767) (lf 1630362445917470794) (lf 3506545)) (node (lf 1368103) (lf 183623811153934) (lf 133605831098546) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 66526426882121) (lf 3440927)) (node (lf 10134659219) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 85232590957988797898440714) (lf 7047094345) (lf 68727060930637) (lf 3375485)) (node (lf 126456052375686) (lf 132506252353737) (lf 138555110105330) (lf 12482723875))) (node (node (node (lf 13624270987) (lf 15704342618) (lf 13624270987) (lf 13624270987)) (lf 133053390676114) (lf 123709622493337) (lf 3309867)) (node (lf 116558702747794) (lf 68723570860085) (lf 1612345848116297766) (lf 3244381)) (node (lf 990878240020267148) (lf 7181393995) (lf 62129722695761) (lf 100065222246416)) (node (lf 11745452171) (lf 63228026183699) (lf 136904835801273) (lf 11677679662))) (node (node (node (lf 139279) (lf 16643981413) (lf 139279) (lf 139279)) (lf 101717107957927) (lf 53332555817037) (lf 3473719)) (node (lf 118209782161559) (lf 8657575993) (lf 66528037642313) (lf 3309929)) (node (lf 794649) (lf 100344827939109294114947084) (lf 64329148555347) (lf 95667712540696)) (node (lf 1941681) (lf 7852499029) (lf 139104664395965) (lf 126456051843126)))) (node (node (node (node (lf 9597689991) (lf 15033172032) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 14564384979) (lf 3293443)) (node (lf 936828446616682632) (lf 66524816023593) (lf 1135028616360984732) (lf 3342661)) (node (lf 972878684850651272) (lf 127008023060679) (lf 130307900334283) (lf 3506547)) (node (lf 30239724199943) (lf 6510223437) (lf 66528306159669) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 14362034262) (lf 1812062219) (lf 1812062219)) (lf 32439284424723) (lf 66526963769417) (lf 3326241)) (node (lf 10403111059) (lf 1414162721943142426) (lf 15705358563) (lf 3408215)) (node (lf 102265051635858) (lf 15638012103) (lf 139104396091627) (lf 3539325)) (node (lf 3825606697) (lf 1080987069898653896) (lf 2039929) (lf 15033172003))) (node (node (node (lf 7453250302387237781643) (lf 16912449626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 136904298930329) (lf 3440943)) (node (lf 47830433718279) (lf 68723570810909) (lf 128108608413863) (lf 3490145)) (node (lf 990895282651824268) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 117657408552976)) (node (lf 15771984011) (lf 118211795902611) (lf 136904768684216) (lf 128654538260526))) (node (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 101167352135846) (lf 68725718605901) (lf 3359035)) (node (lf 963870385950048390) (lf 680003) (lf 136905372803303) (lf 3441003)) (node (lf 4362313753) (lf 13758980237) (lf 1666395641519816786) (lf 117657945423896)) (node (lf 1062952877965000844) (lf 14295916693) (lf 139104060407996) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 14832803989) (lf 8658067521)) (node (node (lf 79174434898054) (lf 136355146301546) (lf 79174434898054) (lf 79174434898054)) (lf 1515577) (lf 139103322218709) (lf 3522875)) (node (lf 119307280507017) (lf 1745097) (lf 131957033582792) (lf 3309933)) (node (lf 6510092305) (lf 14832738445) (lf 134706483716275) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 16241279040) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 14430036119) (lf 3514795)) (node (lf 1204243) (lf 12416630936) (lf 12987084341976316444752) (lf 3490125)) (node (lf 3959644179) (lf 126457260597382) (lf 129758144315562) (lf 3252619)) (node (lf 100617059360903) (lf 7584096337) (lf 112434528969722038816768052) (lf 128653330300956))) (node (node (node (lf 5033517067) (lf 131955757547606) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3309861)) (node (lf 14161436819) (lf 103366643826842) (lf 893029) (lf 3359067)) (node (lf 86322065875085) (lf 15638143177) (lf 15906726093) (lf 3473791)) (node (lf 58827831894059) (lf 1728595) (lf 13872528070710125199448) (lf 16643981347))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 31339772796951) (lf 50033349713947) (lf 3309873)) (node (lf 5838659591) (lf 16980091037) (lf 127008761233574) (lf 3359079)) (node (lf 157231907782670) (lf 1679437) (lf 132507057660081) (lf 128652524994576)) (node (lf 1053944579064422538) (lf 133055269986450) (lf 68726792364093) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 48934106587207) (lf 8657969249)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 139103322218653) (lf 3375425)) (node (lf 119309428007061) (lf 5839069255) (lf 59930565173291) (lf 3408241)) (node (lf 417827) (lf 5436432399) (lf 134156727894194) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 737347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 48934106603545) (lf 3211543)) (node (lf 3422773267) (lf 33539064487979) (lf 123709823844560) (lf 3457359)) (node (lf 6107389979) (lf 5973286983) (lf 68727060930667) (lf 3506553)) (node (lf 100067236438150) (lf 132506252353741) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 15033172058) (lf 13624254603) (lf 13624254603)) (lf 133603213598867) (lf 119311441666201) (lf 3309863)) (node (lf 117108525670547) (lf 35738222026805) (lf 57731273482279) (lf 3490139)) (node (lf 121506572181645) (lf 1663051) (lf 16980484301) (lf 85771570872336)) (node (lf 10994736874783047434250) (lf 63228026216531) (lf 136905641238745) (lf 11677466670))) (node (node (node (lf 13758505101) (lf 15704342629) (lf 13758505101) (lf 13758505101)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3359031)) (node (lf 118207768879251) (lf 4362575921) (lf 62129454243881) (lf 3506535)) (node (lf 794653) (lf 6241787981) (lf 132506990543024) (lf 138548129792016)) (node (lf 1941675) (lf 7852433491) (lf 14020102025498287898684) (lf 12214550582)))) (node (node (node (node (lf 2617434119) (lf 548928) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 1540279456911474710) (lf 3187075)) (node (lf 114910844559501) (lf 66524279136297) (lf 1008927826794610844) (lf 3195205)) (node (lf 972878684850667668) (lf 5839052807) (lf 1630362445917470762) (lf 3539313)) (node (lf 30239724216359) (lf 183623811121166) (lf 2007157) (lf 102265050841116))) (node (node (node (lf 109960827576454) (lf 16241279043) (lf 109960827576454) (lf 109960827576454)) (lf 32439284441139) (lf 48934106505241) (lf 3473695)) (node (lf 10403094675) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 102814874558611) (lf 7047159881) (lf 13429734148749317144652) (lf 3391869)) (node (lf 3288670247) (lf 123709085524113) (lf 136355885498580) (lf 524323))) (node (node (node (lf 11476885643) (lf 16107044954) (lf 11476885643) (lf 11476885643)) (lf 3825639475) (lf 136903762026649) (lf 3326251)) (node (lf 1237015) (lf 68723570860061) (lf 1612345848116068390) (lf 3318163)) (node (lf 990895282651873428) (lf 6107521035) (lf 62129722695729) (lf 102264245534736)) (node (lf 15772016811) (lf 102157552558725185994768402) (lf 136905574121688) (lf 123156980039726))) (node (node (node (lf 3154255887) (lf 16912449637) (lf 3154255887) (lf 3154255887)) (lf 101717107957911) (lf 68725987057755) (lf 3506487)) (node (lf 118209782145171) (lf 11806492703664571351088) (lf 66528037642281) (lf 3342697)) (node (lf 532497) (lf 14027432139) (lf 64329148555315) (lf 100065759117336)) (node (lf 1548429) (lf 14564368595) (lf 139104597410012) (lf 128655075131446)))) (node (node (node (node (lf 10134560903) (lf 827456) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 14564384967) (lf 3326211)) (node (lf 7674638247921714299016) (lf 66524816023577) (lf 1843415) (lf 3293511)) (node (lf 1269787) (lf 118210990497927) (lf 130307900334251) (lf 3539315)) (node (lf 56628540203047) (lf 7583965261) (lf 68727329415253) (lf 10469720092))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 12013723795) (lf 103916399648939) (lf 16242229475) (lf 3424599)) (node (lf 102265051635850) (lf 13490512009) (lf 132507057873101) (lf 3359103)) (node (lf 7046832169) (lf 1008921229187940496) (lf 66528306077785) (lf 15435874339))) (node (node (node (lf 1206980094371930122) (lf 15033213024) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 7852204085) (lf 136903761928345) (lf 3457327)) (node (lf 47832447000599) (lf 11658900734477227950108) (lf 127008828350631) (lf 3514795)) (node (lf 221207) (lf 129206375243915) (lf 13577380161132188794928) (lf 9664413712)) (node (lf 102816082649227) (lf 133604958691475) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 122887) (lf 136354877866086) (lf 122887) (lf 122887)) (lf 101167352135830) (lf 68725718605853) (lf 3391803)) (node (lf 1253401) (lf 811075) (lf 132506789404873) (lf 3457387)) (node (lf 6509797401) (lf 14832771277) (lf 1666395641519816754) (lf 10201284632)) (node (lf 1433647) (lf 14832836821) (lf 3129472) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 16443416725) (lf 8658034801)) (node (node (lf 95667176464522) (lf 138554169589866) (lf 95667176464522) (lf 95667176464522)) (lf 35737953558581) (lf 123709890928797) (lf 3178813)) (node (lf 119309428007063) (lf 1745101) (lf 136355080093896) (lf 3342701)) (node (lf 10625756967207180632080) (lf 15906480269) (lf 134706483585203) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 16643981376) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681310224) (lf 972895731106496662) (lf 3547567)) (node (lf 1812127763) (lf 16644513974) (lf 15101305049) (lf 3359055)) (node (lf 6107127827) (lf 126458200121478) (lf 1062978719843958954) (lf 3375481)) (node (lf 127005875364007) (lf 6510223377) (lf 112434676543674628493180980) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 133055269191766) (lf 9597722763) (lf 9597722763)) (lf 102816619585683) (lf 136904298930391) (lf 3326245)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 958565) (lf 3391835)) (node (lf 103914386186389) (lf 14564270217) (lf 139104396091597) (lf 3506559)) (node (lf 58827026554891) (lf 50033618231379) (lf 13872528070710125199416) (lf 16912449571))) (node (node (node (lf 13758472331) (lf 136354475212896) (lf 13758472331) (lf 13758472331)) (lf 31339772698647) (lf 1558296054712647754) (lf 3162419)) (node (lf 5838921751) (lf 138551150198940) (lf 1908841) (lf 3408231)) (node (lf 237593) (lf 5436448843) (lf 132506789224625) (lf 131951059927056)) (node (lf 1450155) (lf 1744981) (lf 14020102025498824900700) (lf 12214337590)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 48934106587159) (lf 8657969217)) (node (node (lf 114908697059469) (lf 136355683172466) (lf 114908697059469) (lf 114908697059469)) (lf 35737953558553) (lf 139103053717661) (lf 3522881)) (node (lf 119309428007049) (lf 6912811079) (lf 59930564976683) (lf 3457393)) (node (lf 811043) (lf 5033746447) (lf 134156727763122) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 16174686353) (lf 66526963769431) (lf 3244315)) (node (lf 5570256915) (lf 33539064487963) (lf 1859683) (lf 3490127)) (node (lf 50031738707987) (lf 7047028807) (lf 62129722712141) (lf 3187075)) (node (lf 126456052433063) (lf 123709085556881) (lf 139104664576213) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 827482) (lf 10403045515) (lf 10403045515)) (lf 102266796662930) (lf 136903762043033) (lf 3326247)) (node (lf 117108525703317) (lf 35738222026781) (lf 56631493189671) (lf 3539291)) (node (lf 121508719730837) (lf 6107537483) (lf 1135039063399416012) (lf 9663963152)) (node (lf 10994736881380117200906) (lf 50033618214931) (lf 136905641238713) (lf 11677491246))) (node (node (node (lf 13758603405) (lf 16107044965) (lf 13758603405) (lf 13758603405)) (lf 1396146674501730326) (lf 1810525) (lf 3408183)) (node (lf 100615582834823) (lf 8657575997) (lf 66527500755017) (lf 3539303)) (node (lf 204817) (lf 7315529805) (lf 132506722107568) (lf 85772107743256)) (node (lf 1548465) (lf 6241853525) (lf 139104664527069) (lf 123157516910646)))) (node (node (node (node (lf 4764917767) (lf 14362001472) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 1540279456911376406) (lf 3195139)) (node (lf 114910844559497) (lf 66524279136281) (lf 1135030266232471708) (lf 3227973)) (node (lf 7969822186296669536392) (lf 6912794631) (lf 1630362445917274154) (lf 3391859)) (node (lf 56628003282983) (lf 183623408467982) (lf 68727597867123) (lf 10469507100))) (node (node (node (lf 109961364447366) (lf 16643981379) (lf 109961364447366) (lf 109961364447366)) (lf 63225610018867) (lf 66526426882073) (lf 3490079)) (node (lf 12013707411) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 102814874558603) (lf 14027399367) (lf 13429788191944845590604) (lf 3416479)) (node (lf 3825541159) (lf 132505178546321) (lf 138554908754132) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 16241279066) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 136904298930377) (lf 3359023)) (node (lf 3691192343) (lf 68723839311925) (lf 1612345298024710182) (lf 3375457)) (node (lf 990895282651873420) (lf 7181262859) (lf 62129454063665) (lf 9664200720)) (node (lf 12550758539) (lf 102158438002440724053245970) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 3154239499) (lf 128658296356966) (lf 3154239499) (lf 3154239499)) (lf 101717107859607) (lf 53332555816989) (lf 3522871)) (node (lf 118209782145159) (lf 581699) (lf 108807751456828358694338600) (lf 3359083)) (node (lf 794641) (lf 14832738507) (lf 64329148424243) (lf 102264782405656)) (node (lf 1941693) (lf 14832804051) (lf 139104597409980) (lf 131953610063926)))) (node (node (node (node (lf 11208302727) (lf 15435874368) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 14564384919) (lf 3350935)) (node (lf 936845489248256140) (lf 66524279021593) (lf 1835222) (lf 3342663)) (node (lf 3959660571) (lf 127008023044231) (lf 130307900137643) (lf 3178869)) (node (lf 56628003266567) (lf 6510223433) (lf 68727329415221) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 123709622509781) (lf 3195173)) (node (lf 14161207443) (lf 103916399648923) (lf 16242262243) (lf 3473751)) (node (lf 102264984453258) (lf 14564335817) (lf 16175177963) (lf 3383707)) (node (lf 7046897705) (lf 1080978823225868432) (lf 66528306077753) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 126458870415456) (lf 86321394720907) (lf 86321394720907)) (lf 7852236853) (lf 8265118743802991411352) (lf 3506479)) (node (lf 3691175955) (lf 12685107357) (lf 127558852821190) (lf 3162467)) (node (lf 221199) (lf 15705145547) (lf 13577380161131920359472) (lf 123154966773776)) (node (lf 129205167055019) (lf 133605092909203) (lf 70926889492573) (lf 133052584837166))) (node (node (node (lf 385039) (lf 138553901154406) (lf 385039) (lf 385039)) (lf 828762948696850582) (lf 68725987057693) (lf 3440955)) (node (lf 3825410071) (lf 630857) (lf 136904835915977) (lf 3506539)) (node (lf 4362313745) (lf 15906513101) (lf 1666395641519685682) (lf 123155503644696)) (node (lf 26941189316623) (lf 16443449557) (lf 8658067577) (lf 12482773050))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225611082250f99 0x22543a8821f0ead 0x225e1d28390912b 0x157a44cc33f0611) (w 0x1cfc372489b912a 0x2276395865a8dcb 0x227e42f84e910cd 0x1a3a450c73f0d19)) (q (w 0x474162468f8c4e 0x1ca639587289147 0xc22452c4b909bd 0x1cfc32b48a7889a) (w 0x22ae27485c49153 0x18a6314873d0bf9 0x1b5c456c73f0e79 0x1cfc33d48af8bfa))) (q (q (w 0x22c631186ea8cf7 0x17f4456c8ad0e4d 0x195e45086569167 0x1c2a450c3751131) (w 0x157c39e88b58e7e 0xe2418448b78bfa 0x22ee31386389173 0x14dc34b87250e05)) (q (w 0x77c10b45378602 0x3bc0d28280917b 0x230608e82c6917f 0x17f2461c2490585) (w 0x18dc31288c58e8e 0x17f43138748918f 0x197438886349193 0x233606a827c9197)))) (q (q (q (w 0x80a44dc4e91135 0x5d43af48cf838a 0x6a427148d182f2 0x2356126800a91a7) (w 0x90c31e872f0ccd 0xa4413542438322 0x235e16882f48ccf 0x6c246cc01f006d)) (q (w 0x15aa46dc02b0636 0x14ac29688550456 0x84c029852491bb 0x754115853f11bf) (w 0x238e16588a291c3 0x23960f481ed0bed 0x1a5a473c53b0ad1 0x120418086d30e4a))) (q (q (w 0x23a622785da8903 0x163a475c45b0bb5 0xb8c3ff48ed8b56 0x1b7436d48ef9052) (w 0x23ce38886ac91e3 0x23d62fe83950e8a 0x197c47bc6dd0d5d 0x1886310867091f3)) (q (w 0x23ee09a81370015 0x1b5c47ec73f0d89 0x2406312868291ff 0x1b32481c7370cf9) (w 0xb8c43449019202 0x18144344905900a 0x242647e8732920f 0x191c180861f0d35))))) (q (q (q (q (w 0x24363a185fc9217 0xc22464c8c90ced 0x229a487c489090a 0x69c10848a78886) (w 0x244e311865c9223 0x4ee09e80090275 0xada09ec73f0cd9 0x1cac35e466d8466)) (q (w 0x1ae248bc633122b 0x188431949198e7e 0x246e05d80fa8c67 0x17f432e87110e89) (w 0x198248ec2050cbb 0x245435546618c4e 0x24860e98212923f 0x205c3f582911091))) (q (q (w 0x24960d382829247 0x18da493c7370e69 0xa4443346258c4a 0xc02494c7ef1036) (w 0x187c323492b8d26 0x13c10b461f8322 0x24b62d585d88c8f 0x154161492f88b6)) (q (w 0x77c1084931858a 0x24d60ef85249267 0x163249bc9030cdd 0x12e429149398b56) (w 0x24f639f86a69277 0x1aec49fc7370d8d 0x18142ff88269283 0x25162d585d49287)))) (q (q (q (w 0x251e303860f104d 0x252642284fb1081 0x252e30185ff10cd 0x2536303860d10cd) (w 0x253e40d8609104d 0x253c308860b10cd 0x254645886be929f 0x814338c89d0ce1)) (q (w 0x10140a780d2913b 0x1aae39586aa829f 0x85a4a9c1a709c5 0xf344284955834e) (w 0xb3c3d6495790f6 0x13a4411495985a2 0xf34412495b904e 0xb643f1495d9032))) (q (q (w 0x13a426a495f8f22 0x77432382c692c3 0x258e25888608c8f 0x15b42b583410a0d) (w 0x1d1e36e874692cb 0x253443186091115 0x3ac123827c929b 0xcfc1a2856e92cf)) (q (w 0x25ae311870e92d3 0x25b602b8525097d 0x25be3e8842f0fc1 0x1e7c434847d1099) (w 0x7a40fb852492e3 0x1bde39f86f692e7 0x19fc4bac72b0e31 0x25e6295856a92ef)))))) (q (q (q (q (q (w 0x25ee38b87370cdd 0x25f60e082330585 0x184a4bfc671040d 0xc31e89818e5e) (w 0x1cdc38b49838322 0x1c5c39b86e6930b 0x1c5e14888208dcf 0x184e30a86130005)) (q (w 0x15fa30ac9270e19 0x1cdc32c470d8b2e 0xa3c148878a930f 0x1f2414887cc9313) (w 0x26360ce82069317 0x1482313c6270d09 0x67426b4685895e 0x188e3118672931f))) (q (q (w 0x264602a80570a51 0x264e02880530a51 0x15f24cac53b0a45 0x22d435349978b2a) (w 0x26662ca85f4916b 0x17d24cdc93704d5 0x24dc15a499d8a76 0x267e38886fc926f)) (q (w 0x7bc10949a18d02 0x188c37549a383d2 0x269611e82b68c47 0xae24d3c1c50a2d) (w 0x1be24d0c5171342 0x26ae33789a98e6e 0x26b629585950bed 0x1c6638c872b0df5)))) (q (q (q (w 0x1be24d7c6270569 0x67413546f9930e 0x26c62958568930f 0x1ad6349872f0d69) (w 0x1d9a4d9c4e709a1 0x87c4dac7dd043a 0x22544da49b783fa 0x26e629685ec936b)) (q (w 0x209a48cc9190e15 0x17ec41449bb852e 0x26fe296855c937b 0xc224e0c72b0dd1) (w 0x175441349c387fa 0x15a24e2c5950b2e 0x111418449c78a0e 0x19c410049c9887e))) (q (q (w 0x272e22b83088ce3 0xc224e6c5251041 0x16dc2ea49cf87ee 0x274e21b85c893a3) (w 0x9ba4eac4b11041 0x1752311c4d50c46 0x267c28b49d78a0a 0x1a04489820293b3)) (q (w 0x276e0d882828d03 0xc0400189810d25 0x8d411d89829303 0x277e1d9830893bb) (w 0xb224f0c2490505 0x242c0c849e38492 0x180c30888289217 0x279e19c832293cb))))) (q (q (q (q (w 0x125e24b83070931 0x126612481d90591 0x2a4f4c4030b15 0x164a4f5c0f501ee) (w 0x22b42e449ed8492 0x27be2cb88ad8bfa 0x119c4f8c93f0e81 0x180c23a89f38bfa)) (q (w 0xd3c1aa898093eb 0xd0419b84e293ef 0x27ee25c858a93f3 0x16024fec1f70be9) (w 0x17124ffc5190566 0x14b42894a018b2a 0x281627d856e9407 0x281e1e783c71301))) (q (q (w 0x135c26884ed0341 0x28263a285fc89db 0x1bae3758a0b8e22 0x186c36a864d09da) (w 0xd5418980e50006 0x13ac503841901c2 0x135c26883950022 0x1c4435e86e90d5a)) (q (w 0xc4c3a187450e56 0xc22008c34f06aa 0x15ba276c45908a6 0x272a506c21909ce) (w 0xeb44ef49cb88a2 0xd4c090846a93bf 0x15bc0f98568941f 0x284e38886ca9423)))) (q (q (q (w 0x74c00546fd8dfa 0xda50bc1a9142b 0x2866051809f0036 0x1c6a50dc47508d5) (w 0x2876366857b0dba 0x16e250fc2490b19 0x9cc2ed8a218a86 0x13842c58593035a)) (q (w 0x279c182833b07c2 0x288e25c85230646 0x16b4512c53f0a11 0x9cc2ec8a24944f) (w 0x289c2c5858d07ea 0x284c2364a258612 0x1f2c2ac812d0e1e 0x12743ea8499074a))) (q (q (w 0x12663e983c507c2 0x181c24c8a210b15 0x13f427f87dd0fc2 0x139c0d68a25060a) (w 0x14ac25c84df09ca 0x4840a987908933 0x1ccc39f86c51436 0x1f8c30484750bce)) (q (w 0x16bc20384030fc2 0x1f5418485950b5a 0x108424e831b0b16 0x14ac3e984991446) (w 0xd341ae804d00ae 0x2425c85290a46 0x164c0f1824e8933 0x284e00484b90932))))))) (q (q (q (q (q (q (w 0x9b2510c2330b1d 0x5e43e64a239192 0x16a514c7d5144b 0x12b4048809303b6) (w 0x28ae2298115080a 0xe5c516ca0b0d59 0x12740b987d4945f 0x9b42ca8a209463)) (q (w 0x1b7439386750b92 0x105c35c86c10e7e 0x28c43e88313086e 0xa5c50987d901ae) (w 0x1f2a510c7c90ee6 0x12745144a31858a 0x28d60bb87509467 0x1f32515c2a71455))) (q (q (w 0x28ac51bc75102ea 0x28e6319826c9457 0x33c3e6816b0f21 0x14ec3f14a3b8226) (w 0x114c5158a3a947b 0x16ec004849f01f6 0x275a510ca331442 0xa141364a2b8a7e)) (q (w 0x1bb426884e70bae 0x105c36086dd0cea 0x28fe11987c91477 0x28fc22a80dd0ee5) (w 0x10a422087d10626 0x162c2c784af1456 0x28fe3ec87c90b5a 0x17fc51eca3d0fb9)))) (q (q (q (w 0x1f845108a418c0e 0x1f2a510ca13147e 0x180c51e4a3f8592 0x11045154a3d8c1a) (w 0xe942ac4a438b5a 0x1dcc06e8a3a948b 0x8cc515842908aa 0x1f243ec85ad0b1e)) (q (w 0x291e250849e9477 0x27dc1c8836d08d5 0x10cc1e78a49940e 0x59420b841900fa) (w 0x1abc36086cd1497 0x39c46286dd0c6e 0xc4c51d87e10fa6 0x1ebc3e78a330fa2))) (q (q (w 0x1f2401c83e70fae 0x15429484af023a 0x293650987d91442 0x290c3e883131475) (w 0x12bc5268a410fc2 0x1f6451080550a52 0x27ec5214a139426 0x78c4f14a218b5a)) (q (w 0x3cc22184269477 0x284c19281730ee6 0x1262521c49d0faa 0x290e5218a4d83b6) (w 0x16b451589cb093d 0x293e5268a43060e 0x12dc4fb84ef09a1 0x294630d86d50dc2))))) (q (q (q (q (w 0x294e37084b709a1 0x5840018a51072d 0x294618980e501c2 0x1af437486ad1496) (w 0x1cac38886390d8e 0x1d0c3a286910e6e 0x17f409687490e82 0xc4c52787e10fa6)) (q (w 0x1ebc3e78a3b0f96 0xf9c28585710fae 0x1f6452187d10072 0x1dca525ca13149a) (w 0x11543ea8a4f82e6 0xc1c2d68a2b1396 0xb0a52bca4d14ab 0x296e1248a5992e6))) (q (q (w 0x1cc25683b90ea1 0x105c0b287dd0852 0x1ba42688a5109d2 0x18dc35786c10e56) (w 0x17f424386dd0e86 0x296c3e9813b118a 0x295c3f08a470faa 0x15429484af0626)) (q (w 0x290c3e88a4b023a 0x15c43eb87af0f9e 0x1f6401c83e70a16 0x1f5201cca13149a) (w 0x16b451589cb147a 0xe4509ca410fc2 0x17f201cc307149a 0x290e39b8a3d8e82)))) (q (q (q (w 0x292e2f48a478e6a 0xb2c526c1590f21 0x29462f385e908fa 0x17f439e873f0e66) (w 0x100c3f087e31482 0x16542d685af080e 0x15c28d87d30b16 0xe62958039009a)) (q (w 0x146e2fe87470d81 0x295e1898747882e 0x10a422a877301ba 0x1f4425c8a2b0fb2) (w 0x28862d68a210b16 0x23542c9851d0591 0x110c076842694b7 0x127419287d5149e))) (q (q (w 0x292252ec0390016 0x106403c807d0866 0x1af43568165082e 0x1cac38886390d8e) (w 0x1d0c3a286910e6e 0x39c09687490e82 0x1f2c18987d30bfa 0x1f5c3d787cf14b6)) (q (w 0x1f8400580a507ce 0x281a31cc7d10fb2 0x1f421985e708f6 0x105c20c873300f2) (w 0x18dc360873f02ca 0x23142fe86dd0e7a 0x1f8c18987d301ce 0x3042c785950b5e)))))) (q (q (q (q (q (w 0x29743e88639023a 0x1f5c3d787cf0fb2 0x1f8401c800b0a56 0x7b429446379442) (w 0x284e1838a128c73 0x27ac510c325084d 0x10dc360841693d7 0x3ac46287730dba)) (q (w 0x2c12580c701aa 0x292405d89da9493 0x1f844f587d10626 0x163c1ff85ad080e) (w 0x284c31b87c90496 0x2c31c84b90fb2 0xc1c01c83610072 0x18de17187908073))) (q (q (w 0x27ae23a84770fc6 0x292639a87370e81 0x11d452dca470bcd 0x92428e8a5894bb) (w 0x1a6c1804a5f93da 0x298629f87dc8d37 0x2982531c0e70e8d 0x2932530c4d109d2)) (q (w 0x25cc0fc85e905aa 0x16bc20384030fc6 0x2982526c52b0b2a 0x1ba4526858b095e) (w 0x1d0c39f872b0e66 0x1f2c09f85fd0e7a 0x2936003800514be 0x1d4401781f90135)))) (q (q (q (w 0xe5c1cc807100e6 0xf3c3b989f70722 0x105c20c8433086e 0x231436e86af0d82) (w 0x1f4c52687c901ce 0x1f8451987d10626 0x1f5c3d787cf14aa 0x1f6401c800d07ce)) (q (w 0x1abc18383608d5f 0x1382357c039000a 0x162c51384df0056 0x284c3574a278972) (w 0x14a201cc039144e 0x1bac26846af895e 0x289e3ee84e91427 0x1b02526c5610ba9))) (q (q (w 0x1f40b246c18dba 0x17b252fc0e514ab 0x1d22524c5fd1492 0x29862fe82bb0c4e) (w 0x288a33bc6910ced 0xada348c0dd052e 0xb0c3e54a6585aa 0x29a633b827094cf)) (q (w 0x275c30689cb0fa9 0x282c3874a6b8fba 0x13a4505c5590e1f 0x22cc4554a6d8fc2) (w 0x9f401381b094df 0x10a42564a7184f6 0x298253aca6314e7 0x15141844a77825a))))) (q (q (q (q (w 0x299a01cc03914f3 0x275a533c2cb05a2 0x24642094a7b87f2 0x18341d283130ab2) (w 0x24663f0896f09d2 0x29ea4b7c3130825 0x172a53dc3091396 0x1cbc3494a7d9166)) (q (w 0x29b2349c3010dbe 0x291c2f3859513ae 0xe942a087e308ea 0xf6420d87d30612) (w 0x18343ec80390a56 0x275c48c4a6d8fba 0x151418483f507f2 0xf142958a6d0fa2))) (q (q (w 0x24663ee87d90072 0x12bc536c4e909a1 0x275c2c687e114ff 0x294420985950852) (w 0x1cac39986bd0dd2 0x17f439e87430e7e 0x1f8c06180c50172 0x15041c1838707c2)) (q (w 0xe41e2852b060e 0x1f4418987d30fba 0x1f6448c87d5093a 0x2a061cc84ac94a3) (w 0x2a041c84a838ab2 0x2a0c385873f0d4e 0x10cc07280e113ee 0x13a428d84130832)))) (q (q (q (w 0xf9c1fa83f70fc2 0x1f3c528830914f6 0xf1429587d70f5e 0xc4c3e987dd0072) (w 0x24643ea849d0fa2 0x150453d4a518fb2 0x290430087e10fc6 0x1f7448c87d514a2)) (q (w 0x146c20949198072 0xe5c0b1846c94a3 0x106407280e113ee 0x1c4436386bd0d5a) (w 0x1d0c3a287370e56 0x10cc2fe8a7b8e82 0xc4c51587e114a2 0xf143eb87af0f9e))) (q (q (w 0x1f4c1fc83f507ce 0x14f418483d90fa2 0x28ae3ec80391232 0x28ac528c6050f99) (w 0x246648c853b0fc6 0xa0a515c34d0a51 0x29e2541c4e50052 0x2a162ec8a7987f2)) (q (w 0xfdc543c9fd0bf1 0x2a262a085ab0612 0x1b5c545c3a50949 0xd3423386c50e7e) (w 0xc02362c1ed0a52 0x29e401c46978d2e 0x12e41e286c4951b 0x1f8c23a87dd1232)))))))) (q (q (q (q (q (q (q (w 0x9b2362c0391512 0xa8c3e48a8f81ce 0x10c436e87730cea 0xf6423387d10d9a) (w 0x15142948309069a 0x1634142823303da 0x1b142148a8d150a 0x246425c83c508ea)) (q (w 0x10c601c8a890fc6 0x12e40628a790b19 0xd8400284988ceb 0xf8418381ed0a52) (w 0x10c43ea849d0cea 0x1f4c01c89190972 0x1cdc36c8a8a8863 0x18542f344998e6a))) (q (q (w 0xac19146758ab2 0x1b6626f86c589c2 0x142426f473589ce 0x19f6521867c94f3) (w 0x108401c4a438572 0x2a2e28486d8950b 0x12e42188a79150a 0x13ec2ea44319232)) (q (w 0x10c629f8430950b 0x272c18483f90ba9 0x1f743ea853d09f6 0x2a243f186010c06) (w 0x24642188a410fc2 0x22bc25240398072 0x22be2d585f48863 0xa0248cc12d0575)))) (q (q (q (w 0x243c4574a418546 0x180430687e30faa 0x13ac36a8a529513 0x3c0018a070c36) (w 0x104c20b8355079e 0x1a9c35c8897072a 0x1b5c36e873f0dda 0xe9418984a50db6)) (q (w 0x1ae628285da8d4f 0x1f52529c0730ea1 0x122421487d30d4e 0x16ac45789d708de) (w 0x16542f346a78fc6 0x1344214855313ae 0x1cf439f873314c6 0x17f43a1872b0dd2))) (q (q (w 0x2a4625784d0951b 0xd344fb8521066a 0x2a4e1ca839100fa 0x12dc546846f14e9) (w 0xc0434c86d50dc2 0xf1c54983990742 0x1ba43568419079e 0x1d1439587110d7a)) (q (w 0x39c53185fd0e86 0x1dca53ac3130a16 0x2a4e20b8a8d81b2 0x11aa54ac42908b6) (w 0xd343e58a97825a 0xe4254cc52113da 0x12bc26885530022 0x1ebc3e785e71532))))) (q (q (q (q (w 0x1ccc3e483130fae 0x1cdc363873d0e7e 0x1d0c39586e90e82 0x2a663a287110d5a) (w 0xe441a686850021 0x165454c846f1502 0x1af43568a9513ae 0x1d0c3a2872b0e22)) (q (w 0xc4c24f8a750bfa 0x15c43eb87af0f9e 0x28cc3e8830906ca 0x1f6401c87dd1512) (w 0x28cc3e886a70fa6 0x1f5c3d787cf1512 0x1f6401c850b0ae2 0x463ee830906ca))) (q (q (w 0xc3c342c6990601 0x12bc32284d10daa 0x168c0dd858b0322 0x172c2af85950b42) (w 0x1cb437687131156 0x181c25286db0dba 0x1dca353c3a509d2 0x12bc2c546ad853a)) (q (w 0x22ac26885950db7 0x1cfc39587270dd2 0x13a4303873d0e86 0x1c4e2dc858a8e23) (w 0x1c4630387110bf9 0x2662396c3131425 0x1c9c25288ab08de 0x17123a2c6070dae)))) (q (q (q (w 0x6d411348b39166 0x157c269817902ee 0x1cfc395870b0dd2 0x19942fe873d0e86) (w 0x10e418086990daa 0x1c4c35384af0876 0x1ebc3e785dd08ea 0x1f8427486070fae)) (q (w 0x10e429b4665874a 0x1c2c3a285590876 0x13a430387d70f9e 0x181c2fe46a78fc6) (w 0xe94353873f0e7a 0x142c3ec83650fba 0x12743ea87d30cca 0x1f643ee87e106ca))) (q (q (w 0x1b8425b8a128ccb 0x10ac18086990daa 0x1f3c18987110866 0x142c2b887d70f5e) (w 0x1f84274860706ca 0x19943e887d90fba 0x4601c83090022 0x13e2332c3b10ad9)) (q (w 0x6e626884d70372 0x25ca34cc3ad138d 0x16ac45785f706ee 0x12bc0f385228d4f) (w 0x1cac374871189a2 0x1f3430285fd0e86 0x15a42b6831309ce 0x28a424e83ad0fa2)))))) (q (q (q (q (q (w 0x1f6401c86a70fc6 0x1f2a353c0110612 0x18de09681210c6e 0x277c1d88a350fa9) (w 0xc2401c86a7138e 0x1ad418040118022 0x1ad636e86cc8d4f 0x272c2ea84e70e59)) (q (w 0x12bc1838a250faa 0x1f4400885ad0b16 0x1f32366c7d91466 0x121439ec7d50c22) (w 0x1b3452887e3115e 0x1f72366c0110072 0x289c3ec473f94de 0x1cfe39f87d88e8b))) (q (q (w 0xd824ccc0cf0811 0x148c2908a1380b2 0x19f633e82b6944f 0x28d63ec8a6d0fb9) (w 0x17d2355c6ab0dd1 0x1f542d78a75890a 0x2a562ff86090fc6 0x1d1254cc5f50fc5)) (q (w 0x23d23a2c7d90626 0xee41cc875100e6 0xc4c2578745138e 0x28a43ec87e1144e) (w 0xc1c3f08a950fa2 0x4636680390022 0x1b3618580d5084d 0x11a2008ca330021)))) (q (q (q (w 0x17d24f8c5fd13e2 0xc4c1c84a95921e 0x284e1838a129537 0x127436c85cd0959) (w 0xddc1ba85fb0e26 0x7a42c58a130612 0x4449d84b90a42 0x15a2008ca290072)) (q (w 0x4842344a1389f6 0x17f43a087370d8e 0x9f4013827a8d8f 0x2a2430387e08e6f) (w 0xe42c48a268e83 0xcd42684a898022 0x1cac35e86e90826 0xc4c2fe8a7b0e86))) (q (q (w 0xfe4544858d095e 0x1ebc3e7830907ce 0x1f4400883c50fae 0x34a35ec7d30fb2) (w 0x62c0e646e9816e 0x1cae30388aa839b 0xc622d3c4c70b4d 0xbe41ad431985ee)) (q (w 0x73e0c581ce86b7 0x13e227bc4c309ed 0x131c2d444f98986 0x169626385a48b53) (w 0x902122c18d0489 0x6240d04241831a 0x14e626285388343 0xf5229ac4c50a69))))) (q (q (q (q (w 0xbec1eb43d585f6 0x72e0c581ca87af 0x12d20d1c1890345 0x63c25944b5831e) (w 0x12de0c784b68967 0x27da121c18d0485 0xbec503474385f2 0x186e30d80029157)) (q (w 0xa30ec61d0005 0x186400146178c2e 0x186631e81908007 0x64231ec63f0321) (w 0x190c0c8463f8c82 0x64632281908c83 0xdca180c6950601 0x1d242fe43738d4a))) (q (q (w 0xdce36e83728bfb 0x1922321c72f0dbd 0x1cc430b46458e5e 0x18f6398863c8c2f) (w 0x1bc2180c7310601 0x1c9400146498e4a 0x18fe392863e8007 0x190234ac7250d2d)) (q (w 0x1b5434e46418e12 0x1a7636a86a08d2f 0x1a1230dc6d50c35 0x1a2c31d46858daa) (w 0x193e345864e8c77 0x187232ac68b0ca9 0xbf425a461d8d16 0x12ce17e84b2896b)))) (q (q (q (w 0x12d225bc2fd096d 0x130425944b58982 0x12de26084b68967 0x226a345c60511ad) (w 0x1544b646a18c0e 0x1b564a884d08d4b 0x1f8c1ec8a510d79 0x4418483f9152a)) (q (w 0x1a6451a46bd8072 0x10a427385d50fc2 0x24544e0841309a2 0xe42c684af121a) (w 0x1f6400886bd078a 0x10cc21586848d33 0x1f2236fc4130dbb 0x58c1cb427f84fe))) (q (q (w 0x23cc378c46d0832 0x2434504893f122a 0x14841a68709947a 0xf1401c86990b06) (w 0xc1c1f080c50fa6 0x1f4418980110d7a 0x1c4234cc7d9093a 0x39c20c86bf1162)) (q (w 0x139c0d882830f92 0x1f741d6856d0ad2 0x31418986990e82 0x1f441f08007017e) (w 0x441e28039093a 0x1a6635e83070fb2 0x314005831f07c1 0x16e40f485fa8d7b))))))) (q (q (q (q (q (q (w 0x13940d6827d0b9e 0x2fc06283230b1a 0xc1c1bb83e1000e 0x16424e86d906c2) (w 0x1a6425c893b0a42 0x2a6a01cc0390022 0x2824479869986a6 0x1c9649f86a88e23)) (q (w 0x93a397c12314c9 0x7c0d8473184ea 0xa5c06b8a228e93 0x235e1a9846c9137) (w 0x24fc51e4951825a 0x27ce1a989f292db 0x16324fbc3830ad9 0x242a503c3e1018a))) (q (q (w 0x17aa277c4ef09e2 0x2fc4ed4a35948e 0x4843c84a65800e 0xb240f482c494f7) (w 0x1a3254ec0c31513 0x238c2344a9f8c52 0x28f4399893f0bd6 0x1c3c2ae48e38c52)) (q (w 0x2a8e15885169543 0x16ac552ca510fc5 0x2aa630d866a954f 0x1f72555c1930501) (w 0x1d061bf83ad0e82 0x271a48fc91f072d 0x27a2556c7dd0a8e 0xfe42c949e987ee)))) (q (q (q (w 0xffc5404aaf8b1a 0xf14479858b0d32 0xd4c4f487091412 0x283c3c84ab18626) (w 0x2ace3e9846f0916 0x1dca55aca9d07c1 0x3640c987e11482 0x13542e287c901aa)) (q (w 0xcc41998a63082e 0x165403c807d1156 0x1b042c58699072e 0xf1439388f31162) (w 0x1c243148a09118a 0x1f5c558830906ca 0xc4c1a984bb0f5e 0x1f4c3ec849d0fa2))) (q (q (w 0x1f82558c0390fb6 0x16bc2d687e30bfe 0x2ae630587cc956f 0x2adc5268a751549) (w 0x2ae43f08a6b095a 0x27a455b858b07ea 0x2ac401c84bb0612 0x181c556871294d7)) (q (w 0x1f82556c3070b76 0x12ec2c58aad154e 0x2ac453587410072 0x10644a0846c954f) (w 0x1f243e580e7025a 0xf840628a65153a 0x29ac1838aa7078a 0x1f443e983530626))))) (q (q (q (q (w 0xe43ed87d9093a 0x231435a8a0e94cb 0x4be09781ca94d7 0x1f74501899f1411) (w 0x4bc3094a9d8fb6 0xdc4342892b0ca6 0x11b401e8315061a 0xe44289851908ce)) (q (w 0x23cc4cf86b50726 0x1f3c3eb8a09118a 0x17e201ec3530f5e 0x54a097ca7503ee) (w 0x22542ae4aa78096 0x2ac64b6846a955b 0x12bc1c8830b14f1 0x2aee4628a9d11ee))) (q (q (w 0x260255ec5ad1509 0xe4a55fc315061a 0xe641dc8a5394a6 0x283c37e8a029583) (w 0x121c4f48791095e 0x282a561c35308de 0x2aec2d685d509ce 0x2a043ed87dd0a5a)) (q (w 0xc2453287dd1586 0xe43ed87d306a6 0x121c53587909577 0x11f45074a6b88de) (w 0x23dc56084ac9587 0xc2455d8a6b118a 0xe43ed87d306a6 0x1b6e1e286da94d7)))) (q (q (q (w 0x24fc4d4846d0a26 0x29d431b852b147a 0x1f8c48785af0bf2 0x1f4c1a9830914d6) (w 0x11aa535c0390fb6 0x4b415b87e30bca 0x92429587cb14ea 0x24fc4d487c90a26)) (q (w 0x8cc51e86911206 0x163c3b987e1095e 0x114c4e583ff0b16 0x1f4c1a98a6b07ea) (w 0x1f6c184849d0fa2 0x25b455946918072 0x1cd6257873494d7 0x26a43858a030ab2))) (q (q (w 0x29d629686a9127a 0x1cc3a883af0959 0x29ac5408a750726 0xd4c24e869114ca) (w 0x1f6a53ac0390fb6 0x1f741d684ad14d6 0x29ae01c869114ea 0xa0253ac5b90b1d)) (q (w 0x18743714ab38356 0x2b1651683929577 0x1f3230ac6150bd1 0x2b1e22d877302e2) (w 0x138a564c3c50b1d 0x9bc18584e70326 0x262c0738a630b96 0xc34455498b8f92)))))) (q (q (q (q (q (w 0x92455a8a749597 0x8cc1e28a74956b 0x4b416882b708da 0x18844c58ab50f96) (w 0x2434481893f0e4e 0x17743f08a3d0c52 0x1dca4c5c7cd0fa2 0x262c22d8ab582e2)) (q (w 0x10a424e83530f9a 0x1a441838a6514d6 0x294a4c5c0390fb6 0x242a529c399075e) (w 0xa6c14c84f307d6 0x22b42e2846b08da 0x2a542fd85950c6e 0xd943d787cf0fae))) (q (q (w 0x24fc3f083530912 0x1f8c3148727147a 0xe43ed86911316 0x12bc5454a6b8f9a) (w 0x10a4535852b0a26 0x28f44d4835314ca 0x1f7401c87db093a 0x23dc5298489095a)) (q (w 0xd4c4c587e3118a 0x29ae34880390fb6 0x17ec545c1ef0ad9 0x294c5358547159b) (w 0xd4c24488c511ee 0x1a444c587e30fb6 0x2b1c25640398072 0x122401c88af06fe)))) (q (q (q (w 0xe64c587e30d22 0x1f6c3ee852d1491 0x262e26c827a8d23 0x2a82529c4fb1421) (w 0xe43e94a6b8a5a 0x1f7455e87e08073 0x12143f186010bfe 0x114455e4aa187fa)) (q (w 0x17fc3ee87e1157b 0x2ae43f04ac78c02 0x2adc550812e959f 0xe41848ac70fc6) (w 0x2ae401c4aa194ca 0x2ae622d84ac956f 0xe4563c60f0f99 0x15a42a38aa495a3))) (q (q (w 0x1f8456887dd09f6 0x2a843a08a65156e 0x14ac51340398072 0x2a861e987428e83) (w 0x105255bc52b0bcd 0x12bc3a04ad19282 0x25d4399857b0bce 0x1d0623486c911fa)) (q (w 0x1f44363c3cd0d8d 0x121c3c8846f093a 0xe43ef83090fa6 0x2b5624e87d095a7) (w 0x17ac397857708d1 0x156445a83908e5f 0x2614119857e916b 0x1f2c471ca3d11c6))))) (q (q (q (q (w 0x165c1e68741025a 0x22d256bc0390fbe 0x22d629581ed1456 0x12f42748313144e) (w 0x1b7a515c7dd0fb2 0x12cc53c86e10616 0x2614360857b095e 0x28ac2648a3d118a)) (q (w 0x2b5c23d84ad0732 0x1f3c3eb87e30b2e 0xf3428587e115a6 0x27c236fc0390fbe) (w 0x101c0aa4a2b879a 0x18dc09085f90f22 0x5ac3e64ad7823a 0x10cc186841295b3))) (q (q (w 0xd3c24186d30d2a 0x24fc360846d15b2 0x2b5c5158a3d118a 0xf9c25087cf0fae) (w 0xc2436f85dd079a 0xe43ef87e115a6 0x1b4e29585208d2b 0x17a234ac69515a9)) (q (w 0x289c29581ed14ce 0x15fc2bd8233095e 0x29e43ec46df8fc6 0x1c24258830b14cf) (w 0x1f441e68353007a 0xf9c256849d0732 0x1f6c3ef8ad30612 0x1a5634a8039097e)))) (q (q (q (w 0x2a56cc93f08d9 0x8cc4664adb8046 0x2b763608414919b 0x10a456fc0d9118a) (w 0x114c571c77315c3 0xc2421f87d1079a 0x1a5634a80390fbe 0xc54572c30d0e85)) (q (w 0x1bce34286f295cf 0x2b4c25683b9146d 0x1cd42e246958d2a 0xf3457047358af6) (w 0x1dcc01c87df0fa2 0xc2434a843f08a6 0x14d43428704887f 0x1c1655d84b28d2b))) (q (q (w 0x299a51bc0ef0225 0x1f4a533c30b0626 0x23dc560443f887e 0x12bc5334abb918a) (w 0x2b86299890a9583 0x1062574c9270bd1 0x11a434d815d061a 0x88c29985e10c3e)) (q (w 0x1754273855f0ab2 0x1ad436f85950b3e 0x1c2c399891512ea 0x1f74314890d118a) (w 0xf343d787cf0fae 0x5d43a84aeb8bba 0xf9c3e68aeb0772 0x1f443e984ad0732))))))))) (q (q (q (q (q (q (q (q (w 0x2b4c01c87df093a 0x2bae184843f08a2 0x1f74273852b1415 0x16c44ce85d50bea) (w 0x12b41cc8aeb0fc6 0xc2421f845115a6 0x2bae2968558933b 0x137c56b84e70fc6)) (q (w 0x1f7418587d908da 0x1c24258870b0d6a 0xf431488c51576 0x26743ed84bf06a6) (w 0xe643e887d3079a 0xe43ef84ad093a 0x10fc2288ad307ce 0x16c4543403d8612))) (q (q (w 0x267629f856a887f 0x1cbe23e81230e5d 0x1f3255dc31309a1 0x23f439985eb12be) (w 0x1f8c090859708d2 0x11bc245890f0f22 0xe43ef83cd007a 0x48423e846892bf)) (q (w 0x16542cb8a9895a7 0x15ec56083949533 0x2434462897511ee 0xeb43a880731532) (w 0x12b41cc83af06fe 0x12743e883cd12be 0xe43ef87e1007a 0x8cc162495f8fa6)))) (q (q (q (w 0x1b22560c11d1533 0x28742334ad792ea 0x55c05a80d0943b 0x1ca439a4aed82b6) (w 0x1cfe39f890d12ea 0x14f42b484e71165 0x1cd43ec4aef8b2e 0x1c244ba87290626)) (q (w 0x2bbc3ed8353121a 0x12ac3e883cd0e7e 0x165c214803d093a 0x1cd63f080390fbe) (w 0x243448a8a670825 0xe42a08547097e 0x16d42fa473f807a 0x1f441e6873e94cf))) (q (q (w 0x299c01c87df093a 0xf42448039060e 0x10a43e987350fc6 0x1a9c1eb473592be) (w 0x11bc4f585fa87af 0x1cfe00983188d4f 0x257e1d28393112e 0x10c24f5c07d1301)) (q (w 0x187434f4aef874a 0x257c1e9803b0026 0x119c23588970726 0x1244184403b874a) (w 0x1e442fd895f891e 0x11ac31bc1210c6e 0x2bce0af839295e3 0x119a57ac3c508cd))))) (q (q (q (q (w 0xf1457bc521069a 0x17ea57cc0110972 0xf644cc4afb83de 0x187c3834afd8b5e) (w 0x4740918a308e0f 0x27fe4ff846c9463 0x171a57fc59714b5 0x6ee27a855f0376)) (q (w 0x14d2580c52d0bcd 0xc6c26f45358e06 0x2c161818a269607 0x2c1e2b683410ad5) (w 0x1cfe1c9873f0721 0x2be625c8b0515f1 0xe5a582c4b90e25 0x2c2618a8417001e))) (q (q (w 0x169a585c4b90a41 0x162a12ec5cb04ba 0x17122d3c5af07b2 0xda41c8425d84ba) (w 0x3c30e4b0d86da 0x2c3e1ca8391007e 0x972588c30b09bd 0x190c26f871f09ce)) (q (w 0x97625787d9096a 0x15aa38fc1610729 0xfc1ad4b1383de 0x144a1adc3950722) (w 0x1c0a58ac37106d2 0x187c37a46498c92 0x2c1418280108deb 0x1c0e1a683928023)))) (q (q (q (w 0x2c5e25c86391615 0x2c66272833b09c1 0x289a58dc0791301 0x12e45858b1d86ee) (w 0xcfc1a288e6963f 0x2c8e2c185f69643 0x78c592c137058d 0x2c8e5918a26964f)) (q (w 0x10a422c8adf0ee5 0xc4c072841895bf 0x11b4259823f0e86 0x25d449f857b0afe) (w 0x1b844868a3d122a 0x1d0423d84790d0a 0x1cd41818329025a 0x142c3d787cf0fae))) (q (q (w 0x1f4c1e687e30b2e 0x1f8451287d50fa2 0xf344a8423f8fbe 0x28f449f87d30e83) (w 0x1f7c3e8823f0fb6 0xa6c345423f8f96 0x14fc5134b298446 0x2a4a595c3030972)) (q (w 0x1f52549c42908b2 0x22aa596ca25095a 0x11a41a7835514be 0x2cb42378a5f88d6) (w 0x22ec48a893f1526 0xc4c2fe890d147a 0x1f5c0968b2b0fb2 0xca43e587d10f5e)))))) (q (q (q (q (q (w 0xe418289df0fa6 0x2cae51287d5047e 0x1c4a596c4bb0e25 0x12ec2368b2f878a) (w 0x24fc50884fd025a 0x2cac3ed8353147a 0xe418287cb13be 0x1f4c51287d5047e)) (q (w 0x441a68af49657 0xd3c36e4af5962e 0x1c4c1e2841308ce 0xc4c25784b70dc2) (w 0x142c57a87d90e8a 0x1f443f087cf0fae 0x8fc01c83050ae2 0x24543e98a250faa))) (q (q (w 0x2cac51e893f121a 0x14b4551846a9663 0x2cc43ed869106a6 0x24fc3e987cb0fc6) (w 0x2cac3ee8a3d1352 0xd8400483e08d23 0x12dc3a28b170022 0x15c43e887e10a16)) (q (w 0x1b8459583050606 0x1f3c3eb84790d0a 0x1f4c3f1869108f6 0x1f5411f80390652) (w 0x12bc5974011944a 0xd4c501846d0d23 0x26a400887db025a 0x2cac3ee8a3d127e)))) (q (q (q (w 0x8fc01c83050fa6 0x1f8c51287d50f96 0x8fe23788e28023 0x12b2551c0e50e85) (w 0x1cd41d98adf047e 0x1f7c2cb87d3079a 0x443e887e30fc2 0x29d211fca250faa)) (q (w 0x104c3e483c50492 0x2a8a56fc7d114c6 0x11a420c8467024e 0x16f455b85689547) (w 0x1c4c25784d109ce 0x2b7c2158aa3078a 0x249c54984ad08de 0x28f448a89c1127e))) (q (q (w 0x1f5c3ec8313121a 0x1f443f187e10f5e 0xecc19483050022 0x1f543e9823f0072) (w 0x13f45084ab7944a 0xe41d98ab715bf 0x8fe51287d5047e 0x10a422c86ad13dd)) (q (w 0x2ab61da8aac8d5b 0x14b43ed4ab78a5a 0x2cbe45287d89657 0x1f642ae88a51655) (w 0xd0419b86a1112a 0x1a8601c8399076a 0x2b8414d822305e9 0x17b42f585a30b42))))) (q (q (q (q (w 0x27cc3488a029657 0x1a4651e89a906a6 0xd8425781d90a51 0x1f6c57a8b270e8a) (w 0xe6455b46918d22 0x1ab436f84ad0fb6 0x1f743f18597079a 0x28f4493890d12ea)) (q (w 0x1f341818a0912d6 0x12b422c8ab48d5b 0x1f8435687df0d42 0x28244b587d10fc6) (w 0x1f4c39a823f0fba 0x1a863e68a250faa 0x1ab62cb83cd11c5 0xb2c35686910fbd))) (q (q (w 0x1a84237849b1656 0x1ebc3e787d70f9a 0x443e887e30fc2 0x249c49f85fd0d1e) (w 0x1f4c11f87dd147a 0x1cd419483050606 0x1f6a008ca250faa 0xe541a98313165e)) (q (w 0xcdc3a880730726 0x8fe1cc83b50682 0x1562348c1d9058d 0x42350c39d0a66) (w 0x4651287d5093a 0x12f2356c5951159 0x14ec4738a2709fa 0x1f641a284de8dbf)))) (q (q (q (w 0x11bc1858313095a 0x12fc1a989f30e12 0xc0c1d986df0fb6 0x1f441e680110e6a) (w 0x28943ea87d3093a 0xe6455646df8fbe 0x116454684148ea3 0x14ac3a848e38852)) (q (w 0x1d461828a67095a 0x11bc2468a7b08d1 0x1ad44b588e30ea2 0x1f744628a090d82) (w 0xf3400887350dbe 0x1f543e9849d0fa2 0x68236fc7df144a 0xa7c14b80db0c9e))) (q (q (w 0x172c26a84170dc6 0x1d142748313096e 0x1f8428588a50fb2 0x270448a86df0ae2) (w 0x36e3ee890d0e52 0x2a4214bc24904f5 0x148427387d9062a 0x14ec4738af90e86)) (q (w 0x1f6c1e383cf069a 0x484507846908d6 0x1f5c237848d0f22 0x12743e883290f5e) (w 0xa7e01c83b30fa6 0x14ac1a9825d0a25 0x15a43ed83c70626 0xd1459088e31526))))))) (q (q (q (q (q (q (w 0xa7c25684290672 0x2704394893f1352 0x1f844868a3d122a 0x12743e885710bba) (w 0x1b7c01c83b30fa6 0xa7e0088a250faa 0x59211fc23f0071 0x14bc455812b00f2)) (q (w 0x9743a187db0a26 0x1044189831501b6 0x2a4c3b983c7079e 0x116419c834511c6) (w 0x1f843d787d70852 0xca42b880110bba 0x1f4c3e886df0072 0x26a44868729122a))) (q (q (w 0x1f744628625147a 0x28943ea849d053e 0x1e440908a5e81b7 0x36c256846f091a) (w 0x24fc4798625047e 0x1f5c51e8a09118a 0xe419480110f5e 0x1f4c24e87d10dbe)) (q (w 0x34a008ca250faa 0x36e08c811b0166 0x148212ec1c10569 0x19440e6429f8c72) (w 0x13da36fc63f0c9f 0xac0d647358de6 0xa0a3a2c4e109be 0x8bc1de475184a6)))) (q (q (q (w 0x10623b9c56b0ad2 0xc223f0c3d101c2 0x110418448e38a02 0x13fc5814a258896) (w 0x137c19c86d894bf 0x117422a830894f7 0x27ae03c89ea951b 0x2a14548c40313a1)) (q (w 0xdf444c4a9389f6 0x14044e8489987fa 0x14f42b44aad860a 0x2ade27f89d0956b) (w 0x2bd62a189730bf5 0x193239ac1bd0e69 0x17ea0d0c1a10c36 0x942326c54305c2))) (q (q (w 0x2c0e16182c70182 0x2c9e182834113a1 0x2cc648689750af5 0x2cce18984b11365) (w 0x1d0a59ac4e709bd 0xd343694b37824e 0x2cee12382829673 0xa041fc84db084d)) (q (w 0xa8c07985db0bb2 0x2cf61e2842687f3 0x150c59fc2e50bf5 0xdd40f3856c9683) (w 0x14ec2908a270a46 0x2d1623784ac9687 0x12f446286b515ee 0x14f41d689d109f6))))) (q (q (q (q (w 0x28a4556803d060e 0x1f4c3ef83cd0022 0xc14183803c95ef 0x10640548b0e968f) (w 0x1b843718685061a 0x9a41aa81a0961f 0xe4405481b5002a 0x12cc189841909aa)) (q (w 0x17842bd857f161e 0x11e4540855f0ab2 0x1ebc3e787d708de 0x12b2054c6a1079a) (w 0x2c3e1c181a186fe 0x1f5c1d0838b1545 0x2a8e1e684670f5e 0xc3420c800f0729))) (q (q (w 0x88c30c8ae10c26 0x1f34551855f0ab2 0x16042ce859f015a 0x1f5c29084af0af6) (w 0x11a402187af0f9e 0x2c3c1e68467069a 0x2a435a8ab7007a 0x1b0448689c112ea)) (q (w 0x18a438588c511ee 0x1f745a389d109ce 0x28a400887e315ee 0x2a8e3ef87d30a16) (w 0x15642ce83a10e85 0x29c00a86d30bce 0x12f4189841909aa 0x119c1a68aa30fb2)))) (q (q (q (w 0x27044ba80a908d2 0x1ccc47b86c10d6a 0x18a4462890d0e16 0x2bdc4e887dd09ce) (w 0x4428587af0fae 0xf343f18a29168e 0x28a456a87d30fbe 0x7a42578522802b)) (q (w 0x17ec2fa85950af6 0x2a601e890f0a82 0x150c369c4af144d 0x13fc2ea85950af6) (w 0x24344ba80a90606 0xf3400a80111452 0x9fa054c7d30fbe 0x173c2bf823304d2))) (q (q (w 0x9a60c980d50b2a 0x119c472834d0a4d 0x150c13485f508de 0x9a627384d5079a) (w 0x149c091834d08d9 0x19340f487910f96 0x9fe2a185fb1682 0x17cc2348a310f21)) (q (w 0x8cc13f846f091a 0xf342ea85950afe 0x27044ba841904d2 0x231448686c10d6a) (w 0x2a43ec84bd0626 0x28a43ef87d3079a 0x28a456a80150022 0x14b42b98674802b)))))) (q (q (q (q (q (w 0xd4c3ee8a9d074a 0x1f7c3e9847513e6 0x14c44c040a98fb6 0x144c18b830f0082) (w 0x1f6425884d10a32 0x26a450d80a909f6 0xf2c1e986b51382 0x27cc462890d147a)) (q (w 0x443d787cf0fae 0x11d43ed83530fbe 0x1f72054c4e70fa6 0x179c295852d0ee6) (w 0x175418283070b2a 0x44314873313a2 0x2a43e984750fb6 0x2a600a87d50fc6))) (q (q (w 0x11bc23b8b3f0f21 0xf34196803a84d3 0x14ac13489f315de 0x1f741d288970ab2) (w 0x1ebc3e784c909f6 0x2a43ea83530022 0x23dc314870b09ce 0x543ed88c50d6a)) (q (w 0x187201dc7df0fa6 0x1f2c4ff81c907a6 0x11cc23886a70d36 0x14643d787cf0fae) (w 0x72a13fc5130a56 0x10430d8653025a 0x9fc4f9846b07a6 0x134428c8317061e)))) (q (q (q (w 0x26a401d87d90962 0x28f435a89c112ea 0x1ebc3e788c5121a 0x543ed83530fbe) (w 0x139c05487d50fa6 0x156419787348077 0x1f741d288970aba 0x1f3c3eb852b0a92)) (q (w 0x9a413fc4c90b76 0x293a134c47108e6 0x15f411e87c90546 0x1f2c2ea85db0b2a) (w 0x12c4289852b0d4e 0x25d44d482690fb2 0x243451e870b11ee 0xd4c3ef8629118a))) (q (q (w 0x1f543e980150fb6 0x9a601d80110152 0xc241b2827f15e1 0xf341e587d114be) (w 0x27cc38588f70d6a 0x12fc3ef8629118a 0x1f4c00a87db06a6 0x17542d882690faa)) (q (w 0x2a605480110076 0x15f411982b3147d 0x4740e085d50b2a 0x25d44d4846b0a32) (w 0x23144868a3d0d6a 0x9a405487d90962 0xd4c3ef80110076 0xee3e980150fb6))))) (q (q (q (q (w 0x179a054c46f1501 0x156405489f30ae6 0x18a454e870b0e66 0xec3e983530fbe) (w 0x543ed87dd0a5a 0x444e884e709f6 0x9a63f1803b168e 0x274213fc31315a9)) (q (w 0x270413f84d109ce 0x9a43ec84b1121a 0x4400a87db0fbe 0x11b2134c03b168e) (w 0xd4c3ef83cd0c6e 0x9a43e980150fb6 0x231435a81a115aa 0xec134890f007a))) (q (q (w 0xe420d0c01109fe 0x27cc2378a811622 0x1f7c46288f7079a 0x1f4c1a9803b0342) (w 0x2b5400a84bf0fb6 0x192429c41a18076 0xccc1b785530372 0x26a41c884d10a26)) (q (w 0x243451e88f71382 0x1f64258827f118a 0xec13485dd0342 0x1f5c00a87db06a6) (w 0x1f7c3e980110b76 0xee1e58aa0802b 0x25ba0d0c8ff08d5 0x277c55a41b9879a)))) (q (q (q (w 0xf3422d8ae284d3 0x4451484470fa2 0x563e987df002a 0x243213fc51b0371) (w 0x76416142b392ea 0x1a4c25a436f8492 0x11ce0778ab28797 0x149e0f781f102b5)) (q (w 0x2baa2b9c2490589 0xc4c5974637874a 0x1a404c46498616 0x1a4e2a485f68ceb) (w 0x1a9e1848547115d 0x12bc39aca070b15 0x12743e8831309a2 0x139c5a3890d1382))) (q (q (w 0xe43b9c4ff0fb2 0x1e4600880151452 0x14b42578a270fb5 0x27042f384d10a56) (w 0xc4c314890d0e66 0x1f8c181849d0fa2 0xe427f87d909ce 0x165400880151452)) (q (w 0x92453847918f22 0x1f3e25c8a5e8f97 0x22ac20c816308d1 0xe441ca835500fa) (w 0x1f6c51987d10c92 0x1ad42f385330a5a 0x231439988f70d82 0x1ebc3eb87d30c52)))))))) (q (q (q (q (q (q (q (w 0x17542ca87e30652 0x28a401c84570f22 0x13420b1c011002a 0x192457c87d90da6) (w 0x14ac29685530fb6 0x1ccc35a89c10bce 0x1f4431488c5121a 0x1f8c18187d3093a)) (q (w 0x115c3c885d50b2a 0x4400a8a290072 0x1404508416382c6 0x2d1c0b187dd13be) (w 0x4451480150072 0x1f4411f84ac82c7 0x1f4c46288f7093a 0xe422b816308de))) (q (q (w 0x58e00880151452 0x58c2d587730ba9 0x54514803908ae 0xb5439740118022) (w 0x58e25884d0802b 0xc2211fc4fb0361 0x1a40a845538b62 0x1b4e117856c8c93)) (q (w 0xa8c3a2472f8a7e 0x10fc18447738bb6 0x1e460968164887f 0x12523d7c5970bd5) (w 0x88c30f47d7860a 0x13c40cc84d2912f 0x13c62bb826c8333 0x15de34287210b49)))) (q (q (q (w 0x15da390c3771385 0x64247fc25f07e2 0x16b42c549ff851a 0x179a514c3d9140f) (w 0xd247fc5ed11fe 0x9341644a31803e 0x273e1bb89ce9467 0x193a51fc4fb0ee5)) (q (w 0xd1453c464f8006 0xf3420a4a4f89be 0x2a761e684129503 0xae2550c8d50589) (w 0x22642ea4aa39202 0x15042fa4ab38bea 0x2ade47b86fe956b 0x15a2528ca510021))) (q (q (w 0x1f8c2a385f50b9a 0x272c56387dd14a2 0x4439e84ab094e 0x17da39ec011159e) (w 0x2b1c0084a5183e6 0x2a965528010958f 0x23dc36086b50de1 0xd4c25884d10dda)) (q (w 0x1f7c5a183cd0fb6 0x1f6453284bd0626 0x1f4427384fb0a02 0x18443ea87d3093a) (w 0x2b1c3ee8aa50f9a 0x15242b446f18022 0x1bc42ea85b113be 0x2a943e686110faa))))) (q (q (q (q (w 0x1cf40088ac70fba 0x16da008c011159e 0xd1428446f187fe 0x168c2d08ae08e7b) (w 0x1f6609184688fab 0x171a3eec4b914f1 0x7741634a659252 0x2a960e0820294f3)) (q (w 0x14a2563c29d0ff5 0x2a7c3454acf8972 0x2b8e1a9846a95ab 0x2bae27984f515c1) (w 0x2bc609281290c39 0x186a57bc21b0c31 0xc2257cc1270256 0x642587c48b090e))) (q (q (w 0x82c0d64b118436 0x12bc59a4b2f8046 0xffc1fa858a966b 0x2d2e04182149693) (w 0xb1a5a6c22d0425 0x6842524b4f83be 0x8ac10941a1825a 0x8540f3821696a3)) (q (w 0x114413489ca96a7 0x2d5e116821496ab 0x6e25acc3530a31 0xd820dcc313123e) (w 0x247e294852306f2 0x2d6e0ab80b502b5 0x2d760f781f30bf5 0x280a5afc5bd0bcd)))) (q (q (q (w 0x30416146db8db6 0x7d40aa4b61858e 0xb2c15c4b6382a6 0x2a4654885d496cb) (w 0x27425b3c23d0af9 0x1b9c2bd4b698a0a 0x15ec4bd826e8dcf 0x17542ed8595050a)) (q (w 0x2dae115896492f7 0x2a5b6c3750779 0x93c2c94b6f817a 0x2dce0d3828096e3) (w 0x13925bac1ed0ad5 0x266c15b4b77835a 0x1be637c85169337 0x17ea5bcc34509c5))) (q (q (w 0x65c4c14b6596ca 0x8843aa4197833e 0x2dee11e857e833f 0x139c2ca86150ab5) (w 0x80230ac5db0bb2 0x8f41354b7d8cc2 0x195e32b820096ff 0x2e06346813d04d5)) (q (w 0x13922f9c5f30b6d 0xad25c1c023004a 0x17ea5c2c23505a6 0x136c0d84b878a9a) (w 0x2e2e258857c9713 0x17da5c6c5010ad1 0x314127854305c2 0x2e3e2d5858d0b16)))))) (q (q (q (q (q (w 0xde629183790a51 0x157a5c8c3130729 0x19741034b938752 0x2e5e0ce891c972b) (w 0x4e25ccc0e70829 0x5dc3ab4b9b82b6 0x2e7e468881b173b 0x1fc1c94ba18146)) (q (w 0x2e960b9878c9747 0x217c3c18183103d 0x2ea629f8522974f 0x14a4163805706c1) (w 0x7641bc852303ee 0x1634062824f1757 0xc8c5bb4bad8b16 0x22325d7c361000a))) (q (q (w 0xe941c94bb18c1e 0x29163068a449767 0x2ed629181f7058d 0xb444d7c9af0bf9) (w 0x8440278ada976f 0xb1c5b08adb8426 0xf8a5ddc1d11773 0x100c2da43e387ee)) (q (w 0x2efe2fd8bbd8bee 0xa0a5e0c22b15b5 0x16e25e1c1a501de 0x20625e2c58d155e) (w 0xd40894bc786a6 0x2f2e13982a69793 0x13925e6cb190645 0xc4c40b4bcf8972)))) (q (q (q (w 0x12e42704bd1903e 0x150c5de864c97a7 0xb845814bbd85c2 0x2f5e1fb83e097ab) (w 0xb1a5ecc5430a45 0x1eb25edc1d11346 0xef25eec47508ee 0x277c2b74bdf860e)) (q (w 0x2f8e29d856a97c3 0xe4a5f2c3530721 0xc2c1cb4be786a6 0x2fae0d2828297d3) (w 0x2f743ce847f10b5 0x1db42cb876888ff 0x2fb62d585f697bb 0x2fbe1aa834f1155))) (q (q (w 0x2b225f8c1df123d 0xc1424d4ac98b2a 0x11fc4b84bf38606 0x25c624e83e088ff) (w 0x2fd65c181a90429 0xbd25fbc083041d 0xed41844b819702 0x9c10a4bf9875e)) (q (w 0x2ff65b78bfb8042 0x12525ffc28104f6 0x100c4af837d121e 0x2f7e1828bde9803) (w 0xf061e083030785 0xf0e0f681f30421 0x300e10f84e90ab5 0x2b7a602c0330225))))) (q (q (q (q (w 0x17ea603c30513be 0x15aa600c5f71802 0xd4c5624c0989f6 0x30361a689729817) (w 0x71451e89a90a29 0x28f449f8ae2981f 0x304e1db83089823 0x1342355c6ab09a1)) (q (w 0x14b450546e78dce 0x174c39e4a0b8c02 0x305e0e28514982b 0x30661a283391149) (w 0x306e191800707c1 0x93a60ec8f90409 0x9cc2ed4c1f8502 0xc22610c4ff1632))) (q (q (w 0x17ea611c53d09fa 0x13fc1844c2588de 0x30a602b813e984f 0x252c43486091125) (w 0x2794483881a9297 0x204421b8776920f 0x1fec21b877493cb 0x1f661e687d89857)) (q (w 0x94a616c3410a11 0x1352617c587018a 0x159c1094c318626 0xefa619c3410a0a) (w 0x221a61ac305060e 0x1c2c2ac4c3786a6 0x30ee02882109873 0xa0413d80bd04a5)))) (q (q (q (w 0x26b64d685c6987b 0x85246fc1e111bd 0x1fc0b24c3b9876 0x17ce20185f2987f) (w 0x26fa1f1c0c307c5 0x17fc3d749bf8c02 0x26e630089b88f5f 0x2faa620c1d516a1)) (q (w 0x110c57e4beb81ee 0x300e3038c0295fb 0x15da1ebc2fb07ad 0x183431b4577898e) (w 0x29be3038a6e8c6f 0x2bba4f7c5ff13dd 0x181c0dd4aef8c1a 0xfe622083f88377))) (q (q (w 0x2baa220c4c515c1 0x13143ea4ae18986 0x65e0c481968fab 0x1852277c4c309dd) (w 0x1404446158c02 0x123c57e4087810e 0x1a8630086a08113 0xe52575c605176d)) (q (w 0x2bf618983a700ea 0x1b1645284b90d89 0x134a1dec37f0779 0x7b41084bb78962) (w 0x31160c982149887 0xd82623c6e3096d 0x1c0d84c4986ea 0xc4c43f4c4b84a6))))))) (q (q (q (q (q (q (w 0x30ec0428214989b 0x31460108280989f 0x2852629c0c30b25 0x15456d4a158496) (w 0x138458c850898ab 0x18f433c82a098af 0x21fc27488928543 0x31660f3893a8cf3)) (q (w 0x2a27bc6f509ed 0x13a444246f5834a 0x1f6440c4c5b90ee 0x2f3427247d988de) (w 0xd341a989cc979b 0x211c2cb884a939b 0x317e05d813898bb 0xda630c1d50421))) (q (q (w 0x2ec1624c638692 0x319e079827c98cb 0x2f12634c6a50271 0x1bf428c4c6b8492) (w 0x31b62a485fa8dfb 0xb0a637c3cd0af5 0x122c4e44c7183da 0x31ce1d487689393)) (q (w 0x1a2263ac52f1301 0x165c3fd46898c82 0xb1c02b813898ef 0x30ac3f54c7996c2) (w 0x31ee27485c69857 0x14ac29689350fe9 0x31fe0ef8bb898fb 0xb1a640c6c10831)))) (q (q (q (w 0x9c13e4c8385be 0x127a642c249052e 0x123409c4c87884e 0x31460118c509913) (w 0x322e1a0833f0bb5 0x16da646c45b01f1 0x13c4d14c8f8492 0x69410b4c918592)) (q (w 0x324664882c29927 0x148a64ac1ef1875 0x69c13d4c9783e6 0x17fc52387ae9933) (w 0x11a456485ea948f 0x18a435a87331593 0xc4c26b4c9b918a 0x175c37885da993b))) (q (q (w 0x2b8421985c4993f 0x2f32650c5ff0882 0x8f41364ca3834e 0x329e15285d8994b) (w 0x18a4493868d1655 0x32ae2ff8ca9947a 0x2d82656c2b30afd 0x47c3ce4caf83a2)) (q (w 0x71437c88ce9963 0x305c38c857c8df3 0x1d1238cc23d0962 0x7144d04cb389f6) (w 0x32d637984f89343 0x213265bc4b110a1 0x4b46584cb986a6 0x2a562808a949963))))) (q (q (q (q (w 0x9aa65dc9df0959 0x12c40ce8c171356 0xfb437949ab847a 0xcbc0de84f906d6) (w 0x135c28c85810afa 0x7144d5820109a6 0x267c45889130962 0x9ac33789850ce6)) (q (w 0x1dea27cc19d047a 0x188a337c0e701ae 0x7143fa4623833a 0x3643f546f38fca) (w 0x1e0a337c66f0eea 0x1fd206bc19d01ae 0x5cc3af49ab97ce 0x1a0415c4cbd82de))) (q (q (w 0x80c47c83928d03 0x2df65be85fc91f3 0xe5a65fc6011411 0x330e1898cc180fe) (w 0xbd2662c0e704dd 0x7645ec46578cae 0x331e0f7821097b3 0x732664c07f0409)) (q (w 0xad615a82b70082 0x332e07680f10015 0x1dfa666c07f0f21 0x1dc30d4ccf82e2) (w 0x2dee1e68b7a80ef 0x33461a180910069 0x146028804703f5 0xe4c189835310ed)))) (q (q (q (w 0x22544114cd3872a 0x181456a4895936e 0x183c305888a936f 0x1e6c24584ec95ab) (w 0x5c43c14cd58892 0x3366124858e99af 0xf0a551caa308d5 0x7cc04f4cdb834e)) (q (w 0x11bc0ab4cdd83f2 0x33861a9883a99bf 0x145a671c2d70c3d 0x15c461e4ce58382) (w 0x137c19b86d899cf 0x2d7e5af84a499d3 0x33ae14a828b0c3d 0x2a648c1dd1921))) (q (q (w 0xd3454b4ced826a 0x156c2df85e899df 0x171c2f1855a8b7f 0x33ce58c830899e3) (w 0x20ea375c6eb09a5 0xdb42ac4cf5825a 0x225c3ea8b2b0d36 0x172c2d185a1065a)) (q (w 0x249c3948a6d0b8e 0x24344b588b10d1e 0x88c65f85fd147a 0x14da67bc4e905a2) (w 0x7841094cf986e2 0x13945c1832299f7 0x267c28a4cfd9632 0x34060d2821499ff)))))) (q (q (q (w 0x20ec681c12d1485 0x4a609486129a0b 0x205c16886051a09 0x1762682c8010382) (w 0x335408a4d0788b6 0x14d2684c14102a6 0x33fc65f45358c7e 0xee42b64cff8a5a)) (q (w 0x15bc10c868a9a17 0x229439d83370d1e 0x16541848c230bd2 0x14ac29e858d155e) (w 0xb44302893b0972 0x11e427784d28e77 0x326c0c9823508f6 0x86409682110cfa))) (w 0x28244db883b1162 0x1edc415858d095e 0xb4439d88411092 0x73b8c0a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(8,1425454),(10,7708172398800220013494626989596701),(28,1094498417932353582),(29,284756435538809090376894529542),(30,8301953677456122576942),(40,1062952877964779659),(59,122406174417886808991981574),(67,11678122127),(68,9335146994218279608473),(84,123709554401361),(107,8486186851289478258711),(109,7969948304129068834952),(148,117570471193471488425607174),(151,1139544861244621013),(157,12483526811),(158,3383607),(167,121508719665298),(177,13208386729564038815814),(200,1819509228529057826),(203,255045873673483133110011969546),(204,13208413748962376736809),(207,6862837375892594237487),(208,316941969902793790644191576123),(209,10847144912192706764806),(220,34760417753075723381850126),(221,113652604392412726822567977),(229,1342104577880973322),(230,1342130966160039946),(231,1342130966965346314),(287,9187564044322335940742),(288,11289668611578937106450),(289,34458075451054643992657938),(290,11289920815357093109778),(302,1414224295265525810),(308,8892389116998885998797),(319,4722884453457749278807),(331,1094477526137757862),(335,15772434634),(336,247607352773361936419373989912),(345,3039360),(346,94911671576630870917136430),(384,14499591248083033849922),(396,12027736550504451858438),(429,100957481266341228285886534),(439,1094503914685292727),(441,129661279064764051601571852),(444,129207784546474),(478,1067476271016509584),(480,131956429430928),(481,15906234534),(485,282281160255261593010564563010),(490,12470404365078758055954),(491,282280555275775397087943393298),(497,133055739748507),(508,9187518998433074962585),(536,576514084792107088),(543,1139547609688015048),(544,2535581007851665260734022372622370),(569,1040432681274515591),(575,138553498763357),(576,2028478672963555933725056765018140),(587,138553499295900),(588,14056995507047899037784),(601,194620672491619),(602,194621209362531),(603,194621209395299),(630,123709622419609),(631,299613227610234533880162320418),(632,93696068076206599713513494),(635,297137347494842340577020018722),(636,163354646046384696539016463816118745096239),(653,2809984),(659,120958158610580),(666,277331515939669825596508405794),(667,307042076882518956593744773186),(668,1639378441600868428),(681,1139547611365736648),(697,1094478076094898330),(699,297140974714950986839901093940),(722,13724918087124272185396),(723,1139544311555875029),(724,13724936103172250435636),(735,63145794043468081231188187460934246448),(761,134706416558269),(766,3539072),(777,14351864145614343323654),(778,616559428347343398083389521968),(779,14499438098204019736582),(780,1747451634491129890),(781,14942159955973048975366),(782,15089733908562725388294),(783,1842027226665910306),(784,3449143),(785,31435871654542306642878486),(786,3514655),(787,3547451),(788,3383424),(793,2547999),(795,13577366650333239771233),(796,130307900326090),(797,3350817),(798,1769969632627982370),(799,1787984031137464354),(800,1805998429646946338),(801,3187043),(802,3186983),(803,846779546028261515),(804,846763051944411281),(806,139103993299131),(807,262463237301818387918158381062),(810,3350827),(811,316932297315487604913977245734),(814,2482304),(816,3547439),(818,1085497266327126161),(819,11437526296992653131814),(822,1414228693312036890),(823,117659959230487),(824,1400645875545751590),(826,792719855811936392),(827,3547447),(828,9298276032309361516649),(829,3383611),(830,576493741612089370),(832,18136064226218758803505166),(834,14942313105852063088706),(836,1427696060947824674),(837,11806479192865622130736),(839,3547457),(840,129205234262170),(841,139104597450940),(842,277331515939669829996165791810),(843,3318087),(844,12322906983029065572432),(845,15052993570294320398402),(846,3318091),(848,1657393389933232205),(850,1090000867430719627),(851,76473745663681218024734920),(853,1508763056686776390),(854,1103452285570842680),(855,129206173646947),(858,3514715),(860,9187559539076259971256),(862,8523350641186648252554),(864,3514711),(866,8966176093294126874824),(867,4722884447410435317789),(870,972895731105456151),(873,132506990542993),(874,1544791853705740358),(876,1044962122311319752),(877,896342341883292443312474710090),(878,122408203798455938494070850),(879,262473513392659556898819031050),(882,3383655),(883,35063091988392191936053318),(884,116560246309013),(885,576517933821083686),(888,138554908754137),(889,8633913996085943459883),(890,824254950284607626),(891,3383659),(892,32644945066125572801159182),(894,1562807901146923050),(897,183632065593358),(898,262474119589653374185372729350),(899,1643868843061608482),(900,4722776358269995270214),(902,13651153631026661179442),(903,3022976),(904,4722848424660730306640),(905,9298276039463033012434),(907,1053908840372183095),(908,287236849716500806075570118703),(911,183623811121175),(912,121510599155912),(914,2842959),(916,3449209),(917,13872496542763753201752),(918,576517933821083735),(919,132506923434129),(920,837771247530205330),(922,1099011914909532372),(923,101167352135815),(925,1520418181214753899191741976450548743764204643156203339831),(926,136355549880537),(927,100957333674372041076719688),(928,12765664871794137030715),(929,247615514018863101733507317766),(930,1044962122311057582),(931,576509136654090262),(932,126455515504777),(936,8929061901822569136274),(953,75264192600716640590872729),(968,1288079525166628878),(983,14020088512500852293692),(997,8966153550553824026798),(999,9187573052624927908041),(1002,2535600817311215543840439949131810),(1003,1008927826257715356),(1004,104580237375507793432764445),(1006,74962367014719950362837190),(1008,1540294300318351379),(1098,1080959577744613423),(1099,123616834470152191827386402),(1100,14832836817),(1101,576527276448301081),(1102,1400645875545718798),(1103,9150621011627119288416),(1104,119311240405195),(1105,103366643826715),(1106,1094503917638443206),(1107,119311441690777),(1108,3383599),(1109,2028466291749516060052333485178886),(1110,576527280542253112),(1111,1139547611231781084),(1112,3481959),(1113,576527280542384216),(1114,586854611351677453964606570566),(1115,576522881690370096),(1116,71334740879533037279838348),(1117,3547423),(1118,1058448728514674830),(1119,828762948495417479),(1120,103366643761179),(1121,1094478076094898346),(1122,3506304),(1123,2351232),(1124,2547840),(1125,2482463),(1126,101167351095319),(1127,11142315338119512449038),(1128,15033565249),(1129,1044962120431952007),(1130,1094477525801844870),(1131,1558304301049856026),(1132,109962371203209),(1133,968384434159337639),(1134,8560077448862814265434),(1135,1062978716488294539),(1136,132506923163787),(1137,1121528814004502732),(1138,16980541611),(1139,1139543212648366288),(1140,1121523864993988761),(1141,1121523865665077401),(1142,1139547611231568050),(1143,851266649557827642),(1144,3514721),(1145,3481935),(1146,70374113460238),(1147,3514703),(1148,2951812344557387202574),(1149,102814874558598),(1150,3383643),(1151,4237315833064303522959802078134545244209348674),(1152,2842939),(1153,3416379),(1154,8264992611671437213754),(1155,16913268865),(1156,3121499),(1157,247613398103517356856889901090),(1158,3440768),(1159,139103322218696),(1160,1040432131049119914),(1161,3481903),(1162,3449175),(1163,2810143),(1164,1414180314733232170),(1165,963870386218524806),(1166,576487143736918030),(1167,129207784259722),(1168,96768768458891),(1169,1117010367546572857),(1170,1040432131183337622),(1171,3416445),(1172,1117015865104793657),(1173,14315123807345938333762),(1174,1139547611231617208),(1175,9335174031210012147865),(1176,103366643826827),(1177,1058448728581857446),(1178,1062978718233223343),(1179,1400652473420890154),(1180,1139547611231699122),(1181,1094504467595583658),(1182,3383631),(1183,3416411),(1184,2842967),(1185,16644055165),(1186,1139547611231748312),(1187,16644055153),(1188,9187528005075795230806),(1189,138555109933185),(1190,136355549806721),(1191,16644833409),(1192,1558304301049856059),(1193,1044962120432017583),(1194,1040432130981970062),(1195,1089997560506671187),(1196,1134992872366907451),(1197,1117024656030490688),(1198,133046746112064),(1199,139103053611165),(1200,13208413754460270542886),(1201,8634085096041432768608),(1202,1117025214578606256),(1203,842274297670213779),(1204,132505715417264),(1205,3481969),(1206,2842752),(1207,1540287703315832914),(1208,123709286932626),(1209,15772238013),(1210,3449203),(1211,3039547),(1212,132506721845357),(1213,5050894460773731803735194545209366),(1214,103366642786347),(1215,1400645325454360590),(1216,2028448957264014187361744988487686),(1217,247607957051741242705001398278),(1218,3416435),(1219,11437445227251558137903),(1220,1116976274834137143),(1221,8597223194669492920498),(1222,11142297321521912561678),(1223,13208332681418425950255),(1224,129207784136843),(1225,129207784038539),(1226,1139543212648317098),(1227,1666466560019808306),(1228,73752592536779443454320793),(1229,18136064262251954405949466),(1230,132506923630768),(1231,3481963),(1232,32644945066126123295170586),(1233,12685009038),(1234,11585073225236054728730),(1235,13355929156954310008879),(1236,3416427),(1237,100953939833753197487767566),(1238,931007381037248891014305611832),(1239,576493741612089386),(1240,132506722107501),(1241,1612416766616289350),(1242,1080959577744744497),(1243,562985691509096496),(1244,14020088508102268911676),(1245,1116927895785627673),(1246,1062970470955974720),(1247,13577366650333239574576),(1248,3449191),(1249,121510599164104),(1250,8560262096448073392192),(1251,9150670557827942711496),(1252,1013431426757615773),(1253,136904298930380),(1254,1062942976655319104),(1255,121510196502728),(1256,9298280542513307254996),(1257,113643749955257344492765209),(1258,1053905541636317248),(1259,9187577558973267247304),(1260,1914089222441615402),(1261,8486326530506415587462),(1262,2028404386284037923460473700827142),(1263,132506252378321),(1264,1094477526070509718),(1265,1094477526070542490),(1266,9150422813659485626426),(1267,119311374540934),(1268,133605831188693),(1269,247613398103517356855681761295),(1270,1094498968359362743),(1271,563016481593032760),(1272,576511335945879578),(1273,576519582350270546),(1274,563003285842837578),(1275,1085489020191482032),(1276,127007620407462),(1277,1099011915513651410),(1278,139104597278909),(1279,122105197422657604107534370),(1280,13873054995715153789016),(1281,13356005721448725102666),(1282,1121528813870252208),(1283,1121529913046376658),(1284,3473536),(1285,563012083009781840),(1286,132505110650929),(1287,1558304301117038621),(1288,16175136976),(1289,1121528814205984976),(1290,8965941876972687024262),(1291,1040427732666998930),(1292,7674746351355872551052),(1293,12765709902292852490266),(1294,35063091961364546388115530),(1295,1099011914909311159),(1296,69521204589670402100478086),(1297,576491542320398358),(1298,136903762043084),(1299,129758144512204),(1300,1121529913046393045),(1301,4722884447410435317786),(1302,2744448),(1303,70373710807054),(1304,109962371137673),(1305,1094477525197996179),(1306,576529479565541436),(1307,7969817682696907849863),(1308,1292563883072307222),(1309,8966176068551893532811),(1310,3408000),(1311,75264524642109967362801817),(1312,1121496923670519958),(1313,576493741612023834),(1314,1657386792527921249),(1315,563016481593065532),(1316,576529479028670524),(1317,576529479565672508),(1318,9187577559523492823249),(1319,9150666051479267909830),(1320,139104597016753),(1321,136905372786896),(1322,157231907782663),(1323,576517383058546710),(1324,1058456975657287850),(1325,576529479565672540),(1326,4722929496601989488731),(1327,1121523315976626377),(1328,576493191252230170),(1329,576509136654090295),(1330,7626800096939074717809861051875424),(1331,9335169527061367455956),(1332,1950088878576943126),(1333,4722929494952654798896),(1334,13208413754460270772294),(1335,544999334170386520),(1336,1035929081647349934),(1337,123709823778905),(1338,9298276039462093471922),(1339,576510784042319914),(1340,846779546028163211),(1341,1044962122311344342),(1342,576527279736946744),(1343,13208891140419489685574),(1344,12618090910408166268950),(1345,8523413676186859257991),(1346,1121530463808970968),(1347,16980541660),(1348,12550815898),(1349,132506990543037),(1350,136903761952921),(1351,1396163716999209010),(1352,9298280542513307295960),(1353,76171514204273961841959128),(1354,76473745668184818726019297),(1355,1558296054712582203),(1356,103366643630131),(1357,1504258906229702730),(1358,12618090910408166268998),(1359,2629760),(1360,8965964399367460831366),(1361,27808651491857247890653210),(1362,1360181098931675150),(1363,8117337594290481823883),(1364,11326598117525976858630),(1365,101167351906343),(1366,9298280542513911234761),(1367,133605831123122),(1368,576511335945814042),(1369,9335174031760506552529),(1370,1139544861915709645),(1371,2974031),(1372,1121520017039032473),(1373,1612345848116297815),(1374,9187573055923462873301),(1375,2028456387322249135360833805762570),(1376,103366642786331),(1377,1558314197728321565),(1378,70374113493006),(1379,9150404751430072582169),(1380,63145348115199028455494669118218928154),(1381,2028466291749516060051783729364998),(1382,1139543212715376848),(1383,1094503917571096746),(1384,1562797455048327190),(1385,1558314196654506013),(1386,136355549028417),(1387,3039579),(1388,1878051077896093722),(1389,792729753094414482),(1390,1932092624492707862),(1391,132506654998729),(1392,2535600816102142132265419658395682),(1393,1558304301117038618),(1394,2028466291749552949036331521163270),(1395,247615514129584100224161562642),(1396,15385161086953331720252),(1397,562985691509047338),(1398,8117522258917835604108),(1399,62128917282904),(1400,15089733922307694616582),(1401,183623811153947),(1402,139103993299146),(1403,117269494144196338226946082),(1404,14942272563556993163270),(1405,139104060407985),(1406,12322888965331752443921),(1407,4722929499351238410332),(1408,114852675792886373922201692),(1409,1089974476467519658),(1410,76171477315286115515269330),(1411,132506990485680),(1412,12619077197077225750535),(1413,1094504467595583690),(1414,183624683593798),(1415,123709890822301),(1416,122105197422654854925770786),(1417,132506990739645),(1418,1630361895557636173),(1419,133606435250378),(1420,127008761258150),(1421,2028448957264014187361744988528646),(1422,1062978719844114635),(1423,1094504467595583709),(1424,1139543212648243401),(1425,76473524271223836979593404),(1426,846779545692643467),(1427,9298280542512233455817),(1428,96718677800186443045756969),(1429,34714232180086052712446159812967899255549509206050),(1430,76171477315285565692346578),(1431,100067437764751),(1432,576524531696156754),(1433,13208918158718316372055),(1434,127006881423459),(1435,247615514018863101733507391494),(1436,129207783759947),(1437,842273746773524627),(1438,972895730300797011),(1439,139104060407965),(1440,139103993299101),(1441,139104396075234),(1442,123709555343453),(1443,1013427025824710702),(1444,133605831155925),(1445,792729752825897095),(1446,1085463728873414798),(1447,1058449279075868826),(1448,132502896590990),(1449,11745411214),(1450,9187564045425740357849),(1451,1085463728604979342),(1452,1630361895557619754),(1453,990895282651816076),(1454,16980345009),(1455,63145469524914422804438884659992690768),(1456,103366643761299),(1457,120956816408724),(1458,94910011955220149545811994),(1459,13651113095330338922551),(1460,623997044361407791259610415304),(1461,1117025214578606255),(1462,1008921229120831632),(1463,98416425255046),(1464,8966135548799832473746),(1465,1040432681274695830),(1466,132506721845419),(1467,8523413684433464967302),(1468,1040450824424702118),(1469,111829918476942290041921591),(1470,576487143736950822),(1471,11437499272096421175334),(1472,316932297315487608762469318694),(1473,127008760782983),(1474,11585118260682304167978),(1475,139102986543292),(1476,1049448126262599814),(1477,13651113095330943262770),(1478,1121528814205796553),(1479,9335174031210683580598),(1480,1504258906229702670),(1481,13577380161131920097297),(1482,576486593645559822),(1483,4722830383871055749134),(1484,1540279456911474743),(1485,66497856752715635302170762),(1486,9664471104),(1487,1835152),(1488,1008920677552586888),(1489,183623811153967),(1490,138548666663009),(1491,126458870825062),(1492,132506923581610),(1493,15772434619),(1494,1099011915513610422),(1495,571996610354779223037291446446),(1496,1135039056150757441),(1497,1504264404458881038),(1498,1058470169796755610),(1499,13208386729564038815782),(1500,846779546095444138),(1501,103366643810479),(1502,1139547061408850107),(1503,1139547061408858300),(1504,1085463728873496722),(1505,824256600088977543),(1506,1135043461848514738),(1507,7181262912),(1508,65289373645952675547840646),(1509,136351858450599),(1510,1040455773099180166),(1511,1094503917571063974),(1512,126458199072832),(1513,1094503917638443174),(1514,1139543759182545066),(1515,121510397894802),(1516,139103993348283),(1517,102816082509966),(1518,9298248963432396005392),(1519,123159598211216),(1520,1085495068646342832),(1521,1139543212648366256),(1522,1504261105521393734),(1523,1504261105521393678),(1524,183631797108750),(1525,968374537145409671),(1526,1139547611231781052),(1527,247615514129579596624601300998),(1528,1058470169796796554),(1529,138553297805468),(1530,1040455770549117063),(1531,6494042137350181625991),(1532,123709286916241),(1533,96768768532615),(1534,806241102067851402),(1535,6789226074625692450954),(1536,1139540462124204220),(1537,111225640025577860217970735),(1538,7969898747490334834833),(1539,132506655137993),(1540,1121528814205984944),(1541,576519582283071502),(1542,15772131403),(1543,4722852930459850465327),(1544,576519582350270490),(1545,1085484072456257681),(1546,131957033476281),(1547,13355929156955920621615),(1548,1094503917571219657),(1549,963886882651439303),(1550,1508732266602610702),(1551,6863017556168821358738),(1552,75264155684704996470218931),(1554,139104060145757),(1555,1121524415823773900),(1556,111612913737874),(1557,9150548930945954291766),(1558,136355549880529),(1559,134704335896755),(1560,1612345848116207654),(1561,8597218681173656813710),(1562,131955691233424),(1563,1135035757280059467),(1564,15200693639618629533776),(1565,96768768655499),(1566,1089973376754573478),(1567,157233317101590),(1568,132506923163790),(1569,130303940485286),(1570,96768768458791),(1571,224308023345251),(1572,14027415690),(1573,8929260061856313491623),(1574,1135033558256771143),(1575,792729752825888902),(1576,101167351849095),(1577,1094498966211616915),(1578,792729752087707787),(1579,1117024664487215270),(1580,1094504467595583665),(1581,9150639029324163661929),(1582,9298249001915302977622),(1583,85772310077578),(1584,129204428857510),(1585,128103306305670),(1586,846779546229465235),(1587,968375087236792473),(1588,8929287105992522424466),(1589,9298276039463032807607),(1590,139104395952316),(1591,13651113095330339184727),(1592,130304745889970),(1593,1089950282312196177),(1594,153825742750172195952898288657786420150278),(1595,9150404784419448447030),(1596,914334090999971996),(1597,113643749955257346237980728),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1602,1094477526137757831),(1603,1008925077881274518),(1604,9335065932719629418634),(1605,136903225057464),(1606,75263934283242612441890950),(1607,9298262511619103187123),(1608,102816284008587),(1609,824254950485901447),(1610,103915594236043),(1611,129207784317098),(1612,1040432681274720431),(1613,601692661014597148005957599258),(1614,1612345298024849446),(1615,1135044011537268920),(1616,4192710258614144095408718211193115768867061794),(1617,8523413693229625106566),(1618,11437499272096421175318),(1619,1121530462130847896),(1620,174245343505405999321032553800880154443810),(1621,20771641885506027784754795814830178338),(1622,576524531696025650),(1623,103366643802259),(1624,10469466139),(1625,9187564043226314096814),(1626,2434166482744992868098160277864488),(1627,1035891143395270746),(1628,123152483745867),(1629,1085491220020134100),(1630,15033565209),(1631,28455182449),(1632,183623408468015),(1633,1504258906229653551),(1634,1396163716999208998),(1635,103915594268838),(1636,166029477404710),(1637,118207768879242),(1638,1288079525166833686),(1639,123155503644737),(1640,114908562792582),(1641,100953940049925980071526414),(1642,8302030247994227081244),(1643,126454038577217),(1644,1099011913835569335),(1645,130307631538351),(1646,130306087723150),(1647,846763051944345693),(1648,117654925525067),(1649,123617277192009961460531234),(1650,1630397080600928330),(1651,837770698042949747),(1652,1044962122311319761),(1653,15089981642828732096546),(1654,842259452384067718),(1655,1558357077675171899),(1656,62481180045575623294736281731837919280),(1657,1040455772965273766),(1658,117653516017691),(1659,11693407059937574534086309702197354215650137350178),(1660,307042076882518961542083969090),(1661,1058442681200525451),(1662,1040455773099180175),(1663,563012083009732650),(1664,824255500577259655),(1665,576510784109502506),(1666,963872586315309142),(1667,1121530462734844057),(1668,4563997770212103571511408359211094),(1669,1085497267669303441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c2f484e712f1 0x1c9c399821912f3 0x1cec2ca8629136e 0x1cee42482d10c0a) (w 0x21043028cf7136d 0x21145e284af0972 0x20ac42489230e76 0x17743f587b7107e)) (q (w 0x14fc2b6473b902e 0x8640ba875b0772 0x308e0bc883d136e 0x116c67bc1791079) (w 0x14941ba856c9a1b 0x1404184853f0456 0x34342ec85db0b5a 0x308c142828f0ef6))) (q (q (w 0x343e03480a29847 0x275c2ea83410066 0x1dec0b5845b0f36 0x86411281710eb6) (w 0x5e441e8845136e 0x11bc5fc8ab89a23 0x5c42f5875b0ef6 0x18a44db8733044a)) (q (w 0x20f468885950b5a 0x2114168860502f2 0x134c13182b49573 0x148c31f84af0ca2) (w 0x189c45885e90a56 0x18a42fe8a090e66 0xa1c14682d10c0a 0x17642ed859509ce)))) (q (q (q (w 0xa14147877b1a1a 0x20fc4208c231572 0x2ae642181fd0f6e 0x14ac5d685951495) (w 0x1cec55c893b0972 0x205c16886050fd6 0x574511473b9086 0xb443028ab98cfa)) (q (w 0x1fac423823d102e 0x15f44bb82b49847 0x148c31f84af0ca2 0x18a439985e90a56) (w 0x33dc22d85d90b2a 0xa34143828f0ef6 0x20fc61182851246 0x205c16886050f6e))) (q (q (w 0x1fac423823d1086 0x2d1215ac1fd0e76 0xf144a8463f8852 0x28f449f85931076) (w 0x205c28584bb0c0a 0x1cee19583d68ca3 0x11b41cb839301be 0x2a5c23d847904de)) (q (w 0x64c038812d06a6 0x86410882131076 0x26dc33b88f3127e 0x20fc2fe8a09147a) (w 0x25de3f585710c0a 0x1bdc25a8ce11405 0x17a444b87330dc6 0x16544a4852d0c2a))))) (q (q (q (q (w 0x33dc22d85d90bb6 0x248c143828f0ef6 0x19442648977050a 0x1fac3db883f0ae2) (w 0xad440b82d10c0a 0x194667a867c856b 0x211c11e82d10c0a 0x341415a87eb102e)) (q (w 0x4b433e42b59002 0x8961128b9292ef 0xf825a2c0550015 0x2d12611c593155e) (w 0x338605d821317f6 0x143e2f6850f08d5 0x2b22682cabd13bd 0x842564c927127e))) (q (q (w 0x5c43bd4d0d8326 0x344e07186129a23 0x181415a82330ca1 0xad6400881705a2) (w 0x15242fd8b0712bd 0xd241a1856e9a2b 0x46c06480fa9a2f 0x2d6c56d4d198232)) (q (w 0x17ec0f681f902ae 0x6ca68dc2b51096 0xfb42d44d1d8046 0x347e1dc84ac8b53) (w 0x34864248549115d 0x2a5a5f0c50117c1 0xd5432749019202 0xdb439d464f86a6)))) (q (q (q (w 0x11b41c9839707d6 0x189c15c864f152e 0x23142fe88f70d6a 0x8f409680e302c2) (w 0x70452143eb8476 0xfac0b280710426 0x7f43db883f1056 0x1fac114883b025a)) (q (w 0x248a1f5c1750eb6 0xfaa327c285125e 0x21121f5c8c50c4a 0xfac305860f1a42) (w 0x1fac400823d108e 0x212c0b5879b091a 0x205c0bc883d056a 0xfac55c87ea87d7))) (q (q (w 0x2fe425643eb9002 0x24be22d85b10e77 0x348614289231a0e 0x2124422845b1a3d) (w 0x346a68fc60b0c1e 0x347c1f582cb0452 0x5ac3cd848d1a42 0x5c43bd81750eb6)) (q (w 0x212c40b8179107a 0x34345bf42b5856a 0x17e21f5c6770382 0x8f433e483d8b56) (w 0x346e67b88169a1b 0x139c2f6863f0b95 0xee42b6856f0a56 0x87c10e88450eb6)))))) (q (q (q (q (q (w 0x26dc39387330432 0x18fe16886050c52 0x332268fc1c30c25 0x9940b24d218cc2) (w 0x26dc46286510c4a 0x20ec09682d10c0a 0x26861a989a084cb 0x38c68f4d238a5a)) (q (w 0x8ec0b282b915ee 0x9943128627046a 0x20ac46285fd0ca2 0xb4430287b7107e) (w 0x1fac03f883b025a 0x20043e8884b102e 0xe0c1844265856a 0x347e2b689690ca3))) (q (q (w 0x9aa49bc93704d5 0x210a14ac295032a 0x4940944d25838a 0x4a606f8d12824b) (w 0x70c0cd819513b9 0x349e21d84a49a27 0x260a4d7c1c5135d 0x311c0cc4983832a)) (q (w 0x34a611d89dd0c3a 0x24e44218233135d 0x2f8c4224d2b971e 0x87c60488449a5b) (w 0x1454100852b0432 0x12bc25c8843038a 0x17f44d486611a56 0x1602695c841147a)))) (q (q (q (w 0x1c8c259857d0b52 0x16a630c861f0c86 0x199a5c7c4b9171d 0x4c441d46718ce2) (w 0x139c2748d2c8263 0x5c10284d50432 0x8641024d2d801e 0x34c600789dc9a5f)) (q (w 0x93a03bc07b00ed 0xfc236407b818a 0x171c0de89dd1076 0x16342c98595078a) (w 0x1edc41f882b0972 0x243439488c50d6a 0x9bc00782010466 0x1f4410387eb0cee))) (q (q (w 0x20042fe8661056a 0x34ce29d856c837b 0x874422875b0772 0x9ba69ac219043e) (w 0x4f43728d291a5a 0x195c34681c31152 0x20ac4218d3505ea 0x67430587b7107e)) (q (w 0x1edc4158076827b 0xae40ae826e8dcb 0x196432d89030c42 0x195c58886e5131a) (w 0x8d411d813d038a 0x67430587b7107e 0x24dc69a8d24827b 0x8f409e46579702))))) (q (q (q (q (w 0x4f60ce860b0cae 0x2114454870b1805 0x14ac69a853b0402 0xfc10d8d308caf) (w 0x145c100820704de 0x17f44d486610cee 0x195c4218201947a 0x20ac15685fb0a56)) (q (w 0x67430587b7107e 0xb3c3cd848d0596 0x2324333413d827a 0x182c0ce813d0caf) (w 0x196e54f82f4827b 0xee4372c5490ad9 0x87c10e88450eb6 0x248c305865b0432))) (q (q (w 0x99468d8849102e 0x6f2454c2b50fa2 0x15041848b190326 0xab4157860b0972) (w 0x2124491813d1082 0x16bc2fd82b50fa2 0xb3c3cd848d0bf2 0x22a41658d1b102e)) (q (w 0x20043f5823d108e 0x20ac10041bd84ca 0x80630587b7107e 0x186432184b5181d) (w 0x6f44218201032a 0x8f415685fb0a56 0x4f430587b7107e 0xad43e888491246)))) (q (q (q (w 0x123416682cb0fd6 0x200445482cf0f36 0x6f668d8265102e 0x80625c85af19e5) (w 0x80442382b30af9 0x65430c86430966 0x1edc41f86710326 0x165442188410c16)) (q (w 0xab609486188403 0x70c464829504da 0x17ec2fc85410402 0x20fc41588431a6a) (w 0x123409e860b0f6e 0x8063058656827b 0x298405381310c35 0x6443db882b1446))) (q (q (w 0x714100819b032a 0xb343cd81bd027a 0x182c45482cb059e 0x1edc41f88171246) (w 0xad43e887eb1002 0x29e4248d1b04ca 0x347a098c07f040d 0x1984098413d87fa)) (q (w 0x8064638164837b 0xab2157c4af132d 0x20ac53082010386 0xace03f87b7107e) (w 0x175427386eb1a55 0x195e68885ab08b6 0xb3c41e848d0f35 0x344c52146718596))))))) (q (q (q (q (q (q (w 0x1edc41f882b0cae 0x12bc3388cf50fd6 0x2a5232bc2331272 0x16ac22d85d50a92) (w 0x183c4228d111153 0x193c3bd46578cae 0x193e40b87eb051e 0x87c3bd88a91089)) (q (w 0x19ba464c2f502e2 0x183c13688451152 0x19ec310868d1192 0x193c32b82b70cfe) (w 0x205c3f58cf50ce2 0x195e11e8ab88c9f 0x2dfc09681950565 0x8f42fe86771076))) (q (q (w 0x195e3f58657059a 0x252427082af1509 0x64c0ce89751082 0x33d44d2899b0cfe) (w 0xbbc422823d08b6 0x1fac32b860f1a22 0x211c11e82b2855f 0xa1c1798cf50fd6)) (q (w 0x193c42382af051a 0xad43e887eb1002 0x205c0538d1b04ca 0x99644e8b7e814f) (w 0x19b423a812d1591 0xd4c54b42af825a 0x79c0f985248567 0x15bc2a588e2856b)))) (q (q (q (w 0xec460942ef8ada 0x27a32bc2ef0c9f 0x30ec5fe466d80d2 0x19c60d38b7304f6) (w 0x160233dcc3b17fd 0x2c1c600467f8962 0x22a6075800a913b 0x15ba29cc7070a71)) (q (w 0x176a383c4fd076e 0x117615184ff08ba 0x232651e89a90a31 0xc3c26848e38962) (w 0x24de2378a969247 0x141a4a4c353134d 0x15bc051810f0ce2 0x31744594997845a))) (q (q (w 0x271c2b684e718b2 0x22ce424853d04d2 0x210c340c1c50d01 0x265c3e8807f1166) (w 0x114c276845900d6 0x1814053842908b6 0x200467a884b05a2 0x5c43bd816b0f36)) (q (w 0x205c0ba875b0772 0x14ac52448b39a36 0xc2411789a7960e 0x12b423784870916) (w 0x1e6c3ad83b91166 0x181468d816b02ea 0x205c400884b05a2 0x210c4d087d09167))))) (q (q (q (q (w 0x13b4035853d132e 0x29c400845b12d2 0xee42b6852b1076 0x269c18449699a36) (w 0x12b423784870916 0x1d6c3bd83b912d2 0x5ac0ba81710f36 0xb44459821919ea)) (q (w 0x346c400884b0c0a 0x151c59f48b3902e 0x12341dc84ad09da 0x5c43cd875b0ef6) (w 0x205c459816b02ea 0x30400548b39a36 0x42c040827d1a12 0x27c087802f020a))) (q (q (w 0x13b403582290146 0xa144db4969895a 0x33840a949979002 0x45408d80910126) (w 0x33c11489971343 0x29c4b484ab17f2 0x1d6c0b5879b1096 0x346c0b8877b02ea)) (q (w 0x7bc0ad4997902e 0xad254ac10d134f 0x31440458a9f80a6 0x7bc085815a9573) (w 0x2a5654a8ab90136 0x42c045804f1a11 0x27c087802f020a 0x13b40358a950146)))) (q (q (q (w 0xa1431f4105895a 0x205c400884b1092 0x354100463f9a36 0x2fe4067863f022a) (w 0x348c42181050956 0x29c4cb87d100fe 0x33d442582d10c1e 0x22cc422883b1002)) (q (w 0x5d43ad816b0f36 0x205c68d81710ef6 0x141426c8a26820b 0x14ac2968c3d1086) (w 0xed41d78bf90b5a 0x12b468385db0c2a 0x29c082845b0546 0x2114400884b05a2))) (q (q (w 0x1dec0ba875b1166 0x41640b8d1b02e2 0x334410882770225 0x56c4d181e90106) (w 0x2fe406789a100d2 0x87c3e889690956 0x211405381050432 0x1d6c0b5879b1166)) (q (w 0x346c0b8877b02ea 0x32ac4244105902e 0xb443db883f1056 0x2a7c04d463f9096) (w 0x3bc421800b0146 0x46429680c9029a 0x18fc15186150236 0x2114400884b05a2)))))) (q (q (q (q (q (w 0xca4254846f1166 0x122c24383090066 0x41425381750eb6 0x5ac3cd81710ef6) (w 0x185605388171a36 0xcc30a82191a1d 0x12a4243848b0612 0x1e6c3ad877b020a)) (q (w 0x205c0b5817502e2 0x14ac5b241059a36 0xd4c32c86f91206 0x2d0442181c5119e) (w 0x29c4b487d100fe 0x5ac3cd88011a36 0x5c43bd81750eb6 0x1a40ad4615902e))) (q (q (w 0x18fe5fc80cf05ca 0x25a43e8821f0c29 0x1e6c3ad877b0c7e 0x20ec0b5817502e2) (w 0x205c053880119ea 0x41445988451a36 0x18560b5879a814f 0x205c08280a7091a)) (q (w 0xa443c940a79a36 0x9165548244820b 0x19ea31fc01f022d 0x77459247b7834a) (w 0x22ce09b8c829093 0x4ca4b4c30b09c5 0xb1a099c0030c5e 0x265e0fb862f83da)))) (q (q (q (w 0x7fc4d0c2150021 0x7fe10c80710326 0x2b60c680ad0489 0xde2344c68905b9) (w 0x15142924a958972 0x263e189898e953f 0x2aa62c385891759 0x2ae60fb81ef1811)) (q (w 0x15f2592c1d9153d 0x7043574b658a1a 0x330c10384d7069a 0x42357c19d0626) (w 0x100c6474b7380fe 0x2ff630088629703 0x84a51ac4751469 0x303e0e88bff8452))) (q (q (w 0x1dd2609c07f0405 0x1de2563c989158e 0x4ca4c4c9891376 0x7645d441338f72) (w 0x316617089309377 0x1a4262ec2e118e1 0xb843174c7185c2 0x16c444e82ee9957)) (q (w 0x32ac163869303ce 0xb8463642ef85c2 0x1dac1488752913b 0x338603a87569957) (w 0x1ba2679c07f0729 0x13c09c4cf5880e 0x15b41d884949a13 0x1a4c2a4889d0806))))) (q (q (q (q (w 0x27cc41843b1845e 0x6c2688c2fb105a 0x113c1fc80cf0c7e 0x18fe15180f30502) (w 0x347e12484b91789 0x30760ce8c1d1721 0x19f24eec1c313b9 0xef46044d238466)) (q (w 0x31b61728c6c877b 0x349626384c30b89 0x2db2369c5490da5 0x14ec2928d33160e) (w 0xb342d488649a53 0x344c42f82b7171e 0x21743f7819d032a 0x21a4430882f0f76))) (q (q (w 0x3cc52045a98b76 0x176a2d4c1930b52 0x39c3f64a4189f6 0x49c4c04d2b9076) (w 0x34b60ec8b029303 0x8bc3364d31971e 0x34d60eb82c69a67 0x34de00280070271)) (q (w 0x34e64cb81d90a45 0x46408884010dd1 0xb1c0f581509a77 0xb7c69a4d3d85be) (w 0xa0400f8d3a9a6b 0x4fa69dc0ef0e6e 0x267269fc005000e 0xd408d499d845e)))) (q (q (q (w 0xe245ad8c289a83 0x351606783089a87 0x2e1a6a3c0cf02a5 0xc626a4c2e50922) (w 0x141924d4b8656 0x81a6a6c361084e 0xec24bec26b12fa 0x263418c43b19a2a)) (q (w 0x1874329869f039e 0xbdc093812b15f2 0x3a631680e8931b 0x18b60c58189040d) (w 0x30bc00f8b89084d 0x319c2ec82810232 0x2fb25c4c2a311d2 0x2e226a7c54305ca))) (q (q (w 0x68a5c4c0f3089e 0x2a9416346458c8a 0x9c26a8c2cb05da 0x27fc137497f92fe) (w 0x8d4689816500ee 0x19f431286770476 0x181446285fd1486 0x3ac611407785a2)) (q (w 0x26b4601423b84fa 0x26b6433885f113e 0x189433e88cd02c9 0x14fc43048cd918a) (w 0x27fe0e081c503f6 0xd541c98d4b072d 0x1a7c094c1650252 0x35446718619023a)))))))) (q (q (q (q (q (q (q (w 0x642601c07f05ae 0xa1c133816515f2 0x66c0ca8c0305ea 0x23dc3478661040a) (w 0x217446285fd0c4a 0x2134205882f0f76 0x241c03f8b9710d2 0x5e4008849f0fde)) (q (w 0x12c412c85769807 0x144c135847b08f2 0x14ac0ce85ed0bd2 0xcac502856d10be) (w 0x32e41c983970732 0x231447b884d105e 0x18a439985fd0cee 0x15de2dd8a09133e))) (q (q (w 0x25f2502c4fb1339 0x217c0ce897d85be 0x19842bb8861140a 0x15de00885fd0cee) (w 0x5ac3cf807f12f9 0x76429f81fa92fb 0x2be40944a0580d2 0x1fc5888af70d2e)) (q (w 0x4a42d189788253 0x219c4be819b033a 0xbb4178879f0aee 0x19dc393873302d6) (w 0x18a431288f70cc2 0x218c3af88c50bfa 0x300c10c821f043a 0x1eec42e890710d2)))) (q (q (q (w 0x1fc426840b105e 0x5e43f78011093e 0x15de4fc8c008253 0x1624433844f084d) (w 0x1a2412f82510b8e 0x138c27282f509ce 0x594078831f04ce 0x2d84161811d11f6)) (q (w 0x7040c98195058e 0x19843938203040a 0x18a442f86250d1e 0x21745cb88c50bfa) (w 0x1fbc402807f0f76 0x257a0cac79f120a 0x15242fd86d3076e 0x654307826790c6))) (q (q (w 0x5ac468879f120a 0xb841d841958bba 0x87c10e88630ebe 0x127c09481950432) (w 0x4a60bc88050022 0x217a0cacc8f0bb1 0x139c25784cd09c2 0x219c2cb85c70afa)) (q (w 0x219411982850546 0x64c4f082830502 0x19843938975040a 0xec62fe8629121a) (w 0x18fc2ec8c8f18cd 0x21a21dbc44f0546 0x5e403f89070762 0xec624f80f30022))))) (q (q (q (q (w 0x464140801f047d 0xa8c4748863099b 0x3cc4a7860f089e 0x1a261cc8c0a8c7f) (w 0x7cc0fc88611742 0xa8c0178bbf0a86 0x230c163828111f6 0x80c10281c10326)) (q (w 0x1e7c482865d00fe 0xec42ee816b11a2 0x3cc4028011109a 0x5e424f81290c7e) (w 0x6c09b808a8763 0x15b4051809f132e 0x2814430868900d2 0x21340b5879f05be))) (q (q (w 0x1d7c10c863f00fe 0xec410f8863043a 0x2014094849f0022 0xd84292412982f2) (w 0xec66a18156843b 0x1bc5858b1f06ea 0x1f3c51483090a8a 0x24a44db46898972)) (q (w 0x1b4e0b5879e8d2f 0x1a5c68688650d12 0xaac3f78b9710be 0xb443408861120e) (w 0x4a4096807f10d2 0x5e4008849f109a 0x26dc14288cc8d13 0x4b403f886905a2)))) (q (q (q (w 0xde2466c011109a 0x12e4514830903d2 0x343442f88650f9e 0x1fbc34b8689172e) (w 0x1fc3408861119a 0x127c426812d0022 0x5e443482d1120e 0x38c4ee46818252)) (q (w 0x217403b8a430cfa 0x86c168882f0f76 0x7e449d896480ef 0x7040e289ff10c2) (w 0x14d42f446899486 0x11ec39981c50472 0x291c3148a430cfa 0x24ec43045358b2e))) (q (q (w 0x7a45218965038a 0x14d4432868903ee 0x1dc3f78b8910ce 0x86410f821b10c6) (w 0x241c43482d10d02 0xaac00887bb10ba 0x127c4268129025a 0x32e437c407782f2)) (q (w 0x2e3c5f688610a56 0xb340e189828437 0x80c10280df01c6 0x1a3c330816505ea) (w 0x24a446285fd0c4a 0x1fbc41787bb10ba 0x7142d48204859b 0x2984330862712ea)))))) (q (q (q (q (q (w 0x219411e85fd121a 0x2e5c42f82cd0436 0x1774426812d00fe 0xbcc132421b8fde) (w 0x217c2bb8a1284cb 0x21941328193033a 0x183c431854917da 0x1fbc03f821b129e)) (q (w 0x99617286d28437 0x26b4133421b8436 0x1e7c0c98281050a 0x1c9c0b588d1040a) (w 0x17f431486610e16 0x24dc2fd426780fe 0x1be432c852b127e 0x1fc4268cb9119e))) (q (q (w 0x150c58f85fa859b 0x1922133c0f304ce 0x1d4406482f38182 0x8143cf81930506) (w 0x17f4330816b11a2 0x1fc166886104ce 0x18fc13280f30556 0xaac008821b1712)) (q (w 0x1dc0bc849f0252 0x5ac68a879e8253 0x99410c821f10c6 0x440bc80770252) (w 0x4a61c2809a80ef 0x29b210dc54317d9 0x64c5be42658626 0xb360d5800a84cf)))) (q (q (q (w 0x1ab42fc45358976 0x349a2bbc46f0946 0xec23445a9873e 0x33d4633403b88d6) (w 0xa8c1db85d9022a 0x19921dbc0f3089e 0x1014089463f8a7a 0x4143d5464987fa)) (q (w 0x11540678114820b 0x8f41e6858088ab 0x1ee4416890a8ccb 0x7a42914681909e) (w 0x162c03d858c8d13 0x14841bb85fa80f7 0x97234bc689144e 0x228460085250596))) (q (q (w 0x2acc2d885db1916 0x16ac55c869284bb 0x14ec55988e68d5b 0x23bc3cb46f989f6) (w 0x11bc23b85f9119b 0x27e45b648d18bba 0x2dfc0c9899d056a 0x13ec11e825d050a)) (q (w 0x97629d8a131812 0x4c2473c2e11a61 0x17f4330819d038a 0x208c1cc86e4920b) (w 0x2e5c5d983930432 0x23dc03f881906a6 0xfb451a4979918a 0x184c163892b0596))))) (q (q (q (q (w 0x71c057811d0736 0xe4c19583170382 0xe5c10389f51436 0x20a403f881906a6) (w 0x198448287ff12f2 0x23142fe88f70d6a 0x67440a87b5103a 0xe6e40f88210f9a)) (q (w 0x231447b807f0d5d 0x282445885fd0cc2 0x208a1f6c81f0fce 0x14a44ca834d1766) (w 0x241622789448d5f 0x139c4828be312b5 0x1abc25784bd09a6 0xc5c4c64945903e))) (q (q (w 0xe4c1cb8a97073e 0x23fa18bc4751436 0xcbc1c584a516be 0x14ac26984d70ae2) (w 0x14a429284af097a 0x11d418b834d069e 0x8640e089451052 0x1fc40c8b97040e)) (q (w 0x1ccc45883ed102e 0x23dc35a88f10cc2 0x23142fe86291412 0x206c40a87b5103a) (w 0x142c3f3881f033a 0xe7e170821a862f 0x1f3440d83170735 0x1d5a18bc0770fce)))) (q (q (q (w 0xe641d3856d045e 0x1ffc1708c008737 0x8640e2856d160e 0x1ac43308205040e) (w 0xd4c2a4839b0726 0x67403f881b1032 0x18344118907103e 0xfb63f388211036)) (q (w 0x4b447682331335 0xa141658973139e 0x86c45787ff0a02 0x12f41cf8905125a) (w 0x67424f844f0d2e 0x14ec3e687e7103e 0x208c4a789071032 0xc5c1f6881b0c1a))) (q (q (w 0x28210dc0770f9a 0x7c0c983179a5e 0x1d5c5bb84e51706 0xe4c1858399074e) (w 0x2f1c1cfc7cd072e 0x23142fe88f70cc2 0x1f3403f821b1036 0x14ac1cd43a780ee)) (q (w 0x1ac6289882307db 0x23dc4cf8bb30726 0x206c1a988c51412 0xe9c40c84af00fe) (w 0xe9e03b87cd1042 0x1c2c1cf8b391489 0x17f431488f70cc2 0x28fc2738823118a))))))) (q (q (q (q (q (q (w 0x206c24f844f0ee6 0x1f3403f83a70436 0x9743ff477380ee 0x1ffa482c7e711ce) (w 0x23940ec859516ce 0x208c5d9834d0a4a 0x1f9c40d8543120a 0x8f469687fe920b)) (q (w 0x271451a857d0596 0x1f9c412890d12ea 0x4b44c6495b889e 0x704103819b0076) (w 0xd34196852b0a4a 0x2ecc5778a45072a 0x139c27d8823074a 0x2414414847512b6))) (q (q (w 0x1ed440e849f0816 0x1f3403f850b1036 0x231435a88f7095e 0x17f431386770cc2) (w 0x24344ba86290e16 0x86c3b984b9104a 0x206403b87e7074e 0xd3414f477380ee)) (q (w 0x198446288f7073e 0xb2c2fb439f8bfa 0x4b42be8d0d0b2a 0x2ef43ff4905847a) (w 0x20944868975120a 0xab2482c8190a76 0xa542be81650b36 0x2a6214ac23d025a)))) (q (q (q (w 0x11943cb858111de 0x1fc0b2816d023a 0x25d446286250f9a 0x2342156c7ff121a) (w 0x10ec2d4832f1402 0x38c30e869f0632 0x102c14a82ad01be 0x1ed440e8355093e)) (q (w 0x1f3403f881b102a 0x19dc46288f10c4a 0x25d431487270bfa 0xe5440c85dd121a) (w 0x241441183a51766 0x1f3403f84c91036 0x209446288f7104e 0x594071803a81bf))) (q (q (w 0x16a416582c5023a 0x1ad43128475146a 0x20642cb88c511e2 0x15f4119823d0ffe) (w 0x209406f88290b2e 0x25d41cf84af0972 0x206c3da881d121a 0x209c3e6807f0fce)) (q (w 0xe9c10d80770ee6 0x19dc313825c81bf 0x12bc11e857d0e3a 0x38e37c85951966) (w 0x12fc07188e70ffd 0x208c35688251966 0x37c483894f0c1a 0x1dc40d87e70436))))) (q (q (q (q (w 0x38e03f87cc81bf 0xd4c6058bb30d61 0x2824479899f1032 0x86e3e684b100fe) (w 0x7b44a488c30ffd 0x208c1cd852b03ee 0x23cc4cf83931766 0x1f3440c83531412)) (q (w 0x206c10d882501c6 0x1dc06f881f1042 0x148429f88228437 0x330c1ca834d074a) (w 0x28b414ac31304bb 0xab603b87cd1036 0x205c5c48bd9076d 0x207c06f80e3055a))) (q (q (w 0x38e25e80770436 0x1f3450488f304b9 0x207c3e6807f0626 0x165c52e425d897a) (w 0x1abc29188290a56 0x1ffa156c8c511ee 0xa0c11981d914ee 0xab40e082070326)) (q (w 0x1fc40c85fd0cc2 0x209c12e881701e6 0x206c41284bd01c6 0x1dc10d87cd01be) (w 0x9ec2c285d681c7 0x135c268819309ce 0x23cc4588295095e 0x206c50483130546)))) (q (q (q (w 0x2e2449683b684bb 0x1fc12e8817089e 0x37c03b87cd0546 0xe94397882284bb) (w 0x2bf45c887570732 0x207c3e68a0911e6 0x1f3410d807f1036 0x168452d429580ee)) (q (w 0x2ac29283d70a56 0x16a4234834d069e 0x251441484751436 0x4b410c81c102ca) (w 0x64c3ff8205040e 0x207463382810492 0x205c40c80f30ae2 0x23cc48986290dae))) (q (q (w 0x28f449f8a091162 0xa0a18cc8c50c4a 0xc242c2842711b6 0x1a5c2fb88a71646) (w 0x150c04482e51a92 0x1684456408981e6 0xd3c05583d707d2 0x11d450d85a908d2)) (q (w 0x5b43cb80891052 0x15c440e812d02ca 0x24fc31486d71032 0x205c4628625147a) (w 0xb7c69b82c88113 0x9241b781d913b6 0xc6414280890ffe 0xa5440b80f30f9a)))))) (q (q (q (q (q (w 0x38c12e882700fe 0x207c06f87cd1036 0x1e5a044c21b00ee 0x133447440e382da) (w 0x127c151844f01e6 0x1dc40d860d1046 0x22606f8089129e 0x34a10dc1c51231)) (q (w 0xc2408a89671a92 0xfe422780f31712 0x22424f845d0546 0xedc5c4425d81be) (w 0x97606f825d093e 0xa562a48b130d25 0x2bbc23789fd0aed 0x172c27382951046))) (q (q (w 0x18a445687270b2a 0x208c2a4839a852b 0x11dc5074319874a 0x206418c8c0a8737) (w 0x9744a7881b00fe 0xe7e03b87cd1042 0x296c4ba8b65040d 0x17f42cb890d0cc2)) (q (w 0x86a1d3c827104a 0x9243ff83b79202 0xa041198193074e 0xe9e40c80f318ce) (w 0x27d418584291679 0x209c4128a2f13de 0x1ffc11983b687f3 0x2a5a1dbcc6b178a)))) (q (q (q (w 0x15aa23bc1c50dfa 0x70410c82c303ee 0xe4a266c207040a 0x26a447b851307da) (w 0xfb626686590cbe 0x208c5d98ab71405 0x27840c984d907da 0x12bc23b87ff0492)) (q (w 0xe9c14283f9076e 0x1fc40c835308ea 0x37c40d849f01e6 0x1f3412e894f0112) (w 0x1dc410839f1052 0x2a040ae8468873f 0xd6423643a7879a 0x1c8429243598256))) (q (q (w 0x110c226854114ce 0x165c2138829114e 0x13742c0857d078a 0x81c0e082ad095e) (w 0x319c14082330326 0x209c2fe866101e6 0x209440c890d12ea 0x128c00b803a855b)) (q (w 0x1ffc1ca812d02ca 0xa545de83190876 0x23dc31287b5103a 0x209c41288c50d6a) (w 0x14942aa8aa48077 0xd341a7852b0d2a 0x16a421c85c714b6 0x11d44f7859707f2))))) (q (q (q (q (w 0xab4142803b1052 0x18a447886610e4e 0x1fc40c88c50bfa 0x2074412849f01e6) (w 0x37c3e6881b102a 0x974413894f0112 0xee03b839f0a16 0x1a5a14ac24b0015)) (q (w 0x2eca156c4b90a86 0xd344118a1b0e4a 0xc6625c8acf1752 0x1a0c1a686b51435) (w 0x7040f682bb1616 0x1ffc119812d0632 0xab44148d1f178a 0xec25c807f1032))) (q (q (w 0x22406f87cd1036 0xee03b839f04ba 0x1e4a03bc9090bcd 0x9c089408982da) (w 0x108c20d811481bf 0x1834301888c84bb 0x20340e28880855b 0xe7e0738a228633)) (q (w 0x1d7a0cfc19f1019 0x1fc56243b782d2 0xede1db879e87db 0xfe610288cb02c9) (w 0x10ee13e87371151 0x4e2226c4b1182d 0x208a266c2c51262 0x1de22a0c7870306)))) (q (q (q (w 0x15de0bc855582e6 0x5b60b9816d0edd 0x223232fc03b0aed 0x1eb2341c8870e5e) (w 0x5cc3a5469382ce 0x7f432f417382ee 0x208234bc4a10d2b 0x1ab61a68353162e)) (q (w 0x342357c1eb02ad 0x1ac60a88157080a 0x216a37cc02113c1 0x221a37ec813025a) (w 0x27ba392c813038a 0x13a453e4773850a 0x23462a18c249197 0x2bbc31485e11871))) (q (q (w 0x17861d284e914de 0x200a46dc12d056d 0x27a473c7950242 0x1c3c5c948e98116) (w 0x30f2480c2210e1f 0x296a482ca711896 0x26e442a49198a5a 0x153c1bf8cdc9263)) (q (w 0x256e01a8118928b 0x26404f8343006d 0x25f600d8cd092f3 0x34d244ac1fd1129) (w 0x183c1124983826e 0x263605e8c64844b 0x28122d4c6090b51 0x1214097499b845e))))))))) (q (q (q (q (q (q (q (q (w 0x130e26184f6825f 0x33e227bc30517c1 0x20b4099499d898a 0x14e626285388267) (w 0x2caa4d6c6031469 0xb7c4cd49b78c1e 0x4be2d7812e9337 0x29aa19fc33f164d)) (q (w 0x8bc32b49dd8c02 0xabe30182ae8caf 0x1d92301c52d10c1 0x27d60e283190442) (w 0x1d924f2c9e51001 0x1df24fec78502de 0x1eb24ffc75d02de 0x2142500c76d02d2))) (q (q (w 0x281620b8a810626 0x1e1251ac3a91721 0x2a51fc843086e 0x69c62b4a5d848e) (w 0x210421b878294cf 0x29de68b803494d7 0x84a54cc1c10571 0x167c1204aa583aa)) (q (w 0x192c00081a28b3f 0x60c6863d0486 0x426084c5182d 0xae41038257036a) (w 0x60e288cf0436 0x18d448189a91226 0x2b8a0d1c12d0c62 0x8cc10d42438d6a)))) (q (q (q (w 0x95e25882648437 0x25e231ac08119f5 0x163a31ec21303d6 0x5e4411464b8806) (w 0x2bf60d88b3a9567 0x2c460eb82e1058d 0x442591ca5d0589 0x5e40714b278192)) (q (w 0x2cae0bc881e81c7 0x2ce641088d71031 0x2cf60c6818f0b01 0x19fa5a6c0811699) (w 0xd4c660467f879a 0xddc1b04b5f8626 0x2d9e14e89d296cb 0x2daa5b6c1c90571))) (q (q (w 0x29e45914b7f8a7e 0x1ffc226882494f3 0x314a226c821103e 0x60c3a54b238182) (w 0x12c45ac4185830a 0x209440c88211713 0x2e4e4f48492971f 0x129450d836709dd)) (q (w 0x1b5c49f85a30b42 0x18a451e88ad14fa 0xb44157436788ea 0x23dc66142af9206) (w 0x286e0e882168daf 0x164a5deccf105e9 0x2f861258bbf87be 0xefa5f1c2a90501))))) (q (q (q (q (w 0x12c43734c03867e 0x309625d89e8982f 0x312e04d81f10141 0x314e3a982250fed) (w 0x202a53dc4fb14f5 0x100c2c84c658a5a 0x34c089459187ee 0x1c1617e870481a7)) (q (w 0x22324c4c9890fcd 0x216a635c6070bfe 0xd7a659c88715c6 0x24c44294cd186ee) (w 0x33e6621856c9263 0x222e2ff86011115 0x1d360ba816b0e99 0x304267dc12d08d1))) (q (q (w 0x25b467d4d13825a 0x5cc65e877e9a2b 0x32f60bc882082e7 0x5e440c4d1790c2) (w 0x333e667881a9a3f 0xb4454b89091371 0x218c42688611972 0x23f457149099036)) (q (w 0x4411687569a4f 0x34c60b387789a5f 0x5c43b74d358f2e 0x48c16a8aa29a87) (w 0x2b8c15889b89a97 0x267c35a87330a2e 0x180465f88c50c52 0x24c2158c3530a5a)))) (q (q (q (w 0x1264498c81905a2 0xe940d0449990aa 0x345c1a981791046 0x21520d0c4a10932) (w 0x348c64d42b38566 0xe0c4f4849a8933 0x124a691cb1f0972 0x1d7a6a9c303060a)) (q (w 0x6060c2877f0302 0x12620c2c49d173d 0x241c2378d55825a 0x2e526abc49d05a2) (w 0x344c4104b95833a 0xdf41fb84929ab3 0x1654295856d0b1e 0x17ac2f6822d0466))) (q (q (w 0x189c3998011056e 0x2a8c36788fd038a 0x345c096835315c6 0x12740c2890708de) (w 0x241c2378d5905a2 0x347c42648fd893a 0x23f624e88fd1547 0x2c7c25c83831725)) (q (w 0x2c0418c409727 0xfdc201858f0496 0x8b431f86350926 0x19540e68a609883) (w 0xf9c1eb869b0162 0x7f4116863f0926 0x16a41aa834f0076 0x24fc4788a9719f6)))))) (q (q (q (q (q (w 0x11bc2058a3d118a 0x4b424e850b0ae2 0x29418783d69ab3 0x12bc273824f09a2) (w 0x100c4f485d50b1e 0x310431f849307ce 0xd3c1e2803b045a 0x24fc4e08a9719f6)) (q (w 0x11bc2058a3d121a 0x209c24e82ab0ae2 0x207c5cf85771ab2 0x355c40e88151036) (w 0x127447e8b93120e 0x23f61be89f6814b 0x29624e80a51545 0x271a4fbc3c51a29))) (q (q (w 0x23f2620c37d0706 0x288268ac377056a 0x20a26abc007017a 0x356e4348d5982f2) (w 0x2960528d5d893a 0x126457182d11041 0x11bc0968a3d127e 0xb5409184989abf)) (q (w 0x126615882b285ab 0x29840b2807f0399 0x1a6c05880ab0caa 0x10e41aa834f07ae) (w 0x16a40968a9719f6 0x21b4440888515de 0x23c4688849910c2 0x28f446288bb127e)))) (q (q (q (w 0x222c2b8840b0bfa 0x2ae052846f093a 0x2bbc48c85bd1415 0x214c24e884d074a) (w 0x2ac0e6c85510b2 0x2ae052888b08de 0x10e422085e30375 0xe9457785a9148a)) (q (w 0x208c40f881b09d2 0xb4416987b5102a 0x23c438587271aaa 0x126644588c50c52) (w 0x219c41382af1479 0x11bc24e8b930932 0xabe05580a51116 0x214434e830f06b5))) (q (q (w 0x14ac2d18b1f0322 0x17b42f582ff0742 0x249c47b8b29136e 0x17f451e88c50d1e) (w 0x213c416850b08de 0x215444582d10f72 0x12745c9430f90b2 0x17ac12d85c68933)) (q (w 0x134c0da87d50882 0x10e44958643096e 0x178452285a90abe 0x1a8424e884d074a) (w 0x23c438587271382 0x2314314890d124e 0x142c2b8846f147a 0x13a43dc884f105a))))) (q (q (q (q (w 0x222c055849910a2 0xabc42c80a510aa 0x348c5878b928157 0x6d60558d5f0f9e) (w 0x2c41eb83351245 0x33ec5778a6107d2 0x206c25781c1025a 0x14842928823103e)) (q (w 0x1314168836506ee 0x296c2f584930a56 0x354c4eb85950806 0x249c4e08d5f093a) (w 0x6d451e890d127e 0x2942b8846f0816 0xc2c59a40ab8156 0x25ac5f285130c6e))) (q (q (w 0x1ccc39c893d0dee 0xd4c4dc852d074a 0xabe05e8730836b 0x1de296807715c5) (w 0x208a1ebc2a318cd 0x2ac1f4c6010c0a 0x86c2c640a5814a 0x11dc36784af0c4e)) (q (w 0x2ae096835315c6 0x29410dc49d1545 0x11de0ba876c814b 0x221a052c0a51ab9) (w 0x31ac44944999a26 0x1a760b58d428bc3 0x219a0d0c1a11211 0x218a398c82702f2)))) (q (q (q (w 0x241c6aa46038c06 0x1f9c13184d68e73 0x2a5c2528c670716 0x24fc47889c10466) (w 0x23144868a61050a 0x207c0968367147a 0xb443da88151036 0x12bc0e089070e72)) (q (w 0x98e39885210a4a 0x1df440c81831099 0x1296577854086cf 0x68409e822d173d) (w 0x252c44c842908de 0x129c6a984610076 0x206239cc0a507fa 0x2e4c6208263061e))) (q (q (w 0x10a423784610e72 0x124c1c18d530e42 0x98e05283fd094e 0x15a425d85cd0b15) (w 0x241c0d0430f94a6 0xace15988808343 0x682230c3531405 0xff42498383061e)) (q (w 0x11bc214841b1132 0x68605284a704c6 0x8cc2bb8aeb1035 0x129c2b485cd0b1e) (w 0xc3e29281c11132 0x11bc18784a5199d 0x684131844f0852 0xe0c6a9841b0e42))))))) (q (q (q (q (q (q (w 0x2941fe84a70926 0x2724349878c8343 0x98e0d080a50892 0x2e4c57789c71119) (w 0xc3c24c885a861f 0x2264214846f1296 0xe0c0d088691aa6 0x2941fe82630926)) (q (w 0xc3c2278ba4861f 0x2940d0826310d2 0x251c56a8822814b 0x38c369881a8343) (w 0x218465c8a9684c7 0x239466385f6861f 0x299c141858519b6 0x127401d80f3034e))) (q (q (w 0xc3e4b6830e8933 0x262252c22d0e0d 0x2c02f80810452 0xf1421380ed01e2) (w 0xc6c51e893f19f6 0x15dc019803b04c6 0x12745cf894f061e 0x1b4e1168b068d27)) (q (w 0x1c1e06480ed0225 0xc741148c3b0015 0x3cc08c84271796 0xf142c9870716e2) (w 0x12ec51e893f19f6 0x257c01d80330d26 0x294237830f0aee 0x98c5cf894f0556)))) (q (q (q (w 0x1a4e24e8aa3093a 0x12e41c185a70929 0x27dc4fd4495963e 0x2942378b1f0bde) (w 0x1f3e18187d68e73 0x2a3eac21f05e9 0xd3c29b47d78102 0x1ad421c8a45152e)) (q (w 0x231457784e90e16 0x205441388230c52 0x14de5958179103a 0xb2369c53b0da5) (w 0x332c18e80830326 0x12bc0f0800b09a6 0xc760198a270a4a 0x15642c5838b14fd))) (q (q (w 0x227c18e852b0bde 0xf141a686d310c6 0x1ad44e08cfb152e 0xec01987070e16) (w 0x1dfc31488c5121a 0x206c39c817110be 0x253c237884d10ce 0x123c3498309173e)) (q (w 0x29424e82630922 0x12642f7807a863b 0x1b4c29b8b1f0972 0xc7468f85770076) (w 0x124424783090652 0x12744a78b9f04c6 0xaac23786930a16 0x208a18ec0a50bba))))) (q (q (q (q (w 0x23b21c5c60d0c22 0x98a247c423055e 0x2ac4264499893a 0x844008869710c2) (w 0x9cc17288e514a2 0x13fc25d858d00f6 0xaac237849912be 0xc742d585d5125a)) (q (w 0x3532055c49d014a 0x2fb44b98377139e 0x1f3c24a89d70a76 0x2ac6a7849d0b56) (w 0xaac18e892d091e 0x181c44040ab814a 0x1fc100431d910a 0x98c222890e891f))) (q (q (w 0x217a222c0a50156 0x2c8460c88631196 0x206c3bf829d061e 0x15dc4a7842910ce) (w 0x11144af8491114e 0x11bc05280ab094e 0x111424888a706ce 0xc3e05580a5094e)) (q (w 0xc3c225895f0889 0x20a2052c0a50156 0x2ae4a188930c16 0x34d2187c49d092d) (w 0x165436d43678d3a 0x28f448c89f31352 0x5ac414444586a6 0x5ac40c444b8f5a)))) (q (q (q (w 0x222c2f044918f3a 0x1eb45078886892b 0x14de0b3877c892f 0x1d5c1a98075072d) (w 0x181440c45e19042 0x2b4c3d2469390b6 0x1d5a34ec46706a6 0x180452d46d382d2)) (q (w 0x2e543f346db8a5a 0x2a82383c07f103e 0xfdc32547399092 0x1ffc0bc88048c97) (w 0x2396052849d0f9f 0x2d2a476c1d1058d 0xb7c39c49098352 0x8b4484891991f6))) (q (q (w 0xc3c24e88e5173e 0x6ac07b89e09247 0x15cc02a8cec9257 0xec3bf49439186) (w 0x197c24e881b02e2 0x248c4e4c49d128f 0x12744f98d169247 0x11bc0558713078a)) (q (w 0x273e49184bb13d2 0x12744fbc657173d 0x248c25d89e9139e 0x33b439c49238436) (w 0x111443147399092 0x208a4e7c86910c2 0x2ac4148821088a 0x2ac23789cf02f2)))))) (q (q (q (q (q (w 0x27824e7c923093a 0xbb44df4a518846 0x299e1d286f70e16 0x26fc0208d270e15) (w 0x1b8c32a88970396 0x299c5018517096a 0x6d429683a505ae 0x1ffc406880506a6)) (q (w 0x1ecc40588071026 0x286a0dac1fd0992 0xc7c0d484270042 0x74416141cb9232) (w 0x72e0e5858905be 0x7ec2c4c229173d 0xe0c1c282df03a2 0x12740da81cb144a))) (q (q (w 0x13920e5c46f0ae2 0x246418fc31f0352 0x15c423781b50396 0x273c24e8923014a) (w 0x180c43441b5861e 0xe162bb8cce8397 0x12740da86558076 0x24660b8877c836b)) (q (w 0x216a0dac1b50435 0x11bc24a89cf039a 0x2ec441441cd9246 0x1504431421b87d2) (w 0x15065598862892b 0x86c6ad8d17088a 0x11162378923093a 0x282c49384eb11fd)))) (q (q (q (w 0x213c4168a3d15de 0xd941d2852d0c02 0x11bc24e8493109a 0x216c2dd89e90ae2) (w 0x2144491885510a6 0x6d425d81cd088a 0xc043318226836b 0x89e0bc87fe839b)) (q (w 0xc061c183771269 0x24a453686cd04d9 0x157a222c85f0fde 0x6640bb86a1039a) (w 0x1f9c2d483a509d2 0x20a440e8815103e 0x23c40fe844502f2 0x1884314870b118a))) (q (q (w 0x1cc4055890d1382 0x12bc1198b7f0a82 0x27a41fe8cd90b1e 0x124c1f383f70806) (w 0x11bc24e8b930602 0x1d8a0ccc8e5036a 0x35c13541cd82ea 0x35e48686211446)) (q (w 0x35c3f781830ee9 0x26244c340d7958e 0x188406b881f0fce 0x163c11980d7921a) (w 0x310424983f70806 0x354c0cc80110076 0x6d424e8b931296 0x2c41aa8244888b))))) (q (q (q (q (w 0x11a4235800d05f6 0xb5c162811d11f6 0x8cc0c685710596 0xbd410f84948163) (w 0x206a058cac70162 0x1a346ad80b10aaa 0x28f431480d7127e 0x11bc008803b1296)) (q (w 0x664472830f014a 0x11140da849d1726 0xfdc2018cd88163 0x124c1bb8b2481af) (w 0x2c40da819981ae 0x1d52058c8e5093a 0x5e4667424582ea 0x21a224ac707088b))) (q (q (w 0x34f2275c2ad17fa 0x100c2c7824d1782 0xc0424983f7080a 0x100c653455583be) (w 0x17f43308c128b53 0x14940e088fd0432 0x16a4249838306ee 0x2c9451245a9920e)) (q (w 0xec00885a90e42 0x1f3c6a9830f0aaa 0x2940da80b1093a 0x289420189d6861f) (w 0x12522aacd530926 0xec00881c1120e 0xe0c1bb83010a4a 0x2943e7830f0aaa)))) (q (q (q (w 0x12740da8b930162 0x12740cc88e4814b 0x127455180a5036a 0x2c60ba875c814b) (w 0x303a0ccc16b0fcd 0x6d617187390106 0x2e7c0da803b0889 0x29424c88e5091a)) (q (w 0x1d5c0da865e85c7 0x1234171881b02ee 0x29605288e50932 0x5de2b980551185) (w 0x1d320dac099173d 0x3d400542e38772 0x85a07ac28317d6 0x91c13c800b0042))) (q (q (w 0xc3e0108c928603 0x2e32222cc950c8d 0x2b3224ac4f703e6 0x13de24a890f0a92) (w 0x13dc44886051049 0x16c42a485f489ef 0x277c41286051122 0x422aac3b3161e)) (q (w 0x1c403a85a98426 0xee40b4876880eb 0x13de27b85550f52 0x67406e8a690ddd) (w 0x205c3f3881f09a2 0x188a2aacbd10ef2 0x1ff443f80dd051e 0x1814425878d189a)))))))) (q (q (q (q (q (q (w 0x5641b340dd8aaa 0x1f2c12580d11852 0xad4115803901ba 0x116c22381ef03e2) (w 0x12bc11984570d4e 0x1b0420b40398976 0x139c2e9803881bb 0x152c2b68a130ad2)) (q (w 0x163c2c589df1396 0x212c30288168073 0x155636a8412851f 0x207a311cc4d10fe) (w 0x188c3028bd10aaa 0x12ec5aa84e7051e 0x155625784470852 0x272c2aa854b1425))) (q (q (w 0xf1422b86a713be 0x18143f340398072 0x18143c645558ffa 0x181440f46238ef2) (w 0xe439a466390fe 0x11f46a54039888e 0x1b360b787568d4f 0x152c2b446d58ef2)) (q (w 0xe42e689df1396 0x1aac1cb40399976 0x23845b946ab8626 0x12bc1a683610d56) (w 0x14fc15a856c8d57 0x1aae25d86ab0ddf 0x3642aa82a30c45 0x1144256470781ce)))) (q (q (q (w 0x5c436647218072 0x2dc12782a30c46 0x16b42ec84090b1e 0x1fc0c989a08c47) (w 0x22c45c884d500e2 0x1b36189839911e6 0x8cc66c8a8f0aa9 0x10641e2858f0c46)) (q (w 0x1c1c36686730d7e 0x22bc14786630626 0x1c841dc8a4d0ace 0x17642738285093a) (w 0x16b455e84510baa 0x27a201cc4f70072 0x1e5a2aac49b0d56 0x125c3028821141e))) (q (q (w 0x17843028a00892f 0x195c11588f30022 0xc4c34984970d96 0x23f468a828f0cc6) (w 0x198c2378555060e 0x16b4328428f851e 0xa3a24bc5d50ad2 0x2c3c24b84e709f6)) (q (w 0x127425484a7092a 0x1062147c03909ee 0xc4c20c4497922e 0x277c24a890e89ef) (w 0xe601c828f090a 0x289a24ac1b3189d 0x84a2aac3ad0ac2 0x15522f0c2111a3a))))) (q (q (q (q (w 0x15b4604856b097a 0xd4c66988428aab 0x21445c8883a8c47 0xc4c56987a28ca3) (w 0x28d2331c3cd189a 0x31e4294467380e6 0x3134268469383be 0x1b360e881fa8d57)) (q (w 0x23e23e7c05f02a5 0x2672472c353038a 0x75425f447188e2 0x8a44848211179a) (w 0xb7c03486cc91e3 0x23e62a48a8a8d9b 0x10c247fc11d1905 0x2092217c609085e))) (q (q (w 0x2264051443182f2 0xc2c20b46098226 0x18141688ca8922f 0x1da40ba88249247) (w 0x7e40fb815a9253 0x26760048c54930f 0x1e224d0c90911f5 0x12b20c1c1830076)) (q (w 0x69c25e49bf89da 0x60e0c18864939f 0x303a500ca811031 0x2ec1644a678102) (w 0x9cc6484a69848e 0x2a8656b846c94ff 0x2f4456ac1a709c9 0x1a5c40d4b218616)))) (q (q (q (w 0x289c24485fa8d2f 0x2fc44248692966b 0x2a0e0d58a828d27 0x26f224bc49702c9) (w 0x119c295846f0bbe 0x1a4441083530a2e 0x127440b8819079a 0x70436486fb104a)) (q (w 0x8ac48245df858e 0x15b450985690b9e 0x4467088ce8d23 0x300458382190456) (w 0x206c1c586910c9e 0x253c48385f70b62 0x8ac01d46fb8ffe 0x30045838c8b054a))) (q (q (w 0xa241498538937b 0x13e422682898ef2 0x8ac41080110076 0x207c18483651a2a) (w 0x26f42b68a13171a 0x20742ee85bb0fce 0x183441288150f6a 0x16c42fd881b0716)) (q (w 0x1ffc4a789070bee 0x7145c7881e8527 0x1ffc25f882109be 0x8ac0088341066e) (w 0xa4c3488c01160e 0xe2c483894f0bee 0x109c40b444d9036 0x287413b83c5079a)))))) (q (q (q (q (w 0x12f440c834d09c6 0x11344ca82b5095e 0x2c1c1a08c8b03ce 0x1a4460083371132) (w 0x206c1c588250526 0x11bc4a785f70b2a 0xe4a149c9070bf6 0xad4008834d19c2)) (q (w 0x2c1c37d88210456 0x193c600866111ee 0x1a4438086ff0732 0x2fb440d838b0526) (w 0x253c48385f70b62 0xad435283608527 0xdf45838c7117b2 0x11362fd8bed1802))) (q (q (w 0x113450984bd17b1 0x90c38d444d97da 0xb0c08e82330afa 0x12c440c81e705de) (w 0x20942b68a13103e 0x11bc2fb859517da 0xa4c22688210bf6 0x253c483881b0716)) (q (w 0xf8c13a8c868487 0x322c0f382ef0586 0x300419b8899160e 0x206c1c582930486) (w 0x253c48385fb17da 0x13e414487188487 0x4401d88210ffe 0x79c1158d151606)))) (q (w 0x2e3440f830906ca 0x1f9c4de856d1426 0x20942ca85b10486 0x16ec5f685f70bf6) (w 0x207448385dd129e 0xe2c30688150f6a 0x2439036 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(8,1425454),(10,7708172398800220013494626989596701),(28,1121528813466951794),(29,15033811097),(30,8301953677456122576942),(40,1062952877964779659),(58,96768431890447),(59,316950433269073898224441057306),(61,1099011914909302966),(67,11678122127),(68,100066027905078),(82,16309264599),(83,14362820694),(84,123709554401361),(85,16913465473),(86,282270278373146871828672757766),(88,9664413761),(105,65289816381322892860866696),(107,1094496219781619895),(109,7969948304129068834952),(110,1932092624492609558),(111,7969745625102869921927),(113,1278049),(116,118477903405421912725274630),(122,7932924208295196278922),(130,9150404801458388541468),(146,14351864159359312551942),(148,8154397742011788673160),(151,139104530211029),(152,166029410254886),(153,27202970889757340920266758),(157,12483526811),(158,1085489020795486384),(167,121508719665298),(177,13208386729564038815814),(182,10470228065),(185,15033630864),(187,1094478076094898315),(192,123155504037953),(193,1089994266803847233),(194,1761424),(200,1819509228529057826),(202,623997043402050974995499638963),(203,255045873673483133110011969546),(204,12214255645),(207,8855274904080005603375),(208,16644964481),(209,5821333838919515698717910599327758),(218,1008903083084841096),(220,34760417753075723381850126),(221,113652604392412726822567977),(222,238047421874214),(229,9298240005718076661856),(230,126453501706305),(231,1342130966965346314),(255,3288653839),(256,70370489188366),(269,16913399937),(270,1062978718367301770),(274,1657386792259166225),(275,12483043386),(285,73450582433781526690152601),(287,9187564044322335940742),(288,11289668611578937106450),(289,1062972669979271232),(290,102264245592122),(299,108203325485551235583762519),(302,968389930710671508),(305,1835164),(306,13208413754460270772311),(307,752171509736661034),(308,8892389116998885998797),(319,4722884453457749278807),(327,9298280541963080966258),(330,1094475326778589318),(331,1094477526137757862),(335,15772434634),(336,247607352773361936419373989912),(342,138554572284001),(343,102266997989527),(344,4612194984015327617083),(345,12766227891567956033595),(346,15772238001),(358,1040432130444902538),(362,73446966471072129072193565),(369,1085491219281444929),(377,6936782002369686823057),(384,56524034381555443589898378),(391,824254950485975175),(395,747778653221185014048957448206),(396,8855491099955487432747),(398,1117024664687747178),(399,1040455773166362759),(415,1135044011537080521),(428,1558304301049856011),(429,100957481266341228285886534),(435,1278104),(439,1094503914685292727),(441,129661279064764051601571852),(444,129207784546474),(450,1835160),(453,16107184225),(461,1558304301452582941),(463,576508584817778738),(467,104584701487576381735501911),(472,584374197137547170310356443276),(475,123155772473440),(478,616566985868155841590272065680),(480,131956429430928),(481,15906234534),(485,282281160255261593010564563010),(490,12470404365078758055954),(491,1121514516997619865),(500,16107184253),(501,1072109273214080733941170888747),(502,70374113493039),(508,1771099121151069306894),(535,544988887400505424),(536,16241279073),(541,828762948696744074),(543,1139547609688015048),(544,2535581007851665260734022372622370),(546,102816082608267),(549,16912711804),(554,9187437916593593720982),(558,1121523314298642585),(560,13356005721448725102683),(568,307042076882505450743671619650),(569,1040432681274515591),(571,138548129792065),(575,138553498763357),(576,2028478672963555933725056765018140),(583,70371898507286),(584,1278042),(586,8486322025807343648902),(587,3210102802479558344718),(588,1761436),(594,1085494517279613073),(601,194620672491619),(602,194621209362531),(603,194621209395299),(609,36271648864101102147403810),(614,846779546229506194),(629,138554573062273),(630,123709622419609),(631,299613227610234533880162320418),(632,93696068076206599713513494),(635,1540287703248683030),(647,63145347830456800377835441619514777626),(653,2809984),(659,120958158610580),(666,8634098644228005576842),(667,10201284637),(672,16107962480),(681,1139547611365736648),(682,75264561580639609889235120),(697,1094478076094898330),(699,1245281),(708,15033835695),(712,1094498969097773234),(719,757657087291571744494617780242),(722,13724918087124272185396),(723,1139544311555875029),(724,96768432914478),(735,63145794043468081231188187460934246448),(751,1039942781313687728694250971200),(752,1035927981665935530),(761,134706416558269),(766,3539072),(769,8855491120847081283680),(772,547222695745580433061920735368),(777,14351864145614343323654),(778,117658213859393),(779,14499438098204019736582),(780,1747451634491129890),(781,14942159955973048975366),(782,15089733908562725388294),(783,1842027226665910306),(784,3449143),(785,827014676889547573699134709774),(786,3514655),(787,3547451),(788,3383424),(790,166029410197518),(791,130304745889946),(793,2547999),(794,1058442681200550027),(795,13577366650333239771233),(796,130307900326090),(797,3350817),(798,6494042127453167665286),(799,1085496716571312273),(800,1805998429646946338),(801,3187043),(802,14352026286197521571846),(803,846779546028261515),(804,995412625906122888),(805,133605495578802),(806,139103993299131),(807,132505379938449),(808,12323460986806060318734),(810,1835182),(811,136905372631185),(813,576496490458316848),(814,2482304),(815,15033811041),(816,3547439),(817,856730677998323770544490209351),(818,111829881506892948957519927),(819,11437526296992653131814),(822,936845490053587086),(823,117659959230487),(824,1040432681274704047),(825,1504264404861640721),(826,792719855811936392),(827,3547447),(828,9298276032309361516649),(829,828762948562706598),(830,576493741612089370),(831,111829881547431942942285874),(832,3320792277422692532264),(833,9298095841595022508138),(834,14942313105852063088706),(836,129758144512189),(837,11806479192865622130736),(839,3547457),(841,1058470169864003759),(842,15033180207),(843,15032909871),(844,12322906983029065572432),(845,15052993570294320398402),(846,104580717175522187203534930),(848,1657393389933232205),(850,1090000867430719627),(851,4612095886679368613917),(853,886441238941028775907484778583),(854,1094501709151559744),(855,990895283591422106),(856,6936682921528885657740),(858,3514715),(860,9187559539076259971256),(862,8523350641186648252554),(864,3514711),(866,8966176093294126874824),(867,4722884447410435317789),(870,8707705472689995227281),(873,9664200733),(874,10201727040),(875,1932100870829850671),(876,1044962122311319752),(877,563013732679901276),(878,122408203798455938494070850),(879,262473513392659556898819031050),(882,139104395854000),(883,35063091988392191936053318),(884,116560246309013),(885,576517933821083686),(887,132506923434186),(888,138554908754137),(889,8633913996085943459883),(890,824254950284607626),(891,3383659),(892,8965959893569615552647),(894,138550948364315),(897,183632065593358),(898,32040297801453765893636102),(899,9298280511170312593431),(900,4722776358269995270214),(902,13651153631026661179442),(903,576522881690107921),(904,4722848424660730306640),(905,9298276039463033012434),(907,1053908840372183095),(911,183623811121175),(912,75264598474121708987613313),(914,9298212957725321977899),(916,3449209),(917,13872496542763753201752),(918,576517933821083735),(919,132506923434129),(920,16644833400),(922,1099011914909532372),(923,101167352135815),(924,8965964399368870273158),(925,1013430876934668433),(926,136355549880537),(927,100957333674372041076719688),(928,12765664871794137030715),(929,247615514018863101733507317766),(930,1044962122311057582),(931,576509136654090262),(932,126455515504777),(934,10470162497),(936,8929061901822569136274),(953,833234658661392472),(968,1288079525166628878),(983,14020088512500852293692),(987,828762948562706567),(997,8966153550553824026798),(999,8117274542246028517515),(1002,96718788444595699669467183),(1003,788210208870621318),(1004,104580237375507793432764445),(1006,74962367014719950362837190),(1008,1540294300318351379),(1054,1139547611231649980),(1060,846779546028187787),(1093,136355549028477),(1098,131951059410991),(1099,123616834470152191827386402),(1100,14832836817),(1101,576527276448301081),(1102,139104395952315),(1103,9150621011627119288416),(1104,119311240405195),(1105,103366643826715),(1106,1094503917638443206),(1107,119311441690777),(1108,824242854582894726),(1109,2028466291749516060052333485178886),(1110,576527280542253112),(1111,1139547611231781084),(1112,3481959),(1113,102815746990219),(1114,586854611351677453964606570566),(1115,576522881690370096),(1116,71334740879533037279838348),(1117,3547423),(1118,1058448728514674830),(1119,828762948495417479),(1120,103366643761179),(1121,1094478076094898346),(1122,3506304),(1123,2351232),(1124,576519582752784426),(1125,4722911480553876947000),(1126,851248503589388316),(1127,11142315338119512449038),(1128,139103993036893),(1129,1044962120431952007),(1130,1094477525801844870),(1131,1558304301049856026),(1132,109962371203209),(1133,1414180314800414770),(1134,8560077448862814265434),(1135,1062978716488294539),(1136,132506923163787),(1137,4722884455657577725994),(1138,32342123342433154566053902),(1139,102265050841115),(1140,62870636657580721998741638),(1141,1121523865665077401),(1142,103366643802266),(1143,851266649557827642),(1144,8929264580848835149969),(1145,3481935),(1146,70374113460238),(1147,3514703),(1148,139104395854013),(1149,102814874558598),(1150,132505983885488),(1151,102815746990107),(1152,576522881690099729),(1153,3416379),(1154,8929260061856649109678),(1155,16913268865),(1156,1040428282691068039),(1157,247613398103517356856889901090),(1158,3440768),(1159,139103322218696),(1160,1040432131049119914),(1161,3481903),(1162,3449175),(1163,1540340479873966102),(1164,10201284673),(1165,963870386218524806),(1166,576487143736918030),(1167,129207784259722),(1168,96768768458891),(1169,20771641885506027784754795814830170146),(1170,1040432131183337622),(1171,3416445),(1172,16241524850),(1173,8966158069546815512711),(1174,1139547611231617208),(1175,76473745672679621185970321),(1176,114856808354456190638047291),(1177,1058448728581857446),(1178,1062978718233223343),(1179,1558366973212573755),(1180,1139547611231699122),(1181,1094504467595583658),(1182,3383631),(1183,3416411),(1184,2842967),(1185,8965964399369407144070),(1186,9298240007368015487118),(1187,15034146990),(1188,13355929156955450859567),(1189,138555109933185),(1190,136355549806721),(1191,16644833409),(1192,1558304301049856059),(1193,1044962120432017583),(1194,1040432130981970062),(1195,1089997560506671187),(1196,1134992872366907451),(1197,65289373785565913397985414),(1198,133046746112064),(1199,139103053611165),(1200,13208413754460270542886),(1201,8634085096041432768608),(1202,1117025214578606256),(1203,842274297670213779),(1204,127558852329543),(1205,3481969),(1206,2842752),(1207,1540287703315832914),(1208,123709286932626),(1209,15772238013),(1210,3449203),(1211,576510784109502514),(1212,6493938540813246103686),(1213,5050894460773731803735194545209366),(1214,14026924169),(1215,16624574905800796888285198),(1216,16617195854582279560451134473835200518),(1217,12550643851),(1218,3416435),(1219,130306893127828),(1220,1116992773347082297),(1221,8597223194669492920498),(1222,103366643605651),(1223,13208332681419566800943),(1224,129207784136843),(1225,129207784038539),(1227,15906332826),(1228,73752592536779443454320793),(1229,1085496715363197073),(1230,96768768565387),(1231,3481963),(1232,69822365957758154433585297),(1233,12685009038),(1234,11585073225236054728730),(1235,990889235337871500),(1236,3416427),(1237,100953939833753197487767566),(1238,563013731606028348),(1239,4722848401019082522671),(1240,132506722107501),(1241,1612416766616289350),(1242,1080959577744744497),(1243,4237577169922119083631047376055497164277121058),(1244,14020088508102268911676),(1245,132506923581627),(1247,1013430876397731993),(1248,3449191),(1249,121510599164104),(1250,8560262096448073392192),(1251,9150670557827942711496),(1252,1761454),(1253,136904298930380),(1254,1062942976655319104),(1255,1089995916675768487),(1256,9298280542513307254996),(1257,113643749955257344492765209),(1258,1053905541636317248),(1259,9187577558973267247304),(1260,1914089222441615402),(1261,8486326530506415587462),(1262,563012083009585200),(1263,132506252378321),(1264,1094477526070509718),(1265,1094477526070542490),(1266,9150548933144977547322),(1267,119311374540934),(1268,133605831188693),(1269,247613398103517356855681761295),(1270,1094498968359362743),(1271,563016481593032760),(1272,576511335945879578),(1273,576519582350270546),(1274,594281947880267333963476230187),(1275,136905372729556),(1276,127007620407462),(1277,1099011915513651410),(1278,128653062176874),(1279,10201727066),(1280,12618090908758831530006),(1281,13356005721448725102666),(1282,12618608837559453409302),(1283,1121529913046376658),(1284,3473536),(1285,563012083009781840),(1286,132505110650929),(1287,1558304301117038621),(1288,16175136976),(1290,8965941876972687024262),(1291,1040427732666998930),(1292,7674746351355872551052),(1293,102816082608270),(1295,1099011914909311159),(1296,69521204589670402100478086),(1297,576491542320398358),(1298,136903762043084),(1299,129758144512204),(1300,1121529913046393045),(1301,4722884447410435317786),(1302,2744448),(1303,70373710807054),(1304,109962371137673),(1305,1094477525197996179),(1306,12322934004626560786446),(1307,7969817682696907849863),(1308,1292563883072307222),(1309,8966176068551893532811),(1310,3408000),(1311,8634040080387332194393),(1312,1121528813870317752),(1313,576493741612023834),(1314,1657386792527921249),(1315,563016481593065532),(1316,576529479028670524),(1317,576529479565672508),(1318,9187577559523492823249),(1319,9150666051479267909830),(1320,8966086009753754329254),(1321,136905372786896),(1322,157231907782663),(1323,576517383058546710),(1324,1058456975657287850),(1325,576529479565672540),(1326,842273747645841542),(1327,1121523315976626377),(1328,576493191252230170),(1329,576509136654090295),(1330,7626800096939074717809861051875424),(1331,102816082436235),(1332,842273747041968275),(1333,8486466127797655748697),(1334,13208413754460270772294),(1335,544999334170386520),(1336,1035929081647349934),(1337,123709823778905),(1338,9298276039462093471922),(1339,1085464276884332678),(1340,6936818045462168944774),(1341,9187564043226314383574),(1342,576527279736946744),(1343,6899915550115495207051),(1344,12618090910408166268950),(1345,1040455771018903687),(1346,1121530463808970968),(1347,16980541660),(1348,12550815898),(1349,132506990543037),(1350,136903761952921),(1351,1396163716999209010),(1352,9298280542513307295960),(1353,76171514204273961841959128),(1354,1094503917571121322),(1355,1558296054712582203),(1356,1414224295265525786),(1357,1504258906229702730),(1358,12618090910408166268998),(1359,129206375235754),(1360,1670885495037050906),(1361,1835098),(1362,129204428857486),(1363,8117337594290481823883),(1364,1094503916228755635),(1365,101167351906343),(1366,9298280542513911234761),(1367,133605831123122),(1368,576511335945814042),(1369,16107044961),(1370,1139544861915709645),(1371,2974031),(1372,136905372786877),(1373,1612345848116297815),(1374,9187573055923462873301),(1375,2028456387322249135360833805762570),(1376,103366642786331),(1377,1558314197728321565),(1378,70374113493006),(1379,1116992773347090489),(1380,8458366497383761163934009743867930),(1381,2028466291749516060051783729364998),(1382,1139543212715376848),(1383,1094503917571096746),(1384,1562797455048327190),(1385,1558314196654506013),(1386,1040455772025577647),(1387,3039579),(1388,1878051077896093722),(1389,792729753094414482),(1390,1932092624492707862),(1391,132506654998729),(1392,2535600816102142132265419658395682),(1393,1558304301117038618),(1394,2028466291749552949036331521163270),(1395,247615514129584100224161562642),(1396,15385161086953331720252),(1397,562985691509047338),(1398,8117522258917835604108),(1399,62128917282904),(1400,15089733922307694616582),(1401,183623811153947),(1402,139103993299146),(1403,117269494144196338226946082),(1404,14942272563556993163270),(1405,139104060407985),(1406,69520134534379144305860742),(1407,4722929499351238410332),(1408,114852675792886373922201692),(1409,1089974476467519658),(1410,76171477315286115515269330),(1411,132506990485680),(1412,12619077197077225750535),(1413,1094504467595583690),(1414,183624683593798),(1415,123709890822301),(1416,139100771532939),(1417,132506990739645),(1418,1630361895557636173),(1419,133606435250378),(1420,127008761258150),(1421,2028448957264014187361744988528646),(1422,1062978719844114635),(1423,1094504467595583709),(1424,8338892192254033190976),(1425,133605830647955),(1426,129206375235771),(1427,6789108968389319221384),(1428,96718677800186443045756969),(1429,15435874401),(1430,76171477315285565692346578),(1431,100067437764751),(1432,576524531696156754),(1433,13208918158718316372055),(1434,9335115480016877265084),(1435,247615514018863101733507391494),(1436,1558374119434092570),(1437,842273746773524627),(1438,203417369329699),(1439,139104060407965),(1440,139103993299101),(1441,139104396075234),(1442,94018647244934),(1443,1013427025824710702),(1444,133605831155925),(1446,1085463728873414795),(1447,1058449279075868826),(1448,132502896590990),(1449,11745411214),(1450,9187564045425740357849),(1451,1085463728604979342),(1452,1630361895557619754),(1453,990895282651816076),(1454,16980345009),(1455,12322906983029065572399),(1456,103366643761299),(1457,120956816408724),(1458,14832722058),(1459,113643749955257344492838937),(1460,623997044361407791259610415304),(1461,1117025214578606255),(1462,11585037196439035527179),(1463,98416425255046),(1464,8966135548799832473746),(1465,1425423),(1466,132506721845419),(1467,8523413684433464967302),(1468,1040450824424702118),(1469,111829918476942290041921591),(1470,576487143736950822),(1472,9298262516566905512115),(1473,127008760782983),(1474,11585118260682304167978),(1475,139102986543292),(1476,13355960682153648021546),(1477,13651113095330943262770),(1478,1121528814205796553),(1480,1504258906229702670),(1482,4722830383870988599310),(1483,4722830383871055749134),(1484,1540279456911474743),(1485,66497856752715635302170762),(1486,9664471104),(1487,1835152),(1488,1008920677552586888),(1489,183623811153967),(1491,126458870825062),(1492,132506923581610),(1493,15772434619),(1494,1099011915513610422),(1495,571996610354779223037291446446),(1497,1504264404458881038),(1498,1058470169796755610),(1499,13208386729564038815782),(1500,846779546095444138),(1501,103366643810479),(1502,511845830827585578781057061702583154311216),(1503,1094498968694833299),(1505,824256600088977543),(1506,1135043461848514738),(1507,7181262912),(1508,65289373645952675547840646),(1509,136351858450599),(1510,1040455773099180166),(1511,1094503917571063974),(1512,126458199072832),(1513,1094503917638443174),(1514,1139543759182545066),(1515,121510397894802),(1516,139103993348283),(1517,102816082509966),(1518,9298248963432396005392),(1519,123159598211216),(1520,1094498968694874259),(1521,1116993324043141270),(1522,1504261105521393734),(1523,1504261105521393678),(1524,183631797108750),(1525,968374537145409671),(1526,1139547611231781052),(1527,247615514129579596624601300998),(1528,1058470169796796554),(1529,138553297805468),(1530,1040455770549117063),(1531,6494042137350181625991),(1532,123709286916241),(1533,96768768532615),(1535,96218677125262),(1537,76171514204273410609610896),(1538,7969898747490334834833),(1539,132506655137993),(1540,1121528814205984944),(1541,576519582283071502),(1542,15772131403),(1543,102816082436238),(1544,576519582350270490),(1545,166029477404714),(1546,131957033476281),(1547,35063092001903540909523014),(1549,963886882651439303),(1550,31133049948863736691679246),(1551,6863017556168821358738),(1552,75264155684704996470218931),(1553,1094498968627724434),(1554,1094503367748329685),(1555,1121524415823773900),(1556,111612913737874),(1557,9150548930945954291766),(1558,136355549880529),(1559,134704335896755),(1560,1612345848116207654),(1561,8597218681173656813710),(1562,131955691233424),(1563,1135035757280059467),(1564,15200693639618629533776),(1565,96768768655499),(1566,1089973376754573478),(1567,157233317101590),(1569,130303940485286),(1570,96768768458791),(1571,224308023345251),(1572,14027415690),(1573,114358941237384),(1574,1135033558256771143),(1576,101167351849095),(1577,111230030661435568656228406),(1579,1117024664487215270),(1580,139100771729547),(1581,9150639029324163661929),(1582,139104127246514),(1583,85772310077578),(1584,129204428857510),(1585,128103306305670),(1586,8633913964753821999162),(1588,8929287105992522424466),(1590,139104395952285),(1591,13651113095330339184727),(1593,1089950282312196177),(1594,153825742750172195952898288657786420150278),(1595,9150404784419448447030),(1597,113643749955257346237980728),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1602,1094477526137757831),(1604,9335065932719629418634),(1605,136903225057464),(1606,75263934283242612441890950),(1607,9298262511619103187123),(1608,102816284008587),(1611,129207784317098),(1612,1040432681274720431),(1613,601692661014597148005957599258),(1614,1612345298024849446),(1615,1135044011537268920),(1616,4192710258614144095408718211193115768867061794),(1617,8523413693229625106566),(1618,11437499272096421175318),(1621,9150404794861318774800),(1622,576524531696025650),(1623,103366643802259),(1624,10469466139),(1625,12766281934764289785882),(1626,2434166482744992868098160277864488),(1627,1035891143395270746),(1628,123152483745867),(1630,15704342625),(1631,28455182449),(1632,183623408468015),(1633,1504258906229653551),(1634,1396163716999208998),(1636,166029477404710),(1638,1288079525166833686),(1639,15033630816),(1640,15705284811),(1641,100953940049925980071526414),(1642,8302030247994227081244),(1643,126454038577217),(1644,1099011913835569335),(1645,130307631538351),(1646,130306087723150),(1647,846763051944345693),(1649,123617277192009961460531234),(1650,1630397080600928330),(1651,837770698042949747),(1652,1044962122311319761),(1653,15089981642828732096546),(1655,1558357077675171899),(1656,62481180045575623294736281731837919280),(1657,183623811121199),(1658,134702188167317),(1659,123159664312385),(1660,1085481871218172070),(1661,1558296054712647739),(1662,1040455773099180175),(1663,563012083009732650),(1664,824255500577259655),(1665,576510784109502506),(1666,9187573055923462873297),(1667,1121530462734844057),(1668,85772310036623),(1669,1085497267669303441),(1670,4722884429816101527578),(1671,936845490053587080),(1675,15705309290),(1676,534854781291855221996496420998),(1677,15034138710),(1678,126456052375695),(1679,794714),(1680,238047489024038),(1682,1693423836756484184),(1684,76473450479737892850974864),(1685,117659958722583),(1686,1090000315057922230),(1687,1085464821270691856),(1688,10201071645),(1689,1085481869942857870),(1691,10470252679),(1692,129207784399002),(1693,828762947220349063),(1694,102814874550420),(1695,12483518599),(1696,65289373785565913263767686),(1698,918844285683703957),(1699,8117526745474831425676),(1700,16980222109),(1704,91280799156778150899605518),(1707,69521204589670402100715667),(1708,16912449633),(1710,16913195132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c74313811f1349 0x8f441084b10afa 0x16ac32788251a52 0x241c4a785950b62) (w 0x84208fc81b0716 0xa9401d8b511a3a 0x47c2fa88990bb2 0x7bc0f482cb04c2)) (q (w 0x2ae440f82e10ffe 0x1e5c4a7881b0716 0x47e483824305ca 0x1764151817d0ef1) (w 0x253c40d85f51132 0x241c12182e50f2e 0xe4a0bec11f0fce 0x134c37688f7178e))) (q (q (w 0x64c03a88210962 0x209461e87571a52 0x16c42d585cf0c9e 0x139c08f87e702fa) (w 0xb8455c856b103e 0x206c1c581e903de 0x253c48382430732 0x206c1c5824311f2)) (q (w 0x257c1314075920e 0x218c5c689070bea 0x253c03a86110c1e 0x1d7c0bf879e823f) (w 0x16c418486571a92 0x241c4a78b8d023e 0x1d4308860f10c6 0x5f63278b9e823f)))) (q (q (q (w 0x47c30788630b62 0x1d4308894f120e 0x47e172826280eb 0x1d648380750bee) (w 0x206c307854910c5 0x2f420bfc90700ea 0xe2a121c30b09be 0x241c03a817f0a92)) (q (w 0x1064257824280eb 0x207c5e88c1682ff 0xa4e25680748513 0xbbe09681211199) (w 0x11b21c5ccc30021 0x12ac37243e3879a 0x158c566444d80ea 0x1d425584a7089a))) (q (q (w 0x330c0398d2e889b 0x1554290834d0372 0x134425888210a7a 0x104c35f88f31162) (w 0xf3440f8bd1097a 0xa3c27d89cb0e42 0x127440b844d0156 0x129c21484e71032)) (q (w 0x17d20dcc0750956 0x86c2e689cb0a9a 0x1d425381b90342 0x13fc1e682888373) (w 0x208421f88250b2a 0x150c2a6883d0bf2 0x206424e881703ee 0x86c0d084e700ea))))) (q (q (q (q (w 0x7e405186d28513 0x12a43cb834903e6 0x1d4144848d121e 0x7d405142898436) (w 0x2754373444d83de 0x209425e83cd144e 0x11342fb8bed0b2a 0x207c5e881690eae)) (q (w 0x12a43cb84ff0692 0x205c246890f0912 0x139c03a8819093a 0x5a60d0821b0512) (w 0x2ce427ccc0d08d9 0x2c843e645399032 0x3544108419038a 0x8cc257827d0a46))) (q (q (w 0x236c15c857b0fce 0x189c48a8975134a 0xf3429c86cf0d92 0x16542e788250ffe) (w 0xb2c17081e905de 0x5a42fd85f5115e 0x68410d83e90512 0x1d440c849d102e)) (q (w 0xa26369879682d3 0x17ec47c82e50772 0x8bc36942ef80ea 0x12344878b070f2e) (w 0x5a4177c07505de 0x22c40b1882487d3 0x2f4425d86cb0e6a 0x1e5c27e8a0f103e)))) (q (q (q (w 0x1234242890f0bde 0x1d440c849d08de 0xfa429d882109ce 0x1584149416382d2) (w 0x6e40b483e902c6 0x12c469c882082c7 0xf3427385950dce 0x12745e8881f102e)) (q (w 0x13ec1478571097a 0x4740b481630156 0x1d440c812d0ffe 0x245416f85de8527) (w 0xa4c2ec87070832 0x6e408e812d0ffe 0x205c14783cd0ae2 0x2ac27d8bd11032))) (q (q (w 0x1d424e816902c6 0x13541168c448527 0x1fc45887570f9a 0x125c35f807100e6) (w 0xa3c1e684e70832 0x2f4440f8819102e 0x5a40b180ab09f6 0x16da1f4c075093a)) (q (w 0x1c1c3bc85d908aa 0xa4c1f480d501b2 0x15c40dc849d102e 0x58c0558169051e) (w 0x2aac3f341b980ea 0x354073870709aa 0x48436583e91162 0x2f440dc879715a6)))))) (q (q (q (q (q (w 0xa3c27d83cd103e 0x5a40b188290156 0x206424e881709ce 0x1c1c0bf416380ea) (w 0x116c4e285db0af6 0x24544ba81670ef2 0x11f41e684690d92 0x20a410d80ab051e)) (q (w 0x1d440c849d102e 0xa8c698416782c6 0x2ad20b4c97b0fce 0x5a425389cb0ba2) (w 0x90c2578571097e 0x58c18584e30326 0x5a603a849d17a2 0x175459c842915a1))) (q (q (w 0x5a441285ab114a 0xc2c0b38163102e 0x5a603a849d17a2 0x1754139845b0549) (w 0xf3441285ab0b1e 0x2f442718169078a 0x206424e88170616 0x5a60b3816300ea)) (q (w 0x5fe03a845b06cd 0x2ce4234853911a1 0xf3420c86bb127e 0x5fc2ea85ab104a) (w 0x206424e881702d2 0x1e5c0b3816300ea 0x1de415187e682d3 0x5a40bfc0d901ce)))) (q (q (q (w 0x5a603a849d102e 0x6840dcc54905dd 0x1e5c0b381690527 0x10644a08b3882d3) (w 0x209425f83cd0486 0x1d440c849d102e 0x6e40b342ef82c6 0x116c69841678f2e)) (q (w 0x5a40b381a10bb6 0x59e0b180750f2e 0x176c0b4cd491395 0x2d040bf82ee8373) (w 0x6e40b485d50b56 0x12340b1849d102e 0x5a6149816700ea 0x101c29f85270ad5))) (q (q (w 0x2d542ea89d11522 0x15c464f870705de 0x5a410d80ab051e 0x1d424e881702ce) (w 0x79c2b5416782c6 0x86c16f8997058e 0x4b43ff811d02c6 0x20640b381210f2e)) (q (w 0xb9431785fa82c7 0x1ffc3cb8163091a 0x59c08e812d0242 0x15fa0b1c0751032) (w 0x20f444483cd1542 0x68442a884506a6 0x8cc5a085491102 0x12741638c5d023a))))) (q (q (q (q (w 0x17e42ca81630c1e 0x1d424685fb03da 0x1fdc66d887882cf 0x25245bd84b10022) (w 0x1b244cf89750a26 0xd4c1e6846d0d96 0x2d0441e88811112 0x58c30781a1101a)) (q (w 0x17e42ca85fb0a56 0x12740b380a7091a 0x2154406812d00ea 0x15240b381630c1e) (w 0x59e03a848d0bf6 0x1e1a0b4c1750ed5 0xb940b3417f82e2 0x6860b587aa82cf))) (q (q (w 0xb8c47c41b98c16 0x86e03a816302ce 0x17ec2548b8d121d 0x6e60dc85490527) (w 0x6e2171c16b0f45 0x59c0b180750436 0x86e0b587a68373 0x58c30781670372)) (q (w 0x6e667a811482cf 0x58c302816b0f59 0xee423b42ef82ce 0x12b4302860f111a) (w 0xa3c2b88aad161e 0x59c055860f111a 0xbbc0b1860500ea 0xbbe0b8878c851f)))) (q (q (q (w 0x59c055828f08b6 0x1d603a81630c0a 0x2ae1158b7516a1 0x58e42283cd10a9) (w 0xaea0b3c34d07c5 0x2b1c4c4428f8466 0xfa60b888228577 0x125e3ec8ad716f5)) (q (w 0x4742bf8ad708d1 0x13ec36c45278466 0x14ee1e684688a73 0x289a2b1c3cd0831) (w 0x2eea2e8c52106ea 0x173c53845df8456 0x182e1198a8e8beb 0xcdc19180251179))) (q (q (w 0xc44268460d89ba 0x183e58784ac8623 0x1a40518033021e 0x243c01980da821f) (w 0xb5623e82d48c23 0x247c34980531345 0x18be0ef84b9159e 0x11a2348c1d517fd)) (q (w 0xb142fd811d08de 0x112a349c2e118ba 0x1afe17086bb85be 0x4743498c3708d9) (w 0xc744f846939512 0x221c2fd8bed08de 0x1a4c365899f16b2 0x1afc16181c103da))))))) (q (q (q (q (q (q (w 0x12bc1248a89023a 0x1f6c0c98130863b 0x74462f8b5913c2 0x17ec161848d0382) (w 0x2a241708c5918ba 0x267c36786610492 0x1aec16141318d96 0x4c44438b590382)) (q (w 0x12bc12486cb133e 0x59420883968263 0x1fc45d869391ee 0x2d643f187010dfe) (w 0x1aec16181c103a2 0x221c1a98a89023a 0x1aee257849d1096 0x11ac3d2816b0d59))) (q (q (w 0x17ec237848d15c6 0x4c435d82e118ba 0x924544811d063a 0x123424841318976) (w 0xb8462e85fb063b 0x1aee12486ad90b6 0x1aec0988b231845 0x4c624e82491512)) (q (w 0x1d4008889516f9 0x79c0f5808b013e 0x2d8465784a90382 0x1c1708c5d0bf6) (w 0x2ec14181930012 0x1d451e46bb9512 0x11b4364c93f0d7f 0x2244367c353079a)))) (q (q (q (w 0x1aec369c84b110e 0x1aee544811d093a 0x2a2408e849d0da5 0x317464485fa8da7) (w 0x1aec36982e118b2 0x1ab63568a890262 0x5c41cc89bf0ef9 0x18a410f870b0aba)) (q (w 0x2ee43e980751032 0x17ec29581f303da 0x2154248848d1a92 0xc405146bb85c2) (w 0x4403f8203112a 0x7040e881e703d6 0x1b4e0058139058e 0x2b8c4218a2b1105))) (q (q (w 0x243c3698b11023a 0x28f42fe893f0cc2 0x1d423784a9091a 0x1ab4123849d05c2) (w 0x4c62ee86bb0262 0xe64311c6230725 0x2314356c8f7095a 0x444e58c2100fe)) (q (w 0x12741828bb90b6a 0x1ab2369c4bf00ea 0x142403f88c50db2 0x10fc5dc83ff168e) (w 0x17e425f849d0612 0x17ec0f681f30a9a 0x10fe35d807505c2 0x11e423683591301))))) (q (q (q (q (w 0xc54186893f08f6 0xd4c3848a3d13e6 0x131c2608b3086b3 0x62c0c785188d5b) (w 0x1ab417b83588d77 0x26a435d83cd0e12 0x421acc353147a 0xe3c20c46ad987e)) (q (w 0x1b9623686bb82ca 0x1b9e041802f0141 0x8b42b681f70bbd 0x177c1dc8d1a8bbf) (w 0x5c440b45df814e 0xec1dc810e8ddb 0x1854376877b0bbe 0x5ac40b4615902e))) (q (q (w 0xcc58789be8df7 0x1bfe04f80a1070e 0x13b2380c8fb132d 0x840518119070e) (w 0x15b437f8701005e 0x1bec3cd803b0772 0x177c376877b0c2a 0x28222efc22f014e)) (q (w 0x32469e461593b2 0x1bec3cd80a70016 0x260c40b81710ef6 0x1bb637d879b014e) (w 0x138c3f58b971081 0x43437fc73d18a2 0x1d42ef84ad08b6 0x864011802500e2)))) (q (q (q (w 0x26c04187d10146 0x1dec0678bf9005e 0x1bec3cd881702e2 0x79c16347018dda) (w 0x28c380814f0e0f 0x1bb40178007014e 0x5c43bd80cf17f2 0x53e37d879b102e)) (q (w 0x53c035814d137d 0x1bec3cd80cf17f2 0x34f440b81710ef6 0x53e37d879b014e) (w 0x123c376ca1b0021 0x44c06a80270042 0xbc08e80750956 0x23ec40b81710ef6))) (q (q (w 0x29c37d879b029e 0x1ac16f815a804f 0x5c43bd8027137e 0x29c37d879b102e) (w 0x44c010809a804f 0x9c66a84a90296 0x205c0b8877b005e 0x1bec3cd814f11f6)) (q (w 0x1bfc3e84027814e 0x8c10c845b021a 0x12b40388083004a 0x5245fc809b0146) (w 0xbc01380cf028a 0x53c47d81710ef6 0x205c05380750bbe 0x205c67b86fb0f36)))))) (q (q (q (q (q (w 0x1d6c0ba8816804f 0x1d44624027804e 0x51401081128293 0x51601780a30142) (w 0x176a0a7c03b08bd 0x1804525445f854a 0x7cc63f45df8a5a 0x31412846fb83ee)) (q (w 0x1c0603a86288dff 0x17642d88611125d 0x1c661068bb88c23 0xf8230ac3530c29) (w 0x1c6e16285931646 0x2ce238ecc530fcd 0x34ac0b2472192ba 0x1d7e1e688d68eb7))) (q (q (w 0x81410389f5033d 0xe841ce869a833f 0x1f461688a488f37 0x247a3e9c4d110f1) (w 0x5ac41147d98972 0x1f6e16f87a78f4e 0x1f8e3ed81a514f1 0x208a3edc7db195d)) (q (w 0x2c0278c0f0e9a 0x6943f188fb0fb6 0x83c04087668fb7 0x1d417a821902ea) (w 0xa14314868d1046 0x5d4411420f8596 0x1fae04087e38ece 0x210e3ed81dd042e)))) (q (q (q (w 0x286c04181750ecd 0x208c42182470016 0xfa43c348438fb6 0xa0a466c2a307d3) (w 0x2a3edc7db1086 0x1d415480ef041e 0x7441618a69119a 0x83e3ed827704ea)) (q (w 0x23ec3d3427784f6 0x9de1648277034a 0x9e410b87eb0601 0xfa213bc7db04ee) (w 0xfa2164c00b01d6 0x77413d8b6f01de 0x83e13b87db041e 0x77410781a50591))) (q (q (w 0x2152107c2770fb6 0x261435f427786b2 0x1e940b588208593 0x2a7469584168603) (w 0x1e7454b87948fb7 0x210e0c9891c8fd7 0x2e640cd832f1155 0x4143c98a7d14c6)) (q (w 0x1b040b58795052e 0x34940c48193118a 0x1f9a0cdc90d0e52 0x48414b816501ce) (w 0x1eaa466c7970ffe 0x71c466816b0336 0x81410188cf0326 0x1d42fe86611176))))) (q (q (q (q (w 0x6860d088268337 0x1244013819b0601 0x2154096880c8337 0x1eae2a48964838f) (w 0x1d2a466c23d14c1 0xfcc2d248d182e2 0x1ccc16887d10bd2 0x6b427145a58c52)) (q (w 0x222401c888e91af 0x56201cc6010bfe 0x3bc45448db87f6 0x23e60608d089153) (w 0x44408a83471385 0x241e2038112868f 0x213248ec0531891 0x25062488d1f091a))) (q (q (w 0x7ec292804d16c9 0x25260ec85430c9a 0x5d44a0892f0eb9 0x25065d98868925f) (w 0x3e209ec8990279 0x2e7a4a7c4471a0e 0xd140ca495d8102 0x92464f8505060a)) (q (w 0x25ee1158210832b 0x53a4c0c2790889 0x15fa20fc41f191a 0xc3a164c3cd0592) (w 0x9d452e87b703ce 0x297407b849e8f6f 0x2f6409884ac9313 0x323c28084ff097a)))) (q (q (q (w 0x26244e585d90bb6 0x92418183051916 0x227421f413184ea 0x2254609443f8c9a) (w 0x59447f83669313 0x76403a807f118e 0x297407787b70022 0x2e444ab48c781aa)) (q (w 0x12b42ca83990afe 0x23fe50284290bb2 0x21ec4418b5f10ad 0xd9c0138b0f11fe) (w 0x261448a88f700fe 0x1afc48688c50022 0x231c25f84e500ea 0x9e406a82490466))) (q (q (w 0x297401480f701de 0x4c609887b704ea 0xe123dbc96310bd 0x4c652e80ef0262) (w 0x158a463c1710f09 0x7ac04e45638626 0x258e0b8882891ff 0x2e1a4caca01102d)) (q (w 0x98a4dec48905c2 0xb8458881370526 0x25ea149c1310a92 0x2a3407c49c383ba) (w 0xb7c13149c5944a 0x2714183841e93ab 0x9e44e18005048e 0x9241498c9f0a02)))))))) (q (q (q (q (q (q (q (w 0x29da4ecc13104ea 0x98c256811b0772 0x47424749f586ce 0x22cc4fa81ef058e) (w 0x17645c08c8f080e 0x1d400280d513b2 0x270c149801103ae 0xa4e13c813104ea)) (q (w 0x123e42b8b8b10a5 0x123a06ec0dd0291 0xe122bfc57f079a 0x260409849c3893a) (w 0x212642482629303 0x1b4a4c0c9810021 0x25240fd83090bde 0x18442ec82310b62))) (q (q (w 0x4dc4e2849106ce 0x2c440eb89bd0092 0x4c400282470492 0x9d4149898103fa) (w 0x271460184ac8b63 0x2c3c0ab806500be 0x2222032c005026e 0x2614385857d0ab2)) (q (w 0x12bc35f86290a56 0x25c0498bcd03f6 0xc1c08d8399077e 0x323c5c08cf5095a) (w 0x3cc683845b0b2a 0x75c27f806506ce 0x16c464f84e7032a 0x9e412382490466)))) (q (q (q (w 0x1d41498131000a 0x26040fe865504ea 0x56401d80d080cb 0x75e378894e832b) (w 0x16c6446821f1051 0x175c1fe8345083d 0xff600285f30bb2 0x107e4c081fd0ca9)) (q (w 0x16c47b834d1745 0x46c04880930292 0xe64601849d01f2 0xaf415f83fd095a) (w 0xa4c4c081fd00ca 0x17646478407060e 0x4c4002841f03ae 0x2c4413a8249048e))) (q (q (w 0x1960988065057e 0x98c5cf81370f9d 0x4c60e6881e81f3 0x186002806112f1) (w 0xd9c683845b0371 0x260c139806504c6 0xa8c4c183668373 0x6e603281b90502)) (q (w 0x1cd20ebc1df0a45 0xd34353427593d2 0xafe29185210382 0x2082147c1c1051d) (w 0x15642d8821f0a5a 0x294a1fec0750abe 0xea41ca441f9a0a 0x17be03987528baf))))) (q (q (q (q (w 0x2d4a2f9c2a311d5 0x18460d38bcd1706 0xcae195832f0ab1 0xa0201cc0391121) (w 0xa44f0406580ca 0x8c37c46558056 0x29a40f4898c8d4f 0x1be60f489e28de3)) (q (w 0x15ca3e7c98d0015 0x19fc40c46f98df2 0x208440f8817104a 0x25260f68bd491d7) (w 0xc62032c06504f5 0x1d34144494f843e 0x9a618382688513 0x1f3a13ac0a504e9))) (q (q (w 0x1c57e474d82ee 0x75e37d81d68f9f 0x355a36fc18b0dbd 0x13fc2fa40c5818a) (w 0x1bee4a4854e8beb 0x1c6a3edc40b0fb5 0x181c67845918b22 0x24be49788188e37)) (q (w 0x2bfa303c6071195 0x18143e845ff8bfe 0x1de30080768c0b 0x2300c2290c79) (w 0x21c0164001825a 0x13de07384f68c7b 0x42267c4cf16b1 0x1f46038807f154a)))) (q (q (q (w 0x181a328c6230ca1 0x64c1fc48cb886e 0x47466f43f981aa 0x21424a4c46d08ce) (w 0x20ec3ae8855146a 0x426782069303 0x10442364001838a 0x20043ca812102ca)) (q (w 0xd4c1cb83530002 0x7160ec891e8003 0x1942267ca2d1469 0x16b44ef4801945a) (w 0x15b41d689cb0bb2 0x6024c6c1f703de 0x16b434b803b0c9e 0x26340fb81ef0ada))) (q (q (w 0x60655c89050022 0x162c5a4841b029d 0x271602b8c48829f 0x1494450840102a6) (w 0xd7a0a7c14f0976 0x13c030435f86ea 0x7a444c814e8803 0x7dc0f7856d03ea)) (q (w 0x2ae4482898d05ce 0x53e28081810bb2 0x217c43287b70dd5 0x64c03a86950303) (w 0x2ae43e5801100ca 0x52447b865085cf 0xf4375c07f0d2b 0x26ec17383ad093a)))))) (q (q (q (q (q (w 0xe640a787cb097a 0x7dc0f780750ada 0xf628084e71572 0xf601e81f71625) (w 0x2414496813d115d 0x2ae40f7803d05c2 0x12ac0be403d83ee 0x4f60fb81ef0ada)) (q (w 0x2f7c2c780810529 0x15b4255813d07ea 0x7dc0f7856b0b9a 0x7a45a88211034a) (w 0x21209ec1ef007a 0x6942ec85ad0c9e 0x2d344ef8b9e829f 0x4f42ec85ad029e))) (q (q (w 0x15b40f48b510422 0x4f60f781f7007a 0x694005896706cd 0x7a41498c910422) (w 0x53e01e81ef05be 0x5f612381b90015 0x8440d2814f04fa 0x53e0f7803d03d2)) (q (w 0xee40c081110aed 0x25f455c8075010a 0x7bc2b6856b09ce 0x6940c98b5103ee) (w 0x7bc01e81e90422 0x53c12980b70012 0x15da088c13d04fa 0x1a520a7c00b01d6)))) (q (q (q (w 0x2e7c129c399093a 0x1c409e84bd0a46 0x7a40fb856d16a2 0xa4e55c803d03de) (w 0x6041498081029d 0x64c0d2807104a6 0x12f429181110422 0x4f40f48b510ada)) (q (w 0x7bc01e856b09ce 0xf603a8ab903ee 0x32b44c2857f12ad 0x4f603f86508223) (w 0x53e0a488f71721 0xee403f80a70262 0x1b5c0a442538732 0x15b40538253174e))) (q (q (w 0x109c157858e814f 0x173c1a680a707b2 0x14192856b0ba6 0xc14292856d1892) (w 0x29c25e8688814f 0x7dc0f7803d0546 0x26ea01ecab903d2 0x15c01e89e3097a)) (q (w 0x2ae40f485251892 0x440fb81ef0ada 0x14942b6891d16a2 0xf60fb81e903de) (w 0x15b4053cc490a49 0x14fc0ea88e10456 0x264c64b821284a7 0xec01b8ba08527))))) (q (q (q (q (w 0x247c00289930426 0xeec0fc81f303da 0xc141838a27093a 0xa560aa8366806f) (w 0xabe48f8991058d 0xc1c513853f006d 0x1dfc44d8866806f 0x286a1ddc7ef05cf)) (q (w 0x3c421380250056 0x3c407c800a81e3 0x3c624e80c50076 0x3c41ddc5770775) (w 0x252c11980a516e2 0x162c203849d1452 0x2abc06285a707b2 0x25da062cb49060a))) (q (q (w 0x2134402881b05a2 0x15fe4a580f190d2 0xc94012802b16a5 0x15dc01d80f3084e) (w 0x127406282490afe 0x8cc5148b49060a 0x3162d383d9155e 0x2c61d822b18ad)) (q (w 0xc7c5148be1034e 0x15fe062849d0076 0x2dc405e82a70229 0x28a45578b490afe) (w 0x15dc1ec858b080e 0x193e37e8cb28aff 0x4fc09d804902b5 0x1ddc14e88108daf)))) (q (q (q (w 0x8cc2bf80f08f97 0x1274514894b155e 0x260c3cf40f18b4e 0x1ad418f8ac30016) (w 0x1fbc17388c50076 0x8cc4348861109a 0xdc24e8a291296 0x3c4124824d018a)) (q (w 0x98a173c5a7155e 0x15fe4d682cb0e72 0x1eb439c817911dd 0x1ad42bf88870736) (w 0x1274155894b118a 0x199c6078b9c8737 0x191c5dc8193165e 0x7760ee82490466))) (q (q (w 0xb2c2f5898308fd 0x17f4399867703ba 0x216c42c87ed0c52 0x252c18f88d50736) (w 0x162c2ca849d1452 0x924062803707b2 0xb9c2d38aaf01e2 0xde24e82e70cbe)) (q (w 0x161c18d8a4f084d 0x3160528a870612 0x3c62c585cd084d 0x260c67a8a671791) (w 0xec26f88d5084a 0x7762278a5f093a 0x260c5338cf51a81 0x7742e7800b0076))))))) (q (q (q (q (q (q (w 0x113c52f824d0b16 0x2f220eec49d0aee 0x23544c18a670dd2 0x297c22781dd0846) (w 0x12742bb803b006e 0x17ec0f98bba83bb 0x97438982e785c2 0x260c22286e91796)) (q (w 0x127401d8037014a 0x7760ee857711aa 0xec4c18a67076d 0x93424e81dd0016) (w 0x29424e80f883bb 0xdc00581dd01a2 0x1a40b940f9849a 0x2940b682df02b6))) (q (q (w 0x333c126803701a2 0x127407c831f0076 0x356431b854081f3 0x17ea0eecd1709ce) (w 0x772126c2e118ba 0xab424e86290e16 0x164c21084df09f6 0x1f620eec0a5049a)) (q (w 0xb0a12ec99103b2 0x1b2c16f899f19ca 0xd4c03b846d08fe 0x21a4431860310c2) (w 0x13ec12e81dd109a 0x2a2408e824d0b72 0xf14210859509be 0x127407c85930b1a)))) (q (q (q (w 0xe2207cc037014a 0x2b6c11481f30782 0x4fc5bb81d30092 0x84a024cd3f1852) (w 0x97602981dd8b12 0x2ddc12e895d00b5 0x5b2033c00500ce 0x1b60b9806d02a6)) (q (w 0xc7c50b80670015 0x16342e7827d0092 0xdc52f83090846 0x108427284df09f6) (w 0x29407c859307be 0x3440364067893a 0x9f402480670076 0xc24211858d0b9e))) (q (q (w 0x137c27d803714be 0x3e42c983df0842 0x1e7a033c49d014a 0xdec0ea81e9032a) (w 0x2c5c54a8545057e 0x11841d083ca80db 0x1b2c4b5899f0ab2 0x32e403b846d08f2)) (q (w 0x4b4036860310c2 0x2134402886910c6 0x124033885d105e 0xc24275827d06ca) (w 0x297c49c84fb0b9e 0xdc052849d0ae2 0x108c1e280f90992 0x139c2c6859507be))))) (q (q (q (q (w 0x1262c9842109be 0xaa2033cd4904c5 0x1b6492827d0076 0x24fc27e894d1479) (w 0x32e4033846d0612 0x21344028861025a 0x14bc340407789be 0x6ec522828b0872)) (q (w 0x21542e385c5074a 0x5b64a888590fda 0x220467d84711489 0x24fc0b6883110a6) (w 0x1c2c4868729147a 0x33ac34f416d8c52 0xd4c2e383a50e7e 0x202c40887e5101a))) (q (q (w 0x5b440187b3100e 0x231448688f70e52 0x132419484fd129a 0x19c184416d89ce) (w 0x1dc2ee840b02da 0x12741e2842109be 0x19e24e842300da 0x19c2a186890bf5)) (q (w 0x16342ca8049178a 0x3e401b80a50b26 0x19e0fb82948093 0x56a036c15b0931) (w 0x1de24c8063014a 0x5b60b9840116c5 0x34424c807703de 0xec0d5800b006e)))) (q (q (q (w 0xf7c12784e5034e 0x29407c80490842 0x9e40624077893a 0x3162a4854d18ae) (w 0x17ec0b9c2e50931 0x31605285ab018a 0x13942e784250501 0x136c2ed419589c2)) (q (w 0x3c426f425d883a 0x65413c827304ba 0x3142dc40f18b16 0x162c024803701e2) (w 0x2d8c13140c580ee 0x65605280f1893a 0x65212ec1d50fb1 0x3145b88b23016e))) (q (q (w 0x12607c804900ee 0x325a03bc1d50bc1 0x1244e4807703ce 0xe1c1bd8520818b) (w 0x76c09f829481f3 0xec06880a503d2 0x3145f08bab093a 0x26440334195806e)) (q (w 0x3440ca891f0a46 0x127401b80a50076 0x4fa033c0c517c2 0xa4c48f40c59322) (w 0x19e033819583aa 0x27b2145c6d70529 0x5b4005429394a2 0xab669f8b62852b)))))) (q (q (q (q (q (w 0x34424e80a5052a 0xa8c1318be1006e 0xa4c01b849d0e26 0x4fc07842958502) (w 0x1262078c0a51876 0xafe01680871a1e 0xafc005816d0931 0xd241a080d101e2)) (q (w 0x2942ea89d70546 0x2f8424e8049006e 0x30bc210841b0502 0x3c61418293052a) (w 0x6c1e0834b1171 0xd8c005808303d6 0x30ec10a82111886 0x3c415485030076))) (q (q (w 0x127414a841b0842 0x19c0248037014a 0xea033c28117c2 0x27dc15489651886) (w 0x1274024803700ce 0x7bc03640678502 0xec06880a503e2 0xa2a036c49d0456)) (q (w 0x3c60f780a501a2 0xea14ac04f027d 0x19c07882bf8b12 0xa4c5f08037093a) (w 0x18c09f8b6280cf 0x7bc0b68b6e81e3 0xa4c052849d0516 0x108c2c98be101a2)))) (q (q (q (w 0x19c07b80f3006e 0x25740ee40678932 0x6945f0800b03a6 0x3de033849d0076) (w 0x56c5b182951345 0xab40d840f181e2 0x19c02480a501e2 0xdc07b80d10932)) (q (w 0x7ac0da40f197c2 0x1a9c00f81e701ef 0x260c16f800b1186 0x34dc64881b082db) (w 0x92437c816d0272 0x12745f0806701e2 0x3dc2f040678092 0x6cc00f8023093a))) (q (q (w 0x16240248067035e 0x12403381af093a 0x1fc5a9801081e3 0x2c8c14a40f780e2) (w 0x6be029836282db 0x77600380090109 0x164a149cb6301a2 0x7a41ef8159016e)) (q (w 0x1a404182110fae 0x2e7c0b680a50452 0x1264078849d16a6 0x34405b8bbe81e3) (w 0x14141a0809a855b 0x2dc420d845f18c6 0x12469f8b2302da 0x195c24e80f10076))))) (q (q (q (q (w 0x19c01b807b0b72 0x2d8c24c818500d2 0x1264078803b055a 0x3c601b80a5093a) (w 0xc7e038807f0dd9 0x6121bdcc3710b5 0xec0e885e10452 0x12424e80f11386)) (q (w 0xdec4a0406780ce 0xd4c57940f1911a 0x152457d438795c6 0x29403d85ab0f56) (w 0x25921cdc0670092 0x2942a4806d115e 0x2f840338049006e 0x7dc457406d8736))) (q (q (w 0x55c131439b907a 0x34fc0ac8498876f 0x84c01d81b1055a 0x7b40248037093a) (w 0x5cc2fd81f303f2 0xeda1e0c067014a 0x5cc2fd81f902da 0xf2e24e80a500ce)) (q (w 0x84c1e0803b17c5 0x7cc0f6849d0796 0x2941cd81730bf6 0xab414543c180ce) (w 0x2f840b983c101e6 0xde0338037014a 0x218c433889f14c9 0x128c54b428b929a)))) (q (q (q (w 0x208c3ff835314de 0x347c39881791a2e 0xa2c51e893f1656 0x16544a6890d0e52) (w 0xdc03d85ab0092 0xde036849d00ce 0x19c0528b4104c5 0xe6a01bc49d006e)) (q (w 0xeea036c067014a 0x934119824900ea 0x7cc2f0407b8076 0xb840e882490bf6) (w 0xdc036807b049a 0x29424e804900ce 0x12742c48bba806f 0x12744ea849d128e))) (q (q (w 0x19e1ff85b88093 0x1b620d844314e9 0xeda03dc4b900ed 0x137421380ed15b6) (w 0x7e41e18583114e 0x17ec2fc854d03da 0x12ec24e803b023e 0x2945ae80a5006e)) (q (w 0x55c4ce800a823f 0x98c484806916b6 0x162425d80a5173e 0xa2e24e80370076) (w 0x2a8c23a846110c1 0x26a407885ed0a82 0x231435f873311ee 0x2372156c0750c52))))))))) (q (q (q (q (q (q (q (q (w 0x3c465e854108c2 0x1afc0e588f71352 0x13642b582ad118a 0x7dc4d1821100e2) (w 0x162414582cb03d2 0xdc25784bb023e 0x3c624e803b00ea 0xec078858900f5)) (q (w 0xe4a03dc037093a 0xe12078c513156e 0xeda03dc49d00f6 0x162410881eb03d2) (w 0x24945a9824b052a 0x127401d80a5034e 0xc14510411f81e6 0x163c1eb85b900da))) (q (q (w 0x47c07983df0496 0x1b6024807b1386 0x8420e5c2290c69 0x61411481cb0dea) (w 0x47c25d81d50496 0x1ec4e1849d0076 0x612145c049006e 0x2fac036800b0396)) (q (w 0x12ec24e803b0516 0x12403d89c3023e 0x424226406d806e 0x24740058085018e) (w 0x2fac0f789a311be 0x160c09d85fb04fa 0x2bd45a085430b0a 0x47c25d806d150e)))) (q (q (q (w 0x1ec4e1803b01e6 0xdc052849d0092 0x1260768b26806f 0x1b62b6851d0bc1) (w 0x85203dc35301e1 0x204a00fc01f0036 0x2964ac879505b2 0x642063c6d702a9)) (q (w 0x2c7429040f184b6 0x8cc492411f895a 0x15c425784bd0b02 0x61607387f28277) (w 0x612145c9cb0bb5 0xab620a84130626 0xb6603a8a57103d 0x12021ddc1c10c29))) (q (q (w 0x165436d437186e2 0x20c01786748783 0xf661518d068797 0x30721efc1c10a51) (w 0x1d8a110c22100fe 0x30b21ffc753183a 0x27ca20dc3410aa6 0x1214613441d80ea)) (q (w 0x1072210cb5d0912 0x10761e68b5d08de 0x484211c0751455 0x109624687a508de) (w 0x47409182c71015 0x2d7420e84248873 0x139c03a872c883b 0x214c21088510962))))) (q (q (q (q (w 0x1d4504441d883a 0x31cc114838a884b 0xd4c21288f30d32 0x21ec44188571112) (w 0x10740f781f317da 0x2d74210890f0a02 0x107624e80268717 0x12f459a438b8716)) (q (w 0x2fb41c5890f09fe 0xe2e5ae81ef03e6 0xd341a985251105 0x1084364846a8843) (w 0x215c23781e70246 0x2fb45ae848d0f52 0x1e22091c1ef03e6 0x20943fc85f302f6))) (q (q (w 0x5ec1308b0282f7 0x1ea40f38123101e 0x12340f781f317da 0x196a091cb5d0716) (w 0xe2c10c85db050a 0x125c40c417b859e 0x17542ca817b0fce 0x5ee5ae838b00ea)) (q (w 0x1e4c1e6823d1959 0x2d74246817b0f3a 0x1d41c585d50b2a 0x2d74246836682f7) (w 0x48c1c5817b0be6 0xe2c2f9853682f7 0xd4c2928438859f 0x24fc2348467069a)))) (q (q (q (w 0x1b1c1674421947a 0xb3e03a8b5d08de 0xb1c16183cd0a4d 0x79c16787950f3a) (w 0x17542ca848d08de 0xb3e0f78b5d0716 0x10821c5cbd50f29 0x2fb41c583cd08de)) (q (w 0x79c5ae848d03e6 0xe2e03a82cf03de 0xb3c1c58bd51005 0x2fb40f3812302f6) (w 0x127401381ef03e6 0x5ee4978a868247 0xb3e03a89cd1561 0xb3c0b58c110f49))) (q (q (w 0xb1c3ca438b80ea 0xe2c08e8121025a 0x7e422681eb0a4a 0x1234237804716ca) (w 0xb8438340478952 0x474090812d0f2a 0xb1c47c82c28717 0x24114808a8843)) (q (w 0x1faa21cc0d3000e 0x79c21082b5069a 0x18c449f8ae30f4a 0xb2c21c80d502ca) (w 0x1d4237879705ea 0xe2c10c8071050a 0x14e0298b648843 0x79c0b581f3059d)))))) (q (q (q (q (q (w 0x11c051838b0842 0x12a4242848d08de 0x1c04346831d094e 0x123406d84a91896) (w 0x123414484a7090a 0xa24019890e808f 0x239a023c047091a 0x11c1b340db9962)) (q (w 0x5ac3ca4047891a 0x1ea43a087a4859f 0x231435a816b0f3a 0x203c3af880a863b) (w 0x1ad4390831d1006 0x11c2fd8543118a 0x127401380db00ea 0x1ea41e684f88717))) (q (q (w 0x1ad418e816b0f3a 0x9c1c582cf118a 0xb3e06d8075093a 0xc7603a896d0e41) (w 0xc7446286b509f1 0xb3c40c8825079a 0x1d424e80270716 0x189434942cf81b6)) (q (w 0x2bd41a688c50717 0x1d401381ef0fa2 0x214413288588843 0x1ad423684908873) (w 0x108457a834d118a 0x36c03a849d008e 0x2fe41c489be8843 0x11164d181af0512)))) (q (q (q (w 0x2082234c1f703ea 0x39c18c8001043e 0x59410282070922 0x1ad43308627133e) (w 0x17f4504862511ee 0x36c03a8027118a 0x11a4008831980fe 0x11a62b88c570326)) (q (w 0x39c14180010fe9 0x64c0b2849101aa 0x1ad43308627133e 0x282418c862511ee) (w 0x9c03f88c50bfa 0x42000c0db00ea 0x11a42c28001088a 0x2a1c1cd81f503ee))) (q (q (w 0x15c41b38047093a 0x621082cf025e 0x16a218cc16b0209 0x13b21cdc07100fe) (w 0x12b404f81af0712 0xe6c32883990512 0x7a40fa88c511ee 0x12ec39a81ef0be2)) (q (w 0x1274210812f0002 0xb3c1b38075008e 0x4be5fc89be8003 0x17ec1b3854d0512) (w 0x11c00085f90b5e 0x7cc1cd4001859e 0xee44df41af83da 0x151c210c289059f))))) (q (q (q (q (w 0x11160008367008e 0x17ec0f78d0b0511 0x60238001088a 0x111609681711031) (w 0x2cfa234c4b31661 0x3642228165035e 0x11c000849d004e 0xd4c0d7838a888b)) (q (w 0xb943c285fb12a2 0x1df409686b51682 0x9c4628625088a 0x1d40238001093a) (w 0x11c60b8878a888b 0x181c40f447f904e 0x5c441244859046 0x5c43ff44898f12))) (q (q (w 0x56a222c4450eee 0x12362da80cf03f2 0x138a1ffc17507fd 0xe641a088011086) (w 0x12b419b807f112a 0x43404c83090022 0x56c14a8adb0212 0x7cc0fc815716b6)) (q (w 0x7b46368d491682 0x12342d78075093a 0x17e400084450bf6 0xfe42714109808e) (w 0xd041a188010232 0xcdc03f88950732 0xc240978011095a 0x2d6c08e8adb09da)))) (q (q (q (w 0x7cc0fc81ed02ae 0x12746368d491682 0x17ec03a8001088a 0x42402385f90b5e) (w 0x11c2fd85f9091a 0x207a084c001088a 0x1cc03a84cf02ea 0x4be0ba8820821b)) (q (w 0x42600082e50211 0xcde3f381750ea5 0x1ffa058c0b11031 0x33a431143f9848a) (w 0x231447b841b0736 0x2d0409181ed097e 0x17e441e837f18da 0x5ec03a849d0bf6))) (q (q (w 0x42422d84ad0732 0xb940008445008e 0xf3427b40018002 0x10e465b88528213) (w 0x2a1a091c83b10ae 0x1df20bdc3050b6a 0x20ec40c885916ce 0x10841b3441b80ea)) (q (w 0x111632a83228843 0x2f420cdc2850335 0xaba246c30b0fba 0x2b62157c2c30b0a) (w 0xd4c35f81490716 0xa4451c449780fe 0x21643f68d2b0eb6 0x128e013807f092e))))))) (q (q (q (q (q (q (w 0x39c547863302c9 0x22143fa807f0522 0x10fa251c0270946 0x11c000824d0492) (w 0x11c1738000887f 0x206424b882085cf 0x1bec41e80110946 0x22744de849d004e)) (q (w 0x47412682330c9a 0x11c17085fb132e 0x2142173c2e70002 0x1afc3698985091e) (w 0x12fc0bd89cb1842 0x7b41738249087e 0x165411985fb03e6 0x193412689bd05c2))) (q (q (w 0x60238001150e 0x2142023c21f0ab9 0x2164429883b04ae 0x28ac5608cac82f7) (w 0x704609424d879a 0x7c404d823084af 0x22041ac884485c3 0x16c410f888910aa)) (q (w 0xa8c23942e780ea 0x7d40f588c2887f 0x128e2b88aac891f 0x136e12580bb1249) (w 0x137603a8bd1145d 0xb4c070819709ad 0x247c4148165095e 0x27040e081c317a2)))) (q (q (q (w 0x19f453080011176 0x1d434b85fd121a 0x207c40b8815103a 0x25ea0e1c819025a) (w 0x133c53088230382 0x70c00880830eae 0xa0c3ff8233025a 0x1403a807113c2)) (q (w 0x207c40b88190042 0x70e0118025179e 0xe8c5f78c811189 0x2f445168395072e) (w 0x1d403880830eae 0x206400687b5103a 0x194c0e742d3902e 0x8040958af9025a))) (q (q (w 0x39c1698011172a 0x142c03881c30fce 0x343da881500ea 0x2f3c40f88171032) (w 0x70e01b8023004a 0x13720e7c0750a35 0xb4e40c882106a6 0x22da1d1c8f717cd)) (q (w 0x2402267c4ad0732 0x139c411875700ea 0x1f9c1d4822089af 0x8863ab8823103e) (w 0x5d43b18b970ea5 0x3bc03f822109d7 0x13fc24e8119004e 0x2e7c44a80750692))))) (q (q (q (q (w 0x139c58784ce89ef 0x1fc27544cf88b6 0x13fc27b84d70546 0xa2403a845b099e) (w 0x133e3f18895173e 0x37a217c475085d 0x121441340df805e 0x238c296887e890b)) (q (w 0xfd408944d78a2e 0x13ae0f388fe87eb 0x213c4388c6f107d 0x28f2260c4c70982) (w 0x19fc3b241118222 0xfec1fa44c78ec6 0x308c06186f887eb 0x296227bc24913da))) (q (q (w 0x92405d87cf03be 0x13e601b84f70972 0x13ee0d281d112f5 0x22940ec86a50439) (w 0x2ca4650421d8a7e 0x2c5424044fd8bd2 0x1e942578b0108c2 0x139c3d18bd309c2)) (q (w 0x171c63d84330856 0x1ca43cc87a1115a 0x225c5de4517921a 0x10cc2de86a10d36) (w 0x16842c783c51732 0x64c28b85950b46 0x19dc394891504de 0x17f448689270d1e)))) (q (q (q (w 0x1e843cb80750d7e 0x8cc07387990f1e 0x25ac35f89a9151e 0x1d42fe86771412) (w 0x22b41f785e68a2f 0xbd4671869b0b42 0x13cc31487330d1a 0xfbe314870b0ab6)) (q (w 0x41614282970209 0x96e2f4825b0c3d 0x2a3a14bc47b0d35 0x7dc291451b8522) (w 0x1b842ce84688a3b 0xd541a9861b0e86 0x82c4b4839488d3 0x2d643df420b80e2))) (q (q (w 0x1692290c18b031e 0x225c2ba85238e46 0x14b45c2851515d6 0x17f43138cbf133e) (w 0x148a28ac2d10bbe 0x5741364523912e 0x19dc14382350cfa 0x242a11ac2d10bfa)) (q (w 0x156c146836d0666 0x32fc4b5868b13ba 0x177c1f985fd0d1e 0x9b6296860505a2) (w 0xa1e47b85110721 0x186c1ca800f082d 0x280c23180af07aa 0xcbc19a82870b02)))))) (q (q (q (q (q (w 0x21cc41b87c50d36 0x267c46286c111ee 0x222c51e8985197e 0xb442ef83f30aa2) (w 0x20440e4852d0c0a 0x12c4261400f8d6e 0x155c00782ff162a 0x225c3028cbf133e)) (q (w 0x1544445852d0a46 0x88c3e281911022 0x1e6c505400f90e6 0x148c11e89a5001e) (w 0x1f141368515112e 0x17f43138873106e 0x177c1f985511116 0x2214296860505a2))) (q (q (w 0x154444582351022 0x8641cd400f9022 0x2b8a0c8c9dd17ce 0x1b843428af908f2) (w 0x1f0c18a8313096a 0x27aa11ac871106a 0x1c241cb83c7079e 0x6441ce83a1046a)) (q (w 0xd4c30a84610382 0x20d43e1849d108e 0x1ad447b852d10e2 0xe4504899f118a) (w 0x223a01cc8911112 0x12b4214845b0b96 0x14ac27385ed08de 0x22241dc8d0b0ade)))) (q (q (q (w 0x1f7c10c821f05da 0x28f4493890d0e52 0x1da4000889100ea 0x8d6412848902ea) (w 0x1c6c27a86450c31 0x1324447899b1112 0x247c14084bd0546 0x220c06a80e50ff2)) (q (w 0x8cc24b8165151e 0x3544161811d026e 0xb5c40781c10326 0x1a2c10182050596) (w 0x1ea43b4823505ea 0x211c0b5817500fe 0x424e88571122 0x20943ef88710f86))) (q (q (w 0x1ca446286250912 0x244c4b5890d0c42 0x1d4314868d1412 0x170c48b84e2826f) (w 0x11e44db423589ce 0x22dc2ad83a10882 0x203c5da84bd046a 0x3540b2811d025a)) (q (w 0xa6414887f90502 0x209443888350f86 0x25ac46286c10c4a 0x18a43468a3d124e) (w 0x80c0e08891050a 0x1fc10281b70326 0x1d450489130fbe 0x2a445b41b79112))))) (q (q (q (q (w 0x176c2ca84e70bd6 0x6dc447845b1a0e 0x249c44480391106 0xbac1428075147a) (w 0x215c412813705e2 0x211c00088910912 0x2ab430740a9893a 0x22cc40741b788b6)) (q (w 0x3bc5b78165025a 0x1fe413d828101aa 0xee40db888f0522 0x8140e081930152) (w 0x1fc3d487690406 0x442b816b02ea 0x122441287df05e2 0x282448988c50c4a))) (q (q (w 0x60c09b828500ea 0x170c65a40a9904a 0x9f209bc1bf066a 0x265c2b641838546) (w 0x220c01c83b9045a 0x6de00088570152 0x203c0db82df169d 0x215c054811d025a)) (q (w 0x5d43b4816b0f52 0x1c43488882836f 0x1da40db816515c6 0x24fc42b80a902ea) (w 0x1d44628625147a 0xcc42318390846b 0x1a6c18687470832 0x209411a847908f6)))) (q (q (q (w 0x58403e80790c3a 0x224443888350f86 0x245424e884710ae 0x1d450488f3121a) (w 0x273c48f42358002 0x8a40ea81cb0422 0x8d40b280e70ff2 0x189424e88470152)) (q (w 0x1b9211ac075118a 0xeea136c3cf01c2 0x342c1c5839b0a56 0xd4c01c846d045a) (w 0x24a413682351106 0x127442388570152 0x28f449f890d122a 0x403a88c50c4a))) (q (q (w 0xe40db88248073 0xe421888648073 0x8440f782c28073 0x139c10540a9834e) (w 0x82e0a88366836f 0x157a11aca2d0bad 0x282438588f3036e 0x1d5c10c83a90c52)) (q (w 0x79c41189550452 0x6de3e680750456 0xa1e3e681a718c2 0x69c1088bf51429) (w 0xbfe0f9893a851b 0xa1c4108bc7072d 0x23cc3e68ad50616 0x12fc03880751412)))))))) (q (q (q (q (q (w 0x1f340d38b53050e 0x2c07582a88663 0x2141158c3a86db 0x1a6a1ddc021073b) (w 0x2bc4219842b06a2 0x205c5308a7d1192 0x2854257800d006e 0x8ac108828d0382)) (q (w 0x278449287ff0466 0x1ed403a84e70776 0xa1c410881d102a 0x209c3e681a70662) (w 0x941ce428d850a 0x1f340d3828d12a6 0xe761158670851b 0x8ac20f89f90779))) (q (q (w 0x69c1ce828d14a6 0x20a2146c3310f9a 0x16140f48cff0bee 0x2fd449284af1886) (w 0x30ec0e0800b17f6 0x20843e681a70422 0xa1e4118331050e 0x208c03a84e70e1d)) (q (w 0xc2c11a439d8eae 0x1d410c839d12a6 0x1d5c14688230f9a 0x8d614681dd050e) (w 0xa1e4aa81e70429 0x8d63e681a7046a 0x8d611a80730ead 0x136c0f481eb0415)))) (q (q (q (w 0x92c49280b301d6 0x84461d83310016 0x8d40db8909034e 0x68c3c840b38f9a) (w 0x6de5168be48347 0x1dfa105cbcf0071 0x10dc42c423582f2 0x105c20c83cd0efa)) (q (w 0xcc65e28038851b 0x15e41cec5930071 0x14121ddc3c5095e 0xf1456e43bd8972) (w 0x7241ab8518879f 0xd5e55780388393 0x21621eac07514ad 0xfce03a88851816))) (q (q (w 0xe220bca330071 0xb5440c4419806e 0x1e5c13180011052 0x54248443180ea) (w 0x28f43998903127e 0x441480390c52 0x10c403a879704c6 0x2c53381b0802b)) (q (w 0x321403289670972 0x42218c2a309ee 0x804038807f181e 0x208421887e701ce) (w 0x48451e893f1586 0x43ff844b0922 0xa241b38797002a 0x118e03a802704c6))))) (q (q (q (q (w 0x12b423783c104e9 0x12bc0e081910732 0x23cc29684610c2a 0x64603a8a09133e) (w 0x12e42738abb0f45 0xf645d685d5095e 0x263c3c943c188b6 0x10c43d184af0022)) (q (w 0x29458f811f126a 0x126c2f5838306ee 0x16b45fc84ad08de 0x6443d283c10b2a) (w 0x243431489c10e66 0x86c000844b0922 0xd9c22d846302d6 0x1d401382630512))) (q (q (w 0x312a1bbc263093a 0xf0601786490042 0x34c24d80210251 0x34e01784a90782) (w 0x86c18c85170f25 0xddc0d080e302d6 0x4a613180010896 0x298c1c8843317dd)) (q (w 0x20743f38bd115a6 0x9c09487970f6a 0x282447983770342 0x42258a3d127e) (w 0xb8a18cc07504c6 0xb43e881c31722 0x163c25d8bcb056a 0x3bc69d83f50b16)))) (q (q (q (w 0x282447983210632 0x34248802706ee 0x1d41b38289005e 0x86c0c887a4805b) (w 0x2b0c41042e382d6 0x28f449f82e30f2e 0x98c24880010896 0x3bc48342e380ea)) (q (w 0xb8c58b8319005a 0xe645fc83b51892 0x3401780d3095a 0x1244000849d0016) (w 0xb613183670512 0x14ac43c8047103d 0x1f4429280111722 0x1d415a81db0396))) (q (q (w 0x103c052848481a7 0xa1423789f10bda 0x5942958281095a 0x14940d8839901b6) (w 0x72c069836f0fa2 0xddc4b982b503b6 0xb8c002849d004e 0x23cc31487330e16)) (w 0x112c46286251412 0x98c14484910002 0xd380ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,14647012050793696149510),(7,614088988508747883508341940279),(8,1425454),(10,10469507131),(15,96768768417927),(19,1753174),(22,8966198602491136983178),(27,1990871),(28,1982578),(29,15033811097),(30,9187564045424464994487),(35,111225898279994890608189487),(36,7932928700348475007112),(40,1062952877964779659),(41,14832722063),(48,792717107032866955),(50,1121499123901980838),(51,138555110105305),(54,596758131813980357348623253679),(58,129),(59,1058472368484516015),(61,3984978658963569115150),(67,11678122127),(68,100066027905078),(82,1135009371148263485),(83,1062978718702846090),(84,8523238035801391882410),(85,132506721837198),(86,282270278373146871828672757766),(88,1179738),(89,127005874454574),(98,1058470169729523858),(99,8117414171427267051666),(105,4929219814427417426659894227026059),(107,1094496219781619895),(109,12483526683),(110,48384350666774),(111,7969745625102869995655),(113,1278049),(116,118477903405421912725274630),(120,14905419605058984935458),(122,7932924208295196278922),(123,1359887),(124,129207784546445),(130,614091708628920171944114331676),(132,12618090917005437362231),(134,126451421208593),(135,68009752032120252874825873),(136,599233709660650307295986245682),(143,8707921672963255632080),(145,886440030458426484283031822426),(146,14351864159359312551942),(148,8966198583799438827585),(151,15704342545),(152,15436218470),(153,27202970889757340920266758),(155,277330306792439746886575341625),(157,111834013960417611940257874),(158,12323479010008984322095),(162,534852967607865303783185719431),(164,428),(167,56630687957006),(177,1080981566031528019),(179,12766061192959392145434),(180,136349106503745),(182,1094498966748487823),(185,16980304061),(187,1094478076094898315),(189,886440030163260555902432714842),(190,1121499123834839174),(191,131951596798017),(192,599233709661082659456545456166),(193,1121496924475826326),(194,1035927976699158551),(200,73450545549268138234568795),(202,15772434607),(203,255045873673483133110011969546),(204,12214255645),(205,337600488032556655317966019905505385111566),(207,747788327911460538984306098190),(208,16644276344),(209,2312459644815663473045342135697422),(215,1941519),(218,1008903083084841096),(219,576519582283071558),(220,1121499123834839179),(221,113652604392412726822567977),(222,238047421874214),(225,1094503911664967744),(226,129207784398986),(227,131953878499355),(228,1630361895557357579),(229,129204361502859),(230,126453501706305),(231,343),(235,129207784399023),(238,9866182799),(255,3288653839),(256,70370489188366),(261,1058472919313989746),(263,1080966727188471920),(269,131951865233473),(270,4888642616424737656740314982342811),(272,72544035498885959733739567),(274,1657386792259166225),(275,12483043386),(282,123155503390744),(285,73450582433781526690152601),(287,9187564044322335940742),(288,11289668611578937106450),(289,1044959372725772352),(290,102264245592122),(294,465521976776258930930501771351),(297,16175161519),(299,166037731803183),(301,67964488917103644906019612287985582114),(302,1094503917570875530),(305,1835164),(306,13208413754460270772311),(307,752171509736661034),(308,1085496718383653069),(310,104584702257691367991099411),(314,134156727894237),(315,72540272106373802984562775),(319,4722884453457749278807),(323,1040432130981937294),(324,1278096),(325,1121523865665241272),(326,103372307846721725492936726),(327,1414228700761120794),(329,66498742205441671552958607),(330,102264984453263),(331,1010196854678500961020067512386),(335,15772434634),(336,247607352773361936419373989912),(342,12618608874393092939858),(343,9039999100032365584554),(344,4612194984015327617083),(345,12766227891567956033595),(346,15772238001),(349,136351656902713),(351,15033835673),(356,522480784801194034),(358,1040432130444902538),(359,8892344074404132757649),(361,1053968771003711502),(362,8965694149300729634845),(364,1035876298645831702),(368,8855374001421535002760),(369,1094506666551607452),(371,623994928667409458959724453935),(375,138548666662977),(377,6936782002369686823057),(383,1094503917570891946),(384,15704752234),(391,824254950485975175),(392,13208337187768711700553),(395,747778653221185014048957448206),(398,1089999758523105306),(399,12550717455),(405,13577380161132188737607),(408,1135043460707270770),(411,12214992950),(415,1135044011537080521),(419,8154379716068944035988),(427,124259109585010),(428,4722929496052166516823),(429,100957481266341228285886534),(431,15705186507),(435,1278104),(438,9150418327106449653894),(439,1094503914685292727),(440,2211030263823540322784191168659484),(441,129661279064764051601571852),(443,136905507078300),(444,129207784546474),(445,138554169589835),(450,1835160),(451,12766651160112598310992),(453,15827698274045075341326),(461,11812552719),(462,124258908258418),(463,576508584817778738),(465,1932103070121590798),(467,104584701487576381735501911),(472,584374197137547170310356443276),(475,1008927275427774604),(477,97863179329587),(478,8966198612941665493192),(481,15906234534),(485,6494042130202483630215),(487,1932160244524965910),(490,56630755123222),(491,1121514516997619865),(492,1121530462734835865),(495,129207784521771),(497,12765664862997775466522),(500,16107372656),(501,1072109273214080733941170888747),(502,70374113493039),(503,11693407059937574635498351071363698453276128509986),(505,1117021358502051854),(508,12483428410),(510,911200040096166663786538336303),(511,4665404862538723675847114367557646),(512,792718756770095243),(523,842266599142613106),(524,1761394),(525,13873068553795116367962),(526,1843286),(527,1121529914053157089),(528,1085491220020035740),(529,517964540790104090),(530,424),(535,4612231007314721300560),(540,108208011476459914353393751),(541,828762948696744074),(543,1121523313090437255),(544,2535581007851665260734022372622370),(546,8966081500107618345143),(549,16912711804),(550,114361894051976),(554,9187437916593593720982),(558,1121523314298642585),(559,1121523865061081240),(560,13356005721448725102683),(564,11693407051768969978620065752717767249644155453446),(568,136349643374657),(569,1040432681274515591),(571,138548129792065),(575,16644243576),(576,2028478672963555933725056765018140),(582,614091710584585824026512384064),(583,133603213631629),(584,1278042),(586,8486322025807343648902),(587,481935193746563098),(588,1761436),(593,9298280541962477576307),(594,1085494517279613073),(601,194620672491619),(602,194621209362531),(603,194621209395299),(608,203425893236837),(611,7505070978808051422927532427984912),(614,846779546229506194),(615,75264487757588882191867951),(619,7342856267819662037427588050796586),(622,1035945567005966350),(629,936842740469186696),(630,123709622419609),(631,299613227610234533880162320418),(632,93696068076206599713513494),(635,1094498968627798199),(636,73450914421133307200888979),(637,1085470326815842439),(638,19084694388333093486258842992169239596609037684083387621867554),(647,63145347830456800377835441619514777626),(653,11437526309087952166962),(654,129207784415402),(656,199027308847139),(666,8634098644228005576842),(668,9187564043226314358984),(669,12765664863547799822362),(682,75264561580639609889235120),(689,12618090917005437362198),(697,1094478076094898330),(699,1245281),(708,15033835695),(712,73450582465323217091780786),(719,757657087291571744494617780242),(728,1135039055814598703),(735,63145794043468081231188187460934246448),(744,129758144512209),(751,563013732679901244),(752,1035927981665935530),(759,100065222246415),(761,1121523865665069209),(762,75264672225056010184048814),(766,3539072),(767,563016481593196636),(768,788213507405496454),(770,563009333223759931),(771,544997684231733304),(772,547222695745580433061920735368),(773,1396214296614469687),(774,581901642305997168734142685359),(775,1013428677374443677),(776,1040455773099319471),(777,14351864145614343323654),(778,576520133112717354),(779,14499438098204019736582),(780,1747451634491129890),(781,14942159955973048975366),(782,15089733908562725388294),(784,3449143),(786,3514655),(787,3547451),(788,3383424),(790,166029410197518),(791,1094503917570973871),(794,1058442681200550027),(796,130307900326090),(797,3350817),(798,59848248285541806252294279),(799,1085496716571312273),(800,1805998429646946338),(801,3187043),(805,133605495578802),(807,12766281934768450797660),(808,12323479010008984322062),(811,136905372631185),(814,2482304),(816,3547439),(817,856730677998323770544490209351),(818,111829881506892948957519927),(822,936845490053587086),(823,117659959230487),(825,1504264404861640721),(826,792719855811936392),(827,3547447),(828,9298276032309361516649),(829,828762948562706598),(830,576493741612089370),(832,3320792277422692532264),(833,9298095841595022508138),(834,14942313105852063088706),(836,129758144512189),(837,11806479192865622130736),(839,3547457),(840,129204361502862),(842,1053968771003842574),(843,15032909871),(845,15052993570294320398402),(846,104580717175522187203534930),(848,1657393389933232205),(851,1094477526070321287),(853,886441238941028775907484778583),(854,157241839927318),(855,990895283591422106),(856,6936682921528885657740),(858,3514715),(860,9187559539076259971256),(861,103373709506519208892252182),(862,8523350641186648252554),(863,416),(864,3514711),(866,8966176093294126874824),(870,8707705472689995227281),(871,517972787127312410),(874,10201727040),(876,1044962122311319752),(877,563013732679901276),(878,122408203798455938494070850),(879,32040223802814887316750346),(883,7674638264415126954119),(885,1053968771003842607),(887,132506923434186),(888,102816619356307),(889,8633913996085943459883),(891,3383659),(892,133603213631642),(894,138550948364315),(895,133055068422323),(896,413),(897,183632065593358),(898,32040297801453765893636102),(900,4722776358269995270214),(902,13651153631026661179442),(904,4722848424660730306640),(905,9298276039463033012434),(907,1053908840372183095),(908,6936818041613878354063),(909,7627097172625338603273428251639856),(910,13577884602226021564470),(911,183623811121175),(914,9298212957725321977899),(916,3449209),(917,13872496542763753201752),(919,132506923434129),(920,16644833400),(922,1099011914909532372),(923,101167352135815),(924,8965964399368870273158),(925,1013430876934668433),(926,136355549880537),(929,247615514018863101733507317766),(930,1044962122311057582),(932,126455515504777),(934,8965964399369407094918),(936,8929061901822569136274),(953,833234658661392472),(979,16107405424),(983,14020088512500852293692),(987,8634112177563386011744),(997,9150422813657874776121),(1000,15772024847),(1001,108207716328554185647472710),(1002,96718788444595699669467183),(1003,788210208870621318),(1005,12618392664777339625542),(1006,74962367014719950362837190),(1008,1540294300318351379),(1009,16107307120),(1024,8634112172066700132366),(1060,1008909683174793355),(1098,131951059410991),(1099,123616834470152191827386402),(1105,103366643826715),(1106,1094503917638443206),(1107,119311441690777),(1108,100615582834826),(1109,2028466291749516060052333485178886),(1110,576527280542253112),(1112,3481959),(1114,586854611351677453964606570566),(1115,576522881690370096),(1117,3547423),(1118,1058448728514674830),(1119,828762948495417479),(1120,103366643761179),(1121,1094478076094898346),(1122,3506304),(1123,128653061865537),(1124,576519582752784426),(1125,4464621029226292117529),(1126,4722884429266077171738),(1127,11142315338119512449038),(1128,83572547919888),(1129,1044962120431952007),(1130,1094477525801844870),(1131,8560329690579020923014),(1132,109962371203209),(1133,66498779342142890883367052),(1135,1062978716488294539),(1138,32342123342433154566053902),(1140,62870636657580721998741638),(1141,111834567592453645087014962),(1142,103366643802266),(1144,8929264580848835149969),(1145,3481935),(1146,70374113460238),(1147,3514703),(1149,102814874558598),(1150,132505983885488),(1153,3416379),(1156,1040428282691068039),(1158,3440768),(1160,1040432131049119914),(1161,3481903),(1162,3449175),(1164,10201284673),(1165,963870386218524806),(1166,14027415695),(1167,129207784259722),(1168,96768768458891),(1169,20771641885506027784754795814830170146),(1170,1040432131183337622),(1171,3416445),(1173,8966158069546815512711),(1176,114856808354456190638047291),(1177,1058448728581857446),(1179,1558366973212573755),(1181,1094504467595583658),(1182,3383631),(1183,3416411),(1185,8965964399369407144070),(1186,9298240007368015487118),(1188,104579020079579251822182474),(1191,72544183090809514660061227),(1192,1558304301049856059),(1193,1044962120432017583),(1194,1040432130981970062),(1197,65289373785565913397985414),(1199,139103053611165),(1200,13208413754460270542886),(1201,16912449561),(1202,1117025214578606256),(1207,1540287703315832914),(1208,123709286932626),(1209,15772238013),(1210,3449203),(1212,6493938540813246103686),(1214,14026924169),(1215,16624574905800796888285198),(1216,100954161410922488376541198),(1217,12550643851),(1218,3416435),(1219,130306893127828),(1220,1360219038525284394),(1221,8597223194669492920498),(1223,13208332681419566800943),(1224,129207784136843),(1225,129207784038539),(1226,12618536779965415292950),(1227,15906332826),(1228,73752592536779443454320793),(1229,1085496715363197073),(1230,96768768565387),(1231,3481963),(1232,69822365957758154433585297),(1233,12685009038),(1235,990889235337871500),(1236,3416427),(1237,100953939833753197487767566),(1239,4722848401019082522671),(1240,132506722107501),(1241,1612416766616289350),(1242,1080959577744744497),(1243,4237577169922119083631047376055497164277121058),(1244,14020088508102268911676),(1245,132506923581627),(1247,1013430876397731993),(1248,3449191),(1249,1761432),(1250,14027415707),(1251,9150670557827942711496),(1254,1062942976655319104),(1256,9298280542513307254996),(1257,113643749955257344492765209),(1259,9187577558973267247304),(1261,8486326530506415587462),(1262,563012083009585200),(1263,132506252378321),(1264,1094477526070509718),(1265,1094477526070542490),(1266,9150548933144977547322),(1267,119311374540934),(1268,133605831188693),(1271,563016481593032760),(1272,576511335945879578),(1276,127007620407462),(1277,1099011915513651410),(1278,128653062176874),(1279,10201727066),(1282,12618608837559453409302),(1283,1121529913046376658),(1284,3473536),(1285,563012083009781840),(1286,132505110650929),(1288,16175136976),(1291,1040427732666998930),(1292,7674746351355872551052),(1293,102816082608270),(1295,1099011914909311159),(1297,576491542320398358),(1299,129758144512204),(1301,4722884447410435317786),(1302,2744448),(1303,70373710807054),(1304,109962371137673),(1307,7969817682696907849863),(1309,8966176068551893532811),(1310,3408000),(1311,8634040080387332194393),(1312,1121528813870317752),(1313,576493741612023834),(1315,563016481593065532),(1318,9187577559523492823249),(1321,136905372786896),(1322,157231907782663),(1325,576529479565672540),(1328,576493191252230170),(1329,576509136654090295),(1333,8486466127797655748697),(1334,13208413754460270772294),(1336,1035929081647349934),(1337,123709823778905),(1341,9187564043226314383574),(1342,576527279736946744),(1343,6899915550115495207051),(1344,12618090910408166268950),(1345,1040455771018903687),(1346,1121530463808970968),(1348,12550815898),(1349,132506990543037),(1351,1396163716999209010),(1352,9298280542513307295960),(1353,76171514204273961841959128),(1355,1558296054712582203),(1356,1414224295265525786),(1357,1504258906229702730),(1358,12618090910408166268998),(1359,129206375235754),(1363,8117337594290481823883),(1364,1094503916228755635),(1367,133605831123122),(1369,16107044961),(1372,136905372786877),(1374,9187573055923462873301),(1375,2028456387322249135360833805762570),(1377,1558314197728321565),(1378,70374113493006),(1380,8458366497383761163934009743867930),(1381,2028466291749516060051783729364998),(1383,1094503917571096746),(1385,1558314196654506013),(1386,1040455772025577647),(1391,132506654998729),(1392,2535600816102142132265419658395682),(1393,1558304301117038618),(1394,2028466291749552949036331521163270),(1395,247615514129584100224161562642),(1396,15385161086953331720252),(1398,8117522258917835604108),(1399,62128917282904),(1403,117269494144196338226946082),(1404,14942272563556993163270),(1408,114852675792886373922201692),(1409,1089974476467519658),(1410,76171477315286115515269330),(1412,12619077197077225750535),(1413,1094504467595583690),(1414,183624683593798),(1415,123709890822301),(1419,133606435250378),(1420,127008761258150),(1421,2028448957264014187361744988528646),(1423,1094504467595583709),(1425,133605830647955),(1426,129206375235771),(1430,76171477315285565692346578),(1432,576524531696156754),(1433,13208918158718316372055),(1435,247615514018863101733507391494),(1437,842273746773524627),(1438,203417369329699),(1441,139104396075234),(1442,94018647244934),(1444,133605831155925),(1448,132502896590990),(1449,11745411214),(1451,1085463728604979342),(1453,990895282651816076),(1457,120956816408724),(1458,14832722058),(1460,623997044361407791259610415304),(1461,1117025214578606255),(1462,11585037196439035527179),(1463,98416425255046),(1464,8966135548799832473746),(1465,1425423),(1467,8523413684433464967302),(1468,1040450824424702118),(1473,127008760782983),(1476,13355960682153648021546),(1480,1504258906229702670),(1483,4722830383871055749134),(1484,1540279456911474743),(1485,66497856752715635302170762),(1487,1835152),(1492,132506923581610),(1493,15772434619),(1495,571996610354779223037291446446),(1499,13208386729564038815782),(1500,846779546095444138),(1501,103366643810479),(1505,824256600088977543),(1506,1135043461848514738),(1508,65289373645952675547840646),(1509,136351858450599),(1510,1040455773099180166),(1512,126458199072832),(1515,121510397894802),(1517,102816082509966),(1518,9298248963432396005392),(1523,1504261105521393678),(1524,183631797108750),(1527,247615514129579596624601300998),(1528,1058470169796796554),(1529,138553297805468),(1530,1040455770549117063),(1531,6494042137350181625991),(1532,123709286916241),(1533,96768768532615),(1538,7969898747490334834833),(1539,132506655137993),(1540,1121528814205984944),(1546,131957033476281),(1549,963886882651439303),(1551,6863017556168821358738),(1552,75264155684704996470218931),(1553,1094498968627724434),(1554,1094503367748329685),(1557,9150548930945954291766),(1558,136355549880529),(1560,1612345848116207654),(1561,8597218681173656813710),(1562,131955691233424),(1564,15200693639618629533776),(1565,96768768655499),(1567,157233317101590),(1571,224308023345251),(1572,14027415690),(1574,1135033558256771143),(1576,101167351849095),(1581,9150639029324163661929),(1584,129204428857510),(1586,8633913964753821999162),(1588,8929287105992522424466),(1594,153825742750172195952898288657786420150278),(1595,9150404784419448447030),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1602,1094477526137757831),(1605,136903225057464),(1612,1040432681274720431),(1613,601692661014597148005957599258),(1614,1612345298024849446),(1616,4192710258614144095408718211193115768867061794),(1617,8523413693229625106566),(1618,11437499272096421175318),(1621,9150404794861318774800),(1622,576524531696025650),(1623,103366643802259),(1631,28455182449),(1632,183623408468015),(1633,1504258906229653551),(1634,1396163716999208998),(1636,166029477404710),(1638,1288079525166833686),(1640,15705284811),(1641,100953940049925980071526414),(1643,126454038577217),(1644,1099011913835569335),(1646,130306087723150),(1649,123617277192009961460531234),(1651,837770698042949747),(1652,1044962122311319761),(1655,1558357077675171899),(1657,183623811121199),(1660,1085481871218172070),(1661,1558296054712647739),(1662,1040455773099180175),(1664,824255500577259655),(1665,576510784109502506),(1666,9187573055923462873297),(1667,1121530462734844057),(1669,1085497267669303441),(1670,4722884429816101527578),(1671,936845490053587080),(1675,15705309290),(1676,534854781291855221996496420998),(1679,794714),(1680,238047489024038),(1682,1693423836756484184),(1685,117659958722583),(1686,1090000315057922230),(1689,1085481869942857870),(1691,10470252679),(1692,129207784399002),(1695,12483518599),(1698,918844285683703957),(1699,8117526745474831425676),(1700,16980222109),(1708,16912449633),(1710,16913195132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac1c681ff0abd 0x39c10084e912c2 0x207c5e8812108fa 0x4a43cb88230fce) (w 0x27041bb81a1004e 0x24fc314870b121a 0x98c000844b147a 0x36c356431980ea)) (q (w 0x5920f0c1e303c2 0x7dc3a681af01b6 0x3540f0852501aa 0x1894171800501a6) (w 0x12742488319118a 0x2a6a069c07504c6 0x11f425687a30732 0x28ec06d846b08de))) (q (q (w 0xc64069834d00ae 0x282451e88f3127e 0x4225849d004e 0x1d417182630922) (w 0x33746168ce881a7 0xc8c3ee41af944e 0x12e44c981af0606 0x12741bb82e301a6)) (q (w 0x34e00282630512 0x12e416284f90631 0xd3464d85930596 0x24fc561846b1042) (w 0x27c446a8a3d078a 0x54090847d0ffe 0x4225849d0f2e 0xb400382630922)))) (q (q (q (w 0x1e8a0d7c07501a6 0x2f1425784b904ca 0x4a4486824b1382 0x6bc0b5821b05c6) (w 0x68400080d3005a 0x98c24e802706ee 0xbc453e402d80ea 0x1c2c27983a10abe)) (q (w 0xfba069c0750c52 0x1c6c45684f50bc6 0x243439482ed05d6 0x4a603a86290e16) (w 0xa6414d84410b7d 0x22b20d7c07505ea 0x6bc17888970b46 0x4a44db84790d36))) (q (q (w 0x1a34385873301a6 0x1e3c3cc87a10c52 0x34e03a816b0436 0x33642468a630fcd) (w 0x17ac4dc85951042 0x22aa094c0751046 0x8041958013007e 0x33643f380e714c6)) (q (w 0x20743da85950bc6 0x1712009c075078a 0xb6c0098a5b15c2 0x1ccc49f846b0252) (w 0xf141e387290e16 0x27c44868629147a 0x208c090847d0ffe 0x1e5c3da8815002a))))) (q (q (q (q (w 0x112c1b2849101a6 0x9c0d0800109da 0xb421484590892 0x1d41bb826306ce) (w 0x1cbc61286568027 0xee422d84ad14a6 0x34e5478792805b 0xbac32580d70466)) (q (w 0xe0c2f68309014a 0x5ac3d689c70a56 0x34a094c07508de 0x2b8c06d80d7020a) (w 0x8cc508830109b2 0x100c4f4858f13f6 0x11bc51e893f07ee 0x18a43998bf30252))) (q (q (w 0x1244016890d0c42 0x424e802702d6 0x98c14483b906ce 0x2b2a069c0750026) (w 0xd4c1cb80190256 0x1a7403f820515c6 0x8b458f80110602 0xd9447e83830432)) (q (w 0x2fcc09480d30936 0x1e843c783b908de 0x1884016849d004e 0x244c3148733121a) (w 0x28f449f8a0911e6 0x43d680130922 0x5ac13183670512 0x2b2c1cb401980ea)))) (q (q (q (w 0xd4c0af812b1612 0x2454180869d15c6 0x24fc50488f3121a 0x66a069c075147a) (w 0x139c0088a7d00fe 0x342c2b48219045a 0xd9c01681a1093a 0x12b4214842106ca)) (q (w 0x4c14483b90032 0x11b2082c07504c6 0x1c4c37083c515f2 0x14ac28984af096a) (w 0xc041a98b09020a 0x1e3c2b884c90e5e 0x243448a802d0f32 0x24fc504899f11e6))) (q (q (w 0x5ac0008491147a 0x12b42148421060e 0x127401383b90032 0xa241b382630026) (w 0xf14596410580ea 0x1e8c4e3896f0a7a 0xc0c1838429020a 0x245400c8421095a)) (q (w 0x127401383b9121a 0x4c0b5802d0002 0x1d4144836704c6 0xb611788fc8033) (w 0xf141348b050a0d 0x20743da89f101a6 0xc0c000844b08fa 0x116c2148365060e)))))) (q (q (q (q (q (w 0x1e5c090802d095a 0x6424e8491004e 0xd9c00982890772 0x2a3a016c07504c6) (w 0x8cc53184d1026e 0x12bc3f3881f17a2 0x20841a789fb0b1e 0x11ac20189e901ae)) (q (w 0xf1c167849b1586 0x18844e0893f078a 0x243451e89f1005a 0x1244013812108fa) (w 0x424e87ff0896 0x1e5c40a881d002a 0x98c00985510032 0x4e03a828906ce))) (q (q (w 0x1fc00881a7050d 0x8d43bc401980e2 0x12b40a5809e805b 0x7ac5ad813e81a7) (w 0x34c25481d103d2 0x84c22d8013133a 0x12a40f486ae81a7 0x16c064800a81af)) (q (w 0xbc03480d702a6 0x4c33684a90cea 0xff41a9888080b7 0x17541e284e708da) (w 0x51c5fc85ad0812 0x4741dc84a90732 0x2d6c5a281fa81af 0x1c2c35f893f01ae)))) (q (q (q (w 0x1a4254845b0c52 0x87c4ee40d780ea 0x2064429885b10aa 0x16c069801101ae) (w 0xd7c4a28675005e 0x4c33683990772 0x1aa201bc037093e 0x1d45f3852d15d2)) (q (w 0x275c2d68bf880b7 0x34e1da83b9162e 0x1345fc80571a8d 0xd206bc3af06c2) (w 0x31c08981ef006e 0x3ec0098983019e 0x12a424e85ad07b2 0x2400280010956))) (q (q (w 0x35422a4037860a 0xbd41cd828502ca 0x18a4462868d0c4a 0x9c008831d05ce) (w 0xb2c08e8055133a 0x17c067815b02a6 0xee400084a9093a 0x14b422540c780ea)) (q (w 0xc7438580470602 0x9c06d86290f4e 0x33a409e404780ea 0x1c2c47b83fd09ce) (w 0x127431488c50f4e 0x1d425f80010732 0x36c490801081b7 0x4165fc83b9018e))))) (q (q (q (q (w 0x8a400883b901b5 0x4a406789a68253 0x42094c4a9012a 0x31c08280db0102) (w 0x31e1dc8bf90252 0x84c4d181eb02b5 0x8415180fa820b 0x7744be81130236)) (q (w 0x41409e801081f7 0x23dc14480cf01f6 0x127425f8539118a 0x30d418284a90732) (w 0x4209bc0750956 0x33c07d81050dd6 0x127409b8abd0026 0x12ac61a84a90732))) (q (q (w 0x23dc5c88130826f 0x302403f8027118a 0x4dc129853f0022 0x1d461a8399093a) (w 0x12f42e886ea826f 0x235a09ec399093a 0xd8400281478646 0x4f429c84bf056a)) (q (w 0x12742b385650022 0x16b420380fb16a2 0x159c0f385f30baa 0xc141838c35026e) (w 0x17ba07dc4ab093a 0x194418f819304d6 0x2434462862111ee 0x33a42c98b710466)))) (q (q (q (w 0x4de03a8399093a 0xcda09eccc50bdd 0x1d44868621198a 0x2d4c0cdc1930297) (w 0x161416181a1852a 0x4de24e8027026e 0x25c409b89c50569 0x7c40f78b5b02ae)) (q (w 0x4c118828503ce 0x17cc4e885db0baa 0x277c25584a90002 0x31f403d413781f6) (w 0x1fb43fa87f70ffa 0x8cc127831f073e 0x1cd42c784af09b2 0x25c4000849d004e))) (q (q (w 0x2c0c0d0407b80ea 0x68624e802700f6 0x1c05d80b51791 0x141425583990342) (w 0xefc1bf83750a4a 0x55c14440b58682 0x79c11881ef016a 0xefc1c084a90b9e)) (q (w 0x3ec4ef81370682 0x2dc426c8b52816b 0x2e0c10b41a1852a 0xb0c39c85850352) (w 0x2d6c0ab89710342 0x79c2db81ef0026 0x141425480010462 0x341c1a083bf0702))))))) (q (q (q (q (q (q (w 0x68609b80fb13be 0x2d60d082850169 0x32642db858515a9 0xa8c23982310646) (w 0xd0428280b507b2 0x127400089df026e 0x16144c540b581f6 0x164c13c84e4826f)) (q (w 0x256c0758971026e 0x12ac24e84730646 0x42db85050682 0xd0415183d901f6) (w 0x68607d89df0be6 0x2fec0d7c4cf0021 0x46400f81ae83c3 0x176c4ef80b503c2))) (q (q (w 0x346200fc0fb0956 0x684009801f006a 0x16dc2558c8b093a 0x7e07d80011a0e) (w 0x2fd40d48c61097d 0x27444ef80b5035e 0xd607d80010956 0x1c2c3108cc50e39)) (q (w 0x6be0c98629121a 0x1d424e80271876 0x2140d7821483c3 0x1d424e802703c2) (w 0x225445b87e2835f 0xd40d7801103c3 0x44e884e713be 0x2d407d84ab0732)))) (q (q (q (w 0x1d400f82850342 0x6be03a81e0806b 0x4403d81dd0429 0xdd425c84d9035e) (w 0xd042e783bf0e6a 0xa141cc849d09ce 0x52c013407b883e 0x138c0a5c193093a)) (q (w 0x6be24e83030646 0x6bc184814b13f1 0x4403f88f48297 0x138c1858025042a) (w 0x1ec0a5819b00ea 0x2d407d8399006a 0xa1424e81a1004e 0x25c45b8401f803e))) (q (q (w 0x12542f0800703a2 0x23dc328807f0022 0x1d424e84bb118a 0x22541ff8220806b) (w 0xd403b801100fe 0xe644ef849d004e 0xcfc4ef8b68806b 0x2d40d0801f006a)) (q (w 0x7e255800101f6 0x194201ac0df0365 0x127403b821500e2 0x247414f865080f7) (w 0x2d61cc849d00e2 0xd3424886630721 0x42e8829f130e 0x4206fc4a90732))))) (q (q (q (q (w 0x194403f812900f6 0xe41cc803501be 0x2da44eb8407097a 0x1ad447b84ab076a) (w 0x400f83b9118a 0xa8c03a849d004e 0xed41dc84ab0d72 0x1a440a34035803e)) (q (w 0xed424e8091005e 0x474034815280f7 0x1fc1e681650922 0xe40a48b310c4a) (w 0xf3424840df80ea 0x3ee03a80391662 0x1a4448d808f02a6 0x37c008822917f6))) (q (q (w 0x12fc03d811301aa 0x16542e78ce9095e 0x12ac01a801f0952 0x1ee24e82a3004e) (w 0x87c00ac0150ffd 0x139c00887a7116e 0x3194409414780ea 0x29410d8d030ab2)) (q (w 0x1c2c2488075002a 0x5610981c10c52 0x25c04881470d22 0x2fc544811316c6) (w 0x139c1f286ff0186 0x403d85d50812 0x7c1dc84a90732 0x1d424e82a30956)))) (q (q (q (w 0x445fa800a80f7 0x12fc063812901b6 0xc2403d80cb019e 0xed41d783b9006a) (w 0x7cc31a40a5803e 0xa7c2e88c49175e 0x36e1d783b5093a 0x133454481f718d1)) (q (w 0x36c26c88f1028e 0x32c2ea8251014a 0xc2403d80cf080e 0xed41cc849d0546) (w 0xd400f83b9075e 0x37c013407b8956 0x30e43d340a5895e 0x174406b852b0c52))) (q (q (w 0x1a4400880a5053e 0xee42548399093a 0x3542ed84e70b2a 0x101c08d8091022a) (w 0x12ac68380010b6e 0x29603a801f00f6 0x2ddc54481530029 0x2dbc005843b0176)) (q (w 0xc8c05284bf018e 0x25c048802f0126 0x16dc20381150236 0x12a41cc8001093a) (w 0xd400f83b50772 0x1ec2ed84e71a0e 0x4fa00ac0750956 0xf7416f8295006e)))))) (q (q (q (q (q (w 0x33c204815302b6 0x1a40698bf90b5a 0x7c00a801301ae 0xa9400ac4ab0952) (w 0xd603a87d4803f 0xe4c01a89cd1031 0x1c54385868f127a 0xd61f4800107fa)) (q (w 0x7a448880110032 0x541cc82cb03de 0xde25585d509ce 0x239203dc075116d) (w 0x220442a880d0032 0x180410c801100f6 0xa5409f8d3f00c2 0xe6401b8b5b02ae))) (q (q (w 0x42a780150952 0xee41da89d7075e 0x1a425585d509ce 0xfec0ad40918026) (w 0x1a404882df19b2 0x12a42d6801f0026 0x25e200fcbf9050a 0x1642d689d705fe)) (q (w 0x24740268309000a 0xebc00f80d31892 0x5425583b9076a 0x55c0ed813e803f) (w 0x29a048cb5b03f6 0xdbc04881eb00c6 0x14fc152803d0026 0x542548c350ace)))) (q (q (q (w 0xf625585d5003e 0xf439a89df0779 0x12ac24e85d50682 0x312402b8156807b) (w 0x24625482b503e2 0x312402b806302ad 0x7ac0fc852480c7 0x12a4009806315da)) (q (w 0x237c1f6801080c7 0x25cc0fb834d1892 0x1d41cc806303de 0x25e16f801280c7) (w 0x18a052c1d9055e 0xf601e85ad002a 0x12ec6828c3515d9 0x4c15284f7091e))) (q (q (w 0x7c00a84a9093a 0x334a031c097007a 0x9cc07b80b1145a 0x30d455e84bb155e) (w 0x9c01e801f0732 0x1d400a82a5093a 0x1d438889fc814f 0x31e09787648177)) (q (w 0x1d5c168801900b5 0x1d543b687670ec6 0x5d43bc405b8002 0x2bb202dc05b02de) (w 0xefc1bf8381006e 0x12a42ea83410a0a 0xde4ef80150956 0x16544ff80bb00b5))))) (q (q (q (q (w 0x29c4ef80c7006e 0x541cc8013054a 0x9c01e801f050a 0xe8a00fc49d00c6) (w 0x4446289ff00fe 0xe642e88611018e 0x51a01bc075093a 0x2a7c4b981d515da)) (q (w 0xdd41c08037097e 0x275c15283bf06fe 0xe644e885b713be 0xcfc00a84ab0952) (w 0x4fa01bc01f0002 0x74c0f58157019a 0x4461989a3020a 0x127405a865100fe))) (q (q (w 0x23dc2b384a90732 0x12f42aa88c50512 0x17545428a4d0ace 0xdc61a801f0956) (w 0x2ac5b9403d80ea 0x231447b80b50ca2 0x7c25e849d0732 0x14fc2e8405b80ea)) (q (w 0x16e00f84bd00b6 0x14fc2b5809101f5 0x33a455c84af097e 0xf42ca85cf00b6) (w 0x30d424e8027003e 0x87425f4037806e 0x2cec4ed823f19d2 0x91c37883231512)))) (q (q (q (w 0x419f849d000e 0x14fc25f403d875a 0x1baa02dc5391812 0x16e02d84bd1376) (w 0xd9c031c2df15d9 0x12a461a83bf0702 0x29e000833f002a 0x17540dc84071735)) (q (w 0x7bc2b382c70586 0x16c4ef81e703e2 0x127400880a7007a 0xcfc25584a90732) (w 0x29fc042403d8002 0x13ec1158b510422 0x12fc67e405b83a2 0xdd459281a712aa))) (q (q (w 0x16c61a83bf16d2 0xcfc255849d03a2 0xdc152803d0002 0x18201bc01f002a) (w 0xd201ecc49123a 0x2444674801109ce 0xe6424e88f7016a 0x42a782a5050a)) (q (w 0x7bc16583b9075e 0xd9a01ac07103d2 0x236400e875105be 0xd44bc8099000e) (w 0xa940fa81ef0292 0x34043004035897e 0x7ac161804680b7 0x236413980990cea)))))))) (q (q (q (q (q (q (q (w 0x441dc8399093a 0x34fa023c00100b6 0x25e400e82830582 0x1a433a815703f6) (w 0x153c02383670952 0x11e1dc83af0002 0x101c0058a8313ad 0x55c0ad82950582)) (q (w 0x7ec1b38aed16b6 0x12a4023808f00a2 0x153c25f82a50956 0xdc01a83b9075e) (w 0x5400f8001067e 0x1d445b83e8808f 0x56c20385d509ce 0x12ac254839915da))) (q (q (w 0x86404a8367002a 0x7c19f8035008e 0x5401b83b90002 0x7bc0488366806b) (w 0x15640b14047802a 0x18a44c2870b0b02 0xb0c29582330d7e 0x17540ec84e703f6)) (q (w 0x56c2008407027e 0xd9c0348b5b02ae 0xe42548399093a 0x2fe425789730772) (w 0x7c023803d053e 0xdc2558035002a 0xff41f4401f80ea 0x4314870b0022)))) (q (q (q (w 0x9dc446403580ea 0x1fd201bc0751102 0x9bc3f687fd06b2 0x8645fa8bcd0326) (w 0x188401a80370abe 0x12fc314890d0e16 0x127433780270072 0x4201ac0750002)) (q (w 0x12a4038807f020a 0xa2446288f70ca2 0x277c2d684070aaa 0xee42ec8399093a) (w 0x176c2b385611482 0xf603a801f0956 0x8141a6829f05cd 0x1fc000849d0726))) (q (q (w 0x17f433088c511ee 0x14ac2e8404780ea 0x11c411855907fa 0x136400886290e16) (w 0x1940c98505034e 0x139c64583990002 0xf4255801f0bb6 0x12bc5d5404780ea)) (q (w 0xf341ac8b311042 0x165400088291032 0xe4255801f0bb2 0x14603a849d004e) (w 0x139c28282f10069 0x1ec2ac852b0ba2 0x139c64580150732 0xf4255801f0bb6))))) (q (q (q (q (w 0x18a43858051008e 0xf400a817f00ea 0xf3448c403580a2 0x14401a84af1662) (w 0x165400a849d004e 0xe4255801f0bb2 0x364666403580ea 0x87c3bc87ff1032)) (q (w 0x231431283e900f6 0x11e03a84e70022 0x4b41e686bb07c5 0x1de43ff881901b2) (w 0x245435f893f0072 0x1d44628625121a 0x11411c86de80a3 0x4b415c867d07c6))) (q (q (w 0x1e343be82d11416 0x7f401c81710eee 0x130449f8903008e 0x14411186bf130a) (w 0x7c2ed84e700f6 0x41f483990956 0xf424e8035004e 0x2bb201ac075002a)) (q (w 0xefa028c1f103de 0xa4a02dc06f00d2 0x84c26c816d17f2 0x7a401380470422) (w 0x14402d8aed00c6 0x12a41cc849d0a0a 0xf464585db002a 0x12ac00f85d90b5a)))) (q (q (q (w 0x59200ac0350026 0x3314345812d03fe 0x5d4655876d0eaa 0x1274013800101ce) (w 0x208425c8ce8803f 0x20a43ab8191021a 0x127401384ab0002 0xf60ba88d0806b)) (q (w 0xd641180351031 0x270425c82650ec5 0x1db40c8890d0eca 0xd40ba876b0ece) (w 0x1cd461684af0162 0x5425585b913be 0x1d4000849d004e 0x8e423c84fc806b))) (q (q (w 0x28ac34687270e66 0xb440968629195a 0x1db43aa87590b2e 0x1dac3ab87670e9e) (w 0x5d4023c075079a 0x5424e80270162 0x90c1ca40618002 0x2cc447b84af185a)) (q (w 0x20a44138597118a 0xf341cc807300c2 0x9c01c80b1008e 0x1d40008015093a) (w 0x26aa01ac03513be 0x11e0738d2b0bde 0x1db4030c1751051 0xe4c0728ae480c7)))))) (q (q (q (q (q (w 0x1ad40b2826d072a 0x231448a862511ee 0x4b43da881d121a 0x9c03980b102ea) (w 0x28c4141406580ea 0x1c45a8408f8226 0x35466681650022 0xc1425580cf011e)) (q (w 0x8cc52181c1186a 0x5c43a582d10cfa 0x1d7409688c50c4a 0xf9c03180650eae) (w 0x12740008399006a 0xc1c254842100ea 0x1961fc8035186a 0x39c3d887f10e85))) (q (q (w 0x246096816504da 0x1ecc0738b370401 0x206404887e5100e 0xe4c186831502ea) (w 0x12740138073072a 0x23dc312890d122a 0xe6403a88c50d6a 0xd6032803507ce)) (q (w 0x1d743a9801f0ead 0x1a343108625006a 0x194314890d118a 0xe1a00fc075002a) (w 0x7043b286150bca 0x7fc10b88bd05ea 0x9c148813d0326 0x1d4c3ae876d093a)))) (q (q (q (w 0x243431086290d1a 0x1c446286b511ee 0x1d4000807f0022 0x1960c88038806b) (w 0x127401384ab06b2 0xd43ab409180ea 0x543b5801f0732 0x1d0c2158414806b)) (q (w 0xc542328095824e 0xe541c98201061a 0x231448a88f7006a 0x543b58399121a) (w 0x39c3ae874f0ec2 0x1d424e80270ea6 0x6340c4897e806b 0x1d447a40998316))) (q (q (w 0x7c4b98d2c814f 0x1ef421587428157 0x2ac58b886b10fa 0x5942328127082a) (w 0x243446289150c4a 0xc54186814f069a 0x5401a8073014e 0x1d424e80270732)) (q (w 0xe6401a8073158a 0x2c5c01c40a780ea 0x10441a684690157 0x23dc1ca8393061a) (w 0x1fc43f487fd118a 0x39c07281850f62 0x1cc0a780a701c2 0xe6424e8027006a))))) (q (q (q (q (w 0x252053c0750002 0xd3c0b2886d1156 0x1484186831506aa 0xe541c9804717ce) (w 0x245431288f7133e 0xfcc48688c51412 0x12740138399014e 0x1d401a8073002a)) (q (w 0xd0c51b40358162 0x56c09a805b0016 0x99a023c2df02aa 0xa0c00889b50382) (w 0x1d40778bc30586 0x16c1198cac80b7 0x12a402380c90016 0x260c16f80350956))) (q (q (w 0xf92023c075003e 0x33c4cc81550186 0x11c2cb816880b7 0x12a416f805b13be) (w 0x127401c801f0956 0xa2400080150b66 0x1d92023c039079a 0x11c23b405b82ea)) (q (w 0x2a9c4f140478002 0x3bc075800b11f6 0xecc4ef80cf011e 0x92400984ab0952) (w 0x3362047c035003e 0x1be409a85b912e2 0x4009808f186a 0x7e01a801f002a)))) (q (q (q (w 0x9c00f80470161 0x15841df4047893a 0x1744121837f0682 0x2cc447b84af072a) (w 0x20641e68399118a 0x209c2cb849d102e 0x1d40008829002a 0x20a403983591042)) (q (w 0x11c40b87571032 0x424e801f0072 0xf436a401f80ea 0x9b200fc01f007b) (w 0x12dc370861b15f2 0x1f41cd81c10c2a 0x1d417e818f00f2 0xd3431c85d0808f))) (q (q (w 0xe6424e83931002 0x8a4023408f80ea 0x1ad4312890d122a 0x23dc047807f0022) (w 0x11e03a801f118a 0x1c4443f819110f1 0xee425583990002 0x220204ac075003e)) (q (w 0x14ac02340a798b6 0x25405380478ba2 0x5424e84e719d2 0x2d62b8801f0772) (w 0x1352023c571008d 0x1ec18989c103fe 0x20044408877121a 0xe6424e8095008e))))))) (q (q (q (q (q (q (w 0x1d405a801f0772 0x2d62848ce8808f 0xed400a849d008e 0x1422023c01f0772) (w 0x7c1dc83b5002a 0x214c45a85d08177 0x214418984e91416 0x216c42a80bb19d2)) (q (w 0x424e804710b2 0x7c1dc80150732 0xe6c381404780ea 0x17440f681f3053e) (w 0x30c443b40cb8732 0xd4c26b40cd814e 0x7fc03d40d380ea 0x48c06980a7019a))) (q (q (w 0x541cc849d011e 0x28244cf890d1382 0x231447b80cb006e 0x400f83b90072) (w 0x70405a80a780ea 0xed41dc8015093a 0x127405a40cd803e 0x7c1dc83b5002a)) (q (w 0x1ec2868c5a816b 0x29c1cd82190aba 0xdc06680b5011e 0x231438588f70196) (w 0x402380390c52 0x7c1dc80150732 0x11e24e802700ea 0x1d41e685971661)))) (q (q (q (w 0x4b416882b680f7 0x13dc28d87f4811f 0x2084429808f1016 0x1ec01c8aaf0466) (w 0x214c442888717f2 0x11c00f8015093a 0x189c4868621083a 0x29e03a80010bfa)) (q (w 0x21f443f807b0071 0x1c446168ce9012a 0xee400a8399093a 0x420e8047003e) (w 0x25603a80cb014e 0x215405d8ce90871 0x127448689c1012a 0x11c00f83b9002a))) (q (q (w 0x1d45168075083a 0x25621c883a808f 0xd6c586836b14b5 0xfc03e861d0d46) (w 0x231447b8391072a 0xba440c403f80ea 0x954650855d0bd2 0xf4401f840d13de)) (q (w 0x165c598857d0376 0x25d404a84b90072 0x1c2c39387331382 0x216c42a8629121a) (w 0x20ec42c882d0f72 0x11c5fc83e7095e 0xe6400a801f0772 0x1d42858001093a))))) (q (q (q (q (w 0x4ac1aa846c807f 0x256093826c80fb 0x11ac1b9812100b9 0x1a6c315847b0a66) (w 0xe4c03c861d0006 0x1ef443580950e86 0x1ad401c84b910f2 0x1ec48a862511ee)) (q (w 0xbdc257890d118a 0x1d418a830d0626 0x187414b84668007 0x1ad404a807d0e86) (w 0x243446289150c4a 0x21f425c8039079a 0xc5400188730f8a 0x1d417b8313061a))) (q (q (w 0x33cc34880108007 0xfc001839500e2 0xee40238bf907ce 0xe6400a801f011a) (w 0x7c0d388f08007 0x17602384b9093a 0x1740088ae719e5 0x1bf433283e30ffa)) (q (w 0x2fe41f384af1026 0x1f1c43a8399003e 0x11c25c80390002 0x33cc573839280bb) (w 0x170413740a780fe 0x1ff40c980e71732 0x77c61680a909c6 0x1604119805d0c1a)))) (q (q (q (w 0x12e401c83cd1662 0x224c4ba8621095e 0x21d43e380a70022 0x189435a80950006) (w 0x231447b890d122a 0xf9c01f849d002a 0x7c1dc804717f2 0xfe03a80010732)) (q (w 0xfc33c86ab10fd 0x27042578003111a 0x11c46288f7121a 0x400a801f0772) (w 0xe24e802700ea 0x138c0d580971285 0x12742228013185a 0x7c1da83b9002a))) (q (q (w 0xfe02384bb097e 0x298c00684330e85 0x1d418583230722 0x17428484e280bb) (w 0x25438b8cc50326 0x245431288f70d6a 0x22143df886d0c42 0x2443fa890d118a)) (q (w 0xee45fc83e7076a 0x12741cc8015003e 0x107402380030976 0x2f0c191405d80ea) (w 0x29c284801112a6 0x1ad411988c7012a 0x19f447989150c4a 0x4b465f890d118a)))))) (q (q (q (q (q (w 0x21b4410880b05a2 0x64403a83e70f7e 0xed4255805d007e 0x5400f83b917f2) (w 0x12ec25f849d0732 0xfe20e80470006 0x274c0a182d7030d 0x18ec12d85df0db6)) (q (w 0xd44340869b0b46 0x267c27a84f30a26 0x282c29687270e66 0x1ee442986291412) (w 0xfc42c884f105a 0xf9c257808d0942 0x5400f804717f2 0x1d420e80030732))) (q (q (w 0x2542988b1a802b 0xc3418a85130726 0x189447b86b5133e 0x28240db8353122a) (w 0x21bc440890d118a 0x5442a88330f82 0x2fe41f384af083a 0xe6400f83b9008e)) (q (w 0x31d200ac0750006 0x2f9c04a851300f2 0x1ad44cf830d062a 0x6dc48a862511ee) (w 0xdec48688c51412 0x20e442d888d110e 0x5442588750f8e 0x2fe41f384af0006)))) (q (q (q (w 0xe6400f83b9008e 0xe03a8001093a 0xe200ac93b0071 0x163c01c401f8b16) (w 0x11e25c8038807f 0x12fa02ec8d50071 0x161401c408d8ae2 0x29e03a82f48123)) (q (w 0x1712054c0750b91 0x1d42e340b580ea 0x32e1ee80388177 0x17a2066c5870071) (w 0x1d42f540d380ea 0x36e124803881af 0xe206fc5ad0071 0x15c425e40eb8496))) (q (q (w 0x3ee2b889d081ef 0x288a082c7130071 0x278401c410d80ea 0x48603a8a628237) (w 0xe2091cb050071 0x1d43844129914a 0x4f603a88ac825f 0x24320a1c0750bf9)) (q (w 0x1d4530414780ea 0x53e4f480388297 0xe20aac5711525 0x1cd401c415b9616) (w 0x5a603a827e82c7 0x1d420b6cb490071 0x15c4548416f8ae2 0x61603a8b3082ff))))) (q (q (q (q (w 0xe20c3c57117b9 0x321401c418b8d8a 0x66e50f80388323 0x296a0d0c8c30071) (w 0x336401c41af80ea 0x6de5b880388367 0xe20dcc0750cf9 0x28ba0ddc0751936)) (q (w 0x1d428741db80ea 0x78e03a89ae83c3 0xe20f9cc230071 0xe20fac0751592) (w 0x1d469241ff959e 0x87603a8b968437 0xe2110c0751485 0x1d468642238476))) (q (q (w 0x8ee59180388463 0xe211fc92b0071 0x250c01c417782ee 0x91e03a89f08487) (w 0x92601c807505a9 0x23c2125caa90071 0x18bc01c42518ae2 0x96e03a865c84ab)) (q (w 0xd62133c0751199 0x1d4464426980ea 0x9de2c8803884db 0x80213fc5730071) (w 0x15c4475420180ea 0x9d613a8038850f 0xe2144c41f0071 0x15c40c042938df2)))) (q (q (q (w 0x1a9c01c418180ea 0xa5e5038038852b 0xc7212ec25d0071 0x15c4173429b8ae2) (w 0xabe03a8b00854b 0x442126c0750499 0x1302088c57100ea 0x1d423442b78ae2)) (q (w 0xae627b803880eb 0xe20e1c1c30071 0x4dc01c40138026 0x25e04b8038826f) (w 0x1d5a01cc0a50071 0xd425640a59956 0x67e03f819e806b 0x55a167c7010d19))) (q (q (w 0x1fba09fcb5b027e 0x19ba16ac089093a 0xb5e04487ef08b6 0xb8e04480010fdd) (w 0x5243608a810fd9 0xb54013842905cf 0x1fb216bc2d505ae 0xa82174c7af08fa)) (q (w 0x3640b582e905b6 0x1ccc3c987b10fe2 0x1c0439380b5037e 0x27bc16a802718ee) (w 0xb8c3fe82d70ff6 0xaec4f742a18852 0xb8c3fe82d70ff6 0x3c417442db8852))))))))) (q (q (q (q (q (q (q (q (w 0xb6c27683650d0a 0x37420a832f0792 0x6fc04487ef0542 0x1fec63b89ef016a) (w 0x1c9c39986c105ae 0xb8c3fe87010292 0x1fc43c982d5004e 0x22621487e90f62)) (q (w 0x184c0928b6d0965 0x37616886190c86 0x37412086410cd1 0x104438681850996) (w 0x25d43f487b10fe2 0x6fc0a18627028e 0x165c3808727016a 0x39421489ef0532))) (q (q (w 0x1f6c01340dd81c2 0x12046718a4681e3 0x2a0420a83c90d36 0x1f9c078832f01ba) (w 0x1124276802706ca 0x5043f487b10fe2 0x52436084a10112 0x1c0439380b5037e)) (q (w 0x22621489ef0b2e 0x165c3d7837101a5 0x27bc04482ba81bb 0xb9a044c4290b76) (w 0x111c22d80270cde 0x22621480890ff6 0x3c63ba81710fcd 0x22604480010ff9)))) (q (q (q (w 0x1f9a092c1cf1501 0x40c2c7ef02f2 0x73e00189be837f 0x1e4a053c2cf014d) (w 0x30401f41998332 0x33c0a6873a8533 0x33c085873a829b 0x26fa085c033161e)) (q (w 0xcc587806b0126 0xa8603f82008127 0x1ac276814d0225 0x1fcc1e6820a8227) (w 0xe5c66189490616 0x127401382b5069a 0x7bc19b819900d2 0x64c0a486b511ee))) (q (q (w 0x1fb40a18661040a 0x53610c818500fe 0x1fd437988c1092d 0x198410181c1029a) (w 0x1fb424e80270286 0x7bc0c2807f0432 0x30c4b8414d8f92 0xcdc114814c859f)) (q (w 0x2c1678298829b 0x224229845b0b72 0x2c3c0a984ad009e 0x27c019802f0216) (w 0xcdc0a680690146 0x6640df81850006 0x8cc01f404f81e2 0x2402b86b08113))))) (q (q (q (q (w 0x7bc25682b516ca 0xf1400f405783e2 0x3c60eb87448147 0x1782085c8b10849) (w 0x8bc687414d83a2 0x61619c8b7882a7 0x2220ccc0b90739 0xccc18840898b2a)) (q (w 0x27c02f800a837f 0x2b9423342998dce 0xb5e214812485ab 0x33f216dc6970165) (w 0x84410a81df011a 0x13fc0c2845e83bf 0x14e453d84a2830b 0xc1427f80fa842b))) (q (q (w 0xb8e21480b481f7 0x522173c4290241 0x152c4b242e99902 0xbac30582c485db) (w 0x8a436642c58596 0x5e60bc881485eb 0x20ba17ec2df18fd 0x4bc416417982f2)) (q (w 0xbdc0bc849d1056 0x58a097c2fb05f2 0xe4127416d82da 0xc1c1b0829e82f3) (w 0x10640f9817902c6 0x1c10581ab008e 0x92c0f94179800a 0x972105c047036e)))) (q (q (q (w 0x106412a820b0012 0x82e0bc804716ee 0x3ac11d819902b1 0x147c00580f90d12) (w 0xa7c48f836116ca 0x25c45eb88da81f3 0x2c3c27f85b88333 0x66400f8157029e)) (q (w 0xa7c02680590a3a 0x4c07c80091322 0x4a402384190002 0x48a00fc20b02f2) (w 0x54139828b0a86 0x11c1bc83091632 0x13407881b6809b 0xd8400481f307c2))) (q (q (w 0x7fc184833b0636 0x13600f804706f2 0x7e406281590025 0x32c12583fb0336) (w 0x5414b80df0a3a 0x11c026814f06ae 0x316284818a802b 0x312078c0471751)) (q (w 0x13418280f10832 0x173c60f4015802a 0xe74003802b0052 0x306c191818b0072) (w 0x7c023849d02c6 0x48c35e83308053 0x11c51383030052 0x56c02c8001003e)))))) (q (q (q (q (q (w 0xc1c513401f802a 0x2aa00fc047003e 0x5600a801f0a3e 0x7e0f282b90359) (w 0x55c587845d0d61 0x285c0d681e90026 0x15402583e1020a 0x792014c0050012)) (q (w 0x4a025c2b9034e 0xc241c4804d961e 0x7ac3a284ff00ab 0x54025800303da) (w 0x6dc16082bd11da 0xd8c0f983e1020a 0x16600a80290096 0x126a02ac00300a9))) (q (q (w 0xd601a80ab82a2 0x2dc01a40c58172 0xcf404e80c5073a 0xc0c22b84ff09be) (w 0x7ac4d185b900aa 0x7c104820d03da 0x12c02c80070476 0x5401483630006)) (q (w 0x13fc22f401f82c6 0xd607583090053 0x84a025c2cd036d 0x2ac60281f103ba) (w 0x122c18484a70192 0x6b418484ff08be 0x12c00380bd01d6 0x122c253839d020a)))) (q (q (q (w 0x13fc15d404b858e 0xc2c14284df022a 0x39c33b82e9198a 0x166587804f0286) (w 0x249c32782af07d1 0x67c0638659127e 0x137c19e82e10142 0x60c008808b0bea)) (q (w 0x301c02c81a70662 0x7c20b8013161e 0x2405c8bcd0326 0x33405f82cf000e) (w 0x53c23783c507c2 0x106401384a70006 0x16600a82750b2a 0xd44d18c050109))) (q (q (w 0x7c2458b0f0096 0x3ac5e681ad0026 0x2411d80b7017a 0x4141ce8419000e) (w 0xd6253814f00b2 0x7c0f58b1900a9 0x25c20c82c7132e 0x2f345878d36803f)) (q (w 0xac02e404b9632 0x2fcc27f898309be 0x7c20c804b009a 0x4141ce8cd1036e) (w 0xd400a814f00b2 0x7c610804c803f 0x129c02c839d020a 0x7bc50c401f829e))))) (q (q (q (q (w 0xd608c80d08057 0x682025c419093d 0xa6c40b404d85be 0x1e14367877c80ab) (w 0x16602a802702e2 0x203202ec22917ed 0x246440c408b841e 0x2ae1ea8cd6813b)) (q (w 0x14d205cc41902d9 0xae408d8135008e 0x11e077817704fe 0x6240c78c9d0f79) (w 0x2fe16f8242817b 0x134a062c0df007d 0x9a443f40c78216 0x2144420849f0002))) (q (q (w 0x4bc55f40cd90ee 0x344539841281a3 0x1ef4237847908f6 0x1894360809510d6) (w 0x37e0a486b500fa 0x33ec08e8d391011 0x52435a80df0846 0xc24e8841079a)) (q (w 0x3dc5a1887f10a2 0x3c607b829e81bf 0x44440825b119d 0x24e04981128247) (w 0x11ec25680d105cd 0x1f4a089c46f08f2 0x12dc00a8121066a 0x2b8c159838f17de)))) (q (q (q (w 0x1b8c0898cfb08d6 0x80452a80790c3a 0x21bc3e0880d038e 0x50c45d80e710aa) (w 0x109445881490d6a 0x11bc2114113825e 0x4d609786dc8253 0x18720a7c12f0c35)) (q (w 0x4bc3094159825e 0x5b6097861682b7 0x2b820bbc12f136d 0x4bc0cb4179825e) (w 0x62609784ee8307 0x248a056c12f0159 0x4bc03a418b825e 0x37609780dc80eb))) (q (q (w 0x22609e80890219 0xf1412c80ad08d9 0x2b60868089027a 0x12ea097c4190445) (w 0x6ac0b7406d80da 0x61e0c3876a831f 0x65e42d86fd092d 0x2fa085c10b176d)) (q (w 0x8fc02341918322 0x7640f484bb0486 0x1340c882a30662 0x36c0b880130f1a) (w 0x13c405440479052 0x154434140a98522 0x1843b683b90a16 0x1274626884a8323))))))) (q (q (q (q (q (q (w 0x15bc0c984e709aa 0xee411688b119f2 0x21fc030876d084a 0x127424b884a80c3) (w 0x184008888710b6 0x11e02386fd0322 0x2042030c1231019 0x1c2c39382d10e36)) (q (w 0x125a091c701014e 0x1ffc40c8821025a 0x48c0cb88868323 0x86400880610322) (w 0x1c4142810f0106 0x1d540c5876a80c3 0x894327874f0ec2 0x1c040a4870b0d6a))) (q (q (w 0x21c0fe80b30fc6 0x12b4194846f00c2 0xc0008c150a12 0x138c273849d004e) (w 0x4c62882a9004a 0x1c010802302de 0x21c1158cf880c3 0x6c001806102a6)) (q (w 0x84011816f0026 0x13fc3074061800e 0x12ec27180610ba6 0x4c62880250006) (w 0x1c010802302de 0x1a422686b080c3 0xc0a9c03d0247 0x1db404787548317)))) (q (q (q (w 0x23dc4c087e30752 0x65e35f89030292 0x10140ccc5b904e9 0x1a4226815102ae) (w 0xb4c0cb86948337 0x66c04383c316d6 0x184272818b0546 0x34fc000849d0006)) (q (w 0x8cc00d802500e2 0x5bc0098c510506 0x9600380210046 0x9c0cb8b910399) (w 0xad2030c14911ee 0x43c226815716ca 0x55e001800500d2 0x186043825300c1))) (q (q (w 0x127400082a902ae 0x8cc00d80711a7e 0x540098c510506 0x8c0b780250386) (w 0x182043c0070042 0x70c04382a30246 0xc0008025002a 0x6c0388d3f093a)) (q (w 0x4c62882830466 0x1c010802302de 0x2794047878c8037 0x27466b8607086e) (w 0x240c1f4802708e2 0x24c04d40218d7e 0x28411482e0804b 0x1e32030c003005e))))) (q (q (q (q (w 0x335c0b884e90e36 0x1c9c38580a708e2 0x340400840878e02 0x21e0438219043e) (w 0x207c3bc88cb104d 0x1d5a043c3e9010e 0x24e40f88230ce6 0x1a2c1198bc31369)) (q (w 0x18c3aa875d011e 0x240c380868d02ea 0x21c03080930d7e 0x6c24e8027050a) (w 0x21e000814911ee 0x81410c80a11369 0xa040c9874900fe 0xc45f80ef0022))) (q (q (w 0x1e34047877c8137 0x1f2c0c5c17102af 0x6c24e809b0042 0x1afc48184251226) (w 0x21c39b82330002 0x35410b86ac8043 0x64c0a582810382 0x209c40c8961025a)) (q (w 0x2f443ff881f1046 0x21c39b82330042 0x52421286251162 0x3332010c01b093a) (w 0x54312818f01aa 0x2064043c1910292 0x9c00387ff0166 0x4204dc021093a)))) (q (q (q (w 0x2d4c0a5808f0e4a 0x63c14180150466 0x4b40d5801b000e 0x52e00086bf1206) (w 0x441688a99042d 0x3540778c3f0f1a 0x189448181710296 0x6c00081490d7e)) (q (w 0x840cbc12d0356 0x1843aa40218136 0x840b8877702ea 0x272010c09b0036) (w 0x840ba875d00c2 0x2ca010c09b0036 0x12740138007010e 0x34cc1224061832e))) (q (q (w 0x1843ff816b0f2a 0x186010801b0006 0x8cc043c1e310a5 0x3bc0c78283002a) (w 0x6ac00381710efa 0x442d881905a2 0x2d5c058409b9006 0x18404d8011031f)) (q (w 0x186010801b0356 0x21a0c7c1a5031d 0x21e14182330dde 0x64c1028a0d09a9) (w 0xd343be80ef010e 0x44661807f02e2 0x23dc48988b1031e 0xb441898149084a)))))) (q (q (q (q (q (w 0x21e42d881910a2 0x2842738c310399 0x864664418f8ade 0x64c3a4818f032f) (w 0x23a0c7c1fd0006 0xa0c023808f8466 0x63c66680d502de 0x6c0108087000e)) (q (w 0x1894001849d004e 0x109445889130292 0x403086bf1206 0x33041a686ee810f) (w 0x23dc0438bd10322 0x9c01080610292 0x2d4a010c003093a 0x840088061834a))) (q (q (w 0xbc01240218036 0x5ac0ba87950eaa 0x1ffc0b8877701de 0x8600d80030042) (w 0xa0445f87490231 0xa8c21f80ef08b6 0x1fc18b40218042 0xc2128913007a)) (q (w 0x9601081930036 0xd9a017c1710eed 0x1d2401240878042 0x8cc0c540258022) (w 0x240c01780250506 0x9601080010d7e 0x9404d814b005d 0x8400d80610022)))) (q (q (q (w 0x740a980868037 0x34fc00180070036 0xac358401b8042 0x1c09180690062) (w 0x12b45f78936804b 0xba421484350d6a 0x2f4440f83d50292 0x20743da849d0006)) (q (w 0x2ca015c0d91032 0x4b406c802b0542 0x6c3ff88190ef2 0x127400680270042) (w 0x34423d84668037 0x2654174842d15ca 0x4740958293079a 0x6c00680d9187e))) (q (q (w 0x1ad404a881d0f6a 0x189424e88170d82 0x441488190292 0x8cc16440218166) (w 0x209c141811b0b2e 0x843bc843f01de 0x441488171032 0x860d5801b093a)) (q (w 0x16043e282690e09 0x25d42cb809500fa 0xb2431286c10d6a 0xae1e68149028e) (w 0x1a1c57b82dd014d 0x166c04a807d02b6 0xb2431286c10d6a 0x1f1c449816b0292))))) (q (q (q (q (w 0xa14119802b10ea 0x10fc07784730506 0x6c1558001001a 0xf3401081ab0992) (w 0x15ec2cf8580805f 0x53c371866b0966 0x25403e877102b2 0x18941e6817104d2)) (q (w 0x25d40a486b50d82 0xaac0068261028e 0xbc17784c90036 0x127401380010042) (w 0x12bc27384e0801b 0x165c119857d0176 0x11cc42c8283050a 0x5c43be843f01de))) (q (q (w 0x1c040a3872712ea 0x6ac000800d10b6 0x59c058400d8042 0x52415a86b5004e) (w 0x33f4163808d023a 0x286c0f3822903de 0x1274006801103be 0xf2006c1ab0036)) (q (w 0x13400e80ef09d6 0x3408d82950026 0x3600d80030356 0x7601385630139) (w 0xae406681490d82 0x335c40f40218976 0x3bc0a486c1003a 0x764026401d81aa)))) (q (q (q (w 0x3bc010801d0026 0x3400d849d01aa 0x7040de8142803b 0x46c009804d0326) (w 0x61a010c01d0036 0x44409c8175021e 0x29c1658027058e 0xc0008007000a)) (q (w 0xa0415482850036 0x741418233050e 0x8424e814712ea 0x51431e402f801a) (w 0x13b409c833b0692 0x15bc17689970a0e 0xc00380050ada 0xa9412b802e8063))) (q (q (w 0x7f400d80010062 0xa0415481430cc2 0x741418233050e 0x1274010814712ea) (w 0x1140c1402f801a 0x330c3f08203040a 0x444189825f00fe 0xbc10c80a7004e)) (q (w 0xa0c1428233050e 0x50c330801d0502 0xadc0a486c111ee 0x84066814712ea) (w 0x65a017c00d093a 0x50a018c1430cc2 0xc05040459a42 0x231c01a8116809b)))))))) (q (q (q (q (w 0xc141a28bcb00aa 0x141c161811d0216 0x15bc0fb899709ce 0x70402688950ada) (w 0xc4022807f040e 0xbc0c987490046 0x6c0018007019a 0x50c330801d03fa)) (q (w 0x7140068021093a 0x8407b801b000a 0x8c275402f801a 0x941b340358e92) (w 0xa0414182a30582 0x7b42b68989006a 0x7f400181c103ce 0xbc0a18661003a))) (q (q (w 0x162012c01b001a 0xa8c1b38c83023a 0x71424e801d0502 0x3401080f7005e) (w 0x7601280050036 0x139c26a8313004d 0x11402688950ade 0x64c3a480230062)) (q (w 0x22c40e280cd003a 0x7f401080f7084a 0x6c24e8003000a 0x131c013401d801a) (w 0x260432882330752 0xc3c02e80710506 0x13ec0e8808b042e 0x7400881a50556)))) (q (w 0x51c4ba814911ee 0x127400d84bb0572 0x20c5ab4021801a 0x22f407b82948047) (w 0x440d2802117e2 0x1400d800d003a 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072801),(1,1843409),(2,15100993671),(7,614088988508747883508341940279),(8,1425454),(9,1278066),(10,129208120254578),(12,15503646735),(15,9298199468923451842674),(17,1085463728604979335),(19,1753174),(20,9187518998982025461912),(21,614056042660622127660481789958),(22,15033630744),(27,9298240005710761820247),(28,134705946517618),(29,15033811097),(30,1245328),(31,134154512908402),(35,76171219002316787645644914),(36,7932928700348475007112),(37,1835122),(39,1490998),(40,990908478133608600),(41,14832722063),(43,71032693910084513913086104),(45,128652524994625),(49,16912613500),(50,68010046909775366771794011),(51,138555110105305),(54,72846267156486791007436975),(58,170160293181962034983775755310433935966214),(59,1058472368484516015),(61,4612231017210795745367),(62,190221619183627),(68,63473070155292609173970966),(69,1080964527627829306),(70,15705333875),(71,11585361491348481908795),(72,134705409581170),(73,12323506031602050981952),(74,12766687287315840819219),(75,12685107314),(76,247723820377620494),(78,1245274),(81,134155586125907),(82,1116992772810154000),(84,7626953570371634206016490975977494),(85,8486186869434104684566),(86,3858193634954732394810793207330336714675798022),(88,1179738),(89,127005874454574),(90,1693419988130267224),(92,134155586969714),(93,1693419988130267192),(94,196828017123363),(95,842273746169413746),(98,1121513419297931378),(99,57181517660198),(101,117112149532786),(102,1053968771004129382),(104,247614305093047990154204168202),(105,1711436585663037500),(107,1711436585662906428),(109,102816619585650),(110,517249969361716922252418954640481151582236),(111,8892389115899373576294),(113,1278049),(116,118477903405421912725274630),(117,100617327632498),(120,129208052957299),(122,7932924208295196278922),(123,15436898419),(124,71032730654925833465020530),(125,9298280536464919437427),(130,9298276030116244635762),(132,12618090917005437362231),(134,30790016974870),(135,68009752032120252874825873),(137,39881403930747573818489364918007422994),(143,8707921672963255632080),(144,48384350666807),(146,517963990832963606),(148,995358745675096090),(151,8338757084265414074482),(152,15436218470),(153,27202970889757340920266758),(154,14942407690241203429452),(155,74055303674590706443673714),(157,111834013960417611940257874),(158,66528238829624),(159,8117414171427266986122),(161,432),(163,420),(164,428),(166,1035930730847666351),(167,1823976541990764550),(170,76171514199764863985320051),(171,94909974683344421276499992),(172,1841990940500246534),(173,1751918947952836614),(177,1099002568255373426),(180,517970588104065111),(182,1769933346462318598),(185,16980304061),(187,517282369375258677201055587897399489036322),(188,309521583996843522005055995938),(189,886440030163260555902432714842),(190,1121499123834839174),(191,9298280537015010918515),(192,70730646958599258543751206),(194,9187518990734413054104),(196,36573880323514957748928546),(200,1053944573225074735),(202,15772434607),(204,9298276030116848631922),(209,2312459644815663473045342135697422),(215,68727262249052),(217,1098993770350174322),(218,1008903083084841096),(220,32989308665882),(221,53801811172330366824841242),(223,13208332681419567013961),(227,131953878499355),(228,1630361895557357579),(229,129204361502859),(230,126453501706305),(231,123709823746201),(235,129207784399023),(237,4966629390),(240,7708172341677700124820318760296474),(250,1032495794575179479632694444058),(256,1745010702),(266,76171514199764864320847987),(269,206716307021912),(270,463901001410535438),(272,32989308600346),(275,12483043386),(280,517946946456313882),(282,123155503390744),(288,11289668611578937106450),(291,50583642456090),(292,563012631691485213),(294,56826413126651923451830359),(296,8523359628592478822515),(297,16175161519),(305,1835164),(306,13208413754460270772311),(307,517946396431958042),(308,563013182521303127),(310,58830449360938),(314,134155587002482),(315,68312463232980814893826162),(324,1121528813870391410),(326,103372307846721725492936726),(327,1414228700761120794),(332,515036255535848813104001589390),(335,15772434634),(338,623994323983048596342249496623),(342,12618608874393092939858),(343,14020088509751939129436),(344,4612194984015327617083),(346,15772238001),(347,203424013377637),(349,136351656902713),(351,15033835673),(354,93698650796019504145473591),(361,1053968771003711502),(362,470967413034733159802061371443771611430918),(363,977344347165614102),(364,1035876298645831702),(365,127008626892864),(369,1693472765024043112),(372,47834259308566),(377,6936782002369686823057),(378,1062952328141971601),(382,1058448728581857437),(399,12550717455),(419,8154379716068944035988),(435,1278104),(438,9150418327106449653894),(445,138554169589835),(450,1835160),(453,15827698274045075341326),(461,11812552719),(467,104584701487576381735501911),(472,584374197137547170310356443276),(475,1008927275427774604),(477,97863179329587),(485,6494042130202483630215),(487,1932160244524965910),(490,56630755123222),(491,1121514516997619865),(492,1121530462734835865),(495,129207784521771),(497,12765664862997775466522),(501,1072109273214080733941170888747),(524,1761394),(525,13873068553795116367962),(529,517964540790104090),(530,424),(535,4612231007314721300560),(541,828762948696744074),(549,16912711804),(559,1121523865061081240),(560,13356005721448725102683),(575,16644243576),(584,1278042),(588,1761436),(593,9298280541962477576307),(594,1085494517279613073),(601,194620672491619),(603,194621209395299),(622,1035945567005966350),(630,123709622419609),(656,199027308847139),(669,12765664863547799822362),(689,12618090917005437362198),(699,1245281),(708,15033835695),(728,1135039055814598703),(751,563013732679901244),(761,1121523865665069209),(767,563016481593196636),(770,563009333223759931),(772,547222695745580433061920735368),(775,1013428677374443677),(784,3449143),(786,3514655),(787,3547451),(790,166029410197518),(794,1058442681200550027),(799,1085496716571312273),(807,12766281934768450797660),(811,136905372631185),(816,3547439),(823,117659959230487),(827,3547447),(829,828762948562706598),(837,11806479192865622130736),(839,3547457),(848,1657393389933232205),(858,3514715),(863,416),(864,3514711),(876,1044962122311319752),(887,132506923434186),(891,3383659),(896,413),(908,6936818041613878354063),(911,183623811121175),(916,3449209),(917,13872496542763753201752),(919,132506923434129),(920,16644833400),(926,136355549880537),(953,833234658661392472),(983,14020088512500852293692),(987,8634112177563386011744),(1000,15772024847),(1003,788210208870621318),(1009,16107307120),(1060,1008909683174793355),(1105,103366643826715),(1107,119311441690777),(1108,100615582834826),(1109,2028466291749516060052333485178886),(1119,828762948495417479),(1129,1044962120431952007),(1140,62870636657580721998741638),(1142,103366643802266),(1145,3481935),(1147,3514703),(1149,102814874558598),(1153,3416379),(1156,1040428282691068039),(1160,1040432131049119914),(1162,3449175),(1167,129207784259722),(1168,96768768458891),(1170,1040432131183337622),(1171,3416445),(1176,114856808354456190638047291),(1177,1058448728581857446),(1183,3416411),(1191,72544183090809514660061227),(1192,1558304301049856059),(1199,139103053611165),(1201,16912449561),(1207,1540287703315832914),(1214,14026924169),(1217,12550643851),(1218,3416435),(1220,1360219038525284394),(1223,13208332681419566800943),(1225,129207784038539),(1226,12618536779965415292950),(1229,1085496715363197073),(1230,96768768565387),(1231,3481963),(1232,69822365957758154433585297),(1233,12685009038),(1236,3416427),(1240,132506722107501),(1241,1612416766616289350),(1248,3449191),(1249,1761432),(1251,9150670557827942711496),(1266,9150548933144977547322),(1267,119311374540934),(1271,563016481593032760),(1282,12618608837559453409302),(1292,7674746351355872551052),(1311,8634040080387332194393),(1315,563016481593065532),(1321,136905372786896),(1322,157231907782663),(1333,8486466127797655748697),(1334,13208413754460270772294),(1336,1035929081647349934),(1344,12618090910408166268950),(1348,12550815898),(1349,132506990543037),(1351,1396163716999209010),(1355,1558296054712582203),(1358,12618090910408166268998),(1369,16107044961),(1377,1558314197728321565),(1385,1558314196654506013),(1386,1040455772025577647),(1391,132506654998729),(1393,1558304301117038618),(1394,2028466291749552949036331521163270),(1399,62128917282904),(1415,123709890822301),(1433,13208918158718316372055),(1438,203417369329699),(1457,120956816408724),(1458,14832722058),(1476,13355960682153648021546),(1480,1504258906229702670),(1484,1540279456911474743),(1487,1835152),(1500,846779546095444138),(1501,103366643810479),(1510,1040455773099180166),(1512,126458199072832),(1517,102816082509966),(1524,183631797108750),(1527,247615514129579596624601300998),(1539,132506655137993),(1557,9150548930945954291766),(1565,96768768655499),(1567,157233317101590),(1571,224308023345251),(1574,1135033558256771143),(1599,1058449279075877039),(1601,102815746990234),(1612,1040432681274720431),(1617,8523413693229625106566),(1618,11437499272096421175318),(1623,103366643802259),(1631,28455182449),(1633,1504258906229653551),(1634,1396163716999208998),(1638,1288079525166833686),(1646,130306087723150),(1651,837770698042949747),(1655,1558357077675171899),(1661,1558296054712647739),(1667,1121530462734844057),(1671,936845490053587080),(1675,15705309290),(1679,794714),(1698,918844285683703957),(1700,16980222109),(1708,16912449633),(1710,16913195132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2087246 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cac4b785950145 0x6e04187d6801b 0x113c45482a30229 0x108c398804f004e) (w 0x7d200eca470462 0x740dc86bf0466 0x38c2bb80cf0942 0x89c0048d5908ea)) (q (w 0x9606580c48043 0x1cc42178419004d 0x12845cf82f3004a 0xe940718577019e) (w 0x188438f8ca4804b 0x32fc0a3804f11e6 0xc2c192828505b6 0x110c1ed8427022a))) (q (q (w 0x94211802701da 0x89c01082cb05a2 0x15dc06783050942 0x356423a83a501c6) (w 0xa642bb4021800e 0x12845cf801b01c6 0x9623785fe8037 0x13a017c31303b5)) (q (w 0x7bc163403181ea 0x64c135403583ce 0x13608e8a88808b 0x15640c812d0ffd) (w 0xe6a02cc16d01d1 0x1c645ed405d83a2 0xd4c5f4406185be 0x24cc046886109ca)))) (q (q (q (w 0xfac133406180c2 0x4b411882eb0286 0x21341c2881b0076 0x182043c49d0096) (w 0x9b447b87b71342 0x345c1a9814900ba 0xec5dc8c7f0382 0x98c025884d070a)) (q (w 0x21c40282df173e 0x1cc202ec49d04c6 0x11e423d83d70312 0x247c0c082330472) (w 0x217c0c981b9003a 0x3574488821101ee 0x4b406482e503d2 0x20c04088050016))) (q (q (w 0x1eec16589a305be 0x21341c284990076 0x1743f78b9f0096 0x5c02c401d893a) (w 0x7041cd8165072e 0x217c3db8b890392 0x5e1a9812d0f76 0x166488828f1249)) (q (w 0x345c4a883d3002d 0x18d40ea891e802f 0x267c02c80f7002e 0x189447b86b50c4e) (w 0x3f40a48143084a 0x2e7c02583850076 0x5e426812d0fde 0x7400b8bbb1009))))) (q (q (q (q (w 0x102c02e87ef01e6 0x162424e83850076 0x5e24e83850076 0x7624e8caf0075) (w 0x2e7c00582290795 0x127402cc03b04c6 0x127401d8849003a 0x17624e82be803b)) (q (w 0x98a030caef1565 0x20e24e8b9f00d2 0x2acc4928155054d 0xd1c2138021064a) (w 0x347c02588a70926 0x304061811d000e 0x1824019895f02a2 0x2e7c064805d01da))) (q (q (w 0x16400e8083027e 0x127400b803b04c6 0x8341338030800f 0xdf40fd809f0382) (w 0x47406080070706 0x3240418151027e 0x2e7c131804b00b2 0x5c24e803b044e)) (q (w 0x3512003c05d003a 0x5441db837d0066 0x2044ce801b036a 0x174003800900be) (w 0xec00b8263173e 0x7a41094007893a 0xec5cf8081000e 0xec5cf8229093a)))) (q (q (q (w 0x2a2c0304009893a 0x7dc6ae897d08ea 0x10a44538d491346 0x3b40648049022a) (w 0x347c004803b00b2 0x127400b800704c6 0x6e0b980068013 0x6c6ae84750f5d)) (q (w 0x347c16587010e66 0x127400b804b000e 0x84433b80448037 0x89c0f48143047a) (w 0x1cc4151804f05be 0x17400482850036 0x12c01d800704c6 0x1e4e18017093a))) (q (q (w 0x47c14f805319b9 0x2cc15d4009895a 0x5d40524017853a 0x104021826c8037) (w 0x86003849e803b 0xf3404a831505a9 0x40442c87c5051a 0x2792018c437085a)) (q (w 0x33ec2cb82cb049a 0x1df43c68a47079a 0x11bc00080310f16 0x18942148003095a) (w 0xadc0a486b50d82 0x9c1c286bf130a 0x108c40c4031800e 0x1c013846f00aa)))))) (q (q (q (q (q (w 0x5f4026853a8077 0x12b423780051032 0x52435a84290006 0xc41c28007004e) (w 0x474211809c8083 0x13c08682331512 0x9c0b8803b0082 0xc256846f000e)) (q (w 0x40c0808429070a 0x2c3c07d80f08077 0x119c3b78785069a 0x1e341e68ad304d2) (w 0x1ad4018803b0efa 0x1c01380010292 0xe1400184ad08de 0x19440540318852))) (q (q (w 0x4409880d0077 0x4c47d8a888083 0xeea021c00501b6 0x263c13880458466) (w 0x10dc23f4049833a 0x1f42025c007004e 0x1894410816500ae 0x195c411814900ca)) (q (w 0xf402a8829090e 0x12b40008013013a 0xe1408084290006 0x1360b8804b0062) (w 0x33ec4368a5517dd 0x44c230812d152e 0x294c32784af0082 0x11bc0008015003e)))) (q (q (q (w 0x1afc4d48003095a 0x1ad431286c1012a 0x61458740538292 0x10c00184ad0026) (w 0xe14018804b009a 0x11417440578852 0x139c40f8bd109a2 0x9bc0c9845f00ae)) (q (w 0x50c0a386771382 0x40c0808171021a 0x12c0268043009e 0x9c21483850062) (w 0x103c52a4045800e 0x4b454b8cfb17de 0x279401880428097 0x52431286b50096))) (q (q (w 0x1dc43be878b0866 0x12b423780450f02 0x9c21483850006 0x301c587404d800e) (w 0x118456187870ede 0x5400f8a3f095e 0x10a400184ad0062 0x52435a878d0efa)) (q (w 0x11400386bf1352 0xfa02bc3850002 0x121c08682330b72 0x12b401880130576) (w 0xf1461584290006 0x15c535831305d2 0x13433780270f16 0xe140008045000e))))) (q (q (q (q (w 0x1dbc1948b0e809b 0x9c01882490096 0xc256846f000e 0x1df43b887810852) (w 0x52435a86250f1a 0x15e1c28001008a 0x1e1425784610f0d 0x12b400a801f14a6)) (q (w 0x1e343be84290006 0x1afc4d48031009a 0x1361c28001008a 0x25c5dd82290079) (w 0xc4c17480490022 0x19bc027804d0f06 0x270402b87770086 0x1140a181470cee))) (q (q (w 0x1c1c28031004e 0x10e54088588063 0x1160a483cf0111 0x106a024c2df11d9) (w 0x1c0442d87270b2e 0x3fc4f7404d824a 0x40188963009a 0x11fc1c28007004e)) (q (w 0x15e05582d8809b 0x13400a805981b2 0xc41c28007004e 0x17e003802680bb) (w 0x14030c0bf0321 0x11fc14e82bb002e 0x17c02b804d0026 0x5e018838500ba)))) (q (q (q (w 0x140b880610165 0x13a030c01300be 0x15c00b8061008a 0x17402f847f009a) (w 0x17c06c8031070a 0x1e0c0928014802f 0xaa022c77d07aa 0x5a43b9827d0466)) (q (w 0x1c3bd878b0062 0x6fa015c0170f1a 0xd545f78159188e 0x25bc0b0802f1722) (w 0x51c47b86c11382 0xac00a87830292 0x35433780e101ca 0x1df40108001008a))) (q (q (w 0x1dec3b887810062 0xae00b850b000e 0x188448a80a90829 0x411a40458e52) (w 0x13600b8779002e 0x1c3bd82690ef9 0x1e3400b802b0f0a 0x1dda02bc017009a)) (q (w 0x1760d9803f011e 0x177c06989b10f0d 0x4f405a82eb09ce 0xc3c687790062) (w 0xb438087330e4e 0x5c026878b0f0a 0xaec086402d8056 0xfc02e82330eea))))))) (q (q (q (q (q (q (w 0x1de40188415078a 0x1b043be878d00ae 0x1dec35f89030292 0x165400b804d000e) (w 0xe2c236402d805a 0x1ad4016815d02c2 0x1dec3be83530292 0x5c0158785000e)) (q (w 0xc406c8124802f 0xae04e8007004e 0x2cc41081a30ffd 0x9c0b880d90032) (w 0x6613084c9000e 0x115c22880511431 0x62016c069095a 0xa400a8005017e))) (q (q (w 0xc01684a7161e 0x2741c28367007a 0x16200cc0170056 0x6400380270062) (w 0x2a7423c8ae48033 0x1b0435a83a708da 0x52407080e502ba 0x1e0401883cd024a)) (q (w 0x1df4003877b0ee2 0x641c280010f1a 0x165439982ae8053 0x13fc23085d50dee) (w 0x7c5878787095e 0xb4144846f094e 0xc00a8785007a 0x4c000878d0efa)))) (q (q (q (w 0x5c1c280190052 0xb423781ba8057 0xb440ab803d0466 0x1405f8777025a) (w 0xf5435f866f1206 0xa4009802b0f06 0x1dec00b80310ef2 0x1e343be8003000e)) (q (w 0x5e00c83850002 0x10a00cc2c501b9 0x24544ca8915008a 0xae115814c8053) (w 0x205c40c82691041 0x1fc10282a50b62 0x440a18661005b 0xc65e68193034e))) (q (q (w 0xf642d81090ff9 0x10a40ae81290959 0x5243608a9d05d2 0xda42414043879a) (w 0x4b467d859907c6 0x9641ec82411126 0x12cc2c0857b0b2a 0x53c36886e10cd6)) (q (w 0x10c189831502b6 0xf3404a814100fa 0x128442d844b0f8e 0x52435a86c10c4a) (w 0x11613086bf130a 0x119c1c9847b0755 0x23dc0ad80750d66 0x342026c1490d6a))))) (q (q (q (q (w 0x1d4233847b08f2 0x146008807f0c5a 0x1f418a830d04a6 0xc1e680950086) (w 0x52435a86c10c4a 0x261415b81430cc2 0x132400380270d7e 0x15c39780b080af)) (q (w 0x1c013850b008a 0x5c01080030002 0x2c4001872e80af 0x15c06f83130086) (w 0x840018007004e 0x56c361843c80af 0x3540c6859d024a 0x4ec03d85810af6))) (q (q (w 0x5c07e8195095e 0xf3435f89850942 0x1f418a830d00a2 0xc1e680950086) (w 0x52435a86c10c4a 0x261415b81430cc2 0x14600380270d7e 0x16600381a704a1)) (q (w 0x200c345828519cd 0x17447d8c8280bb 0x81410181930382 0x164008807f043e) (w 0x206424880b110aa 0x1c0434684c900a2 0x11400281430cc2 0x400380270a16)))) (q (q (q (w 0x8402b80170006 0x10c189805080b3 0x14600380270006 0x87c1a683df0405) (w 0x206442888551986 0x654008807f00a2 0x11402b805901ee 0x400180170a16)) (q (w 0x50c330814911ee 0x1160108007004e 0x11bc0ae82d70959 0xdec1e6846707c6) (w 0x1460a486b510b6 0x5d41f1815f0099 0xc54186882100ea 0x9a404a807d0626))) (q (q (w 0x1ad436086250a42 0xf3435f89a90292 0x261415b84a10aa2 0x402280510d7e) (w 0xc00380270086 0xb4008404d8042 0x21dc5e68ad50326 0xc2c02682690626)) (q (w 0x140a186610086 0x9c0228051011a 0x840018001000e 0x12b42cb82e2805b) (w 0x1b64587885909ce 0xc0038c07042a 0x15ba026c08d0002 0x12c426884e7045e)))))) (q (q (q (q (q (w 0xc02680cd0626 0x51c4e087010e4e 0xc2026c853000e 0x2c4026808d000a) (w 0x4028802d0922 0x1c01380450006 0x26cc2f940318042 0x3340bd83130962)) (q (w 0x214c02680370062 0x14401684910162 0x40018017008a 0x1c01381471382) (w 0xfc4572402d8042 0x11bc25984670af6 0x10a40a784ad0dc2 0x49404a807d062a))) (q (q (w 0x1f1c01e83cd0086 0x1ad4360862510b6 0x39c35f89850292 0xc5403a4031809e) (w 0xcb40a486c10ac6 0x26141e68b3d024a 0x108c23381270d7e 0x49421484ad08de)) (q (w 0x52435a83cd0086 0xc402780e7007b 0x261415b802d0a16 0x400380270d7e) (w 0x73a021c0210006 0x8b4252863f161e 0x5542564045802e 0x10cc00c405788b6)))) (q (q (q (w 0xa442158ca51006 0x47402b88590052 0x5c0228011187e 0x1c0439981470942) (w 0x50c33b81490c4a 0x142c018804f01ce 0x1afc4c282b7005a 0xc0008007004e)) (q (w 0x20640b580b10922 0x216200cc0210086 0x2c3c29584a30bfe 0x10a4256811f08de) (w 0x1b0400c80f7140a 0xc402780e70292 0x261415b802d0a16 0x400380270d7e))) (q (q (w 0x8402184910006 0x116c07d860e8033 0x1160008003002e 0x12b411b81790049) (w 0x10ac2148a8f0176 0x216401482910b2e 0x19dc3808727028e 0x1ee440c80e70286)) (q (w 0x11407b8008804b 0x6442a802508b6 0xc402184910162 0x400180170a16) (w 0x8435f8985056e 0xb40278007004e 0x261415b803c8033 0x1c01380510d7e))))) (q (q (q (q (w 0x5fa014c0030002 0x11425680cd1666 0x13401b802508b6 0xa424880b110a6) (w 0x13c073801900a2 0x40018017005a 0x1c01381471382 0x1465140198042)) (q (w 0x8ac2b64025800e 0xb611480768053 0x2c1b680eb1249 0x8a461d867b1212) (w 0x10ea018c019034e 0x640e5800b01d6 0x248201bc017117e 0x9a01ec0810452))) (q (q (w 0x1b82021c0070322 0x12bc25b800d026a 0xc4c2748a6d0d42 0x204440488130116) (w 0x9c0008019100e 0x2a006c021000e 0x1400c80eb007a 0x1405f403d8042)) (q (w 0x12b2022c0190042 0x11bc64c8925020e 0x24fc49381e10466 0xb4435f82210372) (w 0x18c3aa805b025a 0xc00b80310162 0x6401080150002 0xc60fe80b302ea)))) (q (q (q (w 0xf642f982a3026d 0x6400b80250062 0x13140bb40258042 0x44c1688605001e) (w 0x6429080950082 0x52436086250006 0x1c01381430d1e 0x3e01080010c9e)) (q (w 0x2082018c9311005 0x254007811300ca 0x193c1948adf0062 0xc23784a7161e) (w 0x26a449f80150026 0x1b0431286bf124e 0x9c00c804f0292 0x3e0108001000e))) (q (q (w 0x93c05b80c116c5 0x19c20a83c5007e 0x400184ad0852 0x9c01080190026) (w 0x39c007803f800e 0x9c02781490d82 0x1484029400f800e 0x2c3c32783290062)) (q (w 0x116c2568a5308de 0x24fc4d48927001e 0x5c02780e70d7e 0x4c00380270006) (w 0x6401080150002 0x15b40f783b0801f 0x12b4276854b00de 0xc00b8adf161e)))))))) (q (q (q (q (q (q (w 0x13601080190026 0x30fc666803b038d 0x2fba01dc0210032 0x2b8c235824710da) (w 0xec0ae80e500a3 0x2c3c32783290062 0x1c013846f094e 0x24fc00c80150026)) (q (w 0x52431286bf124e 0x40a186610c5a 0x94008807f0042 0x253c1024053801e) (w 0x1cf42718193040e 0x13402984ad13ce 0x1c03f81430cc2 0x5402180050006))) (q (q (w 0x9400880190042 0x4dc00f4025801e 0xf642f982a3095a 0x5c007802508b6) (w 0x8400080030032 0x9629581ae801f 0x224c43f8a6d1119 0x9c0108001189a)) (q (w 0x33bc0584043800e 0xd2c0ea80330a4a 0x8400180170a06 0xcc3028092809b) (w 0x140c026834b0a56 0x16e40b184af0086 0x121c5878253001a 0xc00b846f094e)))) (q (q (q (w 0x24fc00c8013004e 0x52436088f70d7e 0x270438087270e16 0x141938001028e) (w 0x142c010800f000e 0xc29e89c6801b 0x5c010845909da 0x2140878036809b)) (q (w 0xec41ae81ef1346 0x142a2806f0712 0x8400184ad09da 0x64009800d002e) (w 0x330c54b8808801b 0x1cbc37780b1069a 0x1c01380210006 0x1d8c132876a80a7))) (q (q (w 0x9c04987e302ea 0x140c1a54057800e 0x12bc02980570066 0x121c58785b902c6) (w 0xc00b846f094e 0x1afc49f80190026 0x51c4e0814911ee 0x1c00283270002)) (q (w 0x3c00680110042 0xd740f788e880a7 0xc2a283890762 0x12bc02b806b0042) (w 0x13b402680670172 0x5c0068053095a 0x23dc00c80130006 0x3c0a389c10292))))) (q (q (q (q (w 0x3601080050002 0x400c84870331 0x19c05c404d8042 0x64029c04d095a) (w 0x16601080010006 0x4c02c800d0975 0x1d52006c00f0032 0x6e0ba801b0d16)) (q (w 0x1ffc025c04b05b1 0x2c4031801b103a 0x1afc49f8219045a 0x50c34781490c4a) (w 0x2f4006804f01ce 0x1c01381471382 0x2c3c194846f001e 0x8400c80130002))) (q (q (w 0x3c010800300da 0xb402b401b801a 0x23dc02684af0036 0x3c0a389c10292) (w 0x6e00c8013001a 0x16e4288ccd1011 0x67410e82f11989 0x1fc61f805500b6)) (q (w 0x156003802701ce 0xf1443e82910111 0x10a415682d907aa 0x154008801b095a) (w 0x52436086250006 0x39c00781430cee 0x8400c800d009e 0xfa00dc007004e)))) (q (q (q (w 0x39c00d84bb009a 0x524360800d009e 0x640098007004e 0x31c098400d801e) (w 0x24401b827b0326 0x6e00c8195095e 0x337426e802f0399 0xa7c08f8993069a)) (q (w 0x29c403f809101f2 0x9c001801b0022 0x64003845b0026 0x139c15183d9000a) (w 0x6e00b80210be6 0x40148025008d 0x116c256846f0032 0x5c1ec85950006))) (q (q (w 0xac43aa40258042 0xb4c0ba87650eda 0x1f8c13c821700e2 0xf408c81d30162) (w 0x9428283490016 0x116c256846f000e 0x3ac2f980050006 0x400d84bb025e)) (q (w 0x5c1518021001e 0xc2005c019001a 0x249c312864f0076 0x140435f8149127e) (w 0x6c414080d5161e 0x4c00d800b0022 0x11bc00c800f0002 0x14001845b095a)))))) (q (q (q (q (q (w 0x5c15180210be6 0x2a5c3aa4005801a 0x2c4049834d02ea 0x1dc129802d056a) (w 0x116c256846f004e 0x24fc0018017001a 0x15400888f70d7e 0x18940a18677009e)) (q (w 0x8400380050292 0xb44025400b801e 0x131401480310082 0x165406b81af0a56) (w 0x2c25d864f04ea 0x11bc02a80bd0022 0xca4013804f01ce 0x3422d84ad161e))) (q (q (w 0x640098003002e 0x189435f8927127e 0x27040a186770292 0x3c0038005028e) (w 0x2c2002c0210002 0x8c052876b015a 0x6a403c8073071e 0x12408e88fb0402)) (q (w 0x12b42148121062a 0xaac0018adf161e 0x13c35f893f01ce 0x640098005008a) (w 0x2e00380270042 0x122006ca5500a1 0x2c4290800d023a 0x26a449f801501ce)))) (q (q (q (w 0x13c0a486250d7e 0x640098005008a 0xca400380270042 0x122c587854f05ea) (w 0x14009800108de 0x3600c8021002a 0x12439e88d311f5 0x12b421481210616)) (q (w 0x13c001800b001a 0x640098005008a 0x2e00380270042 0x22aa007c21b10e5) (w 0x74099401b8256 0x12bc007801b10a6 0xc541e280af020a 0x4845cc8365061a))) (q (q (w 0x5c21484ed08a6 0x1c9c0a486c1002a 0x6401080010e02 0xb1a007c007004e) (w 0x19844c481c1012e 0x840018adf0286 0xd468740158032 0x5401980210006)) (q (w 0x47400784ad161e 0x4403f8099187e 0x50400180170016 0x52431280e70556) (w 0x4c0028045009e 0x1c01380210032 0x23dc4e080568017 0xb40058149028e))))) (q (q (q (q (w 0x1140eb84af0056 0x2c00280190026 0x3c25d8052801f 0x8400980010006) (w 0xba007c00b0032 0xc4c174820108ca 0x13c07380b10262 0x640098005008a)) (q (w 0x5603f8007004e 0x207c43c82c502ed 0x10c4c7887d10d6 0x1a3c33b89c1023a) (w 0x50c0a38201124e 0x1fc04c800b0d7e 0x9c073800f0022 0x14022804f000e))) (q (q (w 0xca425780190026 0x12b42378b0f0012 0x4400a899b0006 0x4c002800b001e) (w 0xab2004c0190042 0xc5443588510036 0x4841ea86c1061a 0x9c07381490402)) (q (w 0x10a42768365000e 0x1fc04c80170012 0x13c003802701ce 0x640098005008a) (w 0x2c00780110042 0x4c00580590976 0x24445140098032 0x13fc00885d5187e)))) (q (q (q (w 0x5243128b0f001a 0x39c0008a53003e 0x12b40138045009e 0x25c001801708b6) (w 0x140098009000e 0x42005c0190042 0x341c17e810f002a 0x260c5b28039056a)) (q (w 0x12b400c8013000a 0xc00b800908b6 0xe5a006c00b0042 0xbac06b8c4d06f6) (w 0x9c40c9831f05a6 0x249c47b8677021a 0x5240a185950466 0x12ec13a82770d7e))) (q (w 0x39c000800b001a 0x11bc0138045009e 0xc00b845b095a 0x4c0048007012e) (w 0xc8021000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨⟨Z329,Z4158,Z329,Z329⟩,(R (R Z1392 u95 95) u123 123),Z2351,Z3594⟩,⟨(R u16 Z572 16),(R u34 (R Z1729 u2 2) 34),Z2690,Z3809⟩,⟨(R u16 Z794 16),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4074 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,(R u111 Z2207 111),Z3333⟩,⟨(R Z404 u80 80),Z1415,Z2435,Z3668⟩,⟨(R u15 Z622 15),(R (R Z1793 u97 97) u103 103),(R (R Z2747 u119 119) u125 125),Z3848⟩,⟨Z938,(R u39 Z2017 39),Z2977,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1256,Z2252,Z3491⟩,⟨(R u65 Z449 65),Z1490,(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨Z671,(R u98 Z1837 98),Z2787,Z3882⟩,⟨Z1023,(R Z2061 u103 103),Z3087,Z4009⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4136,(R u86 Z276 86),(R u86 Z276 86)⟩,Z1341,Z2275,Z3543⟩,⟨(R u15 Z525 15),(R u86 Z1535 86),(R (R Z2642 u119 119) u123 123),Z3773⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2897,Z3910⟩,⟨Z1065,(R (R Z2112 u97 97) u109 109),Z3194,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4059,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2166,(R u63 Z3270 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4162,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1397,Z2369,Z3602⟩,⟨Z605,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2699 u84 84) u114 114),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,Z2958,Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4078 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u86 Z1211 86),Z2223,Z3341⟩,⟨(R u1 Z420 1),(R (R (R Z1446 u84 84) u90 90) u96 96),(R u111 Z2463 111),Z3682⟩,⟨(R u15 Z632 15),Z1799,(R (R Z2752 u119 119) u125 125),Z3860⟩,⟨Z962,(R u39 Z2021 39),Z2991,Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,Z2256,Z3498⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2594,Z3737⟩,⟨Z704,(R u98 Z1841 98),(R u86 Z2794 86),Z3886⟩,⟨Z1043,Z2067,(R Z3094 u59 59),Z4017⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4140,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1355,(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z536,Z1617,Z2652,Z3787⟩,⟨(R u16 (R u15 Z779 15) 16),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3915⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2119 34),(R Z3199 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2185,(R u63 Z3274 63)⟩,⟨⟨Z386,Z4166,Z386,Z386⟩,Z1401,Z2375,Z3620⟩,⟨(R Z612 u80 80),Z1754,Z2719,Z3830⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2962 u123 123),Z3943⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,(R (R Z1233 u84 84) u96 96),Z2230,Z3462⟩,⟨(R u1 Z426 1),Z1455,Z2499,Z3688⟩,⟨Z638,(R u34 Z1810 34),Z2761,Z3868⟩,⟨(R (R Z966 u81 81) u84 84),Z2053,Z3003,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4127 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1285 u81 81) u90 90),Z2261,Z3521⟩,⟨(R (R Z509 u66 66) u90 90),Z1504,(R (R Z2615 u55 55) u59 59),Z3742⟩,⟨(R Z718 u80 80),(R u39 Z1855 39),Z2859,Z3900⟩,⟨(R u86 Z1051 86),Z2080,Z3113,Z4023⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3575⟩,⟨Z547,(R u16 Z1623 16),Z2656,Z3795⟩,⟨(R u16 (R u15 Z783 15) 16),(R u34 Z1922 34),Z2912,Z3920⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2131 34),Z3221,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4069 u96 96) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨(R Z400 u80 80),Z1407,(R Z2379 u109 109),Z3639⟩,⟨(R Z616 u80 80),Z1770,(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨Z926,Z2011,Z2968,Z3947⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1242,Z2235,Z3467⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),Z2525,Z3716⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1827 98),(R Z2779 u22 22),Z3877⟩,⟨(R u18 Z974 18),Z2057,(R (R Z3017 u90 90) u114 114),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4131 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),Z2267,Z3538⟩,⟨(R u15 Z519 15),Z1516,Z2624,Z3759⟩,⟨Z722,Z1872,(R Z2880 u55 55),Z3904⟩,⟨(R u86 Z1058 86),Z2093,(R (R Z3120 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4154,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1381,Z2335,Z3582⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1666 1) 34),Z2673,Z3803⟩,⟨(R u16 (R u15 Z787 15) 16),(R u98 Z1937 98),Z2932,(R Z3925 u96 96)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4055 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3267 63)⟩,⟨⟨Z332,Z4159,Z332,Z332⟩,(R (R Z1393 u95 95) u123 123),Z2355,Z3595⟩,⟨(R u16 Z584 16),(R u98 Z1735 98),(R (R Z2695 u84 84) u114 114),Z3813⟩,⟨(R u16 Z796 16),(R u98 Z1948 98),Z2946,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4075 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R u111 Z2209 111),Z3335⟩,⟨(R Z405 u80 80),Z1430,(R u16 Z2448 16),Z3670⟩,⟨Z628,(R (R Z1794 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),Z3849⟩,⟨Z941,(R u39 Z2018 39),Z2978,Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4119,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1259,Z2253,Z3493⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3725⟩,⟨(R u16 Z687 16),(R u98 Z1838 98),(R u86 Z2788 86),Z3883⟩,⟨Z1037,(R Z2062 u103 103),Z3091,Z4011⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4137,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1343,Z2281,Z3546⟩,⟨(R u15 Z529 15),Z1536,(R (R Z2645 u119 119) u123 123),Z3774⟩,⟨(R u15 Z735 15),(R (R (R Z1904 u97 97) u103 103) u109 109),Z2898,Z3912⟩,⟨Z1069,(R (R Z2115 u97 97) u109 109),Z3195,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4060,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1161,Z2170,(R u63 Z3271 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4163,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1398,Z2370,Z3613⟩,⟨Z606,Z1746,Z2700,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),(R (R Z2959 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 Z1212 86),Z2226,Z3375⟩,⟨(R u1 Z421 1),Z1447,(R u111 Z2466 111),Z3683⟩,⟨(R u15 Z633 15),(R u34 Z1800 34),Z2753,Z3861⟩,⟨Z963,Z2037,Z2992,Z3959⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1277,Z2257,Z3500⟩,⟨Z489,Z1500,Z2597,Z3738⟩,⟨Z706,Z1850,(R u86 Z2795 86),Z3895⟩,⟨(R Z1044 u22 22),Z2070,(R Z3096 u59 59),Z4018⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z541,(R u16 Z1618 16),Z2653,Z3789⟩,⟨(R u16 (R u15 Z780 15) 16),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3916⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2122 34),(R Z3200 u61 61),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨⟨Z392,Z4167,Z392,Z392⟩,Z1402,(R Z2376 u109 109),Z3632⟩,⟨(R Z613 u80 80),(R u39 Z1763 39),(R (R Z2721 u55 55) u61 61),Z3831⟩,⟨Z917,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1235,Z2231,Z3463⟩,⟨(R u65 Z434 65),Z1464,Z2511,Z3689⟩,⟨Z643,(R u34 Z1811 34),Z2767,Z3873⟩,⟨(R (R Z967 u81 81) u84 84),Z2054,(R (R Z3013 u90 90) u114 114),Z3985⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4128 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1286 u81 81) u90 90),Z2262,Z3524⟩,⟨(R (R Z510 u66 66) u90 90),Z1507,(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R Z719 u80 80),(R u39 Z1866 39),Z2871,Z3901⟩,⟨(R u86 Z1052 86),Z2083,Z3117,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4149,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1369,Z2331,Z3577⟩,⟨Z548,(R u16 Z1625 16),Z2664,Z3799⟩,⟨(R u16 (R u15 Z784 15) 16),Z1929,Z2920,Z3922⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 Z2134 34),Z3222,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4070 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,(R u111 Z2197 111),Z3325⟩,⟨(R Z401 u80 80),Z1412,(R Z2380 u109 109),Z3641⟩,⟨(R Z617 u80 80),Z1780,Z2732,Z3840⟩,⟨Z934,(R u39 Z2013 39),Z2969,Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4114 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1247,Z2240,Z3475⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1828 98),Z2781,Z3879⟩,⟨(R u18 Z981 18),(R Z2058 u103 103),Z3071,Z3999⟩⟩,⟨⟨⟨Z244,(R Z4132 u109 109),Z244,Z244⟩,(R u18 Z1299 18),Z2268,Z3539⟩,⟨Z521,Z1519,Z2630,Z3762⟩,⟨(R Z723 u80 80),Z1877,(R Z2881 u55 55),Z3907⟩,⟨(R u86 Z1059 86),Z2094,(R (R Z3122 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4155,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3589⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1668 1) 34),Z2678,Z3805⟩,⟨(R u16 Z789 16),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3929⟩,⟨(R u86 Z1126 86),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3268 63)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4160,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1394,Z2367,Z3596⟩,⟨Z600,(R u98 Z1736 98),(R (R Z2696 u84 84) u114 114),Z3816⟩,⟨(R u16 Z797 16),(R u98 Z1949 98),Z2947,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R u111 Z2214 111),Z3337⟩,⟨Z406,(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z2456 u47 47),Z3677⟩,⟨(R u15 Z630 15),(R (R Z1795 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨Z960,(R u39 Z2019 39),Z2989,Z3956⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4120,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,Z2254,Z3495⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨Z702,(R u98 Z1839 98),(R u86 Z2789 86),Z3884⟩,⟨Z1038,Z2064,(R Z3092 u59 59),Z4013⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,Z1344,Z2294,Z3550⟩,⟨(R u15 Z530 15),(R u86 Z1546 86),(R (R Z2646 u119 119) u123 123),Z3784⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1905,Z2901,Z3913⟩,⟨(R Z1075 u81 81),(R (R Z2116 u97 97) u109 109),Z3197,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,Z1167,Z2172,(R u63 Z3272 63)⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,Z1399,Z2371,Z3614⟩,⟨Z607,(R u39 Z1751 39),Z2707,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1962 39),(R (R Z2960 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z139,(R Z4083 u109 109),Z139,Z139⟩,Z1218,Z2227,Z3424⟩,⟨(R u1 Z423 1),Z1452,(R (R Z2487 u80 80) u128 128),Z3684⟩,⟨(R u15 Z634 15),(R u34 Z1801 34),Z2755,Z3863⟩,⟨(R (R Z964 u81 81) u84 84),Z2051,Z2994,Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4124 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1280,Z2258,Z3505⟩,⟨Z492,Z1501,Z2598,Z3739⟩,⟨Z715,Z1852,(R u86 Z2799 86),Z3896⟩,⟨(R Z1046 u22 22),Z2076,Z3111,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4143,(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨Z542,(R u16 Z1620 16),Z2654,Z3791⟩,⟨(R u16 (R u15 Z781 15) 16),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z3917⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),(R Z3201 u61 61),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4065 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨Z395,Z1403,(R Z2377 u109 109),Z3633⟩,⟨(R Z614 u80 80),(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3832⟩,⟨Z922,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2965,Z3945⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4097,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1236,Z2232,Z3464⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u61 61),Z2512,Z3697⟩,⟨Z650,(R u34 Z1813 34),(R Z2776 u22 22),Z3874⟩,⟨(R u18 Z971 18),Z2055,(R (R Z3015 u90 90) u114 114),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4129 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1290 18),Z2265,Z3525⟩,⟨Z512,Z1510,(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R Z720 u80 80),(R u39 Z1867 39),Z2872,Z3902⟩,⟨(R u86 Z1053 86),Z2086,(R (R Z3118 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4151,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1370,Z2332,Z3578⟩,⟨Z554,(R Z1628 u31 31),Z2665,Z3800⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z1932 98),Z2921,Z3923⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4071 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u111 Z2201 111),Z3327⟩,⟨Z402,Z1413,(R u127 (R u111 Z2414 111) 127),Z3649⟩,⟨Z618,Z1781,Z2733,Z3841⟩,⟨Z935,(R u39 Z2014 39),Z2971,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,Z2249,Z3488⟩,⟨(R u65 Z446 65),Z1478,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3719⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1829 98),Z2782,Z3880⟩,⟨(R u18 Z983 18),(R Z2059 u103 103),Z3085,Z4005⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),Z4133,(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,(R u18 Z1303 18),Z2269,Z3540⟩,⟨Z522,(R Z1525 u22 22),Z2636,Z3763⟩,⟨(R u16 (R u15 Z725 15) 16),Z1888,(R Z2883 u55 55),(R Z3908 u109 109)⟩,⟨Z1063,Z2100,Z3177,Z4030⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4156,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3591⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2679,Z3806⟩,⟨(R u16 Z790 16),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),(R Z3930 u109 109)⟩,⟨Z1129,(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4161,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1395,Z2368,Z3598⟩,⟨Z601,(R u98 Z1739 98),(R (R Z2697 u84 84) u114 114),Z3817⟩,⟨(R u16 Z803 16),(R u98 Z1950 98),Z2948,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1203 u22 22),(R Z2220 u123 123),Z3339⟩,⟨(R u1 Z417 1),(R (R (R Z1442 u84 84) u90 90) u96 96),(R u111 Z2462 111),Z3680⟩,⟨(R u15 Z631 15),(R (R Z1798 u97 97) u103 103),(R Z2751 u125 125),Z3858⟩,⟨Z961,(R u39 Z2020 39),Z2990,Z3957⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4121,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1273,Z2255,Z3496⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨Z703,(R u98 Z1840 98),Z2793,Z3885⟩,⟨Z1039,Z2065,(R Z3093 u59 59),Z4015⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4139,(R u86 Z283 86),(R u86 Z283 86)⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨(R u15 Z531 15),(R (R Z1549 u90 90) u96 96),Z2647,Z3786⟩,⟨(R u16 (R u15 Z778 15) 16),(R u34 Z1906 34),Z2904,Z3914⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2117,(R Z3198 u61 61),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2174,(R u63 Z3273 63)⟩,⟨⟨Z383,Z4165,Z383,Z383⟩,Z1400,Z2374,Z3619⟩,⟨Z611,(R u39 Z1752 39),Z2710,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,(R u86 Z1224 86),Z2229,Z3445⟩,⟨(R u1 Z424 1),Z1453,Z2488,Z3686⟩,⟨Z637,(R u34 Z1802 34),Z2756,Z3866⟩,⟨(R (R Z965 u81 81) u84 84),Z2052,Z2997,Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4125 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1282 u81 81) u90 90),Z2259,Z3506⟩,⟨Z498,Z1503,Z2610,Z3741⟩,⟨Z716,(R u39 Z1854 39),(R Z2800 u114 114),Z3898⟩,⟨(R Z1048 u22 22),Z2077,Z3112,Z4020⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4145,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3574⟩,⟨Z546,(R u16 Z1622 16),Z2655,Z3792⟩,⟨(R u16 (R u15 Z782 15) 16),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3918⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2128 34),Z3220,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4068 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3319⟩,⟨Z398,Z1404,(R Z2378 u109 109),Z3635⟩,⟨Z615,(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z924,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2966,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4099,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1239,Z2233,Z3465⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),Z2513,Z3706⟩,⟨Z652,(R u98 Z1826 98),(R Z2778 u22 22),Z3875⟩,⟨(R u18 Z972 18),Z2056,(R (R Z3016 u90 90) u114 114),Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4130 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),Z2266,Z3536⟩,⟨(R u15 Z518 15),Z1513,(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R Z721 u80 80),(R u39 Z1868 39),Z2878,(R Z3903 u96 96)⟩,⟨(R u86 Z1057 86),Z2088,(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4153,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1375,Z2333,Z3579⟩,⟨Z558,(R u34 (R u1 Z1663 1) 34),Z2671,Z3801⟩,⟨(R u16 (R u15 Z786 15) 16),(R u98 Z1936 98),Z2922,Z3924⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4073 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u111 Z2203 111),Z3328⟩,⟨(R Z403 u80 80),Z1414,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3651⟩,⟨(R u15 Z621 15),Z1792,Z2736,Z3842⟩,⟨Z936,(R u39 Z2016 39),Z2972,Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,Z2250,Z3489⟩,⟨(R u65 Z447 65),Z1479,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3721⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),(R u86 Z2783 86),Z3881⟩,⟨(R u18 Z985 18),(R Z2060 u103 103),Z3086,Z4007⟩⟩,⟨⟨⟨Z275,Z4135,Z275,Z275⟩,(R u18 Z1306 18),Z2271,Z3542⟩,⟨(R u15 Z524 15),(R u86 Z1534 86),(R (R Z2641 u119 119) u123 123),Z3765⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R (R Z1899 u97 97) u103 103) u109 109),(R Z2884 u55 55),Z3909⟩,⟨Z1064,Z2106,Z3191,Z4031⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z4157,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R Z1391 u123 123),Z2345,Z3593⟩,⟨(R u16 Z571 16),(R u34 Z1719 34),Z2681,Z3808⟩,⟨(R u16 Z791 16),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3931⟩,⟨Z1135,(R u98 Z2157 98),(R u63 Z3265 63),(R Z4050 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
