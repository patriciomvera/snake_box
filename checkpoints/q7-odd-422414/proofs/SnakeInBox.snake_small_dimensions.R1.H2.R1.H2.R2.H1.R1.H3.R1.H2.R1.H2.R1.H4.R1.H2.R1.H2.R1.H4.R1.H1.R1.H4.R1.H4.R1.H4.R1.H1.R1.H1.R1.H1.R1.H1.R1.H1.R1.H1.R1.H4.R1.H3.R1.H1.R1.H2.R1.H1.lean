import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2498365 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458467762266) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550824083) (lf 8265118743802991411352) (lf 3391763)) (node (lf 792713258540826760) (lf 1423205656064000028) (lf 15101321431) (lf 3162451)) (node (lf 32437539397643) (lf 129207314784459) (lf 1630362445917470794) (lf 3506553)) (node (lf 127005875298439) (lf 1744981) (lf 13724918087124272316500) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 1499191) (lf 122610245066955) (lf 3309867)) (node (lf 14161207443) (lf 12617973936) (lf 123709958095056) (lf 3244381)) (node (lf 120409073868939) (lf 14832771277) (lf 1941613) (lf 9663963152)) (node (lf 58827831861259) (lf 1761367) (lf 66528305946681) (lf 126455514972206))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 66524279136281) (lf 68725718605853) (lf 3506487)) (node (lf 5838659603) (lf 5839052807) (lf 1892455) (lf 3228009)) (node (lf 990895282651824268) (lf 6510223433) (lf 131407344877742) (lf 95667712540696)) (node (lf 1433647) (lf 999917878962176150) (lf 68726792364093) (lf 136351656640566))) (node (node (lf 3154255887) (lf 32439015923739) (lf 139103053766861) (lf 3195205)) (node (lf 1253401) (lf 15638012103) (lf 1071983720075411622) (lf 3482023)) (node (lf 352291) (lf 63227757748243) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 62125695688745) (lf 123709622509781) (lf 8658034801) (lf 15435874371)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 133602945163411) (lf 51133398278219) (lf 3473695)) (node (lf 936845489248239752) (lf 12685107357) (lf 53332555800657) (lf 3359063)) (node (lf 3959644171) (lf 128656552321162) (lf 131407546245347) (lf 3391869)) (node (lf 3825541159) (lf 6241853525) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 84122371432583) (lf 15435956326) (lf 84122371432583) (lf 84122371432583)) (lf 1396146674501828646) (lf 999920078253867162) (lf 3440943)) (node (lf 7748434236364146507923) (lf 811075) (lf 63229100089443) (lf 3490145)) (node (lf 1286173) (lf 14832738445) (lf 68726792478797) (lf 117657408552976)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 13872528070710125068344) (lf 136351119769646))) (node (node (lf 11476787339) (lf 12416639129) (lf 53332555702301) (lf 3391803)) (node (lf 5838921751) (lf 118210990497927) (lf 1612345848116297766) (lf 3391851)) (node (lf 1812127759) (lf 62128917192781) (lf 70926084186193) (lf 117657945423896)) (node (lf 1360113478899417126) (lf 1777753) (lf 14020102025498287898684) (lf 119859250413626))) (node (node (lf 122887) (lf 1414162721943142426) (lf 123709890928797) (lf 3342661)) (node (lf 101715094462613) (lf 15638143177) (lf 62129454243881) (lf 3391859)) (node (lf 1368103) (lf 102158438020455122562727954) (lf 134706483585203) (lf 119857237147676)) (node (lf 11215841098488869093392) (lf 136904298930391) (lf 3187075) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 1466517) (lf 1558296054712647754) (lf 3178789)) (node (lf 5570224147) (lf 2072765) (lf 12987084341976316444752) (lf 3490135)) (node (lf 50031738707979) (lf 7315497035) (lf 130307900137643) (lf 3383707)) (node (lf 7046897705) (lf 14832804051) (lf 16443662549) (lf 16912449571))) (node (node (node (lf 109961364447366) (lf 15704391786) (lf 109961364447366) (lf 109961364447366)) (lf 101717107859607) (lf 1810525) (lf 3309873)) (node (lf 14295441557) (lf 1745097) (lf 133606435250403) (lf 3309923)) (node (lf 121506572230797) (lf 5033746447) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 128654538793098) (lf 122610110882003) (lf 136904835801273) (lf 117659958689846))) (node (node (lf 7453250302387237781643) (lf 1515673) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 118207768879239) (lf 1646665) (lf 131407277777095) (lf 3178861)) (node (lf 794653) (lf 123709085524113) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 131403519221931) (lf 53332287348809) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 1187857) (lf 103366643826842) (lf 139103053717661) (lf 3244363)) (node (lf 972861642219094152) (lf 1663051) (lf 66528037642281) (lf 3277173)) (node (lf 30239724199943) (lf 133605361377491) (lf 134156727763122) (lf 128653330300956)) (node (lf 32439284424723) (lf 136903762043033) (lf 3326211) (lf 126458199326806)))) (node (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 2007225) (lf 122610379350227) (lf 3309861)) (node (lf 82814444134824463330082835) (lf 12617973936) (lf 123709890961617) (lf 3440987)) (node (lf 102814874558603) (lf 100344827939109294114947084) (lf 1071986469458690218) (lf 3506559)) (node (lf 58827831877675) (lf 14564368533) (lf 1135043461982863572) (lf 117659421818926))) (node (node (node (lf 5033287691) (lf 16241279088) (lf 5033287691) (lf 5033287691)) (lf 101167352037526) (lf 53332555816989) (lf 3309875)) (node (lf 5838675991) (lf 5839069255) (lf 827491) (lf 3457383)) (node (lf 990878240020267148) (lf 183623408467982) (lf 16913375436) (lf 136349106503696)) (node (lf 7315234859) (lf 122609976631495) (lf 136904768684216) (lf 126456051843126))) (node (node (lf 112160656171146) (lf 1531963) (lf 139103322218715) (lf 3326269)) (node (lf 963853893275631750) (lf 7047094345) (lf 1071984270166999238) (lf 3375473)) (node (lf 1946361873) (lf 63227757764691) (lf 64329148424243) (lf 136349643374616)) (node (lf 1071952929991475342) (lf 66526426882073) (lf 1949918) (lf 138550948364346))) (node (node (lf 97316511015049) (lf 68723570860077) (lf 9298167940976811344028) (lf 3408207)) (node (lf 1269787) (lf 6107521035) (lf 15638249672) (lf 3375481)) (node (lf 88858040197222780681601030) (lf 1089990970954121427) (lf 68727597867123) (lf 138548935098396)) (node (lf 11289920813158002606098) (lf 136904298930377) (lf 3514795) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 16308986035) (lf 9150562459341049888920) (lf 3244315)) (node (lf 936828446616682632) (lf 1548475) (lf 14967070935) (lf 3277139)) (node (lf 50031738724379) (lf 129206375243915) (lf 1630362445917470762) (lf 3187075)) (node (lf 100067236438150) (lf 5973385299) (lf 13724936101522781798484) (lf 14630469667))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 31339772796967) (lf 122610245066907) (lf 3326251)) (node (lf 12013756563) (lf 581699) (lf 123709958062288) (lf 3342685)) (node (lf 837755303000948874) (lf 15906513101) (lf 68727060930667) (lf 95667175669776)) (node (lf 90067113590792198824411146) (lf 48934106587207) (lf 70926620893241) (lf 128654538260526))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 66524279021593) (lf 68725987057749) (lf 3522871)) (node (lf 47832446984211) (lf 6912794631) (lf 57731273482311) (lf 3309929)) (node (lf 221207) (lf 7583965257) (lf 70926084186217) (lf 100065759117336)) (node (lf 26941189349415) (lf 972895731106496662) (lf 14020102025498824900700) (lf 138550679928886))) (node (node (lf 3154239499) (lf 1414163272303001642) (lf 121510733389981) (lf 3227973)) (node (lf 3825410071) (lf 14564335817) (lf 1908841) (lf 3506545)) (node (lf 417827) (lf 63228026183699) (lf 1666395090623021106) (lf 102265050841116)) (node (lf 62125695688721) (lf 136903762043093) (lf 8658034785) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 133603213598867) (lf 51133398278171) (lf 3490079)) (node (lf 1204243) (lf 16980091067) (lf 6510321753) (lf 3408215)) (node (lf 6107127819) (lf 1679437) (lf 131407546245291) (lf 3416479)) (node (lf 7046766631) (lf 7852466261) (lf 16712114419) (lf 917539))) (node (node (node (lf 110510650499207) (lf 133056342933606) (lf 110510650499207) (lf 110510650499207)) (lf 1396146674501828630) (lf 999920078253801626) (lf 3457327)) (node (lf 86321931657363) (lf 696393) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 4093878299) (lf 15906480269) (lf 68726792478765) (lf 119856431841296)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 13872528070709319761976) (lf 138550143057966))) (node (node (lf 11476885643) (lf 12416639129) (lf 68725987057693) (lf 3440955)) (node (lf 100615582834835) (lf 127008023044231) (lf 1612345848116068390) (lf 3457387)) (node (lf 157231907782670) (lf 62128917192777) (lf 70926084153425) (lf 119856968712216)) (node (lf 1360113478899417102) (lf 53332287348821) (lf 139104597410012) (lf 123157785346106))) (node (node (lf 3154239495) (lf 103916399583387) (lf 139103322218701) (lf 3211591)) (node (lf 101715094462601) (lf 14564270217) (lf 66527500755017) (lf 3424627)) (node (lf 30239724216359) (lf 120410953392339) (lf 133605898215603) (lf 123155772080156)) (node (lf 11879702673) (lf 123709622509721) (lf 3195139) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 15033303136) (lf 2617434119) (lf 2617434119)) (lf 2007219) (lf 1558296054712647706) (lf 3195173)) (node (lf 3422773267) (lf 16980091037) (lf 123710025212121) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 6241787981) (lf 131407411962059) (lf 3408255)) (node (lf 1400875) (lf 16443416787) (lf 139104933028053) (lf 100067235512366))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 828762948696850582) (lf 53332555817045) (lf 3326257)) (node (lf 1237015) (lf 1745101) (lf 15705358563) (lf 3342691)) (node (lf 121506572181645) (lf 183623811153990) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 128655344099466) (lf 119311441748167) (lf 136905574121688) (lf 119858981978166))) (node (node (lf 9887652997286160605194) (lf 2039993) (lf 105181121531399715324264476) (lf 3244349)) (node (lf 118209782161559) (lf 5973286983) (lf 131407143526599) (lf 3244397)) (node (lf 204817) (lf 114912656949392) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 1071953480082866342) (lf 66526963769431) (lf 1139544861982818492) (lf 12483166266))) (node (node (lf 3288473615) (lf 103366643761306) (lf 139103053652125) (lf 3342667)) (node (lf 972878684850667668) (lf 6107537483) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 56628540203047) (lf 120410953375891) (lf 1099011914909499570) (lf 10469900316)) (node (lf 63225878470707) (lf 136904298930389) (lf 3350935) (lf 128657222615126)))) (node (node (node (node (lf 11208302727) (lf 15435874405) (lf 11208302727) (lf 11208302727)) (lf 1548437) (lf 122610379350171) (lf 3326245)) (node (lf 10403094675) (lf 1540280) (lf 1013431976714764496) (lf 3473755)) (node (lf 120407060603019) (lf 14027432139) (lf 1071986469458493610) (lf 3539327)) (node (lf 32438747488267) (lf 16443482325) (lf 2039929) (lf 119858445107246))) (node (node (node (lf 2885902347) (lf 16643981424) (lf 2885902347) (lf 2885902347)) (lf 100617260679318) (lf 68725718605909) (lf 3408183)) (node (lf 47830433718279) (lf 6912811079) (lf 860261) (lf 3506535)) (node (lf 990895282651873428) (lf 1712209) (lf 16040943847) (lf 138548129792016)) (node (lf 4094042157) (lf 122609976631447) (lf 2072701) (lf 128655075131446))) (node (node (lf 1171471) (lf 33539064487979) (lf 123709890977949) (lf 3350935)) (node (lf 963870386017198226) (lf 7047159881) (lf 1071984270166999206) (lf 3408241)) (node (lf 6509797401) (lf 63228026200147) (lf 63228563054643) (lf 138548666662936)) (node (lf 1450033) (lf 66526963769429) (lf 8658067577) (lf 14362001475))) (node (node (lf 97316510998665) (lf 68723570860061) (lf 9298167940976811278492) (lf 3440975)) (node (lf 3959660571) (lf 7181262859) (lf 16644907208) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 981902380739747986) (lf 66528306159701) (lf 11677319203)) (node (lf 11289920815357025861650) (lf 123709622395033) (lf 3547567) (lf 138552827412566))))) (node (node (node (node (node (lf 1204359) (lf 14630649946) (lf 1204359) (lf 1204359)) (lf 16308920467) (lf 9150593986187708924056) (lf 3408159)) (node (lf 936845489248256140) (lf 12685107357) (lf 123160269373654) (lf 3293523)) (node (lf 3959644179) (lf 129207314768011) (lf 1630362445917274154) (lf 3219847)) (node (lf 126455515504774) (lf 6241820755) (lf 13724936103172250566740) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 16912449637) (lf 13355901063) (lf 13355901063)) (lf 31339772796951) (lf 120410684874907) (lf 3359023)) (node (lf 14161240211) (lf 614467) (lf 123709823844560) (lf 3318163)) (node (lf 981886983818403986) (lf 14027432077) (lf 62129722712141) (lf 100065222246416)) (node (lf 90068884478223274941366282) (lf 48934106587159) (lf 13872528070710125199448) (lf 11677859886))) (node (node (lf 13624254603) (lf 1405154423445192728) (lf 53332555767837) (lf 3211577)) (node (lf 3691175943) (lf 98531217821732469624815622) (lf 57731273482279) (lf 3342697)) (node (lf 221199) (lf 7584096337) (lf 62129722695761) (lf 102264782405656)) (node (lf 26941189316623) (lf 999917878962077846) (lf 14020102025498824900668) (lf 12482797626))) (node (node (lf 122891) (lf 1414163272303001626) (lf 139103053766813) (lf 3260741)) (node (lf 5972893719) (lf 15638077641) (lf 66528037642343) (lf 3539313)) (node (lf 811043) (lf 102157552558725185994768402) (lf 134706483716307) (lf 10469531676)) (node (lf 62125695672337) (lf 119311441764505) (lf 8657969249) (lf 917571)))) (node (node (node (node (lf 1543626759) (lf 15033213024) (lf 1543626759) (lf 1543626759)) (lf 1515699) (lf 51133398212635) (lf 3522847)) (node (lf 1812127763) (lf 139100906021021) (lf 6510321745) (lf 3424599)) (node (lf 6107389979) (lf 5436448843) (lf 130307900334283) (lf 3473789)) (node (lf 3825606697) (lf 7852499029) (lf 139104664576213) (lf 16241279011))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3506479)) (node (lf 10537345173) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 6241624093) (lf 5436432399) (lf 68727060930637) (lf 123154966773776)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 136905641238745) (lf 102266795671606))) (node (node (lf 13624369291) (lf 16711622839) (lf 68725718556701) (lf 3473723)) (node (lf 118207768879251) (lf 117661167575174) (lf 1612345298024710182) (lf 3506539)) (node (lf 237593) (lf 62128917192721) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 1360113478899384334) (lf 66526426882133) (lf 139104597409980) (lf 12483076154))) (node (node (lf 385039) (lf 102816351084699) (lf 123709890863261) (lf 3342663)) (node (lf 119309428007061) (lf 15638012041) (lf 66527500754985) (lf 3506547)) (node (lf 56628003282983) (lf 133605092925651) (lf 134156727894226) (lf 10469810204)) (node (lf 11879694480) (lf 136903762043081) (lf 3227907) (lf 123159664394326)))) (node (node (node (node (lf 4764917767) (lf 133055940280416) (lf 4764917767) (lf 4764917767)) (lf 1548473) (lf 1558296054712582170) (lf 3227941)) (node (lf 5570256915) (lf 12685090993) (lf 123710025212113) (lf 3359067)) (node (lf 102814874558611) (lf 7315529805) (lf 131407411962027) (lf 3441023)) (node (lf 32438747504683) (lf 14832836821) (lf 16980582645) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 101167352135846) (lf 53332555817037) (lf 3162419)) (node (lf 47830433718291) (lf 14228750536) (lf 16242229475) (lf 3359079)) (node (lf 121508719730829) (lf 183623811153934) (lf 139104127639757) (lf 9664593936)) (node (lf 3288703019) (lf 119311441748119) (lf 136905574121656) (lf 123157516910646))) (node (node (lf 86321394720907) (lf 16711622809) (lf 123709890978005) (lf 3277117)) (node (lf 118209782145171) (lf 7047028807) (lf 131407143526567) (lf 3342701)) (node (lf 794649) (lf 1728595) (lf 1990771) (lf 10201464856)) (node (lf 1071953480082866318) (lf 53332287348761) (lf 3129472) (lf 133053390143546))) (node (node (lf 97316511015053) (lf 102816283967642) (lf 9298167940976811344076) (lf 3490125)) (node (lf 972878684850667656) (lf 7181279307) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 56628003266567) (lf 133605092909203) (lf 133605831098546) (lf 133051376877596)) (node (lf 63225610002451) (lf 123709622493337) (lf 3449251) (lf 14362214486)))) (node (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 2007229) (lf 121510733439179) (lf 3309863)) (node (lf 14161191059) (lf 1540272) (lf 1013431976714764496) (lf 3490139)) (node (lf 120409073885339) (lf 14832738507) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 58827831894059) (lf 14832803989) (lf 66528306077785) (lf 123156980039726))) (node (node (node (lf 5033385995) (lf 16912449648) (lf 5033385995) (lf 5033385995)) (lf 1515577) (lf 51133398294557) (lf 3424567)) (node (lf 47832447000599) (lf 56630687899719) (lf 893029) (lf 3539303)) (node (lf 990895282651873420) (lf 6510223437) (lf 16040943791) (lf 85772107743256)) (node (lf 7315267629) (lf 999917878962176198) (lf 68727329366109) (lf 12214730806))) (node (node (lf 3154255887) (lf 33539064487963) (lf 139103053766869) (lf 3547567)) (node (lf 963870386017198214) (lf 14027399367) (lf 1044962122311188646) (lf 3441009)) (node (lf 1297089471120080912) (lf 63228026216531) (lf 1666395641519816786) (lf 10469269532)) (node (lf 62125695688749) (lf 66526963769417) (lf 8658067569) (lf 14630469699))) (node (node (lf 114910844559501) (lf 68723570745373) (lf 9298154428528259072156) (lf 3457359)) (node (lf 6107144219) (lf 58829979607051) (lf 1925227) (lf 3424633)) (node (lf 127005875364007) (lf 1089988771796639890) (lf 68727329415253) (lf 12214255651)) (node (lf 12550856883) (lf 136904298930329) (lf 3383707) (lf 123159932829786))))) (node (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 133603213631667) (lf 1794139) (lf 3440927)) (node (lf 936845489248256136) (lf 16980091067) (lf 1843297) (lf 3342675)) (node (lf 6107127827) (lf 119860459298954) (lf 1630361895557480490) (lf 3375485)) (node (lf 3288670247) (lf 7852433491) (lf 139104933028083) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 30239992635415) (lf 999920078253867210) (lf 3408175)) (node (lf 14161436819) (lf 680003) (lf 1859683) (lf 3375457)) (node (lf 981886983818403978) (lf 15906611405) (lf 62129722712109) (lf 102264245534736)) (node (lf 102816082649227) (lf 47834326425623) (lf 13872528070710125199416) (lf 133052584837166))) (node (node (lf 10403045515) (lf 1515703) (lf 68725987057741) (lf 3359035)) (node (lf 5838659591) (lf 127008023060679) (lf 1612345848116297798) (lf 3359083)) (node (lf 188431) (lf 7583965201) (lf 62129722695729) (lf 10201096216)) (node (lf 25841409253391) (lf 999917328870719638) (lf 14020102025498824769596) (lf 117660227125306))) (node (node (lf 3154239495) (lf 1414163272302936090) (lf 139103322218709) (lf 3293509)) (node (lf 5973155865) (lf 14027399305) (lf 62129454243913) (lf 3359091)) (node (lf 1315106069726691362) (lf 102158438002440724053245970) (lf 134706483716275) (lf 117658213859356)) (node (lf 62125695639569) (lf 123709622509769) (lf 3162371) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 1548467) (lf 50033349713947) (lf 3277089)) (node (lf 3422740499) (lf 1548445) (lf 6510288977) (lf 3473751)) (node (lf 50031738707987) (lf 6241755211) (lf 130307900334251) (lf 3359103)) (node (lf 7046832169) (lf 14564368595) (lf 16980549875) (lf 16643981347))) (node (node (node (lf 109960827576454) (lf 138553901154406) (lf 109960827576454) (lf 109960827576454)) (lf 1396146124410372118) (lf 999919527894007962) (lf 3522863)) (node (lf 117108525703317) (lf 1679561) (lf 106994141370980030466244642) (lf 3228003)) (node (lf 51131384569877) (lf 5436399631) (lf 68727060930605) (lf 9664503824)) (node (lf 102266259726474) (lf 1540278906820018198) (lf 136905641238713) (lf 12214362166))) (node (node (lf 13624500363) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 100615582834823) (lf 126457260597382) (lf 128108608643271) (lf 3539307)) (node (lf 237585) (lf 123709085556881) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 1360112928808026126) (lf 48934106603545) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 95667109314694) (lf 103366643826858) (lf 139103322218653) (lf 3162443)) (node (lf 828746454143238280) (lf 8560262142083443769480) (lf 66528037642313) (lf 3178869)) (node (lf 56628540153895) (lf 133605361361107) (lf 134156727894194) (lf 126454307012636)) (node (lf 1466419) (lf 119311441666201) (lf 3293443) (lf 14362124374)))) (node (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 1515669) (lf 1558295504352788506) (lf 3260709)) (node (lf 5570453523) (lf 12617973936) (lf 123710025179345) (lf 3391835)) (node (lf 120407060603027) (lf 7315628109) (lf 1071986469458690250) (lf 3473791)) (node (lf 58827026571307) (lf 16443449557) (lf 16712114389) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 101167352135830) (lf 68725987057755) (lf 3277107)) (node (lf 3691192343) (lf 1630279) (lf 16242262243) (lf 3424615)) (node (lf 846763051944411276) (lf 183623811121166) (lf 15906717900) (lf 133050571571216)) (node (lf 4094009387) (lf 122610110881943) (lf 136905573990584) (lf 12214640694))) (node (node (lf 112159850864778) (lf 16711622809) (lf 123709890977997) (lf 3309885)) (node (lf 118209782145159) (lf 5973352521) (lf 127008828350631) (lf 3285391)) (node (lf 794641) (lf 50033618231379) (lf 64329148555347) (lf 133051108442136)) (node (lf 1071953480082833550) (lf 66526426882121) (lf 1958111) (lf 136351925076026))) (node (node (lf 114908697059469) (lf 1548349) (lf 8265136760400524181660) (lf 3359055)) (node (lf 972878684850651272) (lf 7181393995) (lf 136904835915977) (lf 3252619)) (node (lf 56628540137479) (lf 133605361344659) (lf 2007157) (lf 136349911810076)) (node (lf 63225878437907) (lf 136903762026649) (lf 3482023) (lf 133055269191766)))) (node (node (node (node (lf 11208351879) (lf 917605) (lf 11208351879) (lf 11208351879)) (lf 1098981675520901268) (lf 121510733439131) (lf 3326247)) (node (lf 10403111059) (lf 1507504) (lf 123709958095064) (lf 3539291)) (node (lf 120409073868947) (lf 15906480331) (lf 1071985919098699946) (lf 85771570872336)) (node (lf 58827026554891) (lf 16443416725) (lf 66528306077753) (lf 11677769774))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 66524279136297) (lf 68725718605901) (lf 3473719)) (node (lf 3691175955) (lf 6912925767) (lf 958565) (lf 3211625)) (node (lf 8117414155484147122316) (lf 7583965261) (lf 16040911023) (lf 10200834072)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 68727329366077) (lf 133053121708086))) (node (node (lf 139279) (lf 33539064422427) (lf 121510733455517) (lf 3178821)) (node (lf 963870385950048390) (lf 14564270279) (lf 1071984270166769830) (lf 3457393)) (node (lf 319523) (lf 50033618214931) (lf 1666395641519816754) (lf 95667980976156)) (node (lf 26941189333009) (lf 66526963769369) (lf 8658067553) (lf 15033172035))) (node (node (lf 114910844559497) (lf 1423171021246398492) (lf 15101321435) (lf 3490127)) (node (lf 50029725442067) (lf 99740291233316286277107722) (lf 59930565173291) (lf 3449251)) (node (lf 127005338427527) (lf 1089990970819895442) (lf 68727597867093) (lf 12482723875)) (node (lf 16308953267) (lf 9150593986187843240136) (lf 3244301) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c2422c3710779 0xd141994847897a 0xa8c15484c69093 0x57c0b284c89097) (w 0x213e17182b4909b 0x18a2428c7110d69 0x215635b88538dfe 0x215e40784e5102d)) (q (w 0x1d5242cc3df0ea1 0x216e41d881307be 0x21664168859101d 0x1bf242ec0f904e1) (w 0x1bfc36e485f8dfe 0x4343e548618dfa 0x219625884d890c7 0x1892433c3ef0569))) (q (q (w 0x13943d046258e22 0x21ae27285a490d3 0x21b6400810d0f9d 0x21be2fe870f0ba9) (w 0x1c3a438c7110df1 0x175435388738e22 0x131c42886f890eb 0x191a43bc4e510d6)) (q (w 0x17dc35c46478e22 0x1be243dc4cd10f3 0x21f62ea887390e6 0x213a43fc1a904dd) (w 0x1c4436c48818636 0x17542a9870f1107 0x221e2fd860c910b 0x14c433186f70da5)))) (q (q (q (w 0x6a40ec4889855a 0x22360b981c89117 0x1752447c6250db1 0x182c2fc88918e32) (w 0x17542fd871a9127 0x18ac3708608912b 0x226606883c4912f 0x2244dc19d0395)) (q (w 0x1c0c31a489d8416 0x18d60b381f90c22 0x227e0f084f10a9d 0x228616e82e30789) (w 0x2172441c8830d69 0xe3c440485d84ee 0x10ac214849f0942 0x1bdc33148a388fe))) (q (q (w 0x113e22782ad0d42 0x1c1a452c5870ae1 0x1aac35445fd8bfa 0x22a6370867c914f) (w 0x22ae2ea83370e2e 0x19fa456c261045d 0x22c631688af8d56 0x222fac5f50c79)) (q (w 0x22d608b88b38236 0x193a34ac7110d29 0x1c2c32448b78bf2 0x1a7245dc6051173) (w 0x22d43e448b7916e 0x45408c8008917b 0x1c1a45ec8bd117f 0x17cc33448c18d2a))))) (q (q (q (q (w 0x231630d82ad1187 0x190a463c7150ba9 0x119c15a4895912a 0xf9443348c988d6) (w 0x232e2fb862a90cf 0x49609380070249 0x1902093c1ef04c9 0x1bfc34648cd8bf2)) (q (w 0x23463888688919f 0x17ec37248d38df2 0x1b8438b46e58aa6 0x734315c5d50c56) (w 0x235e2fd862e91ab 0x1f02230c4610569 0x23663da87b107a6 0x3da46dc70b0e11))) (q (q (w 0x17e430548dd84ae 0x237e1f885b68bf3 0x186a470c65f0559 0x16da2f9c1670be6) (w 0x12042ec461b8b0e 0x9c4025826e91c7 0x239e0d4851a91cb 0x19da474c8b90c75)) (q (w 0x12c428c48eb8bfa 0x23be388867691db 0x1c2c34b48f18d4e 0x205a47ac68b11e7) (w 0x205a47bc5df0bb6 0x1a3a47cc5e10bca 0x214c31e48fb90f2 0x214e10e85b68c7b)))) (q (q (q (w 0x23f63ad85dd0ea9 0x23fe14d83fd10a5 0x83c11a49018496 0x115c09280509207) (w 0x1bfc33d4051863a 0x240e0be8902920b 0x1ff2483c4e50995 0x1dba484c76b01fa)) (q (w 0x1c62485c7cf01f6 0x178c41d490d8d56 0x1b7a47cc8f91026 0xf4c3d445f78bee) (w 0x11043fe490f8f32 0x14e2488c76b1032 0x1c4436349138646 0x1bae37f86ea8d8f))) (q (q (w 0x17f4373464b8c96 0x83410a82708bfb 0x245631e81ce8dcf 0x184448bc7030bcd) (w 0x67c48cc1670002 0x138c2d3491b832e 0x247e2bd85a8923b 0x73a490c70b0dd1)) (q (w 0xbac0174923833a 0x17a42f38000924b 0x17a646d86da8bcf 0x189a493c5770b89) (w 0x6743d449298e16 0xadc1df492b8fae 0x17ee2fd8650877f 0x1332496c4a70a2d)))))) (q (q (q (q (q (w 0x191c383492f82e6 0x12c026851e8c8f 0x64c29085189263 0x24d644781cc9267) (w 0x1f2a49bc5770b95 0x9dc2e7493983e6 0x7cc2b1493b8aee 0x117622e8460927b)) (q (w 0x1ba2177c4e305dd 0x1b8436544619252 0x174410e85ca8dd3 0x24fe14885ce9253) (w 0x1b224a0c1f304c9 0x250e31d86c98e16 0x98a4a2c5210ba1 0x223c0e549478bf6))) (q (q (w 0x252e0b982289293 0x197c340c7030d01 0x253e381866e929b 0x15424a8c2870b9d) (w 0x148c2e4495383b6 0x234646886d892ab 0x15424abc371085d 0x1bfc35b49598a46)) (q (w 0x257622b82b492b7 0x19da4afc3950569 0xe5c15a487190e2 0xf841f382b492c3) (w 0x25961fc82b492c7 0x16e24b3c3910569 0x25724b4c5b30432 0x1c2c345496b88aa)))) (q (q (q (w 0x25be1ec85a892db 0x16ca4b8c4e30b71 0x1ba4282497389f2 0x25de4a4855092eb) (w 0x25e632688cb0395 0x8ea317c6e50c5d 0x76c14f423b830a 0xa7c10a829c8dcb)) (q (w 0x154a4bec1ed12f7 0x245c32f46dd8dba 0xa6a48bc2ad0002 0x2606106897f841e) (w 0x260e29f853d0965 0x15ba4c2c1f11231 0x25f410789879306 0xa1c142847c9313))) (q (q (w 0x26361c8849e9317 0xc8424f498f8782 0xacc20189918946 0x138c2da4993855e) (w 0x265e1038274932b 0x127a462c8c502cd 0x128a4ccc4a105c6 0xb7c166499b85ca)) (q (w 0x11e4159847a933b 0x11ee35586e288f3 0x15b244cc8671131 0x11642e7499f8736) (w 0x268e2e787aa9343 0x22476c53b11d9 0x15d24d2c0d501ae 0x1c2c30249a7840e))))) (q (q (q (q (w 0x26ae1a784a09353 0x21ce2ea88730b51 0x23cc38949ad8af2 0x17544d8c411135f) (w 0x26d62ef84371367 0x26de17982f9122d 0xf024dcc4b10ad9 0x13418449bb87d2)) (q (w 0x16da4dec429084e 0x9842b149bf842a 0x15dc2d249c18a0e 0x270e26c856d09c6) (w 0xd1419a88f10921 0x2716291850091e3 0x245a4d4c9a90d2d 0xea406089c786ae))) (q (q (w 0xd7c4e349c9875a 0x131c2748178938f 0x1c5c2ea49cb899a 0x1ae44e7c6e1139b) (w 0x1a9430e89cb13a3 0xafc06380010bde 0x271c1d780c105f2 0x131c19b800f09ce)) (q (w 0x1a3435b867d099a 0x1c5438b86ff0dc2 0x274e17982f9057e 0x27561fd83f50569) (w 0x10524b2c3f312c9 0x1a6a4ebc2f701fa 0x1cf2365c6cb0dc2 0x276e38e89d9829e)))) (q (q (q (w 0x145a4eec4370829 0x11ec35449df8a6a 0x15b4109857488f7 0x278e0ff856e93c3) (w 0x12c44f2c5910ad9 0x27a60f7857093cf 0x27ae14d82910a71 0x27aa44ac8950455)) (q (w 0x233434849ed8566 0x2c407948cd8456 0x273c33e40b187ea 0x15c24f8c33913df) (w 0x1e724f9c219041a 0x27a24fac48102aa 0x19042d4822b0aee 0x1a4438886ab0df2))) (q (q (w 0xafc1ec83ad0d12 0x1e8405b89f50f32 0x1e4c3a0824113ce 0x3dc057875e93d3) (w 0x1e74057c25102a2 0xf0c07589ec93eb 0x279c16789e907ca 0x27a424083e513ea)) (q (w 0x37c12880b081d7 0x3ac4f48007090a 0x3ae10685b68163 0x138c2da823d0455) (w 0x1aac32086bb098e 0x1e4c4f4c3ad0d22 0x2f43a049ed83de 0x1e6415f89ed07ee))))))) (q (q (q (q (q (q (w 0x129c07583c907c6 0x1e4c2c4856d0ae2 0x17843d249ed8f42 0x27de0a8875e93eb) (w 0x10b43ce89f988be 0x1ea44fa80b108fe 0x1e92058c9e713da 0x3ac2b849ed8bca)) (q (w 0x15324fdc58907c6 0x9444f549fd868a 0x12043ce81550e82 0x2f44f449ff8566) (w 0xf241fb874113d3 0x16242b881ef01d6 0x1d7a500c7930f42 0x121c0a88485116a))) (q (q (w 0xccc1898414916b 0xd7c501c9c7136e 0xeb41d7806907ae 0x1a4434e8a058296) (w 0x2244355860b0cfe 0x1e7423f879b0192 0xafc50087a9116a 0x1dec3cb89ff0f32)) (q (w 0x1e4c01983810f3e 0x12c28f84a701f2 0x279c3d085d70162 0x1e6415f8a0093ff) (w 0x27fc4fa87a913f6 0x2c4025851f094e 0x2c62eb89e70f42 0xf0a4cbc1ad132d)))) (q (q (q (w 0x5543a080d307ca 0x12043ce80b1059e 0x10b424249ff93ce 0x15c40758965072a) (w 0x28064ff82b30b12 0x12bc4db84eb098d 0x281e2f786a50d62 0x121c504c4070909)) (q (w 0x1e6c4fc842c9417 0x12bc26349f99416 0x281c19c4a0d8d62 0x31c06081470002) (w 0x1adc33e8a05057e 0x1b8430686970d1a 0x1c5c32e870b0dfe 0x43438d87130e2a))) (q (q (w 0x1e7423f879b0baa 0xafc50087a913f2 0x1dec3cb89970f2a 0xe0427e85550f3e) (w 0x1e844ff87990066 0xa6a058c0b113ce 0x5543a04a018526 0x25941fb879d140b)) (q (w 0xacc2c4857101d6 0x131c27287a4940f 0x1c5437f86b7141f 0x281c3d48a118baa) (w 0x12c28f84a7057e 0x175c4ff87990162 0x1e72058c9e70f42 0x3ac4b289ed93da))))) (q (q (q (q (w 0x27d43d485890ae2 0x2c615980b113ff 0x1c2c503c7130ba9 0x171450ac7091427) (w 0x4fe09f875e942f 0x170c2e2844104ee 0x1c3c38887071433 0x1ea43d589f50baa)) (q (w 0x16242c6839f0736 0x14343cd856d0aee 0x2c41828045009a 0x243434840458a42) (w 0x24361d680b18baa 0x1d0405e8a1b857e 0x3ac3d083c907ee 0x15b42b887990962))) (q (q (w 0x9d250ec58913f6 0x287e44e85750a1e 0x28141f280cd0785 0x2424082cf0f3a) (w 0xf5c5014a21808a 0xeb41d7806500d2 0x1a5c346867d0296 0x1c2c37f86e10c1a)) (q (w 0x1c4c38a87170cba 0x1754064810d0e36 0x27e43ce847f0f36 0x1e5c50f8795057e) (w 0x22c1c0879f0ef6 0x1e643d087a90012 0x170c21f89c68c1b 0x1c1c032806907ae)))) (q (q (q (w 0x1c440a583ad075e 0x1aac387860b0d22 0x1e6c06488910baa 0xafc45a879d08fe) (w 0x15c42bb858d0f56 0x1e6430680f90146 0x1dec3cb87a11442 0x11400485210f3e)) (q (w 0x6ba305ca1d0f52 0x175c2ba851f113a 0x22d615989fe8c1b 0xf0e4d282cf0785) (w 0x1aac1ec86910759 0x2cc06588910e82 0x269600482090152 0xafc4d2809f0475))) (q (q (w 0xe7c3d483c30f32 0x8242b883970b12 0x1e8445a860b0f26 0x114004860d0962) (w 0x11428689e4808b 0x826146875e808b 0xa3621b84390f56 0x27aa1e1c4371346)) (q (w 0x27a43c9450d849a 0xfdc3a082bf0a1a 0x129c0f780eb0792 0x27ec2b685710f32) (w 0x14363d082b30b12 0x27aa305c0b301e5 0x18360aa87410496 0xa6a1e1c4310785)))))) (q (q (q (q (q (w 0xa405749a3850a 0x55c3a0872307ca 0x2be240879d02aa 0xf96384870b0e25) (w 0x1124d2ca150b85 0x19a415640af815e 0x38c079874093d3 0x1a2c2d483ad047a)) (q (w 0x170c384870b0df6 0x16341cf87ab086e 0x1e4a37dc577072e 0xeb2306c2b30c1a) (w 0x170c059870912da 0x16343d584370df6 0x32448646fb8aee 0xafc487860d12db))) (q (q (w 0x7fc2b8460d8f32 0x1622c8c59113d7 0xa404184a508d2 0xcec02d805f0e46) (w 0x1d044db83330672 0xf241eb83d906be 0x19fc34883ad075e 0x1e4c06488910d56)) (q (w 0x1e7423f879b0b22 0x2bc3cc82bf0c1a 0x1dec3cb850d0f52 0xc1c082b30f3e) (w 0x22d43d080450016 0x2744263404593ce 0x1762057c4e500b3 0x16462b6850d8a12)))) (q (q (q (w 0x18362a68883098d 0x1a4233fc4e5068a 0x1a40a548838d56 0x17224e8c0c7116b) (w 0x25b21f2c5d507ca 0xe5c24f49e7857e 0x27fe19d833293f3 0x175413485fb0e35)) (q (w 0x2876128829e9407 0x153250fc2cf0779 0x1e94272886b10c2 0x197432148618f42) (w 0x2f412088948c87 0x288e13d875e9443 0xf02512c27b07c9 0x2792513c3bd004a))) (q (q (w 0x14342ba49e58ace 0x164402289e50a1b 0x9ec1324045808a 0x1e941a2886093cb) (w 0xeb4370868e90c3 0x153423d84909453 0xa7a515c34508f7 0x9b40d74a2d847a)) (q (w 0x9ec1378794945f 0xf2424f4a3184ee 0x28d6321822e9467 0x25cc2f289650f39) (w 0x289c50f4a378f4a 0x76c0428722943f 0x2692039c05b00e6 0x1eac2ee856d0aee))))) (q (q (q (q (w 0x28ee10685b49473 0x25cc1e4847b09c6 0x273c36f4a3d8f4a 0x139451fc54d139f) (w 0xd1451e8a418f52 0x1e942ee8a390ace 0x14843d584370f42 0x28e602282b50a6a)) (q (w 0x1534272858b0f51 0x1c2438586db068a 0x28e42b885770b86 0x1e942ee8521086e) (w 0xad429a87ab0f42 0xfa44b946db808a 0x28e61f4849a8e13 0x1bfc34680b90759))) (q (q (w 0x290e3a085d50e2a 0x21aa2c8c2130b21 0x8c0c24a4590fa 0x14320c2c235046e) (w 0xf24252450d8b22 0x434501459192da 0x16443c982070f2a 0x291e0f7851f0326)) (q (w 0x25cc1e483fd1485 0x290c05787a89487 0x177452384a70ace 0x1ae2057c7a10f4a) (w 0x8640c246b99452 0x2bc2b885910f26 0x175c2408799057e 0xc7c36d879d0a1a)))) (q (q (q (w 0x1e942ee8323064e 0xad43d085350f56 0x12c51740af808a 0x131a286c5750a3e) (w 0x1754271871512b6 0x1e4c12785b50db7 0x25cc1e4840112da 0x1e643d285dd0ace)) (q (w 0x15c2514c4a70f42 0x19fc3d48a290b16 0x1e7415f850d094e 0x175c241847f0f32) (w 0x2bc3cd8427085a 0x1774193831f0a42 0x1e8429a87ab0f4a 0x2782022c045056a))) (q (q (w 0x11602280af8962 0x1e942f285691479 0x162c2ec85090ade 0x1e940228521068a) (w 0x10b629a87ab086e 0xe3c284c39312e5 0x10b6022842d056a 0x14842f28345147d)) (q (w 0x1e7421687a909ca 0xea2216c7a10f4a 0xd1415f854d11a2 0x94c2db450d8bca) (w 0x243c272850c91a3 0xafc1d4450d8f52 0x15440398336945f 0x1c4437f86d90cf6)))))))) (q (q (q (q (q (q (q (w 0xd141d486890d1a 0x19ee2c5897280e7 0xafc0398a3d8792 0x1e8402283550a42) (w 0x14d43d585df0f4a 0xdbc15a83230656 0x10b43cd83710f32 0x1e94286879d008a)) (q (w 0x10b43cd83710f32 0x1141aa85210f3a 0xc8c24d442d8f42 0xfa4521c2b5064e) (w 0x17742ea4a4786da 0xea434886ab0e32 0xc8c3d5849b0792 0x1e641aa8535064e))) (q (q (w 0xad44b285088d23 0x1e6415f86908a13 0x10b452387a50a12 0x16aa348c7a1008a) (w 0x291e120871990fa 0x15341a389ab0e45 0x175438787110db2 0x1282524c7a909ca)) (q (w 0x197a525c323064e 0x293615686ad0e06 0x126a525ca4b0859 0x292c15a838f0722) (w 0x2932216c045085a 0xea417984af07ae 0x19dc15f83330c1a 0x1b6437087110d1e)))) (q (q (q (w 0x10b419d854d0dbe 0xdbc1b6879b0f32 0x139452582b50702 0x1e7c3bd87970f4a) (w 0xd5429084fd0aaa 0x1a443d489f5008a 0x25cc520442d8f42 0x10dc50a85c30aee)) (q (w 0xad41a285350f56 0x120c1b683b10f36 0x10b43d080450a42 0x243a306c7a50bca) (w 0xafc03983c90cf6 0xd5429083230656 0x1e942f287a1008a 0x143233dc60d0f32))) (q (q (w 0xad41c7839312e6 0x148430687990cf6 0x1e943d0804506aa 0x183627284c68a1b) (w 0x25cc2b787a9094e 0x28641d485770792 0x1bfc383868d0d6e 0x175438787150e22)) (q (w 0x1eac05280a7013a 0x14d4193832b06f6 0x1141aa85210566 0xafc23f879b0f4a) (w 0x14343ce84810f32 0x129233dc7a1085a 0x1b7e2a686918676 0x1c4433b86910665))))) (q (q (q (q (w 0x3044db86df0db2 0xea41d783d7018e 0xe443d484e50162 0xad42848381071e) (w 0x1e7c3bd87970cf6 0x1e9402283550a42 0x1e6415f847f0f36 0x10b4286879d0902)) (q (w 0x14d4284442d8f42 0x27d42ee87a90f56 0x1e94286879d085a 0x129c02c442d808a) (w 0x143605883a88a13 0x26dc19c8149082d 0x19f41d780c70182 0x1bfc37086970d1a))) (q (q (w 0x1c4c38a87170e16 0x1b7e05082368cf7 0x147a50cc58b0b6d 0x138c5154a41835e) (w 0x278a515c3b909b2 0x26fc2e749e38b16 0xad41c78391137f 0x14e2525c5350b0e)) (q (w 0x14ec2ec4a4d8566 0xab2528c42d149f 0x29341bd46638cc6 0x15bc0538a2b149b) (w 0x14ec25885210b16 0x101c52887a5085a 0x11452587ab086e 0x294e064822a9457)))) (q (q (q (w 0x162c50c820d0add 0x10b42588a2b0792 0x29562c5856e9457 0x120452684b1014e) (w 0x10b42038a2b0f3a 0x28ae52880451496 0x15bc108820f027d 0x138c23d858b0896)) (q (w 0x148403982b709b2 0x10b429d84b106aa 0xd140228a4b0f56 0x4fe12a874080e7) (w 0x1cc1e483d51432 0xad43ce83230656 0xdbc20c847f0f32 0x28ac3cd842306e2))) (q (q (w 0x1ce3d2804514a2 0xcae2a685e90b85 0x136426d80270599 0x1362515c4e30bd3) (w 0x4341334a4d89f6 0xd14271854c94af 0x1a2438886d90bd2 0xee43cc890f0752)) (q (w 0x1141aa852114a2 0x1cc52682b70f4a 0x294621684b10a76 0x99c324ca130c91) (w 0xdb41d98a429427 0x17a21dcc0450772 0x29341dc8a4389f6 0x10b4258853b00e6)))))) (q (q (q (q (q (w 0x1382039ca510f3a 0x17743d243b98306 0x1ea452587ab085b 0x116022807313ea) (w 0x10dc039c8750921 0x172c21880729497 0x11452587ab0b0e 0x1e941a28a1f0792)) (q (w 0x29462c385ca9497 0x296600480cd1409 0x287c1a283c900e5 0x1e6c18084270862) (w 0x292e3d282b51496 0x292c3ce83e9143d 0x296e08682689497 0xa6a11cc24f0471))) (q (q (w 0x1d0412b824f90a6 0x1a9c24883c902aa 0x10dc2ea870f0e22 0x294423989f690a7) (w 0x1e6c1a288530f56 0x292c24084830f3a 0x292e3d282b5008a 0x1eac3ce88c914a1)) (q (w 0xeba52ec5dd0bca 0x5dc4e389b70186 0x1a9435884af099a 0xf2c17c82ad0cce) (w 0x19f4248884907a2 0x1b84353868d0d6e 0x1c5438b87110dfe 0x17541a282bf0e1e)))) (q (q (q (w 0x1e7c3bd87970187 0x1e9415a830b09fa 0x10dc3cc87930f42 0x109c23189f694bf) (w 0xad452f879b0602 0x29861e484a294bf 0xcec3d082bf12da 0x1c8c1a784a294c7)) (q (w 0xcdc4b683c900be 0x1c5c370867d057e 0xad453187a10baa 0x1e743c9879914c7) (w 0x2974525855514be 0x109a52fc0450f4a 0x1e6c532c30108ae 0x1e6c061879c94cf))) (q (q (w 0x2944218845d08d6 0x1e5c3c98a5f0f56 0x13f42aa879f0ef6 0x292c3cc82b50616) (w 0x1e8402287a514ba 0x272c00784cc8187 0x1a94358861d095e 0xf441e582ad0cce)) (q (w 0x1adc33e8491066e 0x1c4437f86e10d4e 0x1e5c38787150e2e 0xd1415f879f0ef6) (w 0x139c3528a0c9397 0x3400089c70bde 0xea41d682f906be 0x19dc3448849066e))))) (q (q (q (q (w 0x1a9c35587110d76 0xd1415f84910d52 0x272e4e585d48d13 0x297418584fd0aaa) (w 0x8843d080450f4a 0x272a506c4370f32 0x1e6c18084270862 0xc2c27e8555141a)) (q (w 0x29745258799056a 0x8843d080450f4a 0x42c20a49cb8186 0xd5c06389c9136e) (w 0x1a5c1d483ad06be 0x1bfc34687130e16 0xcec1a18a610e2a 0xc2c3cf877b0f2e))) (q (q (w 0x27263d082bf0f4a 0x7bc3ca819314b5 0x129c2ba89a70a3a 0x272419982f113a6) (w 0x8843cf877b0f2e 0x1c6c32e8651057e 0x175438b86e10cfa 0x1143d28a5d0f42)) (q (w 0x283619d84a09393 0xd3c52fc05f0e45 0x10241d483c90936 0x10c450683370666) (w 0x1b84346867d1392 0x175438a87170dfe 0xafc02287a514ba 0x162c4f549c98f42)))) (q (q (q (w 0x30c4e482b493d7 0x292c3cc89cb0f3a 0x299c02287a514ba 0x30e15a89cb0f3a) (w 0xf243cd86890f39 0x25cc218845d08d6 0x27263d5858714a2 0x1e7c3bd87970186)) (q (w 0xc2c3d084fd0aaa 0x29745258799056a 0x170a061c0450f4a 0xf242a289730aee) (w 0x1c44383896d098e 0x1c5437f86b70e1e 0x129c26349cb8baa 0xbc44db851705b6))) (q (q (w 0x298619b833300d2 0x12bc4e584310b21 0xab433386a50d62 0xd5c530833b0686) (w 0x1adc33e83af06be 0x1c5c37f86e10d1a 0x3244b685d50e2a 0x1d022c8c2bf09fa)) (q (w 0x29861d689cb8172 0x1052533c3c907fa 0xbc43ca8a69821a 0x269e2eb8517134e) (w 0x131c2a289d30665 0x1e5c2e189a7094e 0x1e4c15f879f0ef6 0x1a5c38787110e0e))))))) (q (q (q (q (q (q (w 0x1bfc35b87130e16 0x1c5c370867d0e2a 0xbc449689d2934f 0x269c21886910666) (w 0x19f453389730aee 0x1c5c37f86e10d1a 0x28242c885d50e2a 0x1e7c3bd8797057e)) (q (w 0x1e6415a830b0aaa 0x1143d28a5d1496 0x164606185d70f42 0xcdc337803905fd) (w 0x197c33e87031092 0xf2c38b82ad0dc2 0xd144b685d507a2 0x297427e879f0f2e))) (q (q (w 0x1e8415f87a5008a 0x5a4126823487a3 0x1bfc35b84cd1452 0xf443c985d50e2a) (w 0x1e7428b84a7057e 0x16443cd847f0602 0x292c3cc82b50616 0x1e8402287a514ba)) (q (w 0x1e644e480c30bae 0x1dec3cb8a5d1496 0x11427e85550f3e 0x1e9415a830b0f42) (w 0xf4633382ac8187 0x186426386a50576 0x6342b68167094e 0x16ac2a985770afe)))) (q (q (q (w 0x1c0435d86e310d6 0x124429786a90d56 0xd1427285e108f6 0x1e6c18084268b23) (w 0xf242c88431086e 0x1dec3cb879d143e 0xad418587a10f3e 0x197e06187a90f4a)) (q (w 0x15dc337c4a70ad9 0x1be435b886b098e 0x1c3c38a87110dfe 0x19f62ea84e50bc2) (w 0x1aee3d486a98bc2 0x187a370c7a10f4a 0x90c0bc82ad1186 0x21ac2d584c90afe))) (q (q (w 0x1c4437f86f90d6e 0x291c2ea870f0e2a 0x17843cf877b0f2e 0x278425387a909ca) (w 0x1e9437082bb0586 0xf241f587410f42 0xad4185865f143e 0xafc02c465f8186)) (q (w 0x1ea427285e10dc3 0x278425387a10f4a 0x197e32f87990186 0x14c437f81bd0db9) (w 0x169443086d10dfa 0x15b435685770e06 0x1dec3cb84a7095e 0x178427e85550f3e))))) (q (q (q (q (w 0x1e941a287a109ca 0x124421885ca8a63 0x1ad42bb87110d4e 0x13942f084c710ee) (w 0x1ad63d283450f42 0x12444358431126d 0x1b762f086a70df2 0x287c1a283c910de)) (q (w 0x1ea42f080450f3a 0x1eac3d087a50186 0x21f42d246fd8cbe 0x172c2bb8a1f0792) (w 0x178402286fd1192 0x1e9406187a909ca 0x1bf632f87ab0f42 0x243c15f85310d69))) (q (q (w 0x1ea418587a1008a 0x1aea298c7ab0f32 0x1e7446482bf1466 0x1eac37e87990a62) (w 0x30c15a87a10cbe 0x61c0f445318f4a 0x154c26481570a5e 0x1bfc36c86b70a9a)) (q (w 0x7a638787150e22 0x199c35286310baa 0x129c1ee83db055a 0x1e5c21b89e10b22) (w 0x13942f0879f0ef6 0x2222318c3450f52 0xf741ed865f837a 0x1b6436e854d0aa6)))) (q (q (q (w 0x13942f0879f0f2e 0x17842ea46b58f56 0xd1435a87110e1e 0x13f43d0830b0f4a) (w 0x120c3ce879b0c62 0x1e943d4830b0902 0x12bc02c46318f42 0xab433386a50d62)) (q (w 0xafc35483d7079a 0x15543cf877b0f2e 0x13942f0830b09fa 0x1e643d087a50f52) (w 0xad406185310c62 0x62c27a4059808a 0x1e52061c4c7099a 0x82608680fd0412))) (q (q (w 0x287a298c94d0559 0x19dc42443e387c6 0x1a2435382f30e22 0x29443d584370922) (w 0xafc1a283c9072a 0x1e5c3d28a3712e6 0x13f42aa879f0ef6 0x162415987a1008a)) (q (w 0x199e355869c8c63 0x18c63ce86310f31 0xf8c318896512e5 0xf8e02c85890566) (w 0x144c4b98395084d 0x15b41f1879b0bb2 0x1621f1c0590b12 0x282c1f1463193f6)))))) (q (q (q (q (q (w 0x138c37046778c62 0x19dc3ce89650b66 0x16242b684a70566 0x1e84318879900b2) (w 0x1e744b280ea8c63 0x16242b882b30bbe 0x1a7610785cc8cef 0x16242b886770f56)) (q (w 0xfde1fb8a048cef 0xafc1fb86db0b65 0x120c23f87990f3a 0xf8c33b86310f36) (w 0x1142c4856d094e 0x1e921f1c0590f42 0x14b434443f7948a 0xafc37d87a5086e))) (q (q (w 0x1e5c50f8799121e 0x13f42aa879f0ef6 0xe5c3d083e30f52 0x18c602c858d0f56) (w 0x1e8233bca110f41 0x21c443543f787ee 0xafc3d286899092 0xbc450f8799121e)) (q (w 0x1ea4318879b084e 0xe5c2bb87a107c6 0x1e72318c0590736 0xe6c1cb8631093e) (w 0x14b423d463180b2 0x1e6c21b85910d53 0x1e94213834509ca 0x1e7c3bd87970a26)))) (q (q (q (w 0x1ea41f0879d0bb2 0xf242b687a107c6 0x1641ca85cb0f56 0x19f2289c0450c62) (w 0xf243d087a5057e 0xf8c3d485130f32 0x1e6415f8a108a27 0x129c3d4867d8f42)) (q (w 0x18c41f18a1f0ada 0xf8450f45138a26 0x145c02783068c63 0x192413246bb8a32) (w 0x1b6e50787a08c93 0x13942c883450d51 0x19fc2de88768b23 0x127233fc2bf0b22))) (q (q (w 0x241435b449d8676 0x1b7623385ca8d53 0x178c3d5879d0b1a 0x1ea433b86e18bb6) (w 0x1bf62e587aa8df7 0x1bea380c431086e 0x129c3cc87a1057e 0x11402c83e30ada)) (q (w 0x1c5e15f86768df7 0x17c45548618f42 0x1aec253886090e3 0x21de2eb87a908fe) (w 0x1a2425382f10a2d 0x1e5c3d282bf0cfe 0x175c3d0879f0ef6 0x1eac43b879d121e))))) (q (q (q (q (w 0x1e6437d85770b1a 0xacc3d486e10a26 0x19fe1f1804500b2 0x1534334852d0559) (w 0x1c4431986d90cb6 0x164438781e905a6 0x1e5c21b85d50cee 0x1e84272879f0ef6)) (q (w 0x27da0f4c7a5068a 0x7a43d585cb08e2 0x16463d486e10702 0x1eaa319c2770531) (w 0x129c2c8858d03d2 0x120c3ce879b0d76 0x144c2eb867f0902 0xe041f187a90dc2))) (q (q (w 0x16602280590566 0x7a62ea89af0825 0xe5425143e38206 0x9c22c8c4a10a27) (w 0x23242e54669850a 0x1a2615f83328cff 0x1692370c47f0bb1 0x1ea42f4890f09c6)) (q (w 0x16605780588df7 0x1e841b687170f31 0x19fc3d585dd094e 0x1e9402280590aca) (w 0x1a5c07e84128e2f 0x21de2ea87130e16 0x104c2bf80ff136d 0x1c1c34b85c70822)))) (q (q (q (w 0x1c3c38987110e16 0x19dc2ea82bb0586 0x17743cf877b0f2e 0x1d7c51887a10f4a) (w 0x10c422b846d0f36 0x14542b584a706aa 0x1642b2867f0f56 0x3fe38b82b5008a)) (q (w 0x1e4a28ac5d7093d 0x8f41208697846e 0x1c3c38886f90b56 0xed41f587410baa) (w 0x129c33e85150792 0x19fc3d585dd0ad6 0x139402280590aca 0x3fe07f87a10f4a))) (q (q (w 0xf243cc82bf0a19 0x3fc3d489730e12 0x159433f87ab0bba 0x1e8402c8355008a) (w 0xe3c4c640ff8f4a 0x298a1dac5d700b2 0x8ec3c983b50bae 0xdec00280a1014e)) (q (w 0xed63cc8059076a 0xfdc2ea85bd1361 0x1ea41e483551492 0xfda33ec7a10f4a) (w 0x19f43d5867f0aee 0x28e424d87a90792 0x1474178831d0636 0x1e6c07f85d7008a))))))))) (q (q (q (q (q (q (q (q (w 0x1641da836d056a 0x10c41aa88768cfb 0xdb415a846d0ebe 0x1c4e02c879b076a) (w 0xd1c13185bf0a99 0x26ac10387230f2a 0x19442d582410f26 0x1c4432e86d90df2)) (q (w 0x17541fb870f0e36 0x127c1e483eb0e82 0x1c243d587a909ca 0x1e840f785690cfe) (w 0xdb415a87a50bae 0xfdc3d445bf8326 0x15dc28a83c907d2 0x19f438985bf0ade))) (q (q (w 0x3fc02c8045076a 0x8dc011823481ff 0x1e8415f8870876b 0x126c1a787230676) (w 0xf2428645bf88ae 0x1e6415a82bf0b7e 0xd5407f837106de 0x3fe2eb87a100b2)) (q (w 0x143652e85e10f51 0x3fe02287a501fe 0x16da2b5c56b0d75 0x1142b545bf849a) (w 0x131a2b5c05901fe 0x1a3435b83a905b6 0x175433d87150dfe 0x15ac2b784a7057e)))) (q (q (q (w 0x1e5c15a83810726 0x1641aa879f0ef6 0xb6e3cd87a10f32 0x28e22b5c48312ad) (w 0x5840d246518902 0x19762f0886a834b 0x160a279c4bb09e5 0xa8c1624583897e)) (q (w 0xbfe15282fe858b 0x161227ac4bb09e9 0x12fc2c04585897e 0x7ee0b181fa8b03) (w 0x5e20fcc16303f1 0x12f4299417982be 0xda615383688a67 0xd9a1b2c2a706c9))) (q (q (w 0x5840d14367854e 0x5ee0af817a8347 0x12aa256c1650959 0x59425744ab82ca) (w 0x19ee2f0889e895f 0x240a31ac1630c69 0x1794478467d852a 0x14623680508d1b)) (q (w 0x26da35bc1611235 0xa9c4e346ff854a 0x11ee2f2847a8e1f 0x22f7c5ef0001) (w 0x17ac00045f18be2 0x62f680008bd7 0x59a04cc6010131 0x184c0b345ed8c22))))) (q (q (q (q (w 0x184630a81668c03 0x59a309c61702cd 0x198415641678c32 0xab633282ac8c2b) (w 0x175218cc6750631 0x1c2c04c45d58e36 0xc6635583188133 0x17aa30bc7030d59)) (q (w 0x1c1430045eb8e0a 0x185638286148c03 0x1b0230cc6f70d5d 0x1bdc00046618dee) (w 0x184637b86108003 0x184a331c6f70cc5 0x1b5c15646138dae 0x19963528684855b))) (q (q (w 0xf422f7c6a50bdd 0x196c30f43d18d4a 0x188e32d86228c3f 0x17c232cc65b0cb1) (w 0xaa425645f18cb6 0x12ae15484aa895b 0x12b2257c2a9095d 0x12e425544ad8972)) (q (w 0x12be25c84ae8957 0x14232dc3230a6d 0x8744c440518652 0xebc47d84c68ceb) (w 0x1e4c15f84a7017a 0x95c12686bb0e82 0x1ea42d985b709c6 0xd5407f82db0bb6)))) (q (q (q (w 0xdb43cc836f071e 0xe4c33f87ab0f42 0xb6e0228059056a 0x138c2d986db0f51) (w 0x256c1d484c70792 0x15bc25388c7119e 0x1a163d0805906aa 0xf42352c0ff0bb1)) (q (w 0xea4355c3d7079a 0xebc0a483388d5b 0x23cc46788a9082e 0x1abe50388c7139a) (w 0x1a142b2851705e2 0x1e6c07f8355008a 0xb6c159837b014e 0x12043cc82bf00b2))) (q (q (w 0x1e9216dc7a10d4a 0x11416d850d8a1a 0x293c07fc0ff0dc2 0x60c10c823685b7) (w 0x29c166856f09c2 0xacc1bd80050142 0xb6c240847f060e 0x23b429d8517009e)) (q (w 0x11402c80ff0962 0xb6e17b868881ff 0x1e4a342c9cd1152 0x40c4f24689849a) (w 0x90405b88948d4b 0x1b5e19184a08d83 0x43436dc2f7082d 0x1bde4798a068dc3)))))) (q (q (q (q (q (w 0x15ba381c2f71365 0x2782382c37b014e 0x2312385c0ff0966 0x171a388c4eb09da) (w 0x1d7c13d8713942a 0x1c5e51185c68e2b 0x9bc38dc04b0361 0x28411d486b84e2)) (q (w 0x3f43af423b800a 0x2940d8827490e3 0x15042ec4889800e 0x2174209489f81fe) (w 0x281c38388f30b8e 0x273c2a8485d90de 0x23c612f85049187 0x18e247dc9f50f51))) (q (q (w 0xc8c28649038bde 0x246e1c8899e920b 0xe4e2b783930ae9 0x15b416d83970d21) (w 0x1abc4e683551152 0x24b615f82f71236 0x10c423689d70ebd 0x1d0249bc47f0f36)) (q (w 0x2e40b487a90472 0x132c2d287930166 0xb5c16c896d075a 0x15dc03280690e1e) (w 0x220c2b682db0672 0xd5437c88a910f2 0x1abc43789cd1122 0x1e7c49682b50616)))) (q (q (q (w 0xafc17b84b30ef6 0x1e6c3d084810f32 0x3fc3d1889f08fe 0x1eac2ed87a88473) (w 0x992496c58d0b12 0x8243ca8417116e 0x1eac2e78277050e 0x32434448b78bb6)) (q (w 0x22dc51b87a8929b 0x7bc496856d06aa 0x12cc15a891b0726 0x227c23f879b05ee) (w 0x8e611c80ff0f46 0x4341d788f5082d 0x22243c987950192 0xd541bd80a70476))) (q (q (w 0xafc11c82b30e16 0x11fc3cc879b05ee 0x1e8c3d0889f0902 0x199c4eb423981fe) (w 0x27143d2423b9122 0x22264e686e90e17 0x1e6c25387ab05ee 0x1154233891b0f46)) (q (w 0x22de08781a2913f 0x148436e870b0f55 0x129c4e686e90a02 0x26f43cd89f905ee) (w 0x3fc15a889f0f46 0x222644487a28e17 0x1c2c2b6889f13f1 0x179a385c0ff056a))))) (q (q (q (q (w 0xf444708621116e 0xb0415c81b9062e 0x141c2088417006e 0x199c19a83330a02) (w 0x273444888a90dd2 0xbdc3bd87970f3e 0x255e29b86dc916f 0xb0401a81070bdd)) (q (w 0xcd419984170d62 0x22dc4548667095a 0x1dec3cb89cd1122 0x13043d1855505ee) (w 0x126c19d87990702 0xdb41c7879b113e 0xad4385835506de 0x1052385c0ff0472))) (q (q (w 0x230420a489f8dee 0x9ec22081030b92 0x263615b8a4c9313 0x222445784a70666) (w 0xae448b499f9122 0x297c19a49a78582 0x275c36589c4935f 0x11a448d875f094e)) (q (w 0x28fa365c2f70862 0x267c2c485b309c6 0x1a443d187a50a46 0xad411c87a50d96) (w 0x11fc3cd82f70bae 0x1b2e07f87a30e16 0x19ba4cfc44113ad 0x1b2420b850106aa)))) (q (q (q (w 0x8242908a0711e6 0x23242c685cf0dba 0xbdc15a86cb0f56 0x1e8c385847f0f36) (w 0x170420a466f81fe 0x1b7408682650f56 0x140410385210f2a 0x22e447986c90f26)) (q (w 0x129c0f78a071442 0x15b42b887410f52 0xe3c1fa8965072e 0x1e643cd82f70cde) (w 0xad4385848108fe 0x26442e0c0ff0f46 0x1b2e37b89368cdf 0x28aa36ec4410475))) (q (q (w 0x27142a6870b894e 0x19e447786c90db2 0xd3c25249378a46 0x24dc19a805f0e46) (w 0x170411c86cb0d22 0x19bc17b84810bae 0x19be3d280ff0f46 0x1a4032808b0bdd)) (q (w 0x2784358833506f6 0x129c256846d141a 0x2244444875f115e 0x15543bd87970dba) (w 0x1e8c17b84070566 0x12b42f886b28d97 0x26c64f78334926f 0x11b44d549b380be))))))) (q (q (q (q (q (q (w 0x26dc4d98722936f 0x5343af846d141a 0xbdc36583eb0e82 0x54c39146cb8f46) (w 0xa6c13b85c89367 0x2254503823d11b6 0x7bc1038793017a 0x8e426086ca938f)) (q (w 0x1b2e07f866f0b82 0x29341aa82b70d5d 0x1e6444484a713c2 0x22224e4c7a305ee) (w 0x274e2d885e9094e 0x52c533832f0aa1 0x21bc2fc88830db2 0xff43a080b91122))) (q (q (w 0x76c1428795021a 0xbdc4e9829f0536 0x1e9429186dd0ebe 0x8e42eb89c90f46) (w 0x12043cc866f01fe 0x94414d432f8d96 0x1b2e1aa85708cdf 0x1d024e4c28f0cdd)) (q (w 0x17c19a49b39366 0x1c8c44882f7115e 0x12843d1833b069e 0x1eac2e0846b01fe) (w 0x1b5c52849d3865e 0x279612088728daf 0x26be19d834f135d 0x99c1c281991189)))) (q (q (q (w 0x105420b819109de 0x82443985a50f2a 0x17442bb8277050e 0x1dec3cb879f0cfe) (w 0x1ea417b846b0616 0x1be450388f31172 0x170419787ab10de 0x290a4fcc0ff0f46)) (q (w 0x27e42908501094e 0xbdc2eb82390792 0x274c2408a070d92 0x12943d280ff0f46) (w 0x224445789af08d6 0x1e8c17b832f0f56 0x1d7a11cc5c101fe 0xff43a08293029a))) (q (q (w 0x173c19189af894a 0x11ac11c8a510b0e 0x8e619787ab0b82 0xf92197c2f70f45) (w 0xf963d187a50a46 0x274e08e814f0ebd 0x18ca4fcc6c90a01 0x21cc2e28633847a)) (q (w 0x59c4f486ab0afe 0x7940c784ef0be6 0x148c2a8854d03b6 0x21bc36c8a0711b6) (w 0x23c278863483cb 0xeac43985a5044a 0x2244441886f0df2 0x27ee1e489908c6b))))) (q (q (q (q (w 0x99c13281990c69 0x19fc2e8857704ee 0x22e44fd81e50f56 0x1e7c4e98795140e) (w 0x1e8c2aa877b0f2e 0x115c23f830b01fe 0x3e42e082390f36 0x148c46141e58e46)) (q (w 0xdc40f287988c6b 0x109c21587a506aa 0xcec1a7831b0646 0x8e43cd845708fe) (w 0x220f2c7a90b82 0x11fc250467f8596 0x170411c879b08ae 0x1a2414f41e583ca))) (q (q (w 0xff41d58741017a 0x15440ed89910792 0x21bc44886d91106 0x109c3d283550a46) (w 0x115c3d1833b0636 0x115c23f84a108fe 0xc6c21348c38f56 0x11fc328837113a7)) (q (w 0x1b5c46149fb88ae 0x115c0f289fb0f32 0x3fc11c879b08fe 0x3fc4ab41e58b82) (w 0xad421687ab125a 0xc9c28640ff83ca 0x79211cc1e501fe 0x26bc2e7450d93ea)))) (q (q (q (w 0x24142ee87ab0b0e 0x1ea411c81e501fe 0x3da07fc7a50a1a 0x170a0f2c29f00fe) (w 0x12a4291855d0bfa 0x8f40f242398af2 0x1be41ec85a70e82 0x13941a9886f07ee)) (q (w 0x7962bc87a10f4a 0xe540f28a1f0f31 0x119c3d58391073a 0x125407f87a7056a) (w 0x76c13b829c83cb 0x170629086ba8a1b 0x1bfa2fec5230f46 0xadc19946d786c6))) (q (q (w 0x7960f287a89187 0x170a289c5130569 0x1a5435d87070a42 0x3f411c84130f46) (w 0x175c240879906ba 0x11a43af84310a26 0x1e9c2bc84550f36 0x12d415a84670f56)) (q (w 0x8e63d087a501fe 0xeaa289c8c10825 0xf6405c841311ea 0x8e43d4490586ba) (w 0x230420841e583ca 0x1e8c29182f70b86 0xcca11cc5d90a76 0x148c17b85c311d6)))))) (q (q (q (q (q (w 0x23ac52787a291d7 0xd743cc83bd056e 0xcec3d584310472 0x1e6c1c88395092a) (w 0x1e9c3d4857908aa 0xad423387ab01fe 0x17f20f2c7a503ca 0x1c1c2ae85c3094e)) (q (w 0x104c34c86950dd6 0x12043cc835d01fa 0x10c40f284a30bae 0x1e6c234875f072a) (w 0x1e9c3d4857908aa 0xad423387ab01fe 0x129c2e041e58f4a 0x1bac383855d0b86))) (q (q (w 0x8e620986990d2a 0x21da2fec23d0535 0x12043cc887786ba 0xbdc4fc867891d7) (w 0x1e8c254852305b6 0x25ca16dc79b0d76 0x79415a839b072a 0x104433386e28cf3)) (q (w 0x1e8c29182f70a9a 0xcec21885d90a76 0x1b8e3d5835d092a 0x1e641de84d10bb1) (w 0x134627184950dc6 0x16cc26888eb0945 0x119c1ca84310cf2 0x11a43af839b0722)))) (q (q (q (w 0x1e9c15a84550f36 0x7963d281e501fe 0x9ec08185130b8d 0x1a942ac841289a3) (w 0x79424f45138b8e 0x24840f785608cf3 0x1e54352ca0710ba 0x19e42eb8239021a)) (q (w 0x1e9c2bc835d080e 0x14e435d46e381fe 0x1ab2475c4b510bb 0x12ac52686b1056e) (w 0x2484441855d094e 0x23ac2608a071122 0x1b8c21f849f0bae 0x1e5c3cf87ab0af2))) (q (q (w 0x13f420387a903ca 0x1ab607f87a706ba 0x4ea371c35d03d1 0x3f42e7875f073e) (w 0x254a1cfc0f90412 0x174414e88eb8a42 0x1b942a8492d850e 0x1e4c290824b135f)) (q (w 0x9940c981f30a36 0x1d04496879504ce 0xea2096c12d029a 0x1a8433183d70572) (w 0xbc409682f308a6 0x22e44798883082e 0x21bc50388910db2 0x129419d839f0dc6))))) (q (q (q (q (w 0xe0424387970f3e 0x19e42eb85bb06ba 0x1ea40f282b50d5a 0x4b607f87a70f4a) (w 0x794229c481093d 0xef2096c12d0f32 0x29343d046799186 0x1abc25482b70d5b)) (q (w 0x1e641ae82f7116e 0x12942eb84810676 0x79415a8381093e 0x3fc25b87a30f4e) (w 0x8f414c412d825a 0x23124fac1db125b 0x171427784f10376 0x1b64383854d0aa2))) (q (q (w 0x7e00f800893f3 0x27ee19a8035082d 0x2244504c8830755 0x282e3a083c90172) (w 0xf843cc835d07ea 0x4b407f87a7056a 0xb6e16d87a0825b 0xb04507c2b90dfd)) (q (w 0x1b0e1e886c29423 0x1692362c5f10d89 0xeaa385c55d0e16 0x27c0044a238172) (w 0x134513c3c1144e 0x127a514c4270852 0x28c60f28a2b88fe 0x1ab615b82bf0d59)))) (q (q (q (w 0x28c60968a310f35 0x28de2bc8a4f07ed 0x6d401b80111231 0xcd419984f103ee) (w 0x15342a8826504ce 0x224436c85fb115e 0x14843ca886f0baa 0x26842e58277050e)) (q (w 0x1e5c3cf8a370f56 0x28343d2847f0ef6 0x3e421382f1137a 0xf24506c47f0852) (w 0x1e6c518838f072e 0x1ea40f282b5025a 0x1342096c0ff0f4e 0x129c35644d18882))) (q (q (w 0x28e6147829a9463 0x2d615c80b50dfd 0x290e297852d1189 0x167c14f81db0aa5) (w 0x7b414f4a49847a 0x1be452485aa9497 0x292637c85a50db2 0x1714528c2770535)) (q (w 0x15742bb88d094bb 0x231c25386eb14bf 0x22aa531c9130d76 0x175c5314a67857e) (w 0x11fc3cd835d094a 0x3fc3d384810f32 0x4b41f981e5093e 0x28fa531c5bb056a)))))))) (q (q (q (q (q (q (w 0x172c3d284e30a42 0x298c3d585930b66 0xfcc0f284a50676 0x15322c9c2b5025a) (w 0x138c3d58a638a46 0x1e8420b84d9073e 0x1b6433387a5056e 0x21bc44886af0952)) (q (w 0x1e8c25b82f7116e 0x1e643cd835d0b26 0x175c240847f0676 0x3fc3d3849f094a) (w 0x4b41f981e50702 0xbc421341e5856a 0x164e2bb85b6873f 0x144e22081030a25))) (q (q (w 0x171c535c2770cdd 0x104c3a086950e0e 0x1eac07e8579120a 0x10c423688c90ebe) (w 0x3fc3d3835d03ca 0x3f42208412920b 0x15dc2bc86fc94db 0x157451883368dfb)) (q (w 0x231c44886eb115e 0xc8c391805f0dfa 0x2414252833b069e 0x175c240879906ba) (w 0x1e9c3d481e51322 0x23cc4eb46fd81fe 0x1e6a482ca070f46 0x7bc13846fd8dfa)))) (q (q (q (w 0x92c14d4a3181f2 0x29c60ed829c94df 0x2972539ca510b8d 0x8f451b87a30a46) (w 0x281c4d688db14bb 0x1e9c2bc83c90f4a 0x217c3854a7581fe 0xd741fb88c70dd6)) (q (w 0x29d42eb84810f32 0x3fc3d385790792 0x1ab41d4470b8f52 0x128446385d7119e) (w 0x3fc29a8323096e 0x1e641ae81e508d6 0x1e9c19184a10902 0x24a40f2846b01fe))) (q (q (w 0x1c2c3d581e508d6 0x1bf637e83c90f36 0x163438080450a6d 0xd143d38073056a) (w 0xdc38747018f4a 0x141c42483350582 0x1dec3cf82f7116e 0x22bc50386c9068a)) (q (w 0x14ec37d40379122 0x12b401b87a30962 0x13bc21983d10d62 0x217c45385a50922) (w 0x1e7c3cc88c71122 0xd143d387a90f2e 0x19ac16246fb8982 0xcd427780110c2a))))) (q (q (q (q (w 0x217c45785a51092 0x10cc1a288c71122 0xc2c3d287970f3e 0xe843d483f70982) (w 0xd9a385c79b05ee 0x19b434382c50556 0x4401a80950be2 0x1a544248411082a)) (q (w 0x124434686a711de 0x1dec3cb82f70e16 0x1e6c38087a5068a 0xe843d483f70982) (w 0x2934181867e8557 0x12c429d83750a2e 0xaac3d1804500b2 0x1e9c3d483f70df6))) (q (q (w 0x1e6c380830b0f4a 0xc0e149875e8557 0x124421884390b9e 0x1e941a28891114e) (w 0x19fe104841487ef 0x1e6c155857707ed 0x10e418185d08557 0xa4c2e843f78862)) (q (w 0x1bee14985ce8d2b 0x1eaa1b3c53106cd 0xa342e842ab8556 0x14ec356428d8862) (w 0xea415f87a10962 0x17c2298c05906aa 0x141420b803b011a 0x27ec2f846ad85ee)))) (q (q (q (w 0x12ac2b1808f0dfe 0x1ac434a85210d5a 0x10e41e889e90ebe 0xb0421884350866) (w 0xeac24882bf0572 0x1b2445788a70752 0x224446786eb11e6 0x1e941a288c7140e)) (q (w 0xd743bd87970f3e 0xb12356c79d0f32 0xcd442487018022 0x6d4133470b868a) (w 0x173c0b3879504ee 0x1dec3cf85770786 0x10242ae43c38862 0xbdc20684ab0786))) (q (q (w 0xf4433586b10e16 0x139427884ef0c2a 0x1e5c3cf854d0aa2 0x17ec1a28433086a) (w 0x22bc46386eb0baa 0xf0e43786d91122 0x1ea41e185210d29 0x10e43af84310742)) (q (w 0xf0e356879d0f4a 0x13ca206c34500e5 0x13ce43985a50322 0xf0c356c40d0f49) (w 0x1e7415587ab0f3a 0x17c433642ab8f36 0xd8c01d83c38022 0x105442483350e16)))))) (q (q (q (q (q (w 0x23cc17b87030a0a 0x22444578a070d92 0xd41e1466d868a 0x212419a870b06c6) (w 0xf0e1a28411082a 0x1a419b80150295 0x15741b1840f0dfe 0xbcc1e886b10956)) (q (w 0x1674272866d0786 0x1dec3cb879f0a9a 0x221c1ed83d307ba 0x23cc46386eb0baa) (w 0x1b6444888af140e 0xad2336c34510de 0x1744385c47108e6 0x5443af8293116f))) (q (q (w 0x29d6336852113f7 0x1e9253bc3550e05 0xa4414e4a7594ea 0xd14272855303b6) (w 0x82445b875e94f3 0x122c53a420981fa 0xcd245bc7a90f36 0x23cc4578415028a)) (q (w 0x29d617b8a071122 0x1e8a53dc3550821 0x29f61a2804514ea 0xd5428b82f10821) (w 0x29fe02c84b10a76 0x1e943cd8a7d13f5 0x122c3d588b70f4e 0x105a155c79d0556)))) (q (q (q (w 0x15e44d248b79382 0x148402287a71383 0x154c0c685a693f7 0xf440b38a8189e2) (w 0xf6c2e1852f0a5a 0x217c46d85f707ba 0x231c50389cd081a 0x59a541c3450af2)) (q (w 0x13242978a85830e 0x1394257854d0aa6 0x29fc1e887a10d62 0x17dc1ee83db05e6) (w 0x10344da895b11e6 0xd144638a07139a 0x1e9c02c835513f6 0x1dec21b87a51506))) (q (q (w 0x1ea43d1879f0f2e 0x27ee29185c2936b 0xaaa543c4371505 0x1ea45438407090e) (w 0x2a263cf87970ef6 0x19ba545c3550779 0x24a423b8a8d8526 0xabc3d58407090e)) (q (w 0x1ea41ef87410562 0x1e5c3bd8a870a42 0x10343368a890f3e 0xa4c14e466d8f52) (w 0x24a4290855103b6 0x10c41a289cd0bee 0x1eac33684390ebe 0x1e5c3bd87a9150e))))) (q (q (q (w 0x2841bf466d8f3e 0x104a543c3c5077a 0x19b43d24a8986aa 0x2a3e16384d88cdb) (w 0x1e84548c4b10a76 0x1e8c2a684e309ca 0xd144e68a750bee 0x29f62908a7d1527)) (q (w 0x1ad414e82f30cfd 0x1e84272855303b6 0x23cc43787ab0962 0x1e8c4e685f7140e) (w 0x19fe3d2834514ea 0x14ec35aca790f41 0xaac157867f0d76 0x273453a85f70f46))) (q (q (w 0x29f41a28407090e 0x1e9c48787a50f56 0x154a33fc7a90cda 0x1e8427284c9150a) (w 0x231c4ad877b0f3e 0x29e63d289cd0bee 0x29e4258853b0d75 0x14b41e886b1095e)) (q (w 0xabc54985210a5e 0x1e7c53a87a3136a 0xf6c1ee84070f2e 0x1ea433687a7121e) (w 0x19fe33f87a5068a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(15,91819019985034),(27,1940339075621543634761995679780519003715862574),(34,8966185102140568354862),(40,68010231737543660301041803),(44,8966176081197418266670),(57,576514084792107088),(76,126033542186047456325828627),(87,133606435250386),(88,2809984),(90,16617195862012337758505627821839409158),(97,7302553858654636807934968194465862),(117,136905573990579),(127,1094498417932353582),(146,119859250954395),(147,1414228693312036890),(150,74961702769784464954359854),(159,1121498023718141976),(179,1819509227992186914),(188,10846928735012546469894),(189,10847144907794660253702),(194,1035929081647349934),(209,10994520702001000833034),(210,10994736874783114616842),(242,8301953677456122576942),(244,576511335945879578),(252,1378164161762451474),(253,1378164162030886930),(260,76473265854643675301527579),(284,2654108580275650649646941793054265690523582490),(285,576519582350270493),(295,16711876792),(326,626468993401625645455355109422),(341,614085967375128267312690331694),(342,14794739153262386675778),(354,12027736550504451858438),(365,21742468656327940202025249086102998614260880900142),(375,7969930299079226622057),(383,12175328519691929477130),(385,1139514621250879516),(396,129661279064764051601571852),(405,316950433269073898775002185808),(407,1053937976423833646),(434,12470404365078758055954),(435,2312442308819152052944432278290450),(436,12470512453668838203410),(457,133605831123122),(463,999920078253867083),(474,101167352135815),(476,71939609680754869359984774),(479,8191327264458147020871),(481,31608697288277596418337443851041531193861811486754),(488,14942313105852063088706),(497,4722780864068645773341),(498,70728580490922935598940206),(507,76473265737507753926811694),(518,576522881220706392),(534,95666169684014),(551,2028478672963555933725056765018140),(553,123709823844567),(558,139103053766856),(560,3039535),(572,1135030266232520860),(573,34156139369260889183813712),(590,1013431976714764369),(597,194620672491619),(598,194621209362531),(599,194621209395299),(616,38690238436154151035953181),(633,7627077366491404415415201427030088),(634,13282196226605859799080),(644,1022387491137445958),(646,499761),(649,63145348290971402350547984298843529245),(650,131406740816088),(664,6937198176159271245725264650100782),(665,13429788193594314162220),(693,1094495120404332698),(704,1675405039932162132),(705,1675407238955417684),(706,1675407239156768852),(712,123709958037712),(713,136903694680181),(735,136905573990583),(736,8781708649257623978093),(746,3539072),(755,14351864145614343323654),(756,8781695141208057888968),(757,14499438098204019736582),(758,1747451633954258978),(759,14942159955973048975366),(760,15089733908562725388294),(761,1842027226129039394),(762,3449143),(763,3481969),(764,3514655),(765,3547451),(766,1540153),(768,1769969632091111458),(773,972878684850651159),(774,13208413754460270772294),(776,1787984030600593442),(777,1805998429110075426),(778,14499591248083033849922),(779,3187043),(780,3252579),(781,1139547611231617208),(783,3350823),(785,3350827),(786,3383599),(789,2482304),(791,11179303431549678649392),(792,69521536662591675915976904),(793,11811659833),(794,4722929494952654798896),(798,2548015),(801,3547447),(803,3121467),(804,576493741612089370),(805,3039547),(808,1121520017039089872),(812,3350845),(813,15906717905),(814,13872496542763753201752),(815,2515288693821595292415957181939761),(816,3252585),(817,14647165200672710262850),(818,3318099),(819,3514715),(820,102816283861146),(822,74959820859568640488071214),(823,1540249),(826,133606703341712),(827,69519654671306107803713582),(828,100953497265085994234413130),(829,13577348635934796931113),(830,1040435430053781679),(831,614070852481505235336207999022),(832,3187027),(834,4722848424660730306640),(836,1121498023718207534),(838,4169401060405654667278),(840,123709823844433),(842,139104060407965),(843,6789203555526365331502),(846,139104597409971),(850,463028264931168390158119297106),(852,2941263),(853,122408203798455938494070850),(854,6420043451735716069422),(855,4722776358269995270214),(858,7464553201323347789737796240678958),(859,264949393987743655112111964166),(860,1616840650576674838),(861,8781713157805590659276),(864,576527276448301081),(865,13318999627365622546498),(866,13318846477486608433158),(867,3383659),(868,3416427),(869,134156727500883),(875,2332724719933960997886116241883142),(877,1558304301049856026),(878,576529478961553437),(879,950360688727310483),(880,1558304301049856059),(881,4722884447410435317786),(882,1507377),(883,12550873242),(884,3481963),(885,3449203),(891,2842752),(893,139104597278877),(894,74961702832834859737546798),(895,247615514018863101733507317766),(896,12027736550504451858447),(897,576519582350270546),(898,73753441132045579415355603),(900,9187577553475373555912),(901,139103053611165),(903,2028466291749516060052333485178886),(904,2454431560583631633390943951224866),(905,576529479565541436),(906,430850286501206802803624206382),(907,7707746499674135967902759112892462),(908,576527279736946744),(909,128654538793115),(1058,8966117539351138853062),(1059,13429788191944845393964),(1060,1504264404458881094),(1061,196819561537603),(1062,196819561537571),(1063,119311240405196),(1064,3383655),(1065,616546732560202099424351617070),(1066,2941231),(1067,9150621011627119288416),(1068,9150621011629736509529),(1069,1117015863091658841),(1070,9298230999068712845516),(1071,3449209),(1072,69519654671306107803852846),(1073,1008908577555570715),(1074,8966189605742343676102),(1075,119311441690777),(1076,8486285966769593851950),(1077,1053945679448522926),(1078,1035947773545725979),(1079,3383424),(1080,783712103176716315),(1081,576527280542253112),(1082,2891904),(1083,4722884447410435317789),(1084,3481959),(1085,1914086473058533414),(1086,3088512),(1087,1058449279075893423),(1088,119311240405195),(1089,3514711),(1090,576522881690370096),(1091,3547423),(1092,70728580490922936001708078),(1093,8781708627814261244046),(1094,11142297321521979711530),(1095,3023151),(1096,3506304),(1097,2351232),(1098,576491542320398358),(1099,2482463),(1100,8191322754810400415879),(1101,11142315338119512449038),(1102,1094477525801844870),(1103,576511335945814042),(1104,999917328803635350),(1105,123709823869082),(1106,1139547611231568050),(1107,3514721),(1108,3481935),(1109,70374113460238),(1110,93693927983656080322551830),(1111,3514703),(1112,2744623),(1113,986374640459989126),(1114,157231907782663),(1115,61484137894018148777336250832507191355),(1116,3416379),(1117,2580767),(1118,707150362641645626),(1119,102814874558598),(1120,3121499),(1121,183631797157962),(1122,247613398103517356856353030178),(1123,3440768),(1124,139103322218696),(1125,3481903),(1126,1544765462205054998),(1127,3449175),(1128,16712106200),(1129,3088727),(1130,576487143736918030),(1131,3547439),(1132,9150593984536427307062),(1133,3416445),(1134,1121515064739922056),(1135,1121530462063755417),(1136,14315123807345938333762),(1137,15973753047),(1138,103366643826827),(1139,8781713157803979792559),(1140,2580791),(1141,13577871088677286715472),(1142,1094504467595583658),(1143,3383631),(1144,109411771653769707727052827),(1145,3416411),(1146,2842967),(1147,136354475286653),(1148,16644833409),(1149,136351119843374),(1150,138548666703896),(1151,136904298659993),(1152,136904298651801),(1153,11326598117525976858630),(1154,70728580490904793589858333),(1155,13208413754460270542886),(1156,1008926173768187931),(1157,1035930179346415643),(1158,576509136654090262),(1159,9150548926544216793134),(1160,9298167939323382202461),(1161,16913375441),(1162,1400645325454360590),(1163,2028448957264014187361744988487686),(1164,247607956756593337525648572422),(1165,133605831188693),(1166,13873000952519625441336),(1167,113643749955256794804297784),(1168,3416435),(1169,11142315338119445266446),(1170,119306676412550),(1171,14020628948305098670140),(1172,16980476124),(1173,9150422825756194070571),(1174,12617908281),(1175,13208332681418425950255),(1176,1071985919098314891),(1177,1071985919097937963),(1178,1661854653933207566),(1179,282281160218219458583758716934),(1180,8264979077780931534899),(1181,139102985822269),(1182,13651108582383788974135),(1183,16980541660),(1184,11585073225236054728730),(1185,2974007),(1186,139102986403949),(1187,1950091627960090666),(1188,1661854653933240334),(1189,11437445227251558137903),(1190,9187311810301770711063),(1191,3187019),(1192,139104597278907),(1193,13577600845760602931280),(1194,114852675792884724251983932),(1195,9335151508264073208012),(1196,111225898334040836727767088),(1197,3449191),(1198,1013431426891808968),(1199,121510599164104),(1200,134704738697416),(1201,123709622509772),(1202,136904298930380),(1203,121510196510920),(1204,16712007896),(1205,123709890977992),(1206,576509136654090295),(1207,113643749955257344492765209),(1208,136903694680169),(1209,1121530463070650568),(1210,1914089222441615402),(1211,316946806196318497931247566862),(1212,1418660274055233550),(1213,176),(1214,1425552),(1215,1507507),(1216,179),(1217,16040878255),(1218,16616688732438838669006218255830958086),(1219,1099011915781652655),(1220,38690238400125353480118301),(1221,8154442781860312883387),(1222,9150657044280013029447),(1223,8302034751048260427926),(1224,123709958062285),(1225,9150598492536249622680),(1226,136905573728361),(1227,8966176068551893532811),(1228,123709958095049),(1229,1049462423135387849),(1230,119311374540934),(1231,1558314197728321565),(1232,1139544861244612796),(1233,12550865053),(1234,576529479565672540),(1235,2028456387322249135360833805762570),(1236,2842911),(1237,1013431976714674321),(1238,4722929499351238246456),(1239,13577632370957994524752),(1240,70374113493006),(1241,95667713343534),(1243,1013431975707648145),(1244,1099011915513651410),(1245,9187491980683735875734),(1246,8634076146574324023500),(1247,1139547611298758872),(1248,4722929499351238410332),(1249,62478645016754015887189892800768319576),(1250,13356005721448725102666),(1251,330785534982535819772487963261839738257433),(1252,1286297),(1253,783709903885025303),(1254,3473536),(1255,3022976),(1256,157236001456135),(1257,8191345281055680241869),(1258,123709622419609),(1259,1558304301117038621),(1260,85772107710481),(1261,85772108693528),(1262,12765709902292852490266),(1263,9335124487216131842250),(1264,16309305554),(1265,136905506963639),(1266,4722911482202137485337),(1267,576517383058546743),(1268,15052993570294320398402),(1269,136905506832567),(1270,123156980310062),(1271,2744448),(1272,70373710807054),(1273,16309174457),(1274,12616933425),(1275,95667981393966),(1276,37635094579124746490570742429837832925039735357474),(1277,114852675792886373922201692),(1278,13577380161132188991585),(1279,183632468197446),(1280,16980050077),(1281,576493191252230170),(1282,95667712958510),(1283,3408000),(1284,1932092624492707862),(1285,65590645865648801595408430),(1286,2720997204909177119669339023790853777802330158),(1287,2028466291749552949036331521163270),(1288,247615514129584100224161562642),(1289,576493741612023834),(1290,3121280),(1291,576529479565672508),(1292,136905506881720),(1293,576517383058546710),(1294,1441945),(1295,8486502191785355919560),(1296,4722911466257004249113),(1297,1540279456911474713),(1298,4722929492202868924445),(1299,8191327264458147061898),(1300,8191345281056082944210),(1301,123709823869144),(1302,1441849),(1303,1540287703315832914),(1304,103366642786331),(1305,123709958094937),(1306,1950088878576943126),(1307,4766915954828581341205379601334318),(1308,1507485),(1309,136905574121651),(1310,1121529913314705497),(1311,576522881959002192),(1312,71939757254709658328088714),(1313,2535581007852255610590876081127458),(1314,4722911482203815600216),(1315,4722911475605067718681),(1316,124524082331787358938792016),(1317,12349456528),(1318,9150657044280013029574),(1319,15772475614),(1320,1507389),(1321,1396163716999209010),(1322,136905506963634),(1323,1414180314800414762),(1324,64986182951343388093063214),(1325,1414180314733232170),(1326,4237443787375949556520113705477669348962672686),(1327,13651712129607257571410),(1328,103369577728583973072322606),(1329,111225898334040836727963728),(1330,8670983146620136865997),(1331,576517382991380494),(1332,1558296054712582203),(1333,1253437),(1334,1558314196654506013),(1335,12617965721),(1336,1540145),(1337,14020354228727829135452),(1339,950329897300754523),(1341,1558361475721683018),(1343,57494040027610030316901101398561349678),(1344,931042135440921994812029796393),(1345,21270183533375360719054427438841348130),(1347,73148203422957272563351750),(1348,1558361475721682970),(1349,999917878962077779),(1350,16979828889),(1351,8781695141208057897161),(1352,8966176093294126883017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2498365,get4 s2498365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2498365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca4dac2af0d75 0x2192380c3350e02 0x26d453f48658a76 0x26d6203853b0962) (w 0x19fe3d2867f0819 0x145a53ac8650f45 0x29f629d8a798962 0x11253fc48b0cfd)) (q (w 0x1c0417b87a31522 0x138c27786150cd6 0x1e5c3cf85210a9a 0x2122542c7a10742) (w 0x1aec17882af131a 0xcbc29d84b10a2e 0x1ea43d08a850e02 0x1e941a283a1080e))) (q (q (w 0x1e5c3cf86150cd6 0xcbc2c1865c865f 0xaac16882ad0de2 0x273442f88af0bee) (w 0x1e7c3d288c71122 0x101c24387a90f2e 0x19fc21b8433086a 0xaae53f866d0f4e)) (q (w 0xcbe2c6836d0ad9 0x2122380c5830b49 0x29d24c6c3a90812 0x1e9c3d084ad006e) (w 0x1e5c3cf83d10d62 0x1bc438084e3057e 0x263415b82b9055a 0x2244467885f115e)))) (q (q (q (w 0x10d43cb879f118e 0x1e643d28433086e 0x19b433f87a90556 0x163c2b7403794fe) (w 0x19b611e8a508557 0xc4e189830f0665 0xccc01c800d0be1 0x2441b4467f866e)) (q (w 0x19fa378c3a9075a 0xae41d483ad06c2 0x114435086a30cc6 0x1bbc271870088a3) (w 0x1e84256861709b2 0x19fc34346a1894e 0xea41d6809106d2 0x1bbe1a082b90d47))) (q (q (w 0x1afc463885f09e5 0xb4415644f38c2a 0x1bc41aa868300b2 0x1e9c3cb879f0752) (w 0x15440dd85c480b3 0xf440b3852f0c2b 0x15e454085a509de 0x281c46d88c710be)) (q (w 0x1692341c9cd0bee 0x219235fc54d0b7a 0x1a0c3d38059056e 0x233c3bd87970f3e) (w 0x27e2378c7a1118e 0x6d40b3498d8af2 0x15444c684ad0a06 0x1e7c37887a30a46))))) (q (q (q (q (w 0x1b24437877b0f2e 0x1e944e685f7140e 0x13bc1e884e50d62 0x110c35f84e309e2) (w 0x217c3cb879f088e 0xd144e685f7118e 0xa4414d46bf8f4a 0x1eac4c6c23d0de3)) (q (w 0x1bc4128874093f3 0x1e7c2288a7582b6 0x11463d5877b0f2e 0x11243af85770df5) (w 0x27e443984510862 0x224445788c7119e 0x1d02224c7ab068a 0x2cc071823d01ea))) (q (q (w 0xbb417483ab0b56 0x270c26c835509c6 0x1a8c25882b70a62 0x1e5c29d84490f4e) (w 0x231c42f88cf0ef6 0x1e941a28891115e 0x1ea43cc890f0d7e 0x155c1d540e3806e)) (q (w 0xc3c19a8501028e 0x27e44398451062e 0x281c36488c7119e 0x11261a28891115e) (w 0x1e7c1e886f30b05 0xd542b644518f2e 0x14040a384a70756 0x114418b830f066a)))) (q (q (q (w 0x1bbc4fc88730aee 0x38c3d184490f4e 0x233c3bd87970f42 0x22bc50386c9118e) (w 0x1afc3d283451122 0xdc3d48799121e 0xea42ab86a281c7 0x130415f865d0cee)) (q (w 0x1ea43bd879701c6 0xd144878799006e 0x22bc463885f119e 0x1a5a071c7a51122) (w 0x2cc2b081ef044a 0x8f45004449847a 0x11141c6875f10e6 0x243c35f87ab01c6))) (q (q (w 0x38e01b87a90f32 0x157c2ae809706c9 0x111635884aa871b 0xc141808867144d) (w 0x114624184270852 0x22ca298c4830bb1 0x120c213842b06e6 0x19de11e8a388cbb)) (q (w 0xbfa1e3c0d1078d 0x1a5e19b83330072 0x12341c684c30952 0x198c47086710d02) (w 0x1e7c2bc85a509d6 0x231c42f86eb0f2e 0x110c2238891115e 0xadc1e387408987)))))) (q (q (q (q (q (w 0x24246833302aa 0x10a4178804d022e 0x120c2188371084e 0x13ca1e3c44b0ebe) (w 0x1e7c1a083450986 0x15e422184470f2e 0x130c34187a48987 0x111c22183c70f4e)) (q (w 0x1ea43bd87970f3e 0x38c1d080370f36 0x21ca071c891115e 0xc0a1e3c7ab131a) (w 0xf1c2bb85cf14ea 0x38c3d487ab0862 0x29640688a0481c7 0x24163889881a3))) (q (q (w 0x120c1808305056a 0x38e24580e28607 0xf1e24183711451 0x1ab2261c6610da5) (w 0x11241d544f381c6 0x198623289f68893 0x1172331c2c70779 0x120c1de8451058e)) (q (w 0xad42718a8e88a3 0x145c29085350a9a 0x198449446838a76 0x15742ce854d0a42) (w 0xdac1818683094e 0xf24228835506e6 0x1e9c3d483df0e82 0x2a0c3d586b5121e)))) (q (q (q (w 0x1e6c3bd87970f3e 0x1bac3d484f3006e 0x38c4e685f7118e 0xc0e3d387a5068a) (w 0xe7a1b5c57913f5 0xadc163884908ba 0x4f21b9c483077a 0x484143846500aa)) (q (w 0x55c3ca875f0e46 0x3443c981f302a2 0x29d43af439f81a6 0x212422e82f10cba) (w 0x114615b82cb058e 0x1e4c44a85a10ac1 0xf1405980d3073e 0xf241b9835508a2))) (q (q (w 0xdc3cd890f0906 0x1bac27983df0e82 0x1eac44888af118e 0x1e9c18187a306d6) (w 0x38c3d28a0711b6 0xdac3d586b50f52 0x1ea43d383030f46 0x27342fb8a0711b6)) (q (w 0x15aa071c7a501c6 0x544178875f0236 0xef406882b71092 0x22bc07183710782) (w 0x120c1e487a51122 0x13cc01b879b121e 0x1141578538806f 0x136a022c53b14f2))))) (q (q (q (q (w 0x245a068c4e105c2 0xc7435d40e380ca 0xf12181c4b114f2 0x83c13943738596) (w 0x464139439f84ea 0xdf20d6c1ad0233 0x2994228c42b014a 0x11fc15984570602)) (q (w 0xdc506879c89e7 0x9e42e2456b8f52 0x1acc35585f30a5a 0xe8c2ae84ab0d62) (w 0x12741998a81057e 0x1dec3cb879f0792 0x22bc2fb856b0af2 0x2734375885f11b6))) (q (q (w 0x1e944638a071122 0x1ea43cc842705e2 0xdc3ce847f09fa 0x10c422d8714893b) (w 0xdc3ce87a90af2 0xdc451879c8ad7 0x15ac24e837d014a 0x13cc09682b10b32)) (q (w 0x1eac3d380370f3a 0xdc37e879c825b 0x127601b879d1332 0x1bfc15f80c7075d) (w 0x158420b84ab03ee 0x233c37588f30aba 0xf4435888c7140e 0x43411c843f0876)))) (q (q (q (w 0x175c37e82af05a2 0x1dec3cb879f093a 0xd743d5857909fa 0xdc3ce87990f36) (w 0x9742e342398f52 0x23cc46d85610826 0x10c44638a070dd6 0x4b43cd835d0472)) (q (w 0x1eac3d385790f32 0x112448f412d8f52 0xdf4213423986b2 0x79418d81170566) (w 0x1d7c4cc84a11146 0x1e9429185c504f6 0x236c3d487a70af2 0x1e7423f87a3140e))) (q (q (w 0x116c38b449d806e 0xdc3ce849d0862 0x236c3d487a70af2 0xd74370449d940e) (w 0x281c479849d0f36 0x1e9c3cc812d0f46 0x254c14e412d8f56 0x4b60968794893b)) (q (w 0x10a42b880f9024d 0x16662a385a68ad7 0x11fc32ec99901fd 0x2182330c0370f3a) (w 0xf4435884af149e 0x17242e3852d0afe 0xf9427e8a0711b6 0x116c3af827b0f4a))))))) (q (q (q (q (q (q (w 0x1e7c23f86610862 0x1e643d587a90f2e 0x3fc16885550f2a 0x198601b879d025a) (w 0x1a0e1e483fb14c1 0xbcc17c89d10e1d 0x2782356c4150826 0xbc453d46b586aa)) (q (w 0x1b4e02280af0d7f 0xea420882f30d55 0x12bc35889e106aa 0x1e8443082bf094e) (w 0x1e5c3cf84fd0da6 0x4b42aa87990f52 0x231c46786610f36 0x1052370ca0711e6))) (q (q (w 0xf9417b852311e2 0x1e543d586e10f46 0x1b2447986610f36 0xdea370c7a5140e) (w 0x1140578307000e 0x1ea427e84af10c2 0xac415785550f32 0x1e7c21d83d10d62)) (q (w 0x1eac370843f0f2e 0x3fc16886610f36 0x1b8601b879d025a 0x105c35ac4a70d69) (w 0x1e8c08682f7138a 0x281c47986c90dc2 0x4b4330879b0f4a 0x21ca096c7ab0f2a)))) (q (q (q (w 0x128c14d83c9047a 0x1bf2330c5c704ee 0x31c37f46e188fe 0x10ac08f837c8ddf) (w 0x115c250831b084e 0x1e7437e81e50566 0x1e8a08fc12d006e 0x10c41e4836b146e)) (q (w 0x1eac3d289990946 0x8e21beca0711b6 0x14b40b38a430d56 0x10c42e385c3037e) (w 0xdf419d8a811332 0x1e643bd87970f3e 0x217c37588cf0f4a 0x17dc50388db118e))) (q (q (w 0x1eac3d38579139a 0x11244d6423985a2 0x231c37588cf0792 0x8e408f437d8af2) (w 0x47e3d480370f3a 0x8e601b879d0cba 0x112650388db0cc1 0x21aa32ec71b04e1)) (q (w 0xf942918277138e 0x1a8a330c7a50f46 0x1e8415f8059067e 0x15fc2ec86610a76) (w 0xf241fd87410892 0x1ea43bd87970946 0x233c09687990f56 0x1e9444888af118e))))) (q (q (q (q (w 0x10c408f80ff0aaa 0xdc3ce8239080e 0x148c13b849c80b3 0x17dc3d287a307ca) (w 0xc4435543e5939a 0xccc2a68a490d62 0x218415f84e5095e 0xf9427e88650f42)) (q (w 0x16419d82e505ba 0x1eac3d487970f3e 0x2244457886f0f32 0x15543d289cd0bee) (w 0x8e4218811f01fe 0x1e8202cc0370f3a 0x1394330844990ca 0xb7c17485ab0e82))) (q (q (w 0x217c3d283c907f6 0x21a224ec0ff118e 0x244c1f28553136a 0x8f424e84a30676) (w 0xa1414e829b03b6 0x4b43cc87ab0f52 0x27342fb8a0711e6 0x8e423e84310f4a)) (q (w 0x47c07f82af0562 0x1643cd80370f3a 0x1c0c35a89c480b3 0x47e50386c905ee) (w 0x8e62bc835d0d49 0xb7448984d905b5 0x129c252833b05ca 0x15e41ae855d06fa)))) (q (q (q (w 0x231c37587a50f56 0x271216dc2af0f36 0xd7c3d184a70dfe 0xeac43284d906ae) (w 0xafc16080b90f42 0xb7c17486830e82 0x1dec3cf83c907f6 0x11243d1437d85a2)) (q (w 0xcd419b82f7057e 0xb9416e872300be 0x12941f2c33b06a2 0x1ea416d87a706fa) (w 0x231c46787990f56 0x22444578a070d92 0x1e6c37085d70f4a 0xdc3ce805908fe))) (q (q (w 0x129c2e0854e85b7 0x1b4c3d0886109ca 0x1e9c0ed811f0f46 0x10c44c58239053a) (w 0x1e643d587a905b6 0x17dc50388f3025a 0x1e6c2eb87a5139a 0x1b8415882af08fe)) (q (w 0x16601b879d00b2 0x4b614d821b01ed 0xcfc11cc52d0a99 0xac416e8a8685b7) (w 0xac41638a8686fb 0x17061be84a2893b 0x127c1e48a5d1359 0x236c3d285790902)))))) (q (q (q (q (q (w 0xdc3ce8059140e 0x19863d587a70f52 0x79433084570df9 0x1572351c0370f3a) (w 0x13941c186b30956 0x154c4d68a430be6 0xcec0ed823d1502 0x15e4251829d0536)) (q (w 0x17dc463885f0dd6 0x1e5c3cf852f139a 0xf9c16884810ef6 0xdc3ce80590d46) (w 0x171c13b836b0b86 0x281c46d86610862 0x1e9c3d485790f4a 0x262c14e436b8f56))) (q (q (w 0x154c0ed810d0f2a 0x273447985f70826 0x1e6c21884e5140e 0x219438187a28cc3) (w 0xdc43cd86610f42 0xb9416e83bd06aa 0x128c21887a50676 0xabc24087a9093e)) (q (w 0xdac07f83e70562 0x16601b879d00b2 0x7941b5c3231251 0x1702351c9990942) (w 0x1e6c43b879907ce 0x232423784590ebe 0x1e7402c86a30862 0x25ea351c7a7006e)))) (q (q (q (w 0xcec2a886a583b6 0xfec4e583aa8d6b 0x148435a46d38792 0x104a35ac929094a) (w 0x1ad4218846f10e2 0x220c33385f70da6 0x1b843d28891139a 0x12043cc835d00b2)) (q (w 0x1e74351847f0f36 0x211a351c7a7006e 0xccc30b82f30da2 0x1ea443082bf095e) (w 0x1a8c2aa80590b76 0x2a2c33046b58f42 0x154c0de86b50f32 0x21943d084e50a9a))) (q (q (w 0xb9416e823b0f46 0xabc3d484a30676 0x11bc3af84310562 0x3fc4cc84590f36) (w 0x16401b879d0d46 0x1e944e685f71152 0x2ec30f81788477 0xeb435982430482)) (q (w 0xafc25785ab0996 0x21943d0886109ca 0x1a8c2aa87a909fa 0x231c42f895b119e) (w 0x1d0448280bb8f4a 0xfec16f82e90f32 0x10c411d83c907ce 0x11643cd846f0ebe))))) (q (q (q (q (w 0x1e7435180ff1332 0x8d211dc059006e 0xf9407f4243840e 0x42c032814a87cb) (w 0x1e8c28085250e1e 0xb0405d86a10dfe 0xd5c1af83a7057e 0xba436986830e82)) (q (w 0x1e7c1e483fb05be 0x1642dd87a90ef6 0x1a8c07f82d10aaa 0x11fc3cd87990bae) (w 0x1b24463885f119e 0x1e9444885f9140e 0xdc3ce823b0902 0x1d7c07e86ac8177))) (q (q (w 0x2ec252843108de 0x23cc45485f907ca 0x1e7c50389cd1122 0x3fc16880590ef6) (w 0x1e6c24087990d46 0xdc3ce823b08fe 0x1660c98262806f 0x2ee231845f0569)) (q (w 0x8ee28b83270a71 0x4b222fc2c90789 0x9c0c1446384ae 0x1e92013c4db09b2) (w 0xd54213461f868a 0xd8406083ae8cc3 0x147c02581ae8d07 0x1a8e27b8a8e8d43)))) (q (q (q (w 0x1ab622183cb0921 0x76c0aa813f053d 0x4fe4e685f70aa6 0x138c2dc82571409) (w 0x1e743d28345027e 0xb7c2f4413f806e 0x95c51c46b589b2 0x112c3af81550e82)) (q (w 0x4fc1e487a5081a 0x4fe3d5879d006e 0x213a368c257053d 0x25a2369c3950642) (w 0x107433c46e189ee 0x1144213467985e2 0x1bee12b829a88a3 0x5543af87410526))) (q (q (w 0x1c5601b86fd82a2 0x1e7238bc2570b71 0x60a09fc13f0e2a 0xf1426e80230462) (w 0x5e42f7861c8463 0x1c5618089de82f3 0x25a238dc53b0969 0x28ac3cd472385ca)) (q (w 0x1c8c2514793827e 0x1e4c22b81e508fe 0x1e4e01b813f0f36 0x211e46386eb0ab9) (w 0x213e22888810941 0x259422b83f308fe 0xdc3c983e90f36 0x138c26c4793827e)))))))) (q (q (q (q (q (q (q (w 0xdc30f885290c3 0x1bf43ce87930f56 0x129230fc0370f3a 0xacc0f246fd8862) (w 0x23c33f48538562 0x1acc1e882b9075e 0xbe40bc467f8d62 0x23c0c38013044e)) (q (w 0xafc1d784cb0666 0x15742b0867f0956 0x1a442a9854d0b7a 0x1e5c3cf84310876) (w 0x5e616d835d0ef6 0xc9c33fc3230949 0x145c2538a5e90d3 0x14ec1ae841105e2))) (q (q (w 0x199c37081e510d2 0x231c4ad86eb02f2 0x1b6444888af1106 0x1e944b484e310de) (w 0x13f430f80370f56 0x1bfa370c7a70f26 0x170c2a6857d0686 0x21de19d84a290e3)) (q (w 0x175c43b8149066d 0x4c43885210a2e 0xafc1d784cb011a 0xbc437087a1096a) (w 0x1bac0bc84130822 0x22bc441866712b6 0x224446386d90e0e 0x25a43d284e310de)))) (q (q (q (w 0xdc27e877b0f3e 0x1e9c1ae87ab0c3e 0xc7432840138f26 0x21a428b41798636) (w 0x79429d84cf02f2 0x101c543896905c2 0x4c3cc848110a6 0x13e43c9861f006e)) (q (w 0x12044b48a8705c2 0x1e4c20380130f32 0x4e30f8853006e 0x232429a85950b95) (w 0x129c35d417983ca 0x172e2ca85b285c3 0xdc30f817909ee 0x25342db41798026))) (q (q (w 0x224444183af0b2a 0xd740bc87a1057e 0x4c01b87a70f26 0x17044c881e48027) (w 0x1e642408793080e 0xcaa009c61f0026 0x22241a285230aae 0x10dc38182f70f4a)) (q (w 0x138c3d187a70f26 0x5e44b4803682f3 0x5e6009879d0f56 0x10341ae82d30785) (w 0x153429083f70e06 0x13043d283451092 0x1e7417b877b0f2e 0x21bc36c84e302f2))))) (q (q (q (q (w 0x1e8c4488667115e 0xb4e3d387930026 0x22dc0d083630be1 0x10cc14689e90f2a) (w 0x1dec3cb879f086a 0xa3628085210a0e 0x17bc310810d0345 0x1c0c20a83630076)) (q (w 0xb0c15d81b9051a 0x12a426385070a02 0x1bac36482d30f42 0x231c503866712b6) (w 0x1e9c3bd87971122 0x1e4c00987a305ee 0xa3627181790f3a 0x5e2169c33b1185))) (q (q (w 0x5e614680370b96 0xa3624e85d70d45 0x170a195c4310d21 0x153419587030aae) (w 0x21bc44486d90e0e 0x5e43c982f70f4e 0x4c3d187a50a46 0x1eac01b896909c6)) (q (w 0x1e642408a868657 0x105a1b1c2b7057e 0xbdc3d3835d0412 0xcac3c980130f46) (w 0x19441698a868413 0x19fc10487990902 0xdc44888af0cce 0x4c3d182f7080e)))) (q (q (q (w 0x23240f288530f26 0xdc27b81790656 0xadc28a84d883cb 0x1c0c21886910666) (w 0x1e9c44888af06ba 0x1e4c17b817903ca 0x82600984b70f46 0x232415b89ff0ca1)) (q (w 0x1e64240828d0462 0x101c44888af0412 0x4c3d182f7096e 0x7942dc832b0f26) (w 0x14ca0f2c03702f2 0x15140dc80c30986 0x140428382d9062a 0x256c3648333098e))) (q (q (w 0x22444638a07115e 0x7943d084a906c6 0x5e4429832b0b76 0x1e7c00987a305ee) (w 0x1e4c20380370b36 0xd6c36b40138f4e 0x5e61ae8a2e8187 0x1e641ae83fd1415)) (q (w 0x4c01b861f07d2 0x5e2009c7930f4e 0x1bac46340b18162 0xd14291847a82f3) (w 0x7961a28a628373 0x162c104c2030ae1 0xa860ed82a0851b 0xb4e15b82bf0891)))))) (q (q (q (q (q (w 0x128a18ac58711a1 0x1c142b6432b8902 0xafc26384a706c7 0x231c4ad832b0f32) (w 0xb942718853080e 0x3fc1fc84f70f42 0xf0e01b8013027e 0x1e6c1fbc47f0945)) (q (w 0x3fc1fc82e50786 0x162c01b8013027e 0x1a221e1c0370026 0x9c43ca825d112a) (w 0xd542b4841301f2 0xfe41e283bd0166 0x1e6c11e803701fe 0x171c13b88910cce))) (q (q (w 0x4c2bb886f0e0e 0x128a219c13f0902 0x1204219844985ba 0xfe41e185b30b72) (w 0xdc09f801301fe 0x52420944338f56 0xbe4034870f075e 0x1e641698333066e)) (q (w 0x14b429187a30866 0x22bc44186670b86 0x1e6c43788910e0e 0x1eac168877b0f3e) (w 0xfe41e185b30aee 0xdc009813f01fe 0x1d7c13d87948867 0x10bc22d8a270242)))) (q (q (q (w 0x11fc1b883c70cf2 0x131c27486108243 0x11430c87a1095e 0xccc34b82f10ce2) (w 0x1e8c090879905a6 0x171c296852f0a46 0x1c1c457895b0b86 0x101c4378891118e)) (q (w 0x15543bd879f0866 0xf0c2d985770f56 0x4c09f80ff07f2 0xb842634045806e) (w 0x26d425187a10bae 0x148c2a287a305a6 0x199c4ad85c30a42 0x21bc44888c70e0e))) (q (q (w 0xabc3cd832b0f32 0xf0c2d985770f56 0x4c09f80ff07f2 0xfdc022833b006e) (w 0x3fc1fc80450676 0x1e9401b8013027e 0x1e641f284a4808b 0x2244457849f0902)) (q (w 0xfe402284310f36 0xdc009813f01fe 0xfe402284311456 0xdc09f801301fe) (w 0x4864cd85b2808b 0x4c07f83f90b0e 0xb4e022813f006e 0x1e6415f850906c5))))) (q (q (q (q (w 0x138c429848108fe 0x161c2d984f70f42 0x4fc07f83f9008a 0x4e16980370026) (w 0x16da01bc27b0a25 0x2ec21540458b2e 0x4fe086814a8177 0xb4e15a85351251)) (q (w 0x11da170c5790b8d 0x5bc264432b8562 0x93414d416f89da 0xf4437985808787) (w 0xf9618e895e878f 0x227a1fbc2870cdd 0xe2c1e34433821a 0xdd406a83c08717))) (q (q (w 0xe2e1c585c281ab 0xf1e15782b307fd 0xffe10c821d0535 0x52a105c20b04e9) (w 0xf4437942759352 0x1e603c802e88f7 0x1bb2261c6f90b49 0xd741d544e99106)) (q (w 0x144e1ae83a88a13 0x114228ac89d04e1 0x155e4b283e908ae 0x8d2169c8c905a5) (w 0xfe4464456983de 0x173a2cbc4a30942 0x10b400945c18b1e 0x10b42cb87aa885b)))) (q (q (q (w 0x172e00989ed11f6 0x25941fe834f1365 0x4c3d285e10f52 0x27b42e5849f0c33) (w 0x190c116461f8026 0x187c39188c88c43 0x172c30c842d0f56 0x4c47d801313da)) (q (w 0x172e22c84a0885b 0x1eac30cc2530de1 0x187e00987a50bba 0x173c328c2190535) (w 0x19e6129824e8ce3 0x4e009861f11f5 0x13ea30fc21d0b69 0x15fc521467f85d2))) (q (q (w 0x1a464b885528d13 0x293236bc1030825 0x28400446e18962 0x6ac28d46ed8046) (w 0x1d7e258851e8e0b 0x17223bdc1eb03ad 0xbdc20a479384f6 0x13bc2788a428f2b)) (q (w 0x41408485f08f3b 0x41c08585ee8f3f 0x11b423482b48f43 0x1e9608e82728f47) (w 0x15b23d4c4a710c1 0x12c43d5c397071e 0x218610785ce90a7 0x762434c39512b9))))))) (q (q (q (q (q (q (w 0xbdc28348718366 0x2226101826e90ef 0x147c28c831f060d 0x11ee23d8700913b) (w 0x26e09e809b0281 0xad209ec53914f1 0x214c35a870185d2 0x295244fc4b10a76)) (q (w 0x16742e148b38406 0x9cc051826e916f 0x23c60f181ca9187 0x73247dc0930d6d) (w 0x7cc2af490582d2 0x247e27c8968921f 0xf124a6c5210aa1 0x154a4a9c3bd0dda))) (q (q (w 0x18bc0e6495d8db2 0x25640ce89488c5f 0x25a61b889e09293 0x137a4b8c1a7073d) (w 0x5b448c498b85d2 0x78c393416d82ea 0x266e0f98560931b 0x7224d4c5210a35)) (q (w 0x7cc11449b391ae 0xaa425c8918936b 0x98c0b485689387 0x15a646b85fb0392) (w 0x17124e3c173101d 0x12a42af49cb8a46 0x83438085b493a3 0x1c0429a869c8e03)))) (q (q (q (w 0x3ac3d585870ade 0x147a29ac5870ade 0x1dca34ec519063e 0xcda380c81302a2) (w 0xd1c2a949df857e 0x27de31581ce93db 0x1ed24fcc17311a9 0xba427c49c7938e)) (q (w 0x27fe06483aa93f7 0x28ea216c94b0859 0x1d2a4a5c56f13f6 0x26741dc4a0582aa) (w 0x1dca0d7c1af0006 0x3ba4cec7d301f6 0x5fc2708025003a 0x8440d781ab0012))) (q (q (w 0xabc2d884010406 0x11fc09e851f0d6a 0x14ec1d883630842 0x15b40538535149e) (w 0x764a587ab0ade 0x27f2012c3450669 0x7407541af8bca 0x14e428c401d8ade)) (q (w 0x251c2ea40eb8d3a 0x14660f587368803 0x7540e98047003d 0x15ba00fc2731186) (w 0x34416642738432 0x16c625884e08a73 0x9ba35ac35d09a1 0xadc27047ab842a))))) (q (q (q (q (w 0x251e1c8837a9187 0x17344a5c3270a6d 0x14f42ec49fd8b9e 0x1eae10687aa9417) (w 0x283621b84390ef1 0x17cc513c6b30959 0x28ae17b83329453 0x50251bc2f70669)) (q (w 0x28ee23684a1064a 0x258a44ec53d1139 0x14ec26f4a49863e 0x1da4225880a94ab) (w 0x15e439b4a59941a 0x264423e4a5d8e76 0x161c2e64a5f893e 0x298e141829a94c3))) (q (q (w 0x1c3a43fc20310fd 0x252a53ac2f905e6 0x1eac2e785cd0352 0x6a444e4a798432) (w 0x222e29e888a913b 0xa0c53dc7ab0535 0x1b2e2bb86ca94ff 0x2a0e15782b108f9)) (q (w 0x2662488ca591221 0x10c45194a599506 0xa0c53c829a9467 0x11fc240837a94f3) (w 0xd3c1a882b4950b 0x16d44fd85b69517 0xc1408d842a93f7 0x75c02481b2951f)))) (q (q (q (w 0x2a46272854e8093 0xa622b3c5670969 0xbdc4d84a93850e 0x1360268122952b) (w 0x48e50388f30f29 0xdfc5438005059d 0x17742918a3e859f 0x28fe0ce850286ff)) (q (w 0x2a1e17482df10c9 0x2a5e166800506f5 0x27b254cc8b10399 0x13dc15a4a9b8db2) (w 0x20642f18842953b 0x21ec4e648f791ee 0xf643a2487b8952 0xf643a14a9f8fae))) (q (q (w 0xb9427d4aa18f82 0xf4c1ec874c9547 0x1d641ea8816954b 0xf7c3a443d5954a) (w 0xafc2654aa58fda 0xac41598352954f 0xf5455287f89553 0x2a9617b883687ab)) (q (w 0xba555c6d90a99 0x13a42b1402f85ce 0x1762274c35d0a12 0x17944f74aad8a7e) (w 0x232c01f81ca955f 0x10dc4a789cd05fe 0xa94356849111c2 0x154425d852d10ea)))))) (q (q (q (q (q (w 0xae44e785e50aa6 0x17945578335066e 0x95c4d1403f868a 0xd1431a803e85ff) (w 0x1ab6036814a807f 0x128a43ac45b1145 0x2a2c0f6494f92c6 0x2abe05680f6939f)) (q (w 0x239a422c4831089 0x17744ac48e78a7a 0xb862ed82e092b3 0xdf24aac5dd12a9) (w 0x5944e1437d85c6 0xd9e15383669387 0x29120f2c5e503c9 0x176c4d64a458bc2))) (q (q (w 0x10362f2840c935b 0x290a540c5e11501 0x12ec3ce4a43897a 0x1a2625e86888f3b) (w 0x1c420b6c15f02d9 0xfcc2ab47118976 0xfe2ee803e8aaf 0x36e06d800501b9)) (q (w 0xb6a06ec47f14c9 0x14ec09e42db8bba 0xc0e29d8302827b 0x291a370c53b0dc1) (w 0x11fc2ab4a658bb6 0x25262ee89488aaf 0x2ac640c81510ef1 0x74a559c4a90991)))) (q (q (q (w 0x25942df40498092 0x2ade35984ae956b 0x20ba55cc20f046d 0x5f44fd4abb857e) (w 0x1aa63548336957b 0x2afe26d80d109f5 0x91630086450489 0x180641784e51085)) (q (w 0xb8226ac4d50add 0x139441f464584f6 0x139441a4ac19056 0x14e42704ac3904e) (w 0x1ff428487ec8a73 0x15e43fd4ac5902a 0x11fc5564ac78fee 0xc617680309593))) (q (q (w 0x9c2565c47f0855 0x34c11b4acd813e 0x15761ae855c959f 0x27b2568c46d12c5) (w 0x9f40b34ad389ca 0x20f42bc883895ab 0x1496292891695af 0x2b663bb84411011)) (q (w 0x1846308865304fd 0x1f02184c31b0611 0x2e428446538af2 0x2a8655087b095b7) (w 0x7a56ec4e50b4d 0x15b200fc1a90a7a 0x4742154adf86e2 0x2b8e44183ae95c3))))) (q (q (q (q (w 0x147628d871b0a39 0x81c1218023046d 0x1c6e1ec85088487 0x2b9617282e30b71) (w 0x10ba573c09f046d 0x5f411a4ae985e2 0x176c50a82e095d7 0x104c36585c695db)) (q (w 0x21bc33387070d97 0xcec19b4aef9122 0x2bce15f84cc95e3 0x290c3ce83d70b49) (w 0x7cc1154af58bb6 0x5e60bc856095ef 0x7222b0c0fb0ed1 0x1dc2230c55f08c2))) (q (q (w 0x161c2da4af981f6 0x2bf6254880095f7 0x158257fc2f70ff9 0x250c1144561821a) (w 0x7cc2548173147e 0x2c06143826e9287 0x13d418883870d85 0x158c2af82d5031e)) (q (w 0x72426484cd0a0e 0x232c254819d1286 0x248431f86e910f2 0x5cc0f982290c76) (w 0x5a40c981d28d87 0x32405b87489287 0x1eb40ce87ba9607 0x4ec0208056960b)))) (q (q (q (w 0x2e43d840418282 0x1eea02bcb030e86 0x5543964b07946e 0x5cc4da4b0982a6) (w 0x25e64bc82669617 0x22c60e588b10669 0x1752586c06d1135 0xb8c42249b39366)) (q (w 0x17744e6484585ba 0x2c460368338961f 0x3241164b13857e 0x2c5e10182aa962b) (w 0x8ba58cc06d0399 0x59a58dc08d03e2 0x4fa58ec4bf0312 0x18c2f7413f80da))) (q (q (w 0x2b164418ac4963f 0x2c8624180c90fd9 0x266a591c16b0399 0x13144da499b86ba) (w 0x175437c86430b4e 0x3ec32444c590de 0xafc17b8826964b 0x28fa593c337066a)) (q (w 0x7ac14e4b298a46 0x2cb610385709657 0x18d2597c3970805 0xf42598c5dd068e) (w 0xd2411c4b338886 0xd261a289588473 0x2566223844313d1 0x2cca182c3050a3d))))))))) (q (q (q (q (q (q (q (q (w 0x15e45144b33888e 0x2cde27789e8966b 0x136626c82dd0bd1 0x1242100c20104e1) (w 0x8fc2f945e9916e 0x2ce602a8136916f 0x243e3fb8ac7121d 0x140a156c3430559)) (q (w 0x22dc4f44b3b8dd2 0x2b365668236967b 0x16da59fc1090bcd 0x3ec3b34b4187fa) (w 0x148c59d8b0e9687 0x171c1e486fc968b 0xe4c2bb8a8b10e6 0x1bf643787070ade))) (q (q (w 0x2d1e24f84691515 0x26dc4ea8b498946 0x15d41c9837a9697 0x2d3e0b4822e969b) (w 0x1b2e46d88f30d95 0x3e407d88750ecd 0x2d4e2ee85d496a3 0x2d563b389c90e91)) (q (w 0x22ec0a54b5782aa 0x2d664e487669177 0x1ca40a9814f16a9 0x1faa5adc1eb16ab) (w 0x1d9a5a8c10d16a2 0x2d6c4bd4b5d851e 0x2d7e2fb8b0e96b7 0x128a468c58b11a1)))) (q (q (q (w 0x3142f34b619516 0x24762bb891c96c7 0x2492544ca890ae1 0x86c07980ef0036) (w 0x97444a401b842a 0x249619189d484bb 0x16125b2c18f0b4d 0x7cc5924585870e)) (q (w 0x2d9e0888a02964b 0x127c25083f51515 0x161e2c385ce96d3 0x1d9a5b5c1f30c91) (w 0x178456e4b6d829a 0x2dc60a6874896df 0x2dce2ea88d71631 0x23b400e8521124d))) (q (q (w 0x7c458d8648924f 0x5ba58dc5d50c86 0x17bc2f686b1095e 0x12c44934b758bce) (w 0x31411f8918924f 0xa5a5bcc0bf16ef 0x12c42b78273043a 0x7bc0ed81730fe2)) (q (w 0x2dee13181cb039e 0x9840a580c516e9 0x8bc5bb822896eb 0x17e40b98b1b16ea) (w 0x256c2ea86431122 0x2dd60ca819b118e 0x148419a848d0b91 0x14ec3af88ed05e2))))) (q (q (q (q (w 0x2dec0c98b750fe2 0x1e043f787db00da 0x22bc3fc87990f62 0x17542fd88d71122) (w 0x1fb42ef886f0e0e 0x2dde27e85550ff6 0x2dee11f816b0451 0x2ddc5abc27b16ad)) (q (w 0x1f1c3fd87ed16b6 0x524516822c96ef 0x5cc0e481cf03b6 0x6f451f4a2d8fe2) (w 0x179c35985ed095a 0x73c0b8816b0f3e 0x28b4260806d1136 0x1f6c13381050212))) (q (q (w 0x6742aa87810fde 0x29c40e441bd8fe6 0x280a516c277033a 0x28b2538c10503e2) (w 0x2d5c0de4a2d82d6 0x2d6c3cc87b116ee 0x17542fd864311ae 0x1fb42ef8a070d92)) (q (w 0x8ba0dec7c70ff6 0x2dde0e78b578292 0x2ddc0b8816b1385 0x280c131810904f2) (w 0x17ec32188d714e2 0x3144e14b7d8baa 0x1314117823f017e 0x7cc2ea864302e6)))) (q (q (q (w 0x17cc0b589b4898b 0x131425586b3116e 0x190c3c087ef09fa 0x2df40ca819b0baa) (w 0x6743f944c583e6 0x243c0f98b7d098a 0x1bac0de87f7158e 0x1e643d887f9118e)) (q (w 0x1fb42ef87c716b6 0x7743fa41bd8ff6 0x5ac2f385ed1387 0x1b40e581cf02e2) (w 0x1e043f787db0212 0x12bc0c784c896fb 0x17c42f386b30bda 0x7240e7806300ce))) (q (q (w 0x89c0a54b7f82e6 0x280c0368b81839e 0x29c45ad879916fa 0x175446b88910bf2) (w 0x1f1c3fd87b10bbe 0x2cfe0828b3e96fb 0xa5a45dc8bb04d1 0x95c3f6815116ba)) (q (w 0x5540e6874903b6 0x177c0b985d511ae 0x249c3f8806d0fda 0x6743f981930f62) (w 0x1fb42ef886f0e0e 0x17b40ed8b2296bb 0x31412b85e7052e 0x5540a58749017e)))))) (q (q (q (q (q (w 0x1b43c087ef0fb6 0x2d74591c27704be 0x22442ea85f911ae 0x66c3fd85df0f62) (w 0x1f1c3f68b7d032a 0x17b25aecb5b0f32 0x9e40b8816b167e 0x235c501826316ee)) (q (w 0x2dde2ea85fb0c86 0x17ec4a080fb16b1 0x177c0aa87490baa 0x2ddc0cd81951646) (w 0x22442ea85f911ae 0x6f45ae87f703e6 0x1fbc3ed87ed0bbe 0x2d6c3cc87b10f02))) (q (q (w 0x284a0dec7c70ff6 0x176c3e381bd16a2 0xa6a591c7fb0ff2 0x2dfc3f884b104e6) (w 0x1e043f787db09fa 0x9e413b85550f32 0x235c3d88a711646 0x7bc463895b0baa)) (q (w 0x1fec3fc85db1406 0x1f1c0de8b5116b6 0x19c516898494e3 0x29c43f98b8100c6) (w 0x175450185f911ae 0x1e043f787db1122 0x2d445ad87990f62 0x2c8c13c87f90bb6)))) (q (q (q (w 0x28b60de87c70ff6 0x26140e681df0e51 0x89411384b10dfa 0x2dd40a587f1018a) (w 0x15543c087ef0fb6 0x6743f981950336 0x175446b88910bf2 0x1b42ed864903de)) (q (w 0x2d8a0efcb510f62 0x71c1174225817e 0x2dec2f682250296 0x17e432181df04b6) (w 0x1fbc3ed88910baa 0x176c5a887b10f02 0x1fe451681950336 0x2d6c0de87fb0f32))) (q (q (w 0x17743fa41df8f8e 0x28b645c8a070dfb 0x17542fc88d71701 0x162c5a04a719122) (w 0x17e40a5805704ae 0x1ec437e8a709647 0x2d44516826900da 0x1ac425784c884d3)) (q (w 0xff438b85ef09c6 0x15c06282270fe2 0x1c1c4ad814b124e 0x224443788c70bf2) (w 0x15543d887810fb6 0x5ac4c242278fe6 0x249e0ca819b02e2 0x2d441328b230c9d))))) (q (q (q (q (w 0x7c437e8226945b 0x64c5a887b1145a 0x15a113c19d0336 0x1bf44484a2d8df6) (w 0x9dc516814b0bf2 0x77c1348b51044e 0x1e643e387fb037a 0x2d6c3cc806d16b6)) (q (w 0x1fd42ee8b7683bf 0x1fec3c087ef0fb6 0x89e3d887f703e6 0x231c26286eb121d) (w 0x2b1c3fd85db0fee 0x131612b88fe84d3 0x2bda37ec14b00ae 0x1ec451688ff8bfa))) (q (q (w 0x22e42fa826504ee 0x2d4437e86050c0e 0x1fe403687f703e6 0x6743f987b104d2) (w 0x6f40ef8799044e 0x12420decb5b0f8e 0x94c14d41df87ba 0x9a60ce8400844f)) (q (w 0x1a22200ca350ba9 0x2adc0b746fd83c2 0x243e0f889850be2 0x1284251846d12c9) (w 0x157c2c28562945b 0x17cc30b86f50956 0x12c429a45858bda 0x1bd603189848a6b)))) (q (q (q (w 0x12c42b7891d09b5 0x66c5b3491d8a76 0x15ec04883650bde 0x281c490855f0ac6) (w 0x11944a243658cca 0x44401e87eb0a0a 0xa641498b428af7 0x524116823d128b)) (q (w 0x99c0e481cf03b6 0x1fd2538c173146b 0x542658b2389ca 0x12bc59184c896b3) (w 0x8b445b86b316bb 0x66c0ca890f16b2 0x1e043f787db14e2 0x67451a490f82e6))) (q (q (w 0x6545ac8918946b 0x98c5bd822f0336 0x5cc3c087ef0fb6 0x29c40f9890e94e3) (w 0x235c321895b146a 0x17544638b1b1172 0xaaa487c173140e 0x28d43f984b103de)) (q (w 0x190c50388b911ae 0x178c48787f10baa 0x7340ed8944946b 0x2516117823d0292) (w 0x235c51a86490452 0x28d62f185d50c86 0x12b451f85270fe9 0x15ec2f789850d62))))))) (q (q (q (q (q (q (w 0x99c3f98b430526 0x7c41118927123a 0x1e043f787db03de 0x5c40b487f10aaa) (w 0x153c3fa4a7182d6 0x23b426d852109c6 0x70c26dc53b0962 0x9a413187f30326)) (q (w 0x1fc451a816914e2 0x281c36488b9121e 0x21bc36c88c710be 0x25144da48ed8bc6) (w 0x4142f7494583e6 0x6544a2817102ce 0x25041318b7b0336 0x190c47687f703e6))) (q (q (w 0x281c2ea88b911ae 0x1f1c3c087ef0fb6 0x6f45ad87990f62 0x23b63f687f90bc6) (w 0x26124a2c1db0399 0x1f6c1168063001a 0x1e6251ac7810fde 0x7244e186f500d6)) (q (w 0x1e043f787db039e 0x2d6c3cc87b10f8e 0x1bd62fc86ac80d7 0x23b44e1c6190379) (w 0x2c6e0338b1e91db 0x214429086d9035d 0x6ec0ca81c890a3 0x1bcc1ed8582963f)))) (q (q (q (w 0x63c2f785a70b56 0x8b40068a3500c6 0x73c0e481db125a 0x1e043ed81f104b6) (w 0x178c2aa82770b76 0x2c7c42f87ed0ff2 0x13f45ae458382e6 0x5240e745ab8aaa)) (q (w 0x1fcc0ce8a359406 0x8bc45b86b30b56 0x256c58f85830452 0x175446388d70c86) (w 0x1e043f787f90bc6 0x1f1c30c81730fda 0x1e643d888ed037a 0x235c51a458396b6))) (q (q (w 0x66c11245ab8baa 0x8bc5bd85ed0b56 0x235c3218b1f0b57 0x1f6c3fc85e30baa) (w 0x28d60f987810fde 0x5cc2c187f70c32 0x2d6c3cc87b10f8e 0x160e47687ed037a)) (q (w 0x15dc2d3818f00d5 0x231c42f84b10ade 0x2d6c3cc81c903de 0x2d92035c5d511ae) (w 0xe42e689850aee 0x63e51f85070a42 0x2d0e2568b1b0d61 0x3403587f3031e))))) (q (q (q (q (w 0x7240ed892d045a 0x1f6c0f8825b039e 0x1b2413b87810fde 0x231c42f8643140e) (w 0x178c2ea88d7163e 0x1fc451a87f70ff2 0x1e643f688ed0b06 0x6f43e387b116b6)) (q (w 0x1fbc3ed8b1f0b56 0x2d6c3cc87b10f02 0x175432188d711da 0x1f1c3f687f90bc6) (w 0x28fc01c8936801b 0x6ec0df889b0a0a 0x226c2bb859880d7 0xc4401c85cd0a66))) (q (q (w 0x12b451f85070a42 0x17b42f986170daa 0x24743f9806b130a 0x7bc0f8825b0446) (w 0x16ec3c087ef0fb6 0x5c40b487f104ee 0x173a0c7c55502d6 0x1c5422e82b50b1a)) (q (w 0x12c4068810d0fd6 0x151c29941bf8a76 0x17c42bb86d50b4e 0x1484188803d0b9a) (w 0x7262dd8a3f0a0e 0x406080857b0ecd 0x1ac2f88a270391 0x8ac0a4808d1136)))) (q (q (q (w 0x9dc08087810fb6 0x280c0df87f30cda 0x281c36487f104ee 0x217c2ea864311ae) (w 0x1fca035c555118e 0x64c0ce81c309b6 0x1b243f8818f00d6 0x217c2ea88d7140e)) (q (w 0x5a443786d9118e 0x4242f7406b82e2 0x2340e581bb02ce 0x1e043f787db0292) (w 0x7cc50185d511ae 0x19b412e408d8bc6 0x178c0f98a03011a 0x17cc359408d8fee))) (q (q (w 0x52c0b383650956 0x6740ca825f038e 0x1ac3fb81f3011a 0x17e4006817102d6) (w 0x1f6c3fc85e31122 0x1ec43e387810fde 0x1fb40de8b5b0f32 0x161a006c58311da)) (q (w 0x32035ca611296 0x8942f6400d9386 0x22e45a88266811b 0x52411641018c4e) (w 0x175445c864304ce 0x12c41554149940e 0x1ec43fb890f0fe2 0x1ec40f981ef0fe6)))))) (q (q (q (q (q (w 0x4040a481ce831f 0x217c5384101833a 0x281c46388b90d92 0x4040b981f30fee) (w 0x73a080c7b1031e 0x17843fa414980da 0x2db2080c101031f 0x19bc3a485c108de)) (q (w 0x1fdc3fc810104ee 0x52a080c7b103e6 0xa4433741bf9126 0x88e12087490393) (w 0x1e643d887c70202 0x1fe400681bd16b6 0x6545bd89188203 0x190c06280bf0336))) (q (q (w 0x63c2ea88951406 0x1e043f787db16a2 0x24a205fc7f90f62 0x1164250849f124a) (w 0x2fe05f8798818b 0x40405f82230ff1 0x6f45ad87b10f8e 0x11bc45140bf801a)) (q (w 0x63e12b8b408203 0x259423582910b0d 0x340de82530c36 0xa4437d4223817e) (w 0x96c02b86ac84b7 0x1ec44a0864f0bf2 0x1bd4320425b96a2 0x9dc37d805711fe)))) (q (q (q (w 0x96e3d88b5104b6 0x97652a84b709b9 0x2fc111825b0fed 0x6f45ad87990f8e) (w 0x43436540bf801a 0x49e0868127086e 0x98a111c2f714d1 0x7fc0c2425b833a)) (q (w 0x11762548b4486cb 0x136e10c82150b99 0x1c2a26ec5771489 0x186c57d858705d2) (w 0x14ce272888485d3 0x151e50386c90a0d 0xf24348457b8952 0x85411a45838db2))) (q (q (w 0xaec2634599841e 0x16ae22d84a08577 0xd3c327c965093d 0xd4446446918942) (w 0x25e236ac5970d22 0x6c1194893833a 0x91c05f401b841e 0x1bc2476ca390467)) (q (w 0x240c0fd42338466 0x4660d3811891ff 0x44e00086030225 0x69e15182a7075d) (w 0x5a40e281d70025 0x23fa0e2c1db00b6 0x7ea301c1630126 0x1dc20fdc3d10c72))))) (q (q (q (q (w 0xafc49746398962 0x240e036801291ff 0x1c4a487c5dd1025 0x232c0a44713886e) (w 0x21ea31fc22f0c7e 0xcda48cc173057e 0x1c0c3f1491d80da 0x277a492c2a70fba)) (q (w 0x266a497c1731532 0x1922325c9410c96 0x674509493783de 0x12fc25d85a49297) (w 0x270e12f81ca92f3 0x28d63f580c90f65 0x21aa530c107122d 0x90c0044a718406))) (q (q (w 0x2a6619d80828487 0x20d257dc0df01e5 0x7fc567492b9256 0xed400442498492) (w 0x4540044b1f91ca 0x2d463ce85529683 0x8ba07ac02301e9 0x3e40a54915922a)) (q (w 0xce425388c296b3 0x230e2eb8aff0a0e 0x26ca5adc2bf0c19 0xd040ef4b5d82d2) (w 0x1054061841283bf 0x95612a8a1896c7 0x9c250cc173154d 0x160c2064b658406)))) (q (q (q (w 0x21da2c1c34510de 0xd742b14b67833a 0x1f744624b6d83e6 0x27ea462c7ff0f06) (w 0x9dc02c45678ace 0x5cc0ce814880b3 0x2df62c585b496eb 0x13d25bfc2af0dc1)) (q (w 0xd040ba818b0d8a 0x1a0c43d84c705f6 0x12a415f8b1313be 0x233c4e688791152) (w 0xd6448b418b918e 0xbec17a834102ea 0x277c341887b0752 0x22a415f83d31626))) (q (q (w 0x5d646388cf139a 0x73a1a0c19d14b5 0x10e44eb44f584c2 0x14240a184128873) (w 0xbf420b468386ba 0x23042e142fd8216 0x296e0f983408d8b 0x1efc4158b751065)) (q (w 0x5443b14b138faa 0x2e060b98ab296eb 0x141c36785fb0681 0x7cc0ce84a905ee) (w 0x2e0e064863e8d9f 0x18fe3fe8b210c7d 0x1f443dd8b0b104d 0xbdc35b8506970b)))))))) (q (q (q (q (q (q (w 0x1f343eb801509da 0x8b426482a303ea 0x5cc43d8229136a 0x1b24463895b0bea) (w 0x1eb2114c4a9140e 0x1b24254822916ce 0x296c3dc4229940e 0x2c4c5c282290f9e)) (q (w 0x281c45c88c70bea 0x2fa114c5d511ae 0x8b43e480c90906 0x325b3c173136a) (w 0x1f04036848302ea 0x1ecc3db877d0f5e 0x324006417596ce 0x1ee44008af70906))) (q (q (w 0x2c4c5c281750f9e 0x17542fa88d70452 0x17d45854175918e 0x1ed440a880f0f96) (w 0x27e20bac175118e 0x8a614f81db00da 0x120c11780c90379 0x2c2e3e8880303e6)) (q (w 0x1b4241818b0379 0x2ca428382f70f66 0x1eec3e1819d0952 0x8a43d6877d0f5e) (w 0x2c4c2cd8a070d92 0x9a20c5c5d511ae 0x209c41581f314a2 0x1c4a114c7cf0f72)))) (q (q (q (w 0x20dc2bc8b0b14a2 0x1c4e46385f5106a 0x280c283840f0ac5 0x231c375819d03e6) (w 0x157a585ca070d92 0x10dc5b1850711f6 0x1f6416182f70b3e 0x1bac585877f0fae)) (q (w 0xa8c50386c911e6 0x64425d887b05aa 0x231c4ad84a90992 0x2d5c501459f82e6) (w 0x17d40ce81f3039e 0x23ee2ea88d7118e 0x1f2448c84830379 0x5cc389859f11f6))) (q (q (w 0x7dc0b681488b3f 0x141c2af852b05f6 0x67425485790a06 0x1ebc3dd87c10f86) (w 0x1bac2cf87ad0f6e 0x235c50386c9118e 0x62c0ba8b130baa 0x5262ea88d70452)) (q (w 0x21aa0b6c1510ee1 0x16d410e81758426 0x5cc559816c8317 0x1eca0fbc8c712b6) (w 0xafc3d88483133e 0x1f0c3b084a9098e 0x231c4ad81f70f76 0x1dba0fbca0711e6))))) (q (q (q (q (w 0x201a0fbc1f702a2 0x28643fb8483133e 0x231c503895b11e6 0x20ac41988410eea) (w 0x62c27181f70f7e 0x1de2114c01305fe 0x17c44f485290872 0x2541ad8161033e)) (q (w 0x1c0c20a85070a02 0x1b2447982c305ee 0x283415184a9140e 0x67e0b9887b1346) (w 0x1ada17dcb230ff1 0x1b42af81cf03ea 0x202440584ed0af2 0x246416182fb0906))) (q (q (w 0x235c46386eb0976 0x21ec15184a90baa 0x21ec16a819f02e6 0x21aa0cfc4bb02e6) (w 0x171c161c1ef04ee 0x1d842bc844b0abe 0x12a40cf87c10f86 0x21bc38381f70452)) (q (w 0x268c0b688c70dd6 0x67e00981c90292 0x1dbc2bc844b14e5 0x1c1c0cf882d105e) (w 0x5244d1822910de 0x1dd20cfc0130392 0x281c47989a3133e 0x1fdc1e989e683ef)))) (q (q (q (w 0x21040fb88070906 0x1efc41f882b1066 0x4c0a48229033e 0x1daa0a4c2510392) (w 0x23cc3fe899f1392 0x24643f68a070906 0x1ed440a880f1032 0x72400981491022)) (q (w 0x1f0c36787d88293 0x120c5c181bc833f 0x6740f9819f1016 0x67e3e181730fb2) (w 0x20dc0cf82ff1561 0x23dc2ef882f1082 0x7cc367863e833f 0xa7a0dec173033a))) (q (q (w 0x1af446b806d128a 0x1f2c0c584e30992 0x203c0b984a9037a 0x67c40887b5102a) (w 0x7240a488f704ae 0x27243b841498026 0x76c586418b82a2 0x7cc13482770532)) (q (w 0x27245ba8251033f 0x4c2ea88d70316 0x6f60a887608317 0x2bda0c5c18b1392) (w 0x19ba0cfc19f047a 0xa0c33741f7850a 0x226a0c5c18b0453 0x175446b806d0d4a)))))) (q (q (q (q (q (w 0x4c0c588330faa 0x281c47984388533 0x7dc0a8877485f7 0x20520c5c18b0532) (w 0x2c840cf41f794b6 0x17d43e581f70ffa 0x235c50388b9118e 0x1ed400988110baa)) (q (w 0x62e114818b102a 0x67e41b86191069 0x7de0c5861911f1 0xa662ef85e51079) (w 0x22ea0fbc18b03ee 0x5a4461443981f6 0x232c45486e9039e 0x101c03683410c9a))) (q (q (w 0x10e43b544ed833a 0x1ff4590806d1392 0x20540f9819d09da 0x13b648788188873) (w 0x20443da84390f95 0x5260a4801303ee 0x5240fb83f709d9 0x5443b441498316)) (q (w 0x5440ab871e8317 0x10e614889fc83ef 0x15ba295c20f0add 0x3ca2b7c20f043a) (w 0x7da1ddc3bb0762 0x55c393459f9392 0x26745948ab08c7f 0x5b45ba819d1426)))) (q (q (q (w 0xa640098a070d92 0x19bc13b856f094e 0x19360e481491392 0x1ade3e9819d1061) (w 0x2d12326c2290c99 0x94414d856f094e 0x67440981c91032 0x20440a480130f96)) (q (w 0xa7a0a4c2290c9a 0xd244ce464d8496 0x17e436c8ab10296 0x1b40e6862d0c4a) (w 0x5a455c80b302da 0xa7c0ed89c90b32 0x52412580130536 0x26343e943498392))) (q (q (w 0xd2611483488d7b 0x9dc40c856916a5 0x674125829b0392 0x20443e5864d03b6) (w 0xd2400981491026 0xd260a7872c8293 0x1dda0a4c2290291 0x1dcc2c1840d07a6)) (q (w 0x160c245803e8b07 0x1b455881510ee6 0x76c00689c90532 0x363788013053e) (w 0x17243e18b6b1081 0x64c178851b0a42 0x175c0868a13082a 0x21bc38388910cce))))) (q (q (q (w 0xeec2b8818b16ea 0x874107821b1222 0xa6414d82771392 0x1bc40a4800d0906) (w 0x12c42af8814801b 0x22540758b1d094e 0x64c0ca81710bde 0x734084810504c2)) (q (w 0x235c375814b0396 0x22442ea88c70bf2 0x1e142eb84851642 0x1b44fc880f0fbe) (w 0x1f2c3da88130bba 0x12c42b7403f9032 0x1ff40868b6b102a 0x27e4407803f0906))) (q (q (w 0x206440985dd00da 0x1bc400687b50f96 0xa6c14f827703b6 0x3612880130292) (w 0xa7201fc3490ed5 0x298c0064149850a 0x14844bb400d84a2 0x232c58742618326)) (q (w 0x5443b9806d039a 0xd260ed80131562 0x7341ddc8970295 0x1f2c3b5806d01f6) (w 0x5a411b80b30692 0xa444e48599041e 0x76c009800d0496 0x693))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(6,1008928924292726937),(9,1425454),(13,6973698022809229508752),(14,9187577560622870315190),(15,1058449279075877039),(18,1504264404458881038),(19,8781695141208057626798),(23,114908629901446),(24,128103306305670),(27,7708172398800220013494626989596701),(31,123155772473440),(32,8117486230120816607376),(34,136903694917816),(36,8781704123664945242278),(38,914332989407846546),(40,68010231737543660301041803),(43,117659959230487),(44,1414234198319259698),(53,1139547611231764668),(57,576514084792107088),(60,900817241850847366),(70,247607957162439724845376921610),(76,126033542186047456325828627),(77,990895282651816076),(87,133606435250386),(88,4722884453457749278807),(90,16617195862012337758505627821839409158),(93,8191340768109532520602),(95,117660227911766),(97,284756435538809090376894529542),(98,1139534415682822297),(104,1071983720075436198),(106,8966117537701804040339),(109,117659959230615),(110,1058469622188753101),(113,2028448957264014187361744988528646),(117,1135037963753504938),(122,7969822193993452159111),(127,1094498417932353582),(128,1139534415480987802),(137,1825580289944514897476308764278790),(140,846779546028187787),(143,73446966471083675018297435),(144,9187577550726393168073),(145,576519582350270490),(146,119859250954395),(147,8458542304514384256673518287552571),(150,118759605084296),(158,9298253517067185127626),(159,1288079525166833686),(164,12550799517),(179,1819509227992186914),(182,128653330301025),(183,13208413748962376736809),(186,1103510564184219822),(188,576524531696025650),(189,10847144907794660253702),(194,1035929081647349934),(197,119857237205082),(199,136905574064281),(207,128651182932074),(209,10994520702001000833034),(210,10994736874783114616842),(211,188022327369750),(214,1058449279075721355),(215,1657386792527921249),(220,37783101309060161311834200),(222,100066027905078),(223,70370489188366),(226,130845172359183),(228,2072729),(239,12987084355170791555145),(242,13577366650333239771233),(244,576511335945879578),(251,10470162529),(252,1378164161762451474),(253,2312442308214393945686843939250194),(256,103366643630227),(260,134156727763131),(261,1094477525197996179),(273,1558304301117038651),(274,14351864157160289263626),(275,2039996),(276,1532057),(280,4706091024657837519533771406647470),(281,139102583734358),(284,111225898334040836526579789),(285,9298230999068712870090),(289,8965959894120512241802),(290,30225248662408704074989592),(292,133605092679833),(295,16711876792),(298,136905506881689),(301,11585037196439035723823),(302,1089998668676251814),(304,586835264922934209310628372494),(308,4722848401019082522671),(313,133605830893746),(314,190767012429838),(326,136905506832571),(332,16912490593),(336,12617973809),(341,139104530219186),(342,121198982830933380784816194),(349,1612345848116297801),(353,1053945128819335219),(354,12027736550504451858438),(359,4908912643605202259445476209877192),(361,1139539913442230472),(365,1657393389933232205),(368,14020088512500852293692),(372,9335174031207529119901),(375,7969930299079226622057),(381,576519582685814813),(382,1558304301049856011),(383,136901748301977),(385,8966180598543021744346),(386,8781708649257690808459),(388,128656887865482),(393,183624683593798),(394,139104933011672),(396,129661279064764051601571852),(405,8265136760399987286172),(407,1139544311555875029),(416,11585037213481465954351),(420,67708073997558704277667993),(433,9003105606939157643476),(434,1094501165637755054),(435,282280555275775397087943393298),(436,12470512453668838203410),(437,139102986576077),(441,8523395679932774531207),(446,8929224050653896777929),(447,563012083009781840),(453,4237315833064303522959802078134545244209348674),(454,916177787583101432530488442964),(457,133605831123122),(463,12550750362),(474,101167352135815),(476,71939609680754869359984774),(477,166577756618766),(479,8191327264458147020871),(481,16711647415),(483,1117015867454570701),(488,14942313105852063088706),(490,1117015867252736089),(497,4722780864068645773341),(498,121510599155912),(507,16980074649),(511,245),(512,576490992228941846),(518,62128917282904),(534,93699942158185451850489906),(537,576511335945814075),(540,16980541674),(546,222108463186019),(548,1013431976446206151),(551,2028478672963555933725056765018140),(552,73148203431966121018425546),(553,123709823844567),(558,4612203994514123972650),(559,8191327264457543041159),(560,287236849347309189185243791398),(561,136903694426248),(572,1135030266232520860),(573,4192714342501109059612010883309064809450373186),(590,73148535482366097423524041),(597,194620672491619),(598,194621209362531),(599,194621209395299),(609,15200693644017212915800),(610,16711950489),(616,38690238436154151035953181),(618,9003105614086855344295),(620,8781695141208057888977),(621,16980476089),(622,1103448436743397464),(628,34760233285634986286137366),(630,138553498542176),(633,8929282601297611768013),(634,91276076326414622486913038),(644,12618090910408166268950),(646,499761),(649,12618090910408166268998),(650,8965964399367460831366),(652,1089968428347703312),(654,1090000867967975594),(658,153825742750172195952898288657786420150278),(661,134156727894205),(664,15973703895),(665,4722911480553876881456),(666,1139547611231772903),(668,8781690634858845749382),(675,576519582752784426),(683,9187568543526937108682),(686,13651113095330339184727),(688,119857236893723),(691,1121522766287667379),(692,1072111691360620170398830813226),(693,6369280803736230665563365718851643),(695,16309305533),(701,4722884455657577725994),(704,1675405039932162132),(706,503638508511097502809358322311511610294306),(707,1139547611231649980),(712,123709958037712),(713,136903694680181),(715,1139547610023706832),(716,12685074598),(719,10268835937),(725,1013431976647590045),(728,8966189605742276296870),(735,136905573990583),(736,139104530170044),(741,1139534415682822352),(746,3539072),(755,14351864145614343323654),(756,63145469524914422804438884659992690768),(757,14499438098204019736582),(758,1747451633954258978),(759,14942159955973048975366),(760,15089733908562725388294),(761,1842027226129039394),(762,3449143),(763,3481969),(764,3514655),(765,3547451),(766,1540153),(768,9298276032309361516649),(769,34456821090471478885957638),(773,972878684850651159),(774,13208413754460270772294),(776,30225396254375692260884508),(777,1805998429110075426),(778,7708226811946787237148528652976173),(779,3187043),(780,2072825),(781,1139547611231617208),(783,136904768463032),(784,1950089428668301334),(785,3350827),(786,3383599),(789,2482304),(791,316946806048744545341571121166),(792,69521536662591675915976904),(793,11811659833),(794,4722929494952654798896),(796,8966158076141804273692),(798,2548015),(799,102264245854266),(801,3547447),(802,114852565094406981989916701),(803,3121467),(804,576493741612089370),(805,287236849089221411937397956634),(807,1121520017173348556),(808,2007228),(809,9150404784419448447030),(812,3350845),(813,15906717905),(814,8633923006042299809963),(815,2515288693821595292415957181939761),(816,999920078253801555),(817,8523395679932775022793),(818,3318099),(819,3514715),(820,102816283861146),(822,499769),(823,1540249),(824,16980345020),(826,133606703341712),(827,1286201),(828,2040024),(829,13577348635934796931113),(830,1040435430053781679),(831,16644907225),(832,3187027),(833,104584701487576381735501911),(834,4722848424660730306640),(836,2535600817311215543840439949131810),(838,4169401060405654667278),(840,1121520017173348497),(842,139104060407965),(843,100957481266341228285886534),(846,1071985919098724522),(848,71939757254709658328088731),(849,9187550532427432255689),(850,49),(852,197367706468366),(853,122408203798455938494070850),(854,157233317101590),(855,4722776358269995270214),(858,316950433269082896627266969629),(859,1053944574902657067),(860,1616840650576674838),(861,8781713157805590659276),(862,837748699420827695),(863,1558361483170775131),(864,576527276448301081),(865,163354646046384696539016463816118745096239),(866,12802616916633994494044),(867,3383659),(868,3416427),(869,8458366497383761163934009743867930),(872,16711549081),(873,14832836817),(874,1139547610023706769),(875,12765561280206010277917),(877,1558304301049856026),(878,576529478961553437),(879,950360688727310483),(880,9150679564477508681926),(881,4722884447410435317786),(882,1507377),(883,12550873242),(884,3481963),(885,3449203),(886,116009685147786),(887,2028466291749552949036881277018130),(888,2072760),(890,235848398487574),(891,2842752),(893,16711647385),(894,20771641895413477735140884063891873826),(895,247615514018863101733507317766),(896,15033663600),(897,576519582350270546),(898,8781713157803979694219),(900,9187577553475373555912),(901,139103053611165),(903,2028466291749516060052333485178886),(904,299613227610234533880162254882),(906,9335124487216131956941),(907,136904768684185),(908,576527279736946744),(909,103367622207080622914215958),(913,136903694885065),(943,8966189605742276329642),(957,1071952929722867854),(969,114852675792881974466011165),(970,1558304301117038618),(974,309521583996843522005056110626),(975,15089733922307694616582),(976,14942272563556993163270),(977,123709890822301),(978,986391685037899933),(980,1071983718195601507),(981,12550873258),(1058,1094495120404390089),(1059,576524531696156754),(1060,1504264404458881094),(1061,196819561537603),(1062,196819561537571),(1063,599230989282822656998403391700),(1064,1616922565938053217),(1065,1094503917571219669),(1066,2941231),(1067,9150621011627119288416),(1068,9150621011629736509529),(1069,1117015863091658841),(1070,9298230999068712845516),(1071,3449209),(1072,139104597278899),(1073,1008908577555570715),(1074,1094503917638443206),(1075,119311441690777),(1076,1013431426891849928),(1078,1035947773545725979),(1079,3383424),(1080,71939720181062681064751242),(1081,576527280542253112),(1082,123709756252314),(1083,1630361895557619754),(1084,3481959),(1085,4722884455657577693222),(1086,3088512),(1087,1094503914685292719),(1088,119311240405195),(1089,3514711),(1090,576522881690370096),(1091,3547423),(1092,133603280773290),(1093,1058448728514674830),(1094,11142297321521979711530),(1095,3023151),(1096,3506304),(1097,32340979549718945017839630),(1098,576491542320398358),(1100,8191322754810400415879),(1101,11142315338119512449038),(1102,8670987648018593210506),(1103,8966176092743431536844),(1104,999917328803635350),(1105,123709823869082),(1106,1139547611231568050),(1107,3514721),(1108,3481935),(1109,70374113460238),(1110,93693927983656080322551830),(1111,3514703),(1112,2951812344557387202574),(1113,136905506963643),(1114,157231907782663),(1115,123617129618052973334986786),(1116,3416379),(1118,707150362641645626),(1119,102814874558598),(1120,3121499),(1122,65889777961274712713953320),(1123,3440768),(1124,139103322218696),(1125,3481903),(1126,1544765462205054998),(1127,3449175),(1128,16712098008),(1129,3088727),(1130,576487143736918030),(1131,3547439),(1132,9150593984536427307062),(1133,3416445),(1134,1121515064739922056),(1135,1121530462063755417),(1136,14315123807345938333762),(1137,15973753047),(1138,103366643826827),(1139,1062978718233223343),(1140,2580791),(1141,13577871088677286715472),(1142,117660227706966),(1143,3383631),(1144,11142342353119804006414),(1145,3416411),(1146,2842967),(1147,138555109933185),(1148,16644833409),(1150,138548666703896),(1151,13208332681419566800943),(1152,136904298651801),(1153,1425423),(1154,1360178899908419598),(1155,13208413754460270542886),(1156,1008926173768187931),(1157,1035930179346415643),(1158,576509136654090262),(1159,123153960378464),(1160,1135030266030686301),(1161,16913375441),(1162,16624574905800796888285198),(1163,2028448957264014187361744988487686),(1165,133605831188693),(1166,183623811121199),(1167,136904634466504),(1168,3416435),(1169,11142315338119445266446),(1170,1053962168162811971),(1171,2028404386284037923464322595741730),(1172,16980476124),(1173,9150639005139001606187),(1174,12617908281),(1175,31133049948863736691679246),(1176,1071985919098314891),(1177,1071985919097937963),(1178,1661854653933207566),(1179,806214706070511642),(1180,8264979077780931534899),(1181,139102985822269),(1182,13651108582383788974135),(1183,16980541660),(1184,11585073225236054728730),(1185,1071953480081825831),(1187,995415378779332754),(1188,309519165923712734181814820878),(1189,4722848401019082498074),(1190,13577871061738244931632),(1191,1013431976379154636),(1192,139104597278907),(1193,8191327264457341853834),(1194,14020088508102268911676),(1195,9335151508264073208012),(1196,123315045737123898500644930),(1197,3449191),(1198,15200693639618360901680),(1199,121510599164104),(1200,134704738697416),(1201,123709622509772),(1202,136904298930380),(1203,121510196510920),(1204,133605831172311),(1205,123709890977992),(1206,576509136654090295),(1207,113643749955257344492765209),(1208,102816082509963),(1209,1121530463070650568),(1210,1914089222441615402),(1212,1693423836756484184),(1213,176),(1214,1425552),(1215,1507507),(1216,179),(1217,16040878255),(1218,16616688732438838669006218255830958086),(1219,1099011915781652655),(1220,38690238400125353480118301),(1221,8781690629910171271334),(1223,8302034751048260427926),(1224,123709958062285),(1225,9150598492536249622680),(1226,136905573728361),(1227,8966176068551893532811),(1228,123709958095049),(1229,111829918476942290041921591),(1231,1558314197728321565),(1232,1139544861244612796),(1233,12550865053),(1234,576529479565672540),(1235,2028456387322249135360833805762570),(1236,1071985917487825005),(1237,1013431976714674321),(1238,563016481593032760),(1239,13577632370957994524752),(1240,70374113493006),(1241,576487143736950822),(1242,11437499272096421175334),(1243,1013431975707648145),(1244,1099011915513651410),(1245,9187491980683735875734),(1246,8634076146574324023500),(1247,1139547611298758872),(1248,4722929499351238410332),(1249,91276150149420264703877134),(1250,13356005721448725102666),(1251,8486511180284925698087),(1252,1286297),(1253,114852675792886373922201660),(1254,3473536),(1255,1013426478418108590),(1256,13651113095330943262770),(1257,8191345281055680241869),(1258,123709622419609),(1259,1558304301117038621),(1260,85772107710481),(1261,85772108693528),(1262,12765709902292852490266),(1263,1504258906229702670),(1264,16309305554),(1265,136905506963639),(1266,4722911482202137485337),(1268,15052993570294320398402),(1269,136905506832567),(1270,13577380161131920097297),(1271,2744448),(1272,70373710807054),(1273,16309174457),(1274,12616933425),(1275,576486593645559822),(1276,4722830383871055749134),(1277,136905574105272),(1278,139104597393596),(1279,1540279456911474743),(1280,16980050077),(1281,576493191252230170),(1282,119856968769626),(1283,3408000),(1284,1932092624492707862),(1285,15772401839),(1286,1134992874514653275),(1287,2028466291749552949036331521163270),(1288,247615514129584100224161562642),(1289,576493741612023834),(1290,3121280),(1291,576529479565672508),(1293,576517383058546710),(1294,1441945),(1295,8486502191785355919560),(1296,4722911466257004249113),(1297,1540279456911474713),(1298,4722929492202868924445),(1299,224308023312483),(1300,34458149445222359743397922),(1301,1504261105521393734),(1302,1121520017173250205),(1303,1540287703315832914),(1304,103366642786331),(1305,123709957054553),(1306,981902378725490711),(1307,1504261105521393678),(1308,1507485),(1309,8302034744999134077076),(1310,1121529913314705497),(1311,13355929156955920621615),(1312,71939757254709658328088714),(1313,309519165997517732023195992098),(1314,544999334170386520),(1315,4722911475605067718681),(1316,1067476821309317323),(1317,12349456528),(1318,9150657044280013029574),(1319,15772475614),(1320,1507389),(1321,1396163716999209010),(1322,1058473471284658342),(1323,1414180314800414762),(1324,9298172445126194438300),(1326,9298248963432396005392),(1327,76170628670473785845645468),(1328,16617195854582279560451134473835200518),(1329,1532088),(1330,4612231011162810408985),(1331,576517382991380494),(1332,1558296054712582203),(1333,1253437),(1334,1558314196654506013),(1335,12617965721),(1336,1094503364929478830),(1338,247615514129579596624601300998),(1339,950329897300754523),(1340,16980074671),(1341,12617998506),(1342,1094504467595583690),(1343,1532074),(1344,113652604392412726822567977),(1345,1135028616763613340),(1346,1013432525933666450),(1347,1094503917571219657),(1348,104581086502245966033936410),(1349,123709286916241),(1350,16979828889),(1351,8670969634721742692491),(1352,111225898316026438285582384),(1353,139100771778736),(1354,576519582283071502),(1355,8043744303020015943879),(1356,653100020690649169),(1357,15200693639618360639505),(1358,1121524415823773900),(1359,9150422813659485626426),(1360,9150548930945954291766),(1361,16644907217),(1362,1135035757280059467),(1363,1612345848116207654),(1364,14295900304),(1365,15200693639618629533776),(1366,15503966383),(1367,972878685119127688),(1368,138553498763388),(1370,1121530462735007927),(1371,224308023345251),(1373,1135033558256771143),(1374,9187577528183787217063),(1375,1117023564975587494),(1376,9150675058121249792105),(1377,9150639029324163661929),(1378,1062225701984066208323351543830),(1379,9298249001915302977622),(1380,127008694296751),(1381,1013430877135913114),(1382,6936818046012461826195),(1383,968375087236792473),(1384,1013431426757615773),(1385,111225898316026437949587473),(1386,122106119917489474559557661),(1387,1135040155125457008),(1388,9150566931049000927325),(1389,12618090910408166268953),(1390,113643749955257346237980728),(1391,1099011914909573335),(1392,8191345281055143190685),(1393,1932092074401251350),(1394,136903225057464),(1395,828762948696760467),(1396,999919527893614667),(1397,1040432681274720431),(1398,563016481593065532),(1399,601692661014597148005957599258),(1400,183632468164622),(1401,1612345298024849446),(1402,511805451490984386646572047264784639655970),(1403,11437499272096421175318),(1404,1053928081825685531),(1405,534854781291855219797137703046),(1406,8486484121854260568154),(1407,1008926170479853643),(1408,139100771729578),(1409,117657945169943),(1410,8633913996085943459883),(1411,100953939833753197487767566),(1412,15033565209),(1415,28455182449),(1416,183623408468015),(1418,1396163716999208998),(1419,139104530219195),(1420,166029477404710),(1421,14942159963120948363279),(1422,14905496164052754554914),(1423,6936818046012461826194),(1426,4722884429816101527581),(1427,100953940049925980071526414),(1428,109412398870107956040917039),(1429,12617900177),(1430,1099011913835569335),(1431,9150688561780017922200),(1432,563012083009323025),(1433,122408351372412926619615298),(1434,2535600817310809674953263623241762),(1435,1010195646232350740450671951938),(1436,6936682921528617214091),(1437,1914089222441812010),(1438,20106601885204116591857456178595725346),(1439,14351864159359312551942),(1440,842259452384067718),(1441,282281160218219465731658104847),(1442,563012083009732650),(1443,8302034751047857315985),(1444,1013431976445845649),(1445,1013431972486389905),(1446,8966135553199758000274),(1447,1396207697397170198),(1448,500916914291154792974195920740155753103394),(1450,14362476630),(1452,157240564826126),(1453,13208413754460270772311),(1454,752171509736661034),(1455,24764194929),(1456,1013431976446296209),(1458,133603280773274),(1460,1013431976714248337),(1461,4722884429816101527578),(1462,111829881506892948957519927),(1463,13872496542763753201720),(1464,117657945423901),(1465,70371965788198),(1466,102265051160634),(1467,21270183481367067735327128900281384994),(1468,2454419169999088397540552545067018),(1469,11437526291494759424041),(1470,136905507012792),(1471,9150679564477508722886),(1472,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2498365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc1da80cb0011 0x92c1a4829e8197 0x34125829b001a 0x36006824b14c6) (w 0x27f201fc1f7007d 0x91c14d43498b1e 0x5540a8873c8b07 0x1b3e15f88288c9b)) (q (w 0x1c4e3a283df0fad 0x34396c28f0c99 0x1ec62c184870382 0x1d6c435c14d0ef1) (w 0x55c0aa871c912f 0x230e030872a9177 0x1cac46181e30399 0x2b1c2e348c3900a))) (q (q (w 0x36247dc7fb0ff2 0x61411a82370302 0x1f64086880a846b 0x20f44d688389233) (w 0x1f640ce8836928b 0x25164a2883a92ef 0x2aaa4c6c4e50e31 0x2914206886f0b7a)) (q (w 0x9924cec34509ca 0x1cb414d49e7821a 0x16640ce8b5c8e5b 0x1cb44e487710ec6) (w 0x54414d829f03b6 0x1f22396c7b1149e 0x15423d8c76301fa 0x148428e4a1996a2)))) (q (q (q (w 0x2b3c10880f28a3b 0x78c2a940d381a6 0xd92108c4e5069a 0x12c09b434d8382) (w 0x25fc0c240438086 0x1cb639681c106cb 0x1ccc39a85231521 0x2742539c73b14b7)) (q (w 0x274641c883115ae 0x20ac41385791395 0x1cb2415c829105e 0x148c4d2472d848e) (w 0x91c4d1872c9397 0x92c53149a38c9a 0x23c2396c72d1346 0x255440248f180c2))) (q (q (w 0x2aae2bc8a449347 0x1d7a559c15f1639 0x177411c475f8a76 0x2a462f08a908473) (w 0x8420efc5e303bd 0x59459a42118bc2 0x6e10a801a9573 0x2612493c163124d)) (q (w 0x11fc062498582c6 0x17a62f185e8818b 0x11ea50cc5db1431 0x16344ab447b92f2) (w 0xb8e17187228b1b 0x18d24abc4bf1571 0x177c09346358bba 0x20ec4e88828824f))))) (q (q (q (q (w 0x1bc612386f093a3 0x1cac40482111009 0x148c40842119002 0x16943ce85c49573) (w 0x2bb442f88db089a 0x15e413d88c7140e 0x1ad635a874a958f 0x277a56bc11d0cd1)) (q (w 0x78c3994b0b9152 0x298a586c19d0d6e 0x16442014b13848e 0x264c1a985918946) (w 0x2bb451989ac963b 0x2c8654f87c69467 0xf6454f86b50e79 0x110457646b58af2))) (q (q (w 0x1fe43f5828f0ece 0x1de2591c2770ff6 0x11043b14b358206 0xd741f14b518f92) (w 0x210c4048ad90fae 0x2b144484b538eee 0x1fb41ea874d0172 0x1c644d68600958b)) (q (w 0x2d760a9875a96af 0x2d8e14e81c103d9 0x2d9e39581530e95 0x2e0e3ab814d0ee9) (w 0x2bb25c2c1530e3d 0x205c40a88191222 0x1cec0a78778970f 0x2e2e1258a4a9713)))) (q (q (q (w 0x2d7439d4b8d8382 0x2e3e0a9873696bb 0x1d7437f4b918eae 0x105c047801505aa) (w 0x142428984410c92 0x290a5c9c10d06ba 0x20143ee878309de 0x127c20183811726)) (q (w 0x10c45a885c50322 0x2bb42bc89790b4a 0x296444b86b51466 0x233c43787070df2) (w 0x9dc50388f3118e 0xa3c5a946b5851e 0x2e0a35acb230d6a 0x2c4c2c186b5051e))) (q (q (w 0x2e1a35ac72d158a 0x2e3435a4a339392 0x2bb42188b6894b3 0x2da421886d6958b) (w 0xd7456287d90ef2 0x2d44562880a96a3 0x281c47989c904ee 0x2b145a58b52958b)) (q (w 0x9dc5198a591646 0x2c4c35a824b0536 0xab431b4a598e5a 0x25c2968a1903f2) (w 0x10c4536879306ae 0x2e2c5a58b690eea 0x20e4403810d0c92 0x1fdc41f87d51082)))))) (q (q (q (q (q (w 0x29643f3878d1042 0xa7c13b81db1466 0x1cb411081c10536 0x1b6435a824b1626) (w 0x281c479886f0e0e 0x8860a6877283f3 0x1daa156c2850f49 0xf5456389ad0cee)) (q (w 0x1e1440c88130f96 0x18de39687df102e 0x2e40d3814d089d 0x1d1c39f879c889f) (w 0xc5c25e84ef089e 0xcdc15c844e8d6b 0x12f435a875500da 0x28643fa4317862e))) (q (q (w 0xe0418b87810fb6 0xcec1e484030b4a 0x10c4250849f1332 0x1b642bc8aed0b8a) (w 0x233c43787070df2 0x9dc4e688a9118e 0xa3c435431783b6 0x160c4bd83170eb6)) (q (w 0x18dc0fc84070e5a 0xa3c3bb43179626 0xc5c3ac8583029a 0x100e1478582862f) (w 0xc5c3ab814d0eea 0x169c0c48b18862f 0x1dac2268af50f3a 0x15e417085c5051e)))) (q (q (q (w 0x1e143f688191026 0x1c1c37c872d0fbe 0x9dc4e688cb10de 0x113e14d829f03b6) (w 0x115c54589d50945 0x2e2c22acb6908aa 0x7e40e0844f0c6f 0x205a227c3170496)) (q (w 0x1cb40e0844f0c6e 0xc5a227c31703f2 0x113c40a8455171a 0x7e60fc872d062e) (w 0xc5e4ed814d1709 0x54c39c444f851e 0xa3c0a787768c6f 0x293c0c246b58e72))) (q (q (w 0x15a40ce8811041e 0x70414187cb0baa 0xa7c0ed82770e5a 0x1e060fc83c3049a) (w 0x26ac194806f0105 0x8d40038ab51516 0xfcc48085b50062 0x6140c0824d0b6e)) (q (w 0x292c107821d0b32 0x9341e181c10f02 0xafc400403183f2 0xc2037c3ad0a12) (w 0xcec31a40318de2 0x19ec25c8a2883f3 0x277a11ac5231652 0xd1c4a445b5868e))))) (q (q (q (q (w 0x61426a85d88f03 0xa540ff821d0b32 0xc60e080310b06 0x1d120d3c1a70fb5) (w 0x91c14f44d5829a 0xf643a940318062 0x14fc009478d8fe6 0x14fc55f47a58bb2)) (q (w 0x1f2a514c17d1293 0x2b02519c7c707a6 0x1d4252cc71916ae 0x29723f8c7f107b2) (w 0x1394522886f1536 0x1d5c322875a94bb 0x9ec47d46458e7a 0x19141ec87fb0ece))) (q (q (w 0x154c19d849b0862 0x139443786d90e0e 0x282c00946458792 0x14f40d480ea9537) (w 0x2ad633e858281d7 0x2b064bd81eb007d 0x2b1601880130806 0x20e441e843105c1)) (q (w 0x19161e48645093e 0x88452e814d0edd 0x4c55a81eb13b6 0x23ea4edc1db0062) (w 0x127c2188645153e 0x276c3f88a150792 0xa6c13b81db158a 0x2c4c0098ab5048e)))) (q (q (q (w 0x56439c46458062 0x7ac32287770eb2 0xa6c14780310026 0x53c39a4645848e) (w 0x3da47dca5d0ee6 0x1cc2017c4a3005e 0xf2447d876f029e 0x86c00d80cf005e)) (q (w 0x92c14d81eb03b6 0x4c55a8ac5051e 0x1914125829b0062 0x1914125829b0d6a) (w 0x6e018801303d6 0x1dda067ca591289 0x25ea322c759029a 0x7ac4bd401b8036))) (q (q (w 0x7ac33a85d88d6b 0xc4009829f0536 0x1d5200dc2470036 0x14fc02440318442) (w 0x1daa024cab502fa 0x1cb433ac74d029a 0x29cc569803091f7 0xa6c13b828f1056)) (q (w 0x76c43786d90e0e 0x1ce2415c36503d6 0x210c41d88351662 0xd940ed81eb1056) (w 0x2b3c107866e86cb 0x91c00d829f06ca 0x148c3728a9086cb 0x7ac1248b5c8dcb))))))) (q (q (q (q (q (q (w 0x54c3a9482b853e 0x76c0f5824914b6 0x4c41586e5053e 0x6c43786d9069a) (w 0x9e42b4434d86ca 0x1d4211ac19d046a 0x7ac124873102a6 0x15540ed82350026)) (q (w 0x17dc374829f0f0e 0x1f3c4138b0f0baa 0x2c4c00d834d105e 0x15dc56f423586ca) (w 0x15a60ce8568869b 0x92439a81530ea9 0x29442b4424983d6 0x20c40ed82490026))) (q (q (w 0x8d414f87d30baa 0x8d61b28b130036 0x8d2124c05f0e75 0xd3456c4235848e) (w 0x1ddc13d87930b8a 0x6c43787070806 0x20ec41a85230fae 0x12cc1b282351086)) (q (w 0x282c0c2401b9626 0x6e00d829b041e 0x15320c2c14d0eb5 0x21342d385530dfa) (w 0x2bb211ac4e51096 0x91c00d434d84f6 0x3744b18a1e8037 0x78c3c0436586e2)))) (q (q (q (w 0x1b961b884268ad3 0x4a365c4410d95 0x76c2cc816916e6 0x1bf6123829b053e) (w 0x263a3c0c06d1125 0x1e4e1a78a8b12c6 0x1bf226ac4d50ec5 0xad200dc01b155a)) (q (w 0xfac06946638cc6 0x1742b440d38496 0x15a60ed890480bb 0x6a37ec6670f29) (w 0x12a45ad482b8de2 0x224e51987d69097 0x1ce2482c1eb03ed 0x53c393494580be))) (q (q (w 0x34e0698316931f 0xa4c250865b0ba1 0x10c4206465b88de 0x6ae0d5830493b7) (w 0xc160b181650ac5 0x1b7a50ac31d060d 0x84c43040a7814e 0x21861ca8a1e8dbf)) (q (w 0x1c42519c91b08e9 0x15fc24889dd061a 0x21cc38c86a711e6 0xc3621b886f140e) (w 0x11422c4c5890e11 0xd4a388c2b3063e 0xdac4b14a5185c6 0x14760c9851c86d7))))) (q (q (q (q (w 0x26f252cc2a10a9d 0x25024dec2b306de 0x20f2474caf711d2 0x202a52dc5e10bb6) (w 0x202a52ec8370f2a 0x268c4014a73966a 0x176c2ee883a9347 0x1b43bd8012953f)) (q (w 0x434209477b80b6 0x48e0868122956b 0x1d32562c6f71569 0x2ad245dc8bb1612) (w 0xa3c1134ac786aa 0x1cf45238760959f 0x148c5124a478eee 0x289654f88050ed2))) (q (q (w 0x14143ca825f12a9 0x21bc37486670e0e 0x148c2ee8b0f1122 0x88c4024ad385ee) (w 0x24de49b8aee8447 0x12c4193891b08f9 0xac423a4ad98606 0x43449b4b19855e)) (q (w 0x27de0b989f69647 0xc0c25883271465 0x2cd61aa8ac49467 0x1dc25a8c1570e55) (w 0x24da5a9c77315a6 0xef25abc27b0206 0x2a2c1a982dd158e 0x2d4c234846d0946)))) (q (q (q (w 0x10c450388f316ae 0x88a563c481153e 0x1b40d2422395a6 0x2443118a030296) (w 0x9e41b389e9012e 0x49c1ed82f905e6 0x77c0868a69156a 0x20744188835081a)) (q (w 0x229c49282231022 0x224444385fb11e6 0x15541d085d5140e 0x2462188ac7153e) (w 0x23144ab82f51389 0xdfc31a81e709ca 0x268c19d872b04f2 0x15fc25182d106a2))) (q (q (w 0x272c3d186c911b6 0x10c42408a25140e 0x200c4048805153e 0x272c2ce837e812f) (w 0x6963fe8345081a 0x20144048803012e 0x24654f84310122 0x25e05786bf0279)) (q (w 0x293a0f3c3510945 0x27cc14d43678902 0x24dc209827706aa 0x2a7c50388f30862) (w 0xd9c519459d821a 0x287c1c88a5e8d7f 0x24de24089259506 0x1cac2a981e31535)))))) (q (q (q (q (q (w 0x1e8c25183510676 0x20042728481126e 0x21bc36c88090d7e 0x61c5214937900a) (w 0x238430b84af0992 0x6bc0ef855307b6 0x24dc3fe8345133a 0x229c36c895b05b6)) (q (w 0x10c4448886f118e 0x1ffc3ee84fd0aaa 0x1afc40084e50f06 0x20244028a9f0122) (w 0x2a742d940918b3a 0x1ea22cec46908da 0x28ac28081e5056e 0x1c3447786c70bee))) (q (q (w 0x255429183450e0e 0x1b143ca46bf85ee 0x228425146c58a46 0x1e52386c14b0166) (w 0x8c23d4c9551182 0x13dc1638ae50aca 0x1e8c2ce86630946 0x49a460c46908da)) (q (w 0x133c2b649379172 0x5543a944cf8b66 0x290e0ab873293e7 0x28b2048c8d10121) (w 0x1c242d98a8305ca 0x2ab446045b38902 0x133c1de47098902 0x133e24083910736)))) (q (q (q (w 0x20da460c53d0025 0x281c38188f3012e 0x8c429f86a2812f 0x246c52f42318b72) (w 0x1a6c3748507094e 0x20dc52e897705ee 0x202c2188ad914e6 0x16e612c8aad0026)) (q (w 0x210c1aa85e1012d 0x11a423687090cc6 0x20f440584310b72 0x48c41b40978122) (w 0x25c40c8a330532 0x25e048880b0862 0x2ad2091ca5b1085 0xd54086805f04ea))) (q (q (w 0x228439d83bd0166 0x1e8c2518a8b05ba 0x202c218892508d2 0x2cd213ac0970122) (w 0x2c6440c8a1f0532 0x202c218809704ea 0x27243ad40978122 0x11e440c815504eb)) (q (w 0x24604880970902 0x25e54f8b5716a5 0x2b6404b8a251005 0x25e04883e90862) (w 0x1dbc52384e50ee5 0x2a7c4158b570eee 0x9044c688048b73 0x20042ed882b0f66))))) (q (q (q (q (w 0x25c2dc88090e96 0x10c41f483eb15a2 0x204a04bc0910792 0x10c421945b99572) (w 0x1ff4487881105ee 0x23cc11188308867 0x10cc2ef8a07081a 0x10c404883c9012e)) (q (w 0x1a6e20688048447 0x10cc1e484310446 0x572111c091012e 0x183c112814b00be) (w 0x129c0b786130bda 0x9e417c835513c2 0x2c8c0868a69156a 0x231c47985f912b6))) (q (q (w 0x205c3da8a071122 0x20343ef8785101e 0x23dc41580e10ffa 0x5761a2880481c3) (w 0xcb41868b790295 0x49c534827905f2 0x1f9441487bd021a 0x103441d881f0f16)) (q (w 0x17e450388f31172 0x1a6c44888a70922 0x101447b882b01c2 0x15c2070c1290792) (w 0x1844fc41279302 0x2140f5801282df 0x2c240a5805b00da 0x1ed405b88910bf2)))) (q (q (q (w 0xc842018085821a 0x1ff4487874d0652 0x88c51980e107e2 0x25c23c8b1908ea) (w 0xc362188091072a 0x10ce20681550ea9 0xc3421883c907e2 0x11e458c8a3301c2)) (q (w 0x10c40488395012e 0x272420240978446 0x25c2498b1908f2 0xa6a070c091072a) (w 0x9dc2b88223841a 0x43436287a90aee 0x2712186c8111026 0x5543fe440585ee))) (q (q (w 0xc3234dc74b0c1f 0xf241d8869b0866 0x124c07083f10862 0x243a186c091012e) (w 0x25c249830d0bbe 0x159c11b430d8122 0x17740424567849a 0x10cc3fe874d1026)) (q (w 0xc3451985170ace 0xc9c19480e107e2 0x2c6423a86d307ca 0x25c2eb8493076e) (w 0x2441ca83c90862 0x23cc52d8a06810b 0x25e539884314ba 0x20ac4c682410f85)))))))) (q (q (q (q (q (q (q (w 0x2b644178a5b107a 0x2b44421875b012e 0x10c424083e907d6 0x25e04280910792) (w 0x20dc2598a7713c1 0x10c4206883c81c3 0x25c04288190792 0xb2444c40858122)) (q (w 0x204457f8a688123 0x33407840978dee 0xcbc23b40cd8156 0x3c618184b1064e) (w 0x117a164c2af0655 0xf8c3b540d781ae 0x6bc32f85528607 0xd1420684e507b6))) (q (q (w 0x1d943b9876f03be 0x199c36b87770eda 0x21bc44886a70db2 0xca621c8084861b) (w 0xcae41a85e11061 0xcbe40485e11009 0x1ff21f1c6630965 0xf8c4f0418b8316)) (q (w 0xf960a7872a87c7 0x67449585e31021 0x2b1222fc2590026 0x163c194449391f2) (w 0x11241de4329810a 0xf1401183b88893 0x14ec25882c701a2 0x2b141f28768878b)))) (q (q (q (w 0xf960f3844906aa 0x112641685e11051 0x131c0b9854b0f79 0x256c4548337099a) (w 0x129c0a586070c12 0xef44f080b3056e 0x221c386454b8782 0x152c1aa8ab50d3e)) (q (w 0xf94197810d0892 0x10c446483c500da 0x2141948a0b0026 0x23e4186830287cb) (w 0x84444788c2861b 0xc2c186818a8423 0x287c1aa839108ee 0x10c41f282c901e2))) (q (q (w 0x21419484fd0b76 0x22442fc813e8593 0xd14354860c861b 0x1ff4402880100da) (w 0xadc253830d1012 0xf041de89e10166 0xf1423788f90026 0xb242398471056a)) (q (w 0xc3619480851416 0x159426488510b99 0x83455743c1894e 0x84401683c10556) (w 0x5540b984e50e96 0x1ff440287b31002 0xc341aa84931012 0x11c414982b5078a))))) (q (q (q (q (w 0x10c4164846f08e6 0x2141948a0b0026 0x23240f380d28423 0x84441588f908de) (w 0x5343a640d3810a 0xaae32686748423 0x34c04284810392 0xc3659588ba8593)) (q (w 0xc320d7c4e3035d 0xa4c24083299392 0x2dc0a543c1810a 0x1ed43a6810d00da) (w 0x76c4a684da87cb 0x123c42d829d0536 0x1b642fc83e50866 0x3447c886f1122))) (q (q (w 0x120421883c10026 0xca21e0c0850526 0x3450243298526 0xb241e087fd0652) (w 0x34e0698481010a 0xc5406984030591 0xf9c46440d3810a 0x23e421880968593)) (q (w 0x25e04280d30592 0x15b423d84a70575 0x15dc1c386f912b6 0xd54522886f118e) (w 0xc0c40788570616 0x155421880f108ee 0x205c1ca83c90b76 0xb2440988f90fbe)))) (q (q (q (w 0x3c604280d3012e 0x1b642e6852114b1 0x26344378577047a 0x2a1c4078857148a) (w 0x204c07882930e16 0x25c164881711f2 0x25e04280d30792 0x10c40a8840d0ee5)) (q (w 0x3c604b80d30792 0x10ca15dc1550eb1 0x10c4078847310ce 0x25c04280d30792) (w 0x25c164818a812f 0x1a6a078c08501a6 0xb24078847310ce 0x25e04b808501a6))) (q (q (w 0x25c1f883e90555 0x25c1f6870b01a6 0x1012042c08501a6 0x1c0c3b84097894e) (w 0x12041c8863081a7 0x23cc53680d281e3 0x134c4f040d3940e 0x12041c883e1077a)) (q (w 0x48e54f81228607 0x10143a9814d0ee1 0xca650386c90062 0xe1e3bc89d7106d) (w 0xd544f084a70651 0x281c479838701a6 0xc0c52f83eb0246 0x11e424085d90862)))))) (q (q (q (q (q (w 0xd5406980e08653 0x48c19484b313c2 0xd0c1bf40d38862 0x268c13e88c509de) (w 0x1b64383857f0cf6 0x148c43789cb0616 0xc0c40280ff08fa 0x1da45418431155a)) (q (w 0x202c40485db1006 0x2caa070c4790902 0x268c395830384ee 0x21bc1bf8707068e) (w 0x2004402854109ca 0x202440185db01c2 0x10c42ec80d31016 0x287a069c4790902))) (q (q (w 0x5341aa874507d6 0x3f450388f30826 0x38624081230ec6 0x13ac047857f03f5) (w 0x1c642168873045a 0x20a43de824102e6 0x20ec40f87e50eaa 0x23e2ea86430792)) (q (w 0x1a241e88ad50b91 0x1dbc27784f10afe 0x1c6443987e10f0e 0x1be44bc8707131a) (w 0x8f453141fb90de 0x1554047843103f6 0x191444b83c911ce 0xc2c0428a5f07d6)))) (q (q (q (w 0xc9c4738a8301fe 0x48c00d847d063a 0x10c407084790902 0x11e454180f1010a) (w 0x2572047c0d315b2 0x1cac312834703c6 0x1d2a070c8051186 0x297c1f581fb829a)) (q (w 0x2b64078808f0ed2 0x11e42408a8301a6 0xfa42678588811f 0x148c2ee89a481a7) (w 0x2a0c0698a5e81e3 0x11e404783e90902 0x34e08c8514811f 0x29c2194c7030fa1))) (q (q (w 0x17a40f24343850a 0x1b1c45386d90e0e 0x7961a285230d9a 0x8c21c3c4811559) (w 0x15943d184f7058e 0x11b41f4859d0cc6 0x1382118c48108d2 0xef629f82cb02fe)) (q (w 0x34e08c8b4101a5 0x1f4a08cc5b91031 0x48c3e887d9023e 0xf964e784a28783) (w 0xa74234848115a2 0x120455683c1050a 0xcc0d1442d8862 0x1acc1ba86230012))))) (q (q (q (q (w 0x12b40db89e1077a 0x7944e28505094e 0x1f2c17b85230d7e 0x1f443ec87d30fae) (w 0x70426085550862 0x13ec26f41a38a7e 0x34c165817f03cb 0x10b429f81a3050a)) (q (w 0x34c1a183c081a7 0x214218842d1632 0x76c0fc40d3811e 0x1204568829d0946) (w 0x201440481a5050a 0x68e40587c91006 0x214218812301a6 0x2cac31f40d3811e))) (q (q (w 0x69629f86bf04ee 0xf2438b86d9035d 0x94346874511de 0x694009806d02aa) (w 0x1f4c3e582f70a46 0x89a0d2c7d10fb2 0x10c40d281af850a 0xbfc50241a58462)) (q (w 0x8c40d287c90ffa 0x34e047808501a6 0x69609184310651 0x23cc20980f916c9) (w 0x6941428123140e 0xd5404780850862 0x68c06984b313c2 0x23c04284310246)))) (q (q (q (w 0x1f44218811e8347 0x22cc3ec87d30bba 0x68c06984b3010a 0x272c2bb8120823f) (w 0x10c424083e90f46 0x202c40285dd1006 0x48604781a3023e 0xdfc46d84e70715)) (q (w 0x1ffc3ee8a07081a 0xc2c1a285230bba 0x10c409084750ffa 0x202c2cd891b0aaa) (w 0x47c40088051006 0x34e06984b30346 0x47e06984811415 0x1f3c4e487131339))) (q (q (w 0x1f4c4718a330f96 0x176c069808f0a7a 0x48604287d90fae 0x1c9c35e816f0f9d) (w 0x20ac0f383670f5a 0x23c2408ad10f46 0x1f643eb85db01a6 0x1d120b7c013010a)) (q (w 0x69600681a382aa 0x1f2c1c88395143e 0xf6c0ee8b3c83f3 0xd142068533046a) (w 0x7e423a830b0fa6 0x1b6437c895b03be 0x224443788c7114e 0x1f2c3e7872d0f5a))))))) (q (q (q (q (q (q (w 0x4c0b78b191466 0x1f643eb85db0242 0x10c43bf87cd0f8a 0x239a090c0d3010a) (w 0x8220b7c327063a 0x5bc23a83910736 0x77e09080d3023e 0x2b4414283e50539)) (q (w 0x11a424081df0242 0xe4443041df811e 0x3e410c8a8883f3 0xa1421882710536) (w 0x23c50388f30406 0x4860ef88f70242 0x77e1c8839b1659 0xfa4118858b0b65))) (q (q (w 0x1032104c121011e 0x10c43e587d3147a 0x82458c8a33010a 0x13b2104c0d30242) (w 0x6bc10442318532 0x1032090c121011e 0x139407041af8792 0x1e6c402880102e6)) (q (w 0x1e8c08f8a4f03ce 0x34c047848115a2 0x386090880b0bb6 0x47e0aa89c90e95) (w 0x1ecc04780e10ffa 0x2d9a070c1211012 0x12041f487a303ce 0x2143e480e105fe)))) (q (q (q (w 0x1d2c3078121011e 0x1f2404780e105fe 0x22070c0850242 0x35406b88bd132e) (w 0x1f242408ad10f46 0x1e6c2ef872c81ab 0x3543fe847502de 0x202c3e480e103be)) (q (w 0x21404780d30242 0x1f4c2f08702811f 0x1f441aa86190fae 0x12043e4843107c6) (w 0x34e164846708d6 0x1784272893513d9 0x1843eb87d30d7a 0x282c00980850e4e))) (q (q (w 0xf143e78173062a 0x34c50581e70026 0x23c24088c90592 0x1d8a069c0850f5a) (w 0x178c3e887c905f6 0x21406987cb0fae 0xf8c43381a281ab 0x178c3e8870306aa)) (q (w 0x2cac0d240d78fae 0x35c070c1570e4e 0x35423984710526 0x1f2406987cb0862) (w 0x23c30c808f010a 0x1d8c0a887ca81ab 0xf1206bc0d3010a 0x3a409b4121950e))))) (q (q (q (q (w 0x22404088a1008e 0x15431781db052e 0x1c9c01680cd0012 0x1d141f7809102ae) (w 0x5cc272806d02aa 0x1f4c1a281210f9e 0x3543d68a0b0026 0x34c3e587d70bc6)) (q (w 0xa4c042870b08e6 0xa4c070808f01ae 0x34c3e5808f01ae 0x11e0478619010a) (w 0x2061a380610c5d 0xd22042c28713f9 0x2460478047050e 0xa6c58b850f09b5))) (q (q (w 0x24410182871602 0x2292023c08f008e 0x1bc404740918762 0x7e41674047808e) (w 0x1272047c047143e 0xb82066c7a315a2 0x2102069c2650c8e 0x173a06ac5df0c32)) (q (w 0x25ac04740d7842a 0x3860ea8012811f 0xeaa022c2530089 0x162c1b140e9919a) (w 0x5be15f83ae8243 0x23fa0d2c3f910d1 0x1fca0efc2bf0d72 0x1faa0fcc2f7164e)))) (q (q (q (w 0x16d2104c80113be 0x2aec263423580be 0x33622d80cc859f 0xbee17b819d1161) (w 0x2561c28095122d 0x1ce2f183d300e5 0x54417fc9c90ee9 0xc540aa8756862b)) (q (w 0x1d414a8136862b 0x1264098808280eb 0x128403e8140852b 0x1e8c175829480fb) (w 0xe6403e829c852b 0x20545a484a11516 0x2d2414a828f062a 0x4ea03ec315102a))) (q (q (w 0x12845458399051e 0xa5618a88151692 0x2c086810b0c05 0x2a42fc80090296) (w 0x1b41068891112a 0x15409981eb0f4e 0x201c1bc8083010e 0x1e8c234845b05d6)) (q (w 0x36c03e82950932 0x1f9c2f0882b0f7e 0x1d5c4b187f70172 0x26dc5a48965107e) (w 0x20e411e8315102a 0x22409a829c80fb 0x1d42fc8b58810f 0xbac04382171122)))))) (q (q (q (q (q (w 0x1fdc05c85910942 0x178403e805b0eae 0x259441f89631072 0xc5440a89b71692) (w 0x4e407c81be80eb 0x2a2c03b86d30732 0x2e403e805b00ea 0x20e42f087570fee)) (q (w 0x2d244b2883f12c6 0x28e418a8815136e 0x210203ac757171e 0x17842ee883f0daa) (w 0x2e0a03bc315102a 0x6403c407580ea 0x2200cc21b01de 0x284c054819300a2))) (q (q (w 0xa422b8379024a 0xfd439b801916d2 0x17741f589d507f6 0x3cc07780fb029e) (w 0x86c3ea87751082 0xa0c1478291041e 0x205414f829b04ee 0x94441c8075062a)) (q (w 0x17e40a5401980ea 0x1e6128807480a3 0x1f5444880fb0de9 0x146403b87a70506) (w 0x20e43ba814f0e6e 0xa7c14d80190166 0x6603a89c900f2 0x280a03ac3fb03cd)))) (q (q (q (w 0x343ab4077833a 0x1f64ea84a480f3 0x6200dc9010035 0x35441f407980f2) (w 0x6ec2f940878bc6 0x15e4469896e8153 0xedc24240d58e36 0x4d61ae8416824b)) (q (w 0x128209cc595137d 0x7cc230429592d6 0x7cc074431582e6 0xc76237849e81d3) (w 0xeba194c1f3045d 0xc6c35d434386ba 0x8444543498a2e 0x8626b82dd059a))) (q (q (w 0x288a15ec2bd098d 0x11045ab42dd87b2 0x81c573824286f3 0x7e60fc8334840f) (w 0x10ec20b82fd14c1 0xb0415c88f3087e 0xbdc3578a070e06 0x87410785708487)) (q (w 0x12fc25c884685fb 0x5840b28506870b 0xe1415182428717 0x1b241c5835d0d5e) (w 0x2fa1c2c2f7140e 0xa6c20181930f56 0x1d9c14785230a0a 0x1b244cf83850fea))))) (q (q (q (q (w 0xbdc2408a0711e6 0x94c38d8834872b 0x100c14d80570ea6 0x29b43b8828f1392) (w 0x281c44888f31106 0xe6624087f306ba 0x6a407c86ad0025 0x2c841378271076f)) (q (w 0x8342848aa115ee 0xa6c02b823d04a6 0x9be240828f1392 0x9443bb80d50e79) (w 0x279a06ac23d04a6 0x9dc141876303e6 0x1d8406480d50536 0xcc41d740d584de))) (q (q (w 0x2cc137c4170296 0x83c3b18237021a 0x91c201829b0506 0x3561ae8a6d01aa) (w 0x7f41418acd163d 0x100c3b380370f8e 0x1b9a0fec481048e 0x15c14d8a7f076e)) (q (w 0x7f405f82830cde 0x17e444185f501aa 0x231c45c88f311b6 0xe642408a071122) (w 0x14742e441fd872a 0x8a413b87d504ce 0x20cc3ab82f114de 0x11044cf814d082a)))) (q (q (q (w 0xcc6201877501fa 0x1b44bd85190025 0x32407e814b029e 0x138c15b825c872b) (w 0xf6453280cf075a 0x94c58a883f02d2 0x272414d8757047a 0x3241ca8775051e)) (q (w 0x220c2fa83310f7e 0x22e447988db0bf2 0x1fdc5038891118e 0x33e24085bb03fa) (w 0x90c3b786390add 0x1d743b682bf0536 0x281c4798a6d075e 0x12044488883034e))) (q (q (w 0xa6c1aa82fc83fb 0x29c06c41fd83fa 0xed4240890113d6 0x9c2053c1ff046e) (w 0x1f1c13b88e5040e 0x3f4220837915de 0x176c201876703fe 0x121412380a70ff2)) (q (w 0x1bc43fd40a7880e 0x24045b840a7814e 0x160c13b8aed0ff2 0x110424284030ece) (w 0x29c3fb86f10ff6 0x29e20384030ece 0x1faa06cc2851655 0x1d2400d847f014e))))))))) (q (q (q (q (q (q (q (q (w 0x2fc0a8814d0fda 0x1fd43fd85dd0ece 0x2c4c00dc8ed0466 0x1b41dd81ca814f) (w 0x1b9c07c87ab0326 0x7ac3cc81db00ae 0xa0c14d825112f6 0x273200dc0a70036)) (q (w 0x6c5aa40a792ea 0x2fe02d8a988037 0x2df20ffc2150c3d 0x177450b420784a6) (w 0x108c1bd42338a46 0x9c42ba8393014a 0x2322101c2030ade 0xad2121cb6900ea))) (q (q (w 0xcc64d589bd1332 0x29a1cac59513f9 0x2941bd40a785ee 0x1b6a1ccc391083e) (w 0xed63d987bb06ba 0x27fc57b85a11335 0x233c34f86430192 0xede1ae86990dd6)) (q (w 0x1af21ddc96b093d 0xef60e681cf161a 0x1eca1e0c2c91251 0x15e426843c58a12) (w 0xf96149867087c7 0x886091822108de 0x48c11081c90ea9 0x88426280308443)))) (q (q (q (w 0x8864098221159e 0x136213804d0851 0x1dcc3aa80d90019 0x55c0a881550e6a) (w 0xe1440243ef9026 0x201408687d2883f 0x10a60f98a028847 0x1f8a216c50b13f9)) (q (w 0x10ce15282a90a02 0xeb41d7838306d1 0x11862ee883886d3 0x3da234c46f0941) (w 0xbac4af4475805a 0xb4a175c0ef01e6 0xd221fac3f507f6 0x1d421fdc5d71226))) (q (q (w 0x193a23bc80f02aa 0xd0a23cc7a3136e 0x220c0374343857e 0x175c298804680df) (w 0x15b420c836288f7 0x241414f44199236 0x1bb223ec64d0496 0xbf425984210e0a)) (q (w 0x21ea210c5d70ade 0x124e40788110462 0x124c0d580cb0421 0xafc2108815096a) (w 0xa442eb84830fda 0x16640b4828f0ed6 0x83c11b8aeb101e 0x4942df40cb848e))))) (q (q (q (q (w 0x23dc1bc8b86824b 0x8dc06587fd024a 0x83c10e88190ed6 0x1f2c13b8291051e) (w 0x91c14d8b13048e 0x205c5af8a908197 0x87433e89fb101e 0xa6c40c881303b6)) (q (w 0x32c29086f1053e 0x100c23e40cb848e 0x178c3e540cb8196 0xcda092c92b08be) (w 0x17c39241ab868e 0x10860f5829e8423 0xa6a22fc6f10245 0x210223ec2470b32))) (q (q (w 0xdac427446188c2 0x124e24f85cb072e 0x1062267c4830dc9 0xacc2c6441988f6) (w 0x134e23f85ca89a3 0xf8a26bc3270e21 0x12044a743e38bb6 0x13ae240879289cf)) (q (w 0x252276c5e10a65 0x12041b24095854e 0x1456129812286cb 0x270228ec5e11319) (w 0x12641b545318bb6 0x23e240808e86d7 0x15c2198c47f0661 0xa1c13889510732)))) (q (q (q (w 0x5be064816e84e3 0x11641e08a491595 0x100c00688fa8733 0x23e441580cb0026) (w 0x11fc091882a8197 0x1ce21e0c6f10196 0x82224cc73b0bb6 0xa442e041f983f2)) (q (w 0x1cec0fe80ce8413 0x2cc02f872b0e52 0x1bc414d820f046e 0x12041e082470806) (w 0x1ad4065845f1056 0x3543b840cf9206 0x231c46785f51172 0x6c1ae8a6d070a))) (q (q (w 0x281c47988910bf2 0x100c0658a9f0902 0x292c12583c116ce 0x292c1258b910382) (w 0x43402840d58382 0x2d9c0a987271122 0x24ca028ca9f0172 0x1d442a888f10962)) (q (w 0x13b42fb88cb0ea6 0xd1c0f18b0f00ba 0x1c743ac87550e8a 0x2002028ca9f00a2) (w 0x2e2c02841fd8b6a 0x12042eb80cf0036 0x7041e08b130196 0x12c4514405181aa)))))) (q (q (q (q (q (w 0x2012024cb130092 0x3563f5872b03fa 0x22a406a8379131d 0x16d43b741fd939a) (w 0x1d9c11bc7730e3e 0x1244e681fd1152 0x2c4c54f8481019e 0x14400984030782)) (q (w 0xdc39b40498196 0x6c11b814f0e4e 0x23cc46d88a901aa 0xde50389cd1172) (w 0x12401b817d08f9 0xf0402880130806 0x32c2408b13019e 0x11f201bc6b5153e))) (q (q (w 0x232c067897b0ad2 0x4c54f8049939a 0x48c0244037806e 0x17843b940498de2) (w 0x1ad400940518eee 0x2e22024c0490197 0x100c02480370de2 0xdc22f882a806f)) (q (w 0x1f4c2f087d6806f 0x206448081848093 0x1bc42ee85e5006e 0x87455e8902819f) (w 0x240401840d588fa 0x4a406786f10462 0x17743b940cf806e 0x1bc4201817d8ef2)))) (q (q (q (w 0x93406a40cf819e 0x4c46a80370786 0x11f40b4821d157a 0x93414f81db0786) (w 0x7e201bc0cf006e 0x1b0440b40cf93de 0x297206ac7b50e9a 0x2a9440541859232)) (q (w 0x7f60aa874283f3 0x8de0368b590275 0x2cac14d8013042e 0x534584876b051e) (w 0x22442fc874d016e 0x1f2c17e887e848f 0x104c1bc881106aa 0x24443b589090f2a))) (q (q (w 0x199c123800d1392 0x23dc23d87b51122 0x120424187fd1032 0x91e23d8209006e) (w 0x11ec36f80910271 0x15c41d888d08123 0x4e64c082470b16 0xa62123c93f1085)) (q (w 0x177c23d82470122 0x210a048c1390bc6 0x178c048858b0b1e 0xa6a048c1390bbe) (w 0x234412983b105fa 0x55c35a873a848f 0x24fc0aa875b001a 0xffc09c847b0902))))) (q (q (q (q (w 0xf6c0ed8a188497 0x1d541a2840d12f6 0x1b6421b87470e7e 0xaec0aa874b10de) (w 0x24409c8483048e 0x272456040918496 0x12040488139801a 0x22ec4e4803e8123)) (q (w 0x92e06487b8848f 0x72126c3450fa5 0x92a1d8c58b13c6 0xea61d583a9057e) (w 0x11e21e0c11d10e9 0xa521e1ca2d06a2 0x3c214ac47f00ea 0x258c5a344038aee))) (q (q (w 0x258222fc9b709ce 0xc76237831d1332 0x11ee0f1806d125d 0x131c17884a70475) (w 0x11f645488790666 0xc5a299c2911655 0x152e23785330392 0x7b41488251052d)) (q (w 0x152e2a5846f062e 0x3f408686e70ec5 0x15843d8456581f2 0x1ccc0a787708ac3) (w 0x1b429987408acf 0x233c0a582dd062e 0x104c34f8699110e 0xdc02b801b0862)))) (q (q (q (w 0x104e240846f0392 0x6c209835d1705 0x1914240846f0392 0xa4414d856504a6) (w 0x1912299c46f0392 0x14cc2b883550826 0x83423781c90aca 0xa4414d82530432)) (q (w 0x7ee0fd87688827 0x11fc23781c90826 0x20045ad88088827 0x16c03680e08a67) (w 0x104c10440e18bae 0x15960a687608413 0x24ec4cd45698e86 0x15b649088b91282))) (q (q (w 0x165444885e1107d 0x15b414885cf1072 0xc5a2b7c6050bf2 0x160e2b0814b0ef6) (w 0x9042e785951011 0x201c4a08af704ee 0x104c2b4856f0e96 0x22e410485610036)) (q (w 0x160c30385f50c0a 0x724240803700ae 0x72426a85d708fe 0x160e0e484d48adf) (w 0x7cc2b6863b045d 0x11fc2b084131706 0xdc02b801b0412 0x15bc0b481c90902))))))) (q (q (q (q (q (q (w 0x72423f81fb0b06 0x7ee01b81c90ad2 0xf92104c4ab108d 0x19c20fdc1fb0826) (w 0xa2e0fd84130516 0x201c2998afd1005 0x29143b744138fd6 0x20022b7c7730eee)) (q (w 0x202440187eb1096 0x1b8c51881788b07 0xdc3b0458986ba 0x86406b458d8482) (w 0x142447a86d681af 0x163439e459186ba 0x16561298a628b1b 0x12662dd86dd0932))) (q (q (w 0x9ec08187a90e69 0x126622084990e4e 0x13260c881890991 0x1c9c39285dd1649) (w 0x166639d87350e3e 0xb1c543895301a1 0x167629d84b10122 0x22322d9c0910bb1)) (q (w 0x14ec2d845b5833a 0x16fe0488a0a8b63 0x2dec11781b70119 0x7cc0868b6b0852) (w 0x2d92046c5d50c86 0xa0c44441b78506 0x19244938a128b83 0x145c130851e8b97)))) (q (q (q (w 0xd741db8ab484c3 0x214c54382b4876f 0x173621b80728a2f 0x14142bd8523105d) (w 0x20842ae87ee8af7 0x12e625f84b90ffe 0x20fc4048adb0eb1 0x177c0cf455d8ff2)) (q (w 0x1d41dd419f8bc6 0xa2c12143bb88fe 0x110c1ed840c8487 0x1e7430a88b68bef) (w 0xd1420685f712b2 0x169427787070db2 0x14c22fbc86f0df2 0x21bc35384910a8a))) (q (q (w 0x298c13c87628c07 0x1db42a285c50be6 0x183e0c8823d0eba 0x18562e280a90aa1) (w 0x13bc4ac860f0f3a 0x1d743b685a50322 0x1b6422185790eca 0x178443787070df2)) (q (w 0xdc45b87608c1f 0x2a0430a852f0c3f 0x183c1ee848912b2 0x21bc36c86f90e0e) (w 0x17843b2875d0eda 0x9e430f460f8af2 0x18563ae876d0ec6 0x18d230fc9ad0eed))))) (q (q (q (q (w 0xe3425582330152 0x2b7427888c70dd6 0x1a0443786f90b4e 0x256459988e10d62) (w 0x187c1e983dd0912 0x283422184470c1e 0x17843b2875d0eda 0x1dac3bb85790b76)) (q (w 0x17843ce85a68153 0x96413f438d8af2 0x27a432c838d0c2a 0x2bb4298852f0a5a) (w 0x9fe3b2875d0eda 0xf6c1ee886f0df2 0x2a43b587770bc2 0x21bc30184c2871b))) (q (q (w 0x17843b580a9071a 0x198a054c7770af2 0x1d9c23f80dd10ce 0xd541ad83590ed2) (w 0xe0435984ab108e 0x14c4297879d0be6 0x17843b2875d0eda 0x16342bc80f10ee2)) (q (w 0x17842d485a50322 0x15bc43e8579148a 0x1ddc2bc80a90bc2 0xe364fa855286b7) (w 0x178427782d70b4e 0xe3456e42d784ee 0x17b430b84ab09ca 0x1db4251833b1502)))) (q (q (q (w 0x211c24085e10eba 0x9fc1e683830ece 0x1be413b852f05ae 0x21bc57685310db2) (w 0x1784078835b0792 0x9fe05487770af2 0x1da216bc43f13d1 0x1e743b8843b09e6)) (q (w 0xd6e3b2875d0a46 0x17142a882770541 0x26b42d2823d06b6 0xf244ea83eb0676) (w 0x10c42aa849f0942 0x21bc38386f90db2 0x1112150c5790bc2 0xebc42386ab057e))) (q (q (w 0x10fc1c2835d0a12 0x12043b487670192 0xdc3b082a108fe 0x2a42bc87650eda) (w 0x1784448888304fe 0x114c3b342a18eee 0x1cf44d683d90792 0x2a43bb82a10b1a)) (q (w 0x2d0a054c27f0862 0x9fe0ce889b111a 0x185c58d89f70959 0x7740f085ed02ce) (w 0x9fe0ce8b2904fe 0x1c7a074c35d01d1 0x822150c72b0932 0x17bc37f86b10afa)))))) (q (q (q (q (q (w 0x1e22104c2f905ee 0xd6e0b0816510ee 0xe0e0b081650a05 0x18d451b81db01c1) (w 0xf7623f800c871b 0xa2c07c8461037d 0x5545c188150cd2 0x1d5c01b87bf016e)) (q (w 0x1b411489810032 0x7ec00c44438f4e 0x110c043881508c2 0x32424087f6810f) (w 0x19b444a41fb8032 0x72c0e689270b96 0x8b2222c5d511ae 0xa7c13b823d0b96))) (q (q (w 0x190c22281db053a 0x7ec3df44458baa 0x1b422241fb806e 0xdc3df88210fce) (w 0x201c3ea810d03f6 0x21e04384430f4e 0x205403cc15500f1 0x121c03c4087810e)) (q (w 0x205423f801880f3 0xeb200cc08700f2 0x25ea03cc2bf07a6 0x6603880190a32) (w 0x1cdc5c8814f05fd 0xd7c060826e810f 0x6600c808683f7 0x21e14282230cd1)))) (q (q (q (w 0x2baa111c2410a39 0xf244f2426f8f56 0x20217fc0370aca 0x1c740b9808183c6) (w 0x282c4d5874301fe 0x12041b28047006e 0x13942f0896307ce 0x3fe3a883e90eb2)) (q (w 0x641698aab0eb5 0xf9c1e480ff0eb2 0x1d541f4875107c2 0x22dc59b40ff86ce) (w 0x3c443985a50876 0x1014053819712ae 0x1b64291867b0df2 0x17844e686e910de))) (q (q (w 0x1c740f18b30832f 0x65c3a5896b1356 0xc2c3a787470e7e 0x5d20cbc0370e86) (w 0x65c3ad8085050e 0x1d643aa87410ea6 0xf9c1e48481155a 0x130407f896307d2)) (q (w 0x65e1b8856a82eb 0x62169c2330ea9 0xb4c2bb8579032e 0x1d141f487590902) (w 0x17542fd83e712d6 0x65e07f875302ea 0x1c743aa86a51661 0x65c13d873d08be))))) (q (q (q (q (w 0x1d1407f87530902 0xc7c267419782ea 0x10a413b80190ba2 0x1d0c3a0819d1296) (w 0xe6407c8037155a 0x258c24081970eb6 0x3fc0ba87450ea6 0x1d520cbc3e712d6)) (q (w 0x1d640cb82d38bc2 0x78c17d419787d2 0x1d040308755068e 0x1d1407f8753155a) (w 0x1c740cb874b02ea 0x23244b184811356 0x22a451542fb87ce 0xd1c52689cd056e))) (q (q (w 0x1ba404b43658bc2 0x14fc2ed89cd06ca 0x117c38e805d0026 0x1d5429189890e7a) (w 0xbdc17d875b0bb6 0x5d43a281970e96 0xfa43ac83e70902 0x8ca02ec0ff0ea6)) (q (w 0x11c4d540978af2 0xd1c2bb871d15be 0xf24240837f148a 0x3fc259875312c6) (w 0x1d441f4875909ca 0x14ac2e7417580ba 0xfa43ac83c909ba 0x3fc02e84b30ea2)))) (q (q (q (w 0x5d43ad83e71192 0xdac25040ff8eaa 0x29142bc875b1192 0x1d541f383c90902) (w 0x3fc00c83e90eb2 0x28aa02ec05d0ea2 0x21144b540ff93de 0x293c3a84175808e)) (q (w 0x18d42a9875309ca 0x139404041978bc2 0x282c3a8874102e6 0xdc3a18481149e) (w 0x2762040c7550bc2 0x18d4119c75b0cb6 0x1d540f187530902 0x1d640408755068e))) (q (q (w 0xd1c1bf823283c7 0x4c556875109ca 0x1d4c3aa848103c6 0x65a040c7590102) (w 0x6436c8aed0a1a 0xcec023875b10de 0x128c4b584311192 0x17424081e7093e)) (q (w 0x1c720cbc7550bc2 0x2063ac81970102 0x19e20cbc287044d 0x294202ec08100ba) (w 0x102c0bc40818642 0x15e40f98aed16d6 0x8ce2d8801883c7 0xbee21a833d0921)))))))) (q (q (q (q (q (q (w 0x9fa190c19d16ed 0x235c37481f303e2 0x9fe2ea89cd0642 0xc862f186190eb1) (w 0x194219ec46507c9 0x1e742f44365851e 0x169c247848b07b6 0x1be43538579135a)) (q (w 0xd9e2ef886f0e0e 0x1d6c3a3873f0bfa 0x1d3419e80190eaa 0xe641b881268733) (w 0xa3c11383650eb2 0x1d6a1b2c74d0c9a 0x1d32190c5df0642 0xefc48e43998c9a))) (q (q (w 0xd5445783c90166 0x7a4448840d037e 0x1d34190806d068a 0xefe1b2874b021a) (w 0x24dc00c43db8eaa 0xa4c5b5875b07c3 0x281c086830d04ee 0x1d0c1cc83650e96)) (q (w 0x1d0401b874d0642 0x1d5447585d287cb 0x1d6c1498651053a 0xf6c2188437091a) (w 0xc8443786d907ca 0xe641b2874b0e9a 0x154401580be8733 0x1c2c09881cb0012)))) (q (q (q (w 0x6b40c981150a42 0x76c37384db12a2 0x1d044fe87550f56 0xc3414d829d0ca2) (w 0x1d34190864d1176 0x2fe14585d88057 0x1ed208ac21913f9 0x1762098c7bd0bca)) (q (w 0x136c3d589fd0a16 0xa1c145829b0432 0x201428e88088643 0x1b8c2ec841b1002) (w 0x9c407c84310032 0x23e44a889fd0a16 0x136c3d5820d0dce 0x6c14d823d0432))) (q (q (w 0x65c19083d5050e 0x1d5405e87bc84e3 0x1d2c1ec880887b7 0xf961d683af06ba) (w 0xa740ed89b30025 0x102c0b48abe8817 0x143c0c9827111f2 0x12c2168a790362)) (q (w 0x86426d87ab0dce 0xc84143829b032e 0x492025c2870cde 0x161c19541258c32) (w 0x9942b682770032 0x65e45c801b021a 0x161c4ff85a31255 0x157c026801906aa))))) (q (q (q (q (w 0x22c14084ab0252 0x15dc2f786550d66 0x26840b386130be6 0x181449085bb04ee) (w 0x20740b08607119e 0x3e4451404d8516 0x65c401804d04ca 0x261430288b90036)) (q (w 0x2c140ce881d032a 0x494009819b006e 0x404401404d8096 0x3e407d810d0ee2) (w 0x6340e6408b8296 0x181c2fa816b162a 0x132080c6091196 0x96409287e308b2))) (q (q (w 0x1b5a026c013033a 0xd7c04c8281025e 0x59c30985ef0caa 0x134401810d04ca) (w 0x26141178a5302e6 0x66c0ca81610b76 0x4c0ce87e3103a 0x181447988b90742)) (q (w 0x402026c6070bea 0x136009804d00da 0x6c30d82c90b0d 0x1614092804d0032) (w 0x24840b9859b12ee 0x181445c826504ee 0x17b459f81c70296 0x5c40b0819502d6)))) (q (q (q (w 0x6743f1881d124e 0xdc0098259160a 0x1342ee86b6809b 0xe52026c01304b2) (w 0x8f40264099850e 0xef42688a8a809b 0x1eec0f989270032 0x1f443f1881d006e)) (q (w 0xa2c19585970132 0x204441885dd106e 0x1341154101833e 0x17d44658101045e) (w 0x2dc04586070c12 0xdc3dd81c100da 0x177441b80990fa2 0x67c40888310656))) (q (q (w 0x90c525404d8ea6 0xcac41b804d04ae 0x67c40888310bba 0x674024404d8382) (w 0x29ea045c619009a 0x22e0c9808b050e 0x1cd204cc19314fd 0x1ef2080c73b0bba)) (q (w 0x49601b87c30bba 0x2644bb85dd0fa5 0x136026819d0116 0xdc3de85e10f81) (w 0xa8c1528b108117 0x4be0cf88108133 0x63644688551701 0x17743ad4197932a)))))) (q (q (q (q (q (w 0x96605b805c833f 0x27f2138c5150535 0x177441443218426 0x2b3c155432b905e) (w 0x9ce1398018872b 0x621dec0030771 0x1974580440b8aea 0x1f4c2f287ca8837)) (q (w 0x10d632889fc885b 0x110e41b85dd1061 0xcd428285490441 0x10d621a82708443) (w 0x7e2222c1c112f9 0x8844b582f71346 0x236c457843109ee 0x18b434881ff0d92))) (q (q (w 0x1340ed81cb0c4e 0x48c21a82770bae 0x7fe11884430532 0x7e4110c5dd1009) (w 0xa7a14cc44305ee 0x11140ff84478a2a 0x7fe09281730656 0xd54253855b0815)) (q (w 0x111414c8506888b 0x4944c089150756 0x233c31386c90886 0x18a41f4801b0792) (w 0x12844b5804d039e 0x175c0ff84a307f2 0x67a229c1230462 0x49401b83db017a)))) (q (q (q (w 0xfa400d8453033f 0x8c409185d70946 0xcd4213829887b7 0x1b4c44083ab06aa) (w 0x48c2eb83c907e6 0xfa400d833b0462 0x48c116823d049e 0x259a14cc231024a)) (q (w 0x26ec450849f1322 0x2cc0cf801b07d2 0x233c45783db0532 0x73c314862d0bea) (w 0x48c2eb804d03fe 0x48c11884c50462 0x73e03684350522 0xc5411e8577032d))) (q (q (w 0x140c15285430d86 0x189c25d86c90a0e 0x166c44684a9031a 0x203c2f28828831b) (w 0x27f42d7829a832f 0x10b40c68197004e 0x76c0e7804d006e 0x106c03584b70032)) (q (w 0x73c05f81c11302 0x5643994027853a 0x23244b2877103ce 0x1d4c145846b08de) (w 0x136013812f0df6 0x1340a986910e65 0x4bc14586fb0ea6 0xa2c36a4027804e))))) (w 0x1ae0a78760809b 0xdc098804d16c5 0x13c291004e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(6,123160269013145),(9,1425454),(12,1982578),(13,1753174),(14,9187577560622870315190),(15,1058449279075877039),(16,581901642305997168734142685359),(18,1504264404458881038),(19,1139547610626924591),(21,911215152148482197808653467672),(23,557140121031231921920337379462),(24,10470228080),(27,183),(31,15033663632),(32,8117486230120816607376),(33,846770748727132299),(34,16711876821),(35,133605495619799),(36,136351925149754),(37,16980295867),(38,139104932864145),(40,136349911883804),(43,117659959230487),(44,1414234198319259698),(46,123709487775768),(53,100066027552785),(55,129665780637790831972638742),(57,544988887400505424),(58,1013431975439179921),(59,4722848400468722704410),(60,12618117938603604238358),(62,1013430876397731993),(64,136904030429328),(66,139104597393595),(67,12550643866),(69,16644055094),(70,1427412408481230520968169685720489260185042954),(71,8486515705333084250312),(72,16309280983),(74,2028471242300489109506482273075206),(75,4612231017211802509372),(76,22414909487),(77,990895282651816076),(83,576520133112717354),(84,9150287690829002579996),(87,133606435250386),(88,4722884453457749278807),(90,16617195862012337758505627821839409158),(93,8191340768109532520602),(95,16980492513),(97,284756435538809090376894529542),(98,139103322202265),(101,1187886),(102,73148535495879095664435357),(103,70730646931632088215584782),(104,1071983720075436198),(105,309521584070553912365539541018),(106,74961665777190734366769202),(107,16980345017),(108,102816082534545),(109,117659959230615),(110,1058469622188753101),(112,122607359049743),(113,2028448957264014187361744988528646),(116,284753715345052498620337020950),(117,1135036313881764015),(120,563013732679901276),(122,7969822193993452159111),(127,576519582283071558),(128,138548129832976),(137,1825580289944514897476308764278790),(138,139103925928121),(140,1135035763991093344),(143,119857304313946),(144,9187573047676253159636),(145,16913465473),(146,16912490550),(147,16376553682),(150,118759605084296),(154,12765664862997775466522),(156,15034212505),(158,9298253517067185127626),(159,1288079525166833686),(164,12550799517),(174,119853277724753),(179,1819509227992186914),(182,128653330301025),(183,1540287703248683063),(186,1094498419341975761),(188,576524531696025650),(189,10847144907794660253702),(190,138548935139356),(194,104581381609640745281486940),(197,123159933321306),(199,136905574064281),(207,1134990677638832151),(209,102264782725178),(210,1121520017106231513),(211,188030850195478),(213,1504264402646474766),(214,1058449279075721355),(215,119304595710044),(219,16308986010),(220,37783101309060161311834200),(222,100066027905078),(223,70370489188366),(226,130845172359183),(228,2072729),(231,131407344050223),(239,31133455813279747976585238),(241,316950433453550337362550546487),(242,9150657044278268182694),(243,1013431976446206097),(244,576511335945879578),(251,10470162529),(252,1135035763588563019),(253,104584702257691367991099411),(254,100065759469622),(256,103366643630227),(257,1094498969231999163),(259,16712098024),(260,11693407051768969978620065752717767249644155453446),(261,1094477525197996179),(264,100065222246415),(272,119855425495130),(273,4464621029226359218201),(274,14351864157160289263626),(275,2039996),(276,1532057),(280,16913268865),(281,1058472919313989746),(282,1504264404861640721),(283,86446313516601469735133206),(284,13577366650333038387277),(285,9298230999068712870090),(289,139103321661585),(290,30225248662408704074989592),(291,1835152),(292,138548129792015),(293,1035927976699158551),(294,102261091606586),(295,16711876792),(298,136905506881689),(300,1013428123859345431),(301,11585037196439035723823),(302,1089998668676251814),(304,39549299800468058595195744286344077326),(308,4722848401019082522671),(311,8523238035801391882410),(312,16912973953),(313,124257230536818),(314,138549002207256),(319,21270183513565901759080624585122897954),(325,16980386015),(326,136905506832571),(330,1013430326641500305),(336,8043483056852460986384),(341,15033663640),(342,120409073991837),(349,136349643374689),(350,13208337187768711700553),(353,1053945128819335219),(354,12027736550504451858438),(356,1139534415615697111),(359,886441238941028775907484778583),(361,83571541745688),(363,1010196854678500961020067512386),(365,1657393389933232205),(366,1540297598853333017),(368,14020088512500852293692),(369,16711819465),(372,9335174031207529119901),(373,8154379716068944035988),(375,7969930299079226622057),(381,12987084341976249335885),(382,16309174461),(383,8006589559908680499225),(385,11745239101),(386,203417369329699),(388,128656887865482),(390,123157920211096),(393,183624683593798),(395,10470228112),(396,129661279064764051601571852),(398,9335156006915696853149),(400,139103925928115),(404,11437499272096353927190),(405,138553901195366),(407,136354072633434),(408,8966171585845470650513),(414,16980336797),(416,11585037213481465954351),(417,12618090917005437362198),(420,8781713157805590659281),(422,4612231017210392829981),(429,199027308847139),(433,9003105606939157643476),(434,1008926727483883544),(435,309521584070648508299149246498),(436,846853145309220564801958363154),(437,1139534415347245265),(441,8523395679932774531207),(444,8965694149300729634845),(446,8929224050653896777929),(447,563012083009781840),(449,199018853261347),(450,4722929496052166516823),(451,127008694263983),(453,199018785882147),(454,827011350129533536353362075728),(457,133605831123122),(458,16711942296),(460,8265141262346856390680),(463,12550750362),(468,12618608874393092939858),(472,136905507037410),(474,856725237389530740534217719834),(475,36574249208860685067837495),(476,71939609680754869359984774),(477,1013430327178371217),(478,71939609680754869359984779),(479,4543809461580788007248304730923032),(480,123709756498077),(481,1121520017172832401),(482,846816880043501910492797386774),(483,1117015867454570701),(488,14942313105852063088706),(490,1117015867252736089),(494,122610244763801),(496,126035128894307208792604731),(497,37783396492986989851140125),(498,846825948315481241548315213846),(503,123160269119600),(506,1139539913442271385),(507,16980074649),(509,9298217483321827082449),(511,245),(512,576490992228941846),(513,1103450635766685788),(514,13356005721448725102683),(517,124258908258418),(518,62128917282904),(521,7261716729515429759248802490753114),(524,1099011914909606109),(527,65891180098493342523678807),(528,12349464721),(529,119859250593819),(532,4722884429266077171738),(537,199027308986435),(540,16980541674),(545,138554169630826),(546,97863179329587),(547,16912875649),(548,136354877939814),(551,12684820624),(552,73148203431966121018425546),(554,1013431976647139473),(558,4612203994514123972650),(559,1013431976378736785),(561,136903694426248),(564,1139534415682732189),(570,7969898764532966391953),(571,126458870825062),(572,9187491980682728808593),(573,34155954825249610090799121),(574,8620648075271516993973909505835078),(585,76473598085216232762212571),(590,73148535482366097423524041),(597,194620672491619),(598,194621209362531),(599,194621209395299),(604,1666464917665529957),(610,16711950489),(612,1612345298024603689),(617,139103322202320),(618,102265051611194),(619,8929291606847599067341),(620,8781695141208057888977),(621,16980476089),(627,123709488234700),(628,34760233285634986286137366),(629,1013428127685329041),(630,544997684231667760),(633,8929282601297611768013),(634,91276076326414622486913038),(644,12618090910408166268950),(649,12618090910408166268998),(650,16912949377),(651,1094503917571219660),(654,544997684231733304),(658,153825742750172195952898288657786420150278),(664,563016481593196636),(665,886440030015632504590749614167),(666,1139547611231772903),(668,8781690634858845749382),(675,576519582752784426),(677,139103322218640),(683,9187568543526937108682),(686,846825949201222249091968204888),(688,119859250954267),(690,100066027552793),(691,128653330612330),(692,100066028355638),(701,7342856267819662037427588050796586),(704,1675405039932162132),(705,7261716727097430492021553269448794),(708,465521976776258930930501771351),(712,284754017687192385712879280150),(713,136903694680181),(714,2039995),(715,1139547610023706832),(716,623978001565761222350484242448),(718,8966176092743297212554),(719,10268835937),(725,1013431976647590045),(729,16309403863),(730,91277847448039477437923375),(732,1053965466496508000),(735,133606435119279),(736,16308986026),(742,4612231007314721300560),(746,3539072),(755,14351864145614343323654),(757,14499438098204019736582),(758,1747451633954258978),(759,14942159955973048975366),(760,15089733908562725388294),(762,3449143),(763,1427417853996346825855569431243481899518582818),(764,3514655),(765,3547451),(766,1540153),(768,9298276032309361516649),(773,972878684850651159),(774,13208413754460270772294),(776,30225396254375692260884508),(780,2072825),(784,1950089428668301334),(789,2482304),(793,11811659833),(794,563012083009585200),(795,136349106503705),(798,2548015),(801,3547447),(802,136349912072312),(804,576493741612089370),(805,287236849089221411937397956634),(806,10470228065),(809,9150404784419448447030),(813,1139539363686498461),(816,999920078253801555),(818,3318099),(819,3514715),(820,102816283861146),(822,499769),(823,1540249),(827,1286201),(828,2040024),(831,16644907225),(833,104584701487576381735501911),(834,4722848424660730306640),(836,2535600817311215543840439949131810),(840,1121520017173348497),(842,139104060407965),(843,100957481266341228285886534),(846,1071985919098724522),(848,71939757254709658328088731),(853,122408203798455938494070850),(854,157233317101590),(858,1433745),(861,8781713157805590659276),(862,837748699420827695),(868,3416427),(869,8458366497383761163933457907425306),(871,126451354099783),(872,16711549081),(873,14832836817),(880,9150679564477508681926),(881,4722884447410435317786),(883,12550873242),(884,3481963),(885,3449203),(887,2028466291749552949036881277018130),(894,1932103070188789786),(895,247615514018863101733507317766),(896,15033663600),(901,139103053611165),(903,2028466291749516060052333485178886),(906,9335124487216131956941),(908,576527279736946744),(909,103367622207080622914215958),(913,136903694885065),(943,1094503917571096746),(960,3947873480190300905498),(966,8634040080387332194393),(970,1558304301117038618),(974,309521583996843522005056110626),(975,15089733922307694616582),(976,14942272563556993163270),(977,123709890822301),(978,15503966254),(981,12550873258),(1016,8486466127797655748697),(1059,576524531696156754),(1060,1504264404458881094),(1062,196819561537571),(1068,9150621011629736509529),(1070,9298230999068712845516),(1071,3449209),(1073,1008908577555570715),(1074,1094503917638443206),(1077,138548935098393),(1078,1035947773545725979),(1079,3383424),(1080,71939720181062681064751242),(1081,576527280542253112),(1082,123709756252314),(1084,3481959),(1088,119311240405195),(1089,3514711),(1090,576522881690370096),(1091,3547423),(1093,1058448728514674830),(1094,11142297321521979711530),(1096,3506304),(1097,9150593984536695742522),(1098,576491542320398358),(1101,11142315338119512449038),(1102,8670987648018593210506),(1103,8966176092743431536844),(1105,123709823869082),(1108,3481935),(1109,70374113460238),(1110,93693927983656080322551830),(1111,3514703),(1113,136905506963643),(1114,157231907782663),(1117,15033630864),(1119,102814874558598),(1120,16040943662),(1122,65889777961274712713953320),(1123,3440768),(1124,139103322218696),(1127,3449175),(1128,16712098008),(1131,3547439),(1132,9150593984536427307062),(1133,3416445),(1134,1121515064739922056),(1135,1121530462063755417),(1136,14315123807345938333762),(1139,1062978718233223343),(1140,34758831188952601950634006),(1144,1360149213027319825),(1145,3416411),(1148,16644833409),(1150,138548666703896),(1153,1425423),(1155,13208413754460270542886),(1157,1035930179346415643),(1158,576509136654090262),(1161,16913375441),(1162,16624574905800796888285198),(1163,2028448957264014187361744988487686),(1164,1135026965348057115),(1165,133605831188693),(1166,183623811121199),(1167,136904634466504),(1168,3416435),(1169,11142315338119445266446),(1172,16980476124),(1174,12617908281),(1176,1071985919098314891),(1180,8264979077780931534899),(1182,13651108582383788974135),(1185,1071953480081825831),(1186,136349106503695),(1187,995415378779332754),(1188,1117019716348928166),(1189,4722848401019082498074),(1194,14020088508102268911676),(1197,3449191),(1201,123709622509772),(1202,136904298930380),(1204,133605831172311),(1205,123709890977992),(1206,576509136654090295),(1208,102816082509963),(1209,1121530463070650568),(1212,1693423836756484184),(1213,176),(1214,1425552),(1215,1507507),(1217,16040878255),(1218,2028404386284037923462673126735878),(1219,1099011915781652655),(1221,8781690629910171271334),(1224,123709958062285),(1225,9150598492536249622680),(1228,123709958095049),(1229,111829918476942290041921591),(1232,1139544861244612796),(1234,576529479565672540),(1235,2028456387322249135360833805762570),(1236,1071985917487825005),(1237,1013431976714674321),(1238,563016481593032760),(1239,13577632370957994524752),(1240,70374113493006),(1241,576487143736950822),(1242,11437499272096421175334),(1243,1013431975707648145),(1244,1099011915513651410),(1249,91276150149420264703877134),(1251,8486511180284925698087),(1252,1286297),(1254,3473536),(1255,1013426478418108590),(1256,916151800548492185391416082482),(1257,8191345281055680241869),(1258,123709622419609),(1261,121503618965592),(1262,12765709902292852490266),(1263,1504258906229702670),(1264,16309305554),(1266,4722911482202137485337),(1268,15052993570294320398402),(1270,13577380161131920097297),(1272,70373710807054),(1273,128653061865569),(1275,4722830383870988599310),(1279,1540279456911474743),(1280,16980050077),(1282,119856968769626),(1283,3408000),(1284,1932092624492707862),(1285,15772401839),(1287,2028466291749552949036331521163270),(1288,247615514129584100224161562642),(1290,121510666264714),(1293,576517383058546710),(1294,1441945),(1296,4722911466257004249113),(1299,224308023312483),(1302,1121520017173250205),(1303,1540287703315832914),(1306,981902378725490711),(1307,1504261105521393678),(1308,1507485),(1309,8302034744999134077076),(1311,13355929156955920621615),(1312,71939757254709658328088714),(1313,128652524994657),(1319,15772475614),(1321,1396163716999209010),(1322,1058473471284658342),(1323,1414180314800414762),(1326,104581381609640741120475162),(1329,1532088),(1331,576517382991380494),(1332,1558296054712582203),(1333,1253437),(1334,1558314196654506013),(1338,247615514129579596624601300998),(1340,16980074671),(1342,1094504467595583690),(1343,1532074),(1344,113652604392412726822567977),(1346,1013432525933666450),(1349,123709286916241),(1350,16979828889),(1351,8670969634721742692491),(1352,13577348635934797389872),(1353,139100771778736),(1354,576519582283071502),(1355,8043744303020015943879),(1360,9150548930945954291766),(1361,16644907217),(1363,1612345848116207654),(1364,14295900304),(1366,15503966383),(1367,972878685119127688),(1368,138553498763388),(1369,1819518574713471015),(1370,1558296054712647739),(1371,224308023345251),(1373,1135033558256771143),(1375,1117023564975587494),(1377,9150639029324163661929),(1380,127008694296751),(1383,2039965),(1386,122106119917489474559557661),(1387,120409074057373),(1392,8191345281055143190685),(1393,1932092074401251350),(1394,136903225057464),(1396,999919527893614667),(1398,563016481593065532),(1400,183632468164622),(1401,1612345298024849446),(1402,511805451490984386646572047264784639655970),(1403,11437499272096421175318),(1404,1053928081825685531),(1405,534854781291855219797137703046),(1408,139100771729578),(1409,117657945169943),(1411,100953939833753197487767566),(1413,1914086472320417806),(1416,183623408468015),(1418,1396163716999208998),(1421,14942159963120948363279),(1422,74961702850856956573450384),(1424,9150548933144977547322),(1429,12617900177),(1431,9150688561780017922200),(1436,6936682921528617214091),(1437,1914089222441812010),(1439,14351864159359312551942),(1442,563012083009732650),(1444,1013431976445845649),(1445,1013431972486389905),(1446,8966135553199758000274),(1447,1396207697397170198),(1448,119856431898714),(1456,1013431976446296209),(1457,12617646127),(1458,133603280773274),(1459,119856969154650),(1460,1013431976714248337),(1461,4722884429816101527578),(1462,111829881506892948957519927),(1463,13872496542763753201720),(1466,102265051160634),(1471,9150679564477508722886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2498365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c05fc0bf11f1 0x163c21c4027804e 0x4c60138446825f 0x145414d82770f01) (w 0x76c013844301f6 0xa0c13841318262 0x9c09887d9031b 0x4c40c687d2832f)) (q (w 0x4c601381970bba 0x5f40cbc5151471 0x9e0138131039f 0x4c63e985dd0fb1) (w 0x2aca0ffc2211015 0x44408781950bde 0x994131899b02e2 0x17ec4908277045e))) (q (q (w 0x594154829b0c86 0x13a411e86930d16 0x3a60f980e90a12 0x192a087c103039d) (w 0xa6c13b810f0b26 0x145409280e90792 0x56408040e9833e 0xfe425884f8821f)) (q (w 0x44610388d10762 0x7fc01380e90032 0x128c391808e81d3 0x12041f48a4f093e) (w 0x3a40c68130824b 0x3a601381250036 0x704074804d12f9 0x2aa4440855681d3)))) (q (q (q (w 0x1164269804d093e 0x1a3a088c47f0222 0x4041d680611616 0x1a441e4833b057e) (w 0x43a030c49f0942 0x25ac0be83f903ce 0x6c0cf806108b6 0x293c088832b024a)) (q (w 0x18601380e908fe 0x1d4419d847b0e39 0xa2c5278597009a 0x17400d875511fa) (w 0x9c01b80610e86 0x1341458122809b 0x3a6026812280c3 0x1d62087c14d00a1))) (q (q (w 0x496026811185a6 0x1904098c3551411 0x8f4106822d0ae6 0x77a0c6c01b0536) (w 0x145c224818d094e 0x1242c880190b1e 0xf2400d804b017a 0x273c02881e709ce)) (q (w 0x119c23788c9065e 0x184218846b08b2 0x22c0928291004e 0x25ec0e081ed009a) (w 0x258c597404981d2 0x127c4d589990b9e 0xa44030804d0092 0x3a44bd81c103da))))) (q (q (q (q (w 0x5cc52784488093 0x9c03080490116 0xa445b14027809a 0x12601381230486) (w 0x62026c28b149d 0x1314024405193c2 0x18641184027804e 0x9e01388f9004e)) (q (w 0xa2c29e865b021d 0x4c47c81c90222 0x2c0a024c0bf004e 0x1864024406184b2) (w 0x22e5a784e08093 0x111a05fc14d0e85 0x1240cb40e98092 0x43c0a7817c821f))) (q (q (w 0x4c07481eb0202 0x286c013c049004e 0x20d454a88088093 0x82c00c40e9804e) (w 0x10c420184188203 0x64c1c6833b094a 0x148c20280a7094e 0x9c4e686e91152)) (q (w 0x175c5bf885c821f 0x24410141118962 0x2b3c32641238962 0x5f60f586d0824b) (w 0x49a0c6c0271109 0x9c4484127950a 0x20c420f883c832f 0x125c33c419f804e)))) (q (q (q (w 0x5041928040839f 0x113a0efc217042a 0x28424b829b01e6 0x49c1028571013a) (w 0x77c18b409d87fe 0x125404e812784a2 0xc5c305814a813b 0x86c2b0859900be)) (q (w 0x125c14d8277051e 0x11fc44885f90032 0x9c04e828b006e 0x2c1a04ec495024e) (w 0x49e0648a350422 0x6204ecaa90139 0x6c24b8385021e 0x29fa0efc0270902))) (q (q (w 0x1cd40ef87330352 0x1cec04e806d0026 0x7fe23f872b0516 0x41c37f83cd0755) (w 0xae4160840f040b 0x7fc19b8335037e 0x231c44888cf115e 0x1cbc0e787390676)) (q (w 0x32423f872b0e42 0x9c240801b0e4a 0x82e0138a6683ff 0x5840b1815f1229) (w 0x88601388aa842b 0x8c6145847f0221 0x23c40f786690ee5 0x129c00981930ac6)))))) (q (q (q (q (q (w 0x244c1fd88e70a36 0xa2c23f85d70032 0x1bfa12cc1ff013a 0x206c4168787079a) (w 0x41c1d582590462 0x53c0a580f9081e 0x233c37585f911ae 0xbc446388910baa)) (q (w 0xb0415c82b70416 0x73c0ff805f0442 0x9c240801b0676 0xcec0ff805f1362) (w 0x8c400c4221804e 0xadc15c83a70412 0x22444578337066a 0x1df43db87af0f86))) (q (q (w 0x30406480c70496 0x7fc02f820b0442 0xcec240801b039e 0x812104c0270516) (w 0xbcc0a5881d0e1e 0xd6c15c82c105f2 0xcdc19a8127146e 0x233c2fc88af0dd2)) (q (w 0x3a44638891139a 0x6c19d847f0412 0x7fc02f81cf0902 0x21c3b440e9804e) (w 0x11fc0df814f01f2 0x17c0748a35004e 0x7fc240809d08fe 0x2760548772810f)))) (q (q (q (w 0x7ea054c037010d 0x12bc35885ef0f42 0x1a40708193014e 0x9c154816500ca) (w 0x11fc1fd80ce814f 0x9c19d828b0902 0x20a4342883081d3 0x29c0ed855107f6)) (q (w 0x21bc36c833b08fe 0x199c2fc88c7119e 0x9c145889101d2 0x20bc0878828814f) (w 0x125c19d828b0d0a 0x2b0c418410f804e 0xd2429080a6824f 0x13640878127014f))) (q (q (w 0x120423f85d709c6 0x29a0ffc555039e 0x29e2aa847f0bae 0xafc4ad81c50995) (w 0x20c441388c7031a 0x175c08780a7019e 0x7fc19d848108fe 0x13ec26c40a7804e)) (q (w 0x12042eb80a7019f 0x29e0548351039e 0x7fe1bf83fb1005 0xa2c405833b09c6) (w 0x7fa102c47f100a 0x81426c880109ca 0x29c404880b100a 0xa2c240847f0bae))))) (q (q (q (q (w 0xfea053c1cf0676 0x209a0ffc28b08fe 0x15ea104c127154e 0x632105c02705ee) (w 0x82c0938209038a 0x12042eb80e90826 0x231c4ad81cf0676 0x7fc0cf89cd0dd2)) (q (w 0x9c23f828b0032 0x175c0c980cf024f 0x2a41a881cf0902 0x12042eb80ce838b) (w 0x33e0548351039e 0x15440c684ff1585 0x3a409380e103b6 0x7fc0cf81c5019e))) (q (q (w 0x29c00c886f0db2 0x73c19d828b08fe 0x29e240801b004e 0x211a067c4810035) (w 0x386013835d0af2 0x1eec529823d12fd 0x641c981ef006e 0x20d441b8a8b01c2)) (q (w 0x29c05481cf1006 0x11fc46385f5019e 0x62074c0270516 0x43c416882f01c2) (w 0x175c3428aa309b2 0x29c0e7833b0902 0x7fc074828b019e 0x136429940e9804e)))) (q (q (q (w 0x256c0748805040a 0x120423f85d7118e 0x9c06780a7039e 0x3a629987ea814f) (w 0x1a5c18983111349 0xe403485f10ce6 0x22444578333066e 0x2bd44d74039804e)) (q (w 0xe41d189ad047a 0x15e44238a8106c2 0x256c07484b10032 0x21bc46386d90df2) (w 0x1f743c1880b100a 0xe0425387eb1012 0x73c05480a71516 0x11fc14584810676))) (q (q (w 0x269201cc02709fa 0x3a6013843f0a5a 0x43e08582f9082d 0x14a093c10703f5) (w 0xc642a880fd0376 0x10fc29684150b92 0x17c400089e90bfe 0x49c37f833500ca)) (q (w 0x12c441487871036 0x17e445786670032 0x38436c8707119e 0x129c43788c71122) (w 0xb0415c82bf0546 0xb5c2084001804e 0x49c08786ff0be2 0x224446785f90cce))))))) (q (q (q (q (q (q (w 0x12c400c835d118e 0x4411878f105a 0xa8c15f82b90582 0xc0c1334001804e) (w 0x73c05487d7021a 0x1f4c30687ce80a7 0x295c18180a8833f 0x38400c84b1033e)) (q (w 0x17544ad85fb00a6 0x64c47384a7118e 0x247400989130a36 0xe4000833305e2) (w 0x1c40538a8b0702 0xa2c19d81cf0152 0x1f0a000c0270bae 0x129c3ec8b6d006e))) (q (q (w 0x29c25880190516 0x1c6508833480a7 0x8b20cfc06d123a 0x5a406489ff0b42) (w 0x2a8c1378a550f86 0x7bc02980210352 0x641ae88470ac6 0x1bac2fa84a70962)) (q (w 0x1e440cf80131086 0x199c0938001104a 0x22bc46388cf0bf2 0xe424081cf1122) (w 0x2a40538a8b0702 0x86013828b0676 0x8430082cf105d 0x256c2538001107a)))) (q (q (q (w 0x29c44888af118e 0x6c013828b039e 0x8f421040018902 0x2c1eb86fe8043) (w 0xadc166833312da 0x2c540b481e5004e 0x49c0cf80130042 0x233c2fc88af0cce)) (q (w 0x20d43c4881d0bea 0x77c3dd88c71122 0x2a4545838106a2 0x175c240833b039e) (w 0x33c05380010966 0x2312010c037004e 0x140428181b505ea 0x18d437484f109de))) (q (q (w 0x200c4e6837f0a46 0xe0425380211012 0x73c05480a71516 0x9c000847f0676) (w 0x49c29480e28043 0xae41608501066a 0x17e445786670dd2 0x273407f82f7119e)) (q (w 0x207c41888c71122 0x8440287e50f16 0x2a2c1c084a7019e 0x11fc19d80a9014e) (w 0x1492010c0270002 0x28dc093850100ca 0x199c37482b90582 0x3fc46785f9115e))))) (q (q (q (q (w 0x7e44638891139a 0x1fa4405883d106e 0x843fd88250f22 0x2a2c1c084a70002) (w 0x120419d80a9014e 0x6013847f0516 0x1002010c2190871 0x9c21481f3038e)) (q (w 0x14e25883b08073 0x1f0c3da844b0819 0x2d82053c7bd0ec2 0x11624083e9008a) (w 0x62054c3710031 0x15c400c40cf8b16 0x3fe258801881c7 0x16920dac555096d))) (q (q (w 0xdb400c41c5804e 0x73e1b78018838f 0x620efc3770031 0x9c2a841e586ea) (w 0x7ee013854c83f3 0x17220ffc0270b85 0x9c2a74205804e 0x82e01385c48413)) (q (w 0x154a110c0270b8d 0x155425a4231804e 0x96601388948497 0x25b2137c0271441) (w 0x2bc00c4271804e 0xa664328018815f 0x21ca167c02710dd 0x9c2ea42d3804e)))) (q (q (q (w 0xbce01388c685af 0x2732181c027140d 0x246c00c4311804e 0xc6653e8018862b) (w 0x1142192c5550939 0x15541be432b8aaa 0xd261b18018865f 0x2c21adc55509e5)) (q (w 0x1b8400c40b1804e 0xd8e4b4801886c3 0x6200ec01d0031 0x22cc00c413d827a) (w 0xdbe44f801886db 0x621b8c02713d9 0xa3400c4375930e 0xdde0138648851b))) (q (q (w 0x9a21bec02713e1 0xba400c4269804e 0xdfe5a6801885d3 0x621c6c5350031) (w 0x9c4d943938ebe 0xeb60138978874f 0x621d8c02716d5 0x15544e843db9372)) (q (w 0xfee013871887e7 0x62200c55509ad 0x9c4fb4047808e 0x104e5b280188807) (w 0xde20f4c02703d1 0x1b8a1bcc019004e 0x155412e441b804e 0x486090801884bb)))))) (q (q (q (q (q (w 0x6220fc8d10031 0xcc400c42038406 0x10b6013862a8663 0xe12214c0270851) (w 0x81c00c4385804e 0x10d60138546840f 0x1a1217ec2fd0031 0x9c0df4439804e)) (q (w 0x110e013890c837f 0x1b2a20cc4190031 0x124a223c019004e 0x9c0bc44498aaa) (w 0x1de013807682f3 0x352225c02713c9 0x24400c40d5804e 0x113e01385888123))) (q (q (w 0x62228c5b30031 0x6dc00c44538b3a 0x11862e08018836f 0x6223dc0271295) (w 0x16fc00c44898a2e 0x12462aa84b8891f 0x1572046c0270119 0x9c13044938aaa)) (q (w 0x125601385f684c3 0xbfa066c5550199 0x5d400c42ff804e 0x78e01381e282eb) (w 0x9fa17dc02705f5 0x4bc00c4027804e 0x95612a8018825f 0x62088c1110031)))) (q (q (q (w 0x14c00c41238246 0x127c04384a48033 0x8bc2fa82f280a7 0x9fe1678706810f) (w 0x125e22086fd032d 0x2cea24cc1f304b1 0x65a24ec3110952 0x40c20d44b19106)) (q (w 0x12de0a887b4896b 0x1f041a687c30592 0x12e63d687610862 0xfa43a1815b0f69) (w 0x1d8425c83f187e2 0xfc61f887608973 0x1ed40ad83f70e85 0x19b4576415b8592))) (q (q (w 0x1f040ad87c3135a 0x1d841e4843107e2 0x5644d5872482b7 0x258c1f5805d02b3) (w 0x1d840de87b50902 0xb2625c815b82b6 0x82c0e2844d0f39 0x1df413d8653069a)) (q (w 0x1f043b083c90f5e 0x1eb416787070df2 0x82c1b587c28417 0x56c1f484a10f7a) (w 0x1d8425b84810592 0x82e121872482b7 0x1df43db80b50e85 0xed200ac01b002a))))) (q (q (q (q (w 0x10f409a801507ea 0x12c3d684b50206 0x220c33385090a26 0x1d841e487b3032e) (w 0x6f43da815b0036 0x109c1c7832a802b 0x40e1fe8056816b 0x24a420089d5017d)) (q (w 0xa2c00a84590ec2 0x560ad81bd0f6a 0x115c1fe81590e85 0x14243d9847f12ca) (w 0x6c1e481971106 0x1d8425b876102b6 0x40c1e480a6817f 0x29e0ad8015017e))) (q (q (w 0xd6c3dd80970f79 0x25e17084410f66 0x275404b827d0489 0x1df43db80570172) (w 0x7140c887070ec2 0x6c32982cf0df2 0x29c3e089ad02b6 0x2fe1e480150f86)) (q (w 0x1f0432982ff0e85 0x40e00a87c3014e 0xc2c1e88ad5012d 0xb541ac810313aa) (w 0x1ed405f84430756 0x26b40e28191037a 0x220c05387c10ca6 0xb3c0cb86f90e0e)))) (q (q (q (w 0x56c00d80150f86 0x1ebc3be87b70ec2 0x54c39240158792 0x29e33b89ac812f) (w 0x25a05fc0150792 0x14243d9847f08f2 0x15c3a181971106 0xfa41fc83fd0036)) (q (w 0x541e480bf0f82 0x112414989a0817f 0x65c44185090f66 0x11bc1e4801b00ae) (w 0x5405f87c30516 0x40c22f80968207 0x5405f87c30516 0x28dc3d940978e86))) (q (q (w 0x1eec108833b115e 0x90c2348197018a 0x1f0c145809707ea 0x142200ac015017e) (w 0x11bc2b240978962 0x2fe3a181550f6a 0x5440a7820b0f69 0x1d82081c0bf018b)) (q (w 0x2fe05f8103151a 0x31654680c50ec1 0xc742e741038ad2 0x1ed414589b70526) (w 0x3143a1810302aa 0x3b451d40c5817e 0x14c14d828b13aa 0x55c14987430f6a)))))))) (q (q (q (q (q (q (q (w 0x31439280bf02a6 0x14e062872500d6 0x1ecc1bc82290f59 0xd3c2528295002a) (w 0x5340a787430e4a 0x12dc3b080530f86 0x45b440158ec2 0x1d0c3da872500fa)) (q (w 0x540a68151029e 0x12dc3b040158ec2 0x1fc12880f680d7 0x128c545839d143a) (w 0x11f203ec3eb0902 0xafc3e0853d09ca 0x67c3dc89730026 0xd7c3dd88af07b6))) (q (q (w 0x125c0cb83110836 0x1ef43d980fd03d2 0xeec1c083910736 0xcec36983511516) (w 0x14c3e1877d0f6e 0x1c9403e801b0862 0x1fe0a68743029e 0x1eb400d841b06f1)) (q (w 0x10c402987c30452 0xa543d980fd00fa 0x53c392801500fe 0x1d84035814d0e86) (w 0xacc1ce82ea802b 0x1f603681be80d7 0x95203fc9c90029 0x29454240bf87fa)))) (q (q (q (w 0x3160f780e2814b 0x117a076c07f03f9 0x26b455080fd8902 0x14c3e181530e4a) (w 0x1f0411e807f0e86 0x54147829b04a6 0x1ed41ef89ac8207 0x8f412987c10206)) (q (w 0x14c3e1828f0536 0x40e03f8743002a 0x38a076c0ed0f69 0x65c44182dd06aa) (w 0x40c22f81358036 0x1f0410c820d01da 0x54c392829b04a6 0x5403f8743051e))) (q (q (w 0x564240813482b3 0x83410c82530f82 0x40c076828f0536 0x5600a807f0e86) (w 0x104a03fc45b008d 0x3ec1d840ed850a 0x94401480f68207 0x143c2858abe826b)) (q (w 0xd14287826082b3 0xfbc50a84db00da 0xa6c52781db0f56 0xa4c23281ad053a) (w 0x2854520415b8a76 0x85c14d41918a76 0x60e01b8182833f 0x24c40cf8b3903d9))))) (q (q (q (q (w 0x64629d8191053a 0x2ad453481710185 0x1d1c39f874f011a 0x49450287590e8a) (w 0x199c0e08a4f001a 0xdc0298033032e 0xb7c4c5403382aa 0x1d2c5b68744811b)) (q (w 0xb442188032835b 0x11cc232815b056a 0x8f423a403388e2 0x56e5b68af70e56) (w 0x1a0c01688dd1125 0x2ac0ad87c90e4e 0x56e00d80c9035a 0x1d541a281db0319))) (q (q (w 0x137c00684e3053a 0x2340ad82c7064a 0x55c0aa80090306 0x2c061408d894e) (w 0x199c375808d14d2 0xcc0f486431106 0x4c16b819705e6 0x1d2c18682d1021a)) (q (w 0xd943a682930e16 0x1cfc3a787450556 0x6d429d843100ba 0xce01c81be8017) (w 0xa4c086830d0026 0x11bc23287fd0f96 0x1d8c1db87768073 0x16443a5408d8ed2)))) (q (q (q (w 0xf24046814d0e8a 0xc5c1a881e70b2e 0xdc02980610516 0x2324025801b0556) (w 0x18615584590862 0x11ac0308a8b09cd 0x18618b82ab08ce 0x5a44e381590109)) (q (w 0x8b411384db0432 0xb5c11e87ab0c86 0x2dc0aa80390536 0xa4c186801300a6) (w 0x216030846f006e 0xd043a9800b0321 0x1d143a585fb03e6 0x235c16786d90056))) (q (q (w 0x4c232805305ae 0x11bc1498037061a 0xefa005c08500c2 0x2c125851f0bae) (w 0x10a417887530326 0x7cc0868a690682 0x1b64333802b0e8a 0xb3c0cb88d70bf6)) (q (w 0x2143a5875505ae 0x4c02984650862 0x11bc01b8293061a 0x4340f4400b80c2) (w 0x5543a5874506ba 0x6c02580570072 0x119401b80530016 0x1f22005c43100c2)))))) (q (q (q (q (q (w 0xe612c809703e6 0x2a01fc54b007d 0x732005c03f0486 0x8942f6816b03c2) (w 0x6ec0e5403f828e 0x157a029c25f0502 0x654030c4ab1566 0x195c029826304d2)) (q (w 0x5cc0b885ef0d62 0x8bc0848145020a 0x235c0f9803304b2 0x1bac16b85fb0c86) (w 0x66c01f405385e6 0x14c0a18429032a 0x312029c2d711ae 0xb6415e40858aee))) (q (q (w 0x202412089ac811b 0x30e05e80971016 0x1042062c6eb05e5 0x250c1314159941e) (w 0x93a0adc1f3136a 0xd1c03841838792 0x9fc4aa418d8356 0x6b608683b08323)) (q (w 0x56e11e827702b5 0x65a0dec47f0b55 0x10744a341c195c6 0x7f603e801283db) (w 0x1f2a105c2cf0db1 0x138c14182070206 0x76c13b876b0412 0x94c14f829b1472)))) (q (q (q (w 0xdc3da81190416 0x24e2081c6191026 0xdc3da812f14f2 0x2dbc4a488588417) (w 0x6d60da8579135a 0x8460e981eb1175 0x76c5488949101d 0x129c4bd88171026)) (q (w 0xdd410881930a06 0x82c40c8119036a 0x1b64364822d02d2 0xc0c06a885f0bea) (w 0x1d3405b82f3059e 0x1ed41288219041a 0x205c01b88111026 0x91a081c23d0206))) (q (q (w 0x82e14f81b583d6 0x1c419b41038206 0x1f6c06481a680e3 0x65c4578098834f) (w 0xa9c154893c8133 0x26604c87968423 0x69a062c0c50421 0xccc2a28433091e)) (q (w 0x256c45486e9098e 0xa8c1798311119e 0x31404c82a9054a 0x3163e287e50fc2) (w 0x16c2a2888b0865 0x133419c833302d2 0x256c45486e9098e 0xa9415182f30622))))) (q (q (q (q (w 0x1f943f080990552 0xe1c0d340c5818a 0xa9415188490fbe 0x22bc04c80c50fca) (w 0x1eba04cc1971106 0x290204cc099006e 0xd2415983070246 0x1764048837f0426)) (q (w 0x8cc0bf80ff0a76 0xdfa062c003000a 0x2ab41dc41238426 0x316062853b01fe) (w 0x31414580190221 0x1c09140c5806e 0xb1c18380078692 0x14ec34e8393056a))) (q (q (w 0xb32088c0c501fe 0xe4c0e383070006 0xac4062853b0d3a 0x44605780ff0222) (w 0x31405783b3152d 0xb2c0f280088247 0x1aec15780af152e 0x13c06280ff0a76)) (q (w 0x1aea027c1110632 0x3fc29d804f0566 0x134159813c809f 0x69e088804f0a22) (w 0x2bc54b80910935 0xad419383230246 0x3160d3804f018a 0x144402682af0279)))) (q (q (q (w 0x1360628111009e 0x1c2ec82030365 0x17f458a4007809a 0x13e00a82d70c86) (w 0x236c13b82210309 0x65c181804f0cce 0x1c08080370862 0x294002853902d2)) (q (w 0x6c2eb831506f6 0x13420c85770122 0x84c205400588fe 0x802002c0050832) (w 0x24424240078512 0x2964d58962809f 0x54c40c845f0e75 0x72062c86b02aa))) (q (q (w 0x8cc0c083610b5a 0xdcc16584530532 0x7607f80910006 0x245a080c53b08a1) (w 0x104420b80350626 0xf5c1e686ff06fa 0x1e1a01ac09906ba 0x4460af816515e6)) (q (w 0x8ca091c099134d 0x7600e80230596 0x1152011c1570e69 0x204c39a813d88fe) (w 0x1dcc0188151029e 0x69e216889a8303 0xa5a0d9c27704c5 0x1c202cc1d300b2))))))) (q (q (q (q (q (q (w 0xcec038c197115e 0x5d60ba849e838f 0x12920e9c4310835 0x1aaa0f2c49f0002) (w 0x2642f742018132 0x84604c85f08407 0x2382109c09907a1 0x2642f342258132)) (q (w 0x8ce04c85ea844f 0x1e7a122c0990d11 0x26457a42478132 0x95604c8b1a849f) (w 0x2cfa12fc0991309 0x26408942618132 0x9a604c84948227 0xd9a013c099004d))) (q (q (w 0x26401f427b8132 0x14e04c8052807f 0x128a04cc62105ad 0x24604883eb02ea) (w 0x216169808504b1 0x3320bac28b0cb5 0x9d455840cd8902 0x120440c827582aa)) (q (w 0x127c128806a84fb 0x27243bc406b93aa 0xad403a873b029e 0x1564071406b80d6) (w 0xbcc0f788cf13fe 0xe3c1cb844b04de 0x210c5a487fb07b2 0x3e4076426f8786)))) (q (q (q (w 0x23cc1b7818514ba 0xdc3e183030186 0xf6405c8049105e 0x6f421887fb1086) (w 0x9bc15a8a8b1332 0xf0c01b87c31692 0x3140a9886b0e76 0x2822035c06b0eb6)) (q (w 0x112c12c81970ab2 0x6a061c241017a 0xec13240ed857e 0xafc1be403b84c6) (w 0x6f607c81e8830b 0x1f2a132c4370a61 0xa6c07c810d0dce 0x4c036828f037e))) (q (q (w 0x434474426f83d6 0xa7c13b87cb047a 0x2dc137829d0292 0x1d3445d8037002a) (w 0x1c00441498556 0x260da897a800f 0x13c3fe81390291 0x167a0a4c4810906)) (q (w 0x1204006897b03d6 0x78c13e400d8292 0x36413b82930e8a 0x2814155804f061a) (w 0xdc00a88bb0906 0x3424081250576 0x6b43a240d98292 0x820d6c277050a))))) (q (q (q (q (w 0x7e4178827d1352 0xd14012827b0326 0x76c3aa823d0396 0x1b40d6829d0536) (w 0x22bc36c80d90026 0xb5c0cb82cf11ae 0x5450282ab0bae 0xaec241804f006e)) (q (w 0x55439f8481024a 0x962006c00d0292 0x860f983b10cda 0x10a446b819b007d) (w 0xdc00a803305ae 0xfc13c83b0807f 0xfe01b801500a6 0xfa027c6b51175))) (q (q (w 0x16543a2803f821a 0x1d3c3aa804f0026 0x13e094874b0e7e 0x10dc00c81b90ea5) (w 0xfb43ad875509f2 0x107c17484e30792 0x1d2c129828f040e 0x5541b2864d009e)) (q (w 0xd142764019890e 0x148418c8752809f 0x940fc8a3705e2 0x13c3a8806d068a) (w 0xb3c0cb86d9115e 0x7ac00981db0e96 0x1d641478755052e 0x193445d801906ca)))) (q (q (q (w 0x35a027c155090e 0x121c0aa8365008e 0x341cc4053809e 0x86410680e281af) (w 0x4ec1aa81bc81b3 0x1934023821701b2 0x14c3ad8437009e 0x121c0aa83650e96)) (q (w 0xa141cc8744808f 0x19340aa800d008e 0x10dc0694047890e 0x1d143ad810d03e6) (w 0x13e13b82850526 0x14e0aa848701ad 0x99411f852f0c21 0x1d6c21b827b15da))) (q (q (w 0x4a439f874f1402 0xdc00a864d0eaa 0x7ac3aa8013007e 0x22ec39f874f052e) (w 0x19340278129090e 0x1d6a01fc037002a 0x9ec36c88d70056 0x68c3aa82cf05ae)) (q (w 0x13c01f823d00a6 0x193400c8759008e 0x1d2c39f8037002a 0x66243815506ca) (w 0x17b2015c05d0e99 0x66c2af8227097e 0xfe0b081f3032a 0x1fc22d832f0f45)))))) (q (q (q (q (q (w 0x126402840478946 0x13b4398404f9306 0x10419d807f019a 0x85c39c8a3b09ce) (w 0xa6c0ed873504a6 0x340a9828f053a 0x1ad418b80190056 0x7e142801e8083)) (q (w 0x1262029c48f0205 0x7c3e580530cee 0xaac08181eb016e 0xdc00a80411176) (w 0x21a00fc0190056 0x271c04c4041938e 0x1540cf813680a7 0x1e45f8007051e))) (q (q (w 0x97433f832509f5 0x8b40b489c70596 0x15600682d70c86 0x15456b81ef01a9) (w 0x205c12080b7006e 0x18f411640558056 0x7440789c7111a 0x15423081930362)) (q (w 0x205c12080070006 0x2dc0ed80370b2a 0xe015801301fa 0x1e009803700a5) (w 0x204409780271031 0x1f2c409880d0f0a 0x17f424c80070202 0x2dc14780030f96)))) (q (q (q (w 0xdc00a897b01fa 0x7c00980190056 0x1dbc0b980988007 0x340a680b7149e) (w 0x640158037002a 0x1e00f80130006 0x9640c882c30ec5 0x3446480c5004e)) (q (w 0x1db43ae8015016e 0x1dc401b801f0026 0x6401582ab029a 0x1e2188003000e) (w 0x7600683e703cd 0x14e00680a5093d 0x1143bb8241000d 0x5340298037002a))) (q (q (w 0xac00182ab003a 0xe00180310032 0x11b422d832f09cd 0xc5c006807f0f46) (w 0x19aa003c0031176 0x5c4162803d0466 0xcdc19a851d09de 0x1cd4115822d0126)) (q (w 0x54c05b81bf0e42 0x65c457824107f6 0x1b41d082d70c86 0xf241f4833b0c6e) (w 0x22ec003849f0942 0xac00f80130006 0xdc00a800d0032 0xfac023849e8007))))) (q (q (q (q (w 0x2743bc4007801a 0x1cec5358aec8033 0x6400ec14f0e72 0x2c21884a30102) (w 0x1c00683eb093e 0x1e00180910006 0x8a42b0807d0f49 0x13ac059808f027a)) (q (w 0x1d41f584a3093e 0x27240018007001a 0x272400140078006 0x2a41f0818a8017) (w 0x2dd400c80e30606 0x1ff200fcab102a2 0xec422380e30152 0x1dac3e580fb0606))) (q (q (w 0x9dc01b8015003e 0x83c46f80071562 0xc1288291043a 0xc128829b0016) (w 0xe001825114c6 0x1e40881a70f95 0xcdc11882b705dd 0x20c044805b03b6)) (q (w 0x12340dd82048017 0x84c0fd820902ce 0x7e2bf8239048a 0xd2c03985bd03f5) (w 0x1be411f81c5003e 0xb3c1fd88db0db2 0x276a00fc3d30606 0x2cc2fc82370792)))) (q (q (q (w 0x20c455780ef032e 0xa5c0f5807b0026 0xae1478251015a 0x6bc01b813515f5) (w 0x2b441881410862 0x944015828f0006 0x87c04b80ce8063 0xbac07983c9078e)) (q (w 0x27c40180c904a2 0x26c09b81170146 0xa3c01580310156 0x1eec001801b090e) (w 0x5b452189f3006e 0xc612981828057 0x562022c00d07aa 0xd7409380478582))) (q (q (w 0x394404878f07ca 0x2c82029c3d9079e 0x2ad42bc8277089e 0x1d2c3ad8aed06ba) (w 0x10c414580530eb2 0x17e41e48001094a 0x12440cb86671106 0x11423f83031242)) (q (w 0xc6018800d0036 0x702029c1ef0889 0x38c0938355008e 0x7bc2fc88830cce) (w 0x2a8412c819707fe 0x2024411878f006e 0x1294218803108fe 0x3941e480450002))))))))) (q (q (q (q (q (q (q (q (w 0x6c1e783d901ce 0xf2420f4047801a 0x22d2023c0470062 0x29a455a8a75074a) (w 0x10143aa4055821a 0x1e34039c4a700bb 0x1294018804d000a 0x1d6c3a583c90002)) (q (w 0x11c00683030d92 0x1d6022828b08fe 0x168414d82770441 0xffc071407b847a) (w 0xd5403d825903de 0x1d43f882bf0382 0x1c1c01b8aa100ae 0x6c0188759059e))) (q (q (w 0x42528431001a 0x11c145875b0792 0xb443d14075808a 0xc41bc80550e7a) (w 0x1294218800d0036 0x1cfc3a783c90002 0x199c2fc875b0e96 0xa2c23f8047032e)) (q (w 0x1cc3a94055808a 0x4252804d000a 0xc43ad874b0792 0x11fc02383030d92) (w 0xa32000c0450516 0x1d4415f81c106aa 0x1d1401b80570002 0x6c023807500aa)))) (q (q (q (w 0xf12000c00d0062 0x220c24980570186 0xaec40b4005832e 0xdc00a80c30063) (w 0x11600680010036 0x11e0cb81310109 0x401880558482 0x6c00a80bd008a)) (q (w 0x12018c00d006e 0xc423f8001006e 0x52002c00d0036 0x6a018c05700aa) (w 0x36451c4045801a 0x220c32283ab06aa 0x402280b9032e 0xdc0184055800a))) (q (q (w 0x34022800500aa 0x2adc04640058002 0xaaa018ca750422 0x26b2022c28b067a) (w 0x29c3ad405584d2 0x1d2c23f80450556 0x1d240008057012e 0xdc0028759001a)) (q (w 0xa6c1aa82fc808b 0x11c441823d13fe 0x1d243ac8001032e 0x15c00280450e86) (w 0xa6a002c00d006e 0x22a022c25305fa 0x11e2eb84a700a6 0x12029c02b1021))))) (q (q (q (q (w 0x2b3c3b44073872a 0x25c23f8005029a 0x6c00a80bd0002 0x1d6039800d006e) (w 0x233c1d583550089 0x5405e800105e6 0x1d400680370036 0x10ec5074005800a)) (q (w 0x199c34184170a26 0x30406381431106 0x41ae8097032e 0x343a4873f0e9e) (w 0x11fc145875b0e96 0x172022c00500e6 0x1b2432189ff008e 0xb5c3a982b71106))) (q (q (w 0x13413881970606 0x15c0248751008a 0x1d2c3ad80370e86 0x1d24039847f0516) (w 0x60068001000a 0x160bd82030c39 0xca2022c8630ff9 0x74c25240478192)) (q (w 0x144c0e083c90286 0x1761ae81971106 0x2039c9c90001 0xd741f140758452) (w 0x1cec39587390e4e 0x8740c78019029e 0x6c4bd866f03d6 0x4145847f001a)))) (q (q (q (w 0x26004807300ea 0x4c4e4856100f9 0x324000800907ba 0x3401b801b002a) (w 0x2004c0010452 0x1584356407b8272 0x7e272801e80ff 0x20b441a83450871)) (q (w 0x1aca040c8091076 0x1f3a041c4af0422 0x208a042c801027e 0x9c4014087875a) (w 0x1cec536871e8113 0xbf421083550e56 0x17c009866f04a2 0x42b081bf0d5a))) (q (q (w 0x65c33385f90012 0x6c064828b08fe 0x1ec01b8015001a 0x282c000c07500e6) (w 0x277419685cc8013 0xa405080de801b 0x144a014c0f701e6 0x1ac410082030582)) (q (w 0x3a4093810f0956 0x199c2bc838501c2 0x65c3ec88871106 0x1c9c3a2824305ae) (w 0xd743e6877f0fae 0x1d6004801280e7 0x2ba03dc0010bb1 0x3fc29d823b03da)))))) (q (q (q (q (q (w 0x2360e780ae8117 0xad424d82e509b1 0x14ec22c87150912 0x2ab2047c00101fe) (w 0x24e00980918002 0x21d405a811b0611 0x422d84a1093e 0xd0c06380348133)) (q (w 0x17e405882bf024e 0x65c3338883115e 0xe240a381c6806b 0xd0c09380b100ba) (w 0x20b440482bf0836 0x220c2fc801b0f1e 0x1bac24881970cce 0x1c3a02ec00305e6))) (q (q (w 0x1a4032804907ae 0x6c20b8185028e 0xf5c37740658006 0x1942048a2f0382) (w 0x220c093843f0876 0xafc0cb86670bf2 0x192034c0030036 0xafc3ca82f70626)) (q (w 0x241a04dc0030036 0xe8c0a5870f001e 0xeba007c3a507ae 0x27615f8185081e) (w 0x51c063803113bd 0x44404d804905f2 0x256c0cb8667115e 0xc00d835f05e6)))) (q (q (q (w 0xb6c17c800f0063 0xb3c36c80030036 0x256c272884d0bf2 0x199c20a81e905e6) (w 0xc4032400f832e 0xf4c01a82fb145e 0xb3c35380030036 0xc60cb86671106)) (q (w 0x1e42032c23b0855 0x5840b28789168a 0x6240af80048137 0x127c0f3896a800b) (w 0x40c009409f8002 0x414002822e8143 0x28fa002c1f315ee 0x28e3e588190b72))) (q (q (w 0xe2c21a8211144d 0x29618186c9033a 0x1a053c3c70911 0xfa003c89b0056) (w 0x1bac0e5889b0956 0xae16b88d705e6 0x76c0e181b3052d 0x91c359802b007f)) (q (w 0x854023817102d6 0x4142fa85fb047a 0xbcc16b8259028a 0x32426081f300fa) (w 0xc00d8037002a 0x27fc18780948057 0x9c420682b90582 0x25601e81971106))))) (q (q (q (q (w 0x16dc0fa857702f1 0xe8c16082570226 0x25448e83c91126 0x65c4578025007a) (w 0xd140a881a300fa 0x1dfc3e9806d0f96 0x54064802b0f9a 0xf6001801b006e)) (q (w 0x964054c23d0415 0xdc00a80c903e6 0x152055c0030036 0x68c0e487d90af2) (w 0x1f4c3e587d71126 0xc05587cd0efe 0x1c202ac037002a 0x93404b81070796))) (q (q (w 0x1f343bf806d0f96 0x324015803d00fa 0xc00d8037002a 0x1c6129820a807b) (w 0xf601e801300aa 0x4f41e480c30e89 0x54001801b013e 0xadc12e4055806e)) (q (w 0xdc40d5816909c6 0x2ae35e8727039a 0x1b43e9803d00aa 0x22bc16786d90056) (w 0x2b616b88d7032e 0x41c1e6818d00e5 0x2b43e480970e36 0x1f40cb88af1106)))) (q (q (q (w 0xdc00a80c90982 0x1f3401e80030036 0x1f5c03687d30efe 0x69434840738056) (w 0x1f4a04bc001013e 0x25c2b040ab8156 0x22bc46b80ab0786 0xb3c0cb82d70db2)) (q (w 0xac036807300fa 0x6c01b80150192 0xae000803d0006 0x110c1e48af10945) (w 0x4240238005002e 0x8445785f5028a 0x6c064819705e6 0x401b80150006))) (q (q (w 0x12844cc8352800b 0x130400240178002 0x1d8a002c02b007a 0x54c0a787451392) (w 0x15404b87d680e7 0x10c42b0841a80ab 0x1f241e4849f1692 0x108411e80550072)) (q (w 0x4c00280730e4e 0x54064803d0056 0x4001801b006e 0x80c3598060800b) (w 0x98c0828247032a 0x7cc1d8825b0076 0xb5c2fd82f30dd6 0x270a015c17102be))))))) (q (q (q (q (q (q (w 0xfc0158033028a 0x2dd44e481a28057 0x235c01540338f96 0x96411e82d70bf6) (w 0x17d402381f30192 0x54001801b05e6 0x9842f6402b806e 0x1db40c381dd02e2)) (q (w 0x3ec10a81cb1246 0xb5c46b80c9028a 0xe60ce80030036 0x246410a87ff0111) (w 0x3240a2810d0846 0x294a01dc0030036 0x5c414b825f047a 0xa4c0ed81e103ba))) (q (q (w 0xec00389230ffe 0x51408681090846 0xb5c46b82f30bea 0xdc00a80030036) (w 0x2d44022400780a6 0xf2c112403d821a 0xae44ff82f5097a 0xda41aa80a3147e)) (q (w 0x1acc343842f095a 0x294130824705e2 0x41410a892302e2 0x32407c81450212) (w 0x235c0cb888300a6 0x6c18186c905ae 0x1ab400084070006 0x6c0cb85f90192)))) (q (q (q (w 0xe4380403f8006 0x294178842b08ca 0x424082892302e2 0xb5c46b80f9028a) (w 0xfc35680558002 0x4c00280c90982 0x6c0cb85f900a6 0xfe01b80150006)) (q (w 0x17e4064803b0d59 0xee001801b032e 0x1ab4003c0070ac1 0x3240cb85f9007e) (w 0xc00d8037002a 0x4032403f8026 0x5a427a822e80c3 0x18418082b501a2))) (q (q (w 0x14ec06480f9028a 0xb5c46b82f30bea 0x32435680030036 0x65c2fc80ff0026) (w 0x3d2030c0030036 0xf5414c83b905da 0xd540e089ff056e 0x8b40f7823d0816)) (q (w 0xad40688169045e 0x1841c68715014e 0x65c17988830bea 0xc00d80150192) (w 0xfc046853b01fe 0x2902030c037000a 0x247417882b7077a 0x108c022815d004a))))) (q (q (q (q (w 0x14ec0098145021a 0x65c2fc88af0d5a 0x6c01b80150192 0xfc07f80130006) (w 0x16201fc061000a 0x964117823d02d2 0xb5c2fd82f30bea 0x8b4319826680b3)) (q (w 0x75c0ea81690326 0x17d406481bf00b6 0x6c16b85fb05e6 0x18601b80150006) (w 0xfe0198091007d 0x21d40c080390acd 0x6c06481fd01f2 0x2be201cc0130006))) (q (q (w 0x1ac04d86ad004e 0xf2406d8181010e 0x4f422b845908b6 0xe41988097013e) (w 0x1be400980050192 0xfc0cb85f9059e 0xdc00a80030036 0x5d403f40398002)) (q (w 0x65c2fc80390076 0x6c00a80c90026 0xe601f80370006 0x9c4043801104bd) (w 0x8b4017823f0792 0x6640ec816902fe 0x99c1bb81930342 0x159c4a282770436)))) (q (q (q (w 0x1ad405f82510cde 0x27242b081bf00b6 0x14564853f0192 0xbcc2fa82cf0df2) (w 0xc00d82d70bf6 0x401f8037002a 0x76410b80428023 0x2c5402d816910e2)) (q (w 0xa6c086823d037e 0x25ec0f5828f16ce 0x17d4564853f0192 0xc00d803f05e6) (w 0xc5a017c037002a 0xe4008802f0d6a 0x5c18d86a08023 0x77c04584a11146))) (q (q (w 0x23c07f813d015e 0x134505853b011a 0x1094520402f8002 0x116c43a8a8f00a2) (w 0x429d804d01fe 0x27c4c9836e8073 0xbc01c8317012e 0xc0088a0b009a)) (q (w 0x46000803f000a 0x116409589550fb1 0x21d445187630862 0xd5c4ff403b81f2) (w 0x2c4425181230792 0xbdc085833b067e 0xec3e48127146e 0x324009806d0d5a)))))) (q (q (q (q (q (w 0x443e8877f0f9a 0x22bc2fc82cf0e0e 0xfc0cb86671106 0xdc00a80030036) (w 0x1ad4393403b8002 0x443e9803b00e6 0xbc01c84d48077 0x14001803b1416)) (q (w 0x160008011007e 0x11a008c4650d29 0x6c00a802b02e6 0x17d4015c0370006) (w 0x9c417402f85e6 0x77412f40279036 0x9c414403983c2 0x6742018215004f))) (q (q (w 0x76c496822c8077 0x9c01fc5b502e6 0x1dc23d816304ee 0xbcc2fa803b028a) (w 0xdc00a82d711ae 0x5142018054804f 0x32401386ad033a 0x6c0cb85f9002a)) (q (w 0x14259803706c6 0xee009802f00a6 0x54451f85270501 0x195c4078829095a) (w 0x16ec12a803f0d62 0x9dc2fa88d70d92 0x9c0df816303e2 0x11ec17982d70606)))) (q (q (q (w 0x5400380c900ee 0xbc01d80030036 0x14c00280370026 0x10ac18f8536800f) (w 0x1448584650022 0x242a008c00101f2 0x9e00284771392 0x6c06480a915ed)) (q (w 0xbe01b80150006 0x3c201dc00301d9 0xf2c1e986f30b02 0xda413886650916) (w 0x5400d80c90076 0x41408681971106 0xc17985f5005e 0x1e441d402f806e))) (q (q (w 0xbc3aa802302fa 0x40c0aa805304ea 0x5400d80c9000e 0xdc00181971106) (w 0x444004023804e 0xda2008c10d000a 0x5dc1238687057e 0x2c5457b81630022)) (q (w 0x8c105823d14a6 0x324003810d020a 0x65c44180150036 0xdc00182f30bea) (w 0x8606480208023 0x8f452981ef04e5 0x54001801b0416 0xbcc2fa84b3006e))))) (q (q (q (q (w 0xdc00a80110042 0x1400380030036 0x20a008c009000f 0x254012402382ca) (w 0x1e1c414882d07a6 0x4cc00540279036 0xf24014802d15ca 0x254217842b0176)) (q (w 0x95c1a2802505e2 0x20a423b890b0e62 0x55c00a801b1036 0x65c45782cf0db2) (w 0x3e400280370006 0x100a005c001028a 0x9a012c173115a 0x22bc00a801b0016))) (q (q (w 0x1401b8003032e 0x51410a8025028a 0x4c00a801b0192 0xc00882f30bea) (w 0x32403e400b806e 0x44009800b004f 0xdc00a80030036 0x3240a280248017)) (q (w 0x1f4008c0030036 0xbcc2fa80090026 0x14003800b101e 0x54001801b0192) (w 0x7ac01e400b806e 0x4c29e802100b2 0x32400381f30056 0x17d400580150036)))) (q (q (q (w 0x9601b800305e6 0x2c086811f0ac1 0xc00f801a8053 0x240138012803f) (w 0xc00d80070052 0x97a014c037002a 0xe9c01181950992 0x18c01c81f1045a)) (q (w 0x4c02089c700ce 0x6fc2fa895b0012 0x204c02282f3004a 0x2c014880d101e) (w 0x324002800709fa 0xdc00a80030036 0xc013801a800f 0x1c019400b802a))) (q (q (w 0xf2404f8726800f 0x1f3c3e98049046a 0x5400d80c9000e 0xdc0018197115e) (w 0x9440964023800a 0xd4c22d82e7062e 0x4251849f1322 0x275422d8316804b)) (q (w 0xeac1aa80dd002e 0x1c35a80250792 0x220c00a801b0192 0x9e01b8003032e) (w 0x3ec00888750edd 0x1c03681bf01f2 0x8c00a801b0192 0xdc00182d70c86)))))))) (q (q (q (q (q (w 0x9c0094029800a 0x1cc39340278052 0xd5c39786fe8057 0x22d40f48a6900be) (w 0x4441688431037e 0x2c7400b810d024e 0x6c064899316ce 0x199c44185f90006)) (q (w 0x4179895b032e 0xf240248084805b 0x65c2fc80c91692 0x443e4402f8002) (w 0x220c321886d013a 0x1b40cb82d7037e 0x1401380090026 0x54001801b0192))) (q (q (w 0x56c1984009806e 0x190c2108b2b03d6 0x274c00b40118bf6 0xf244ff83550022) (w 0x220c16b849f0942 0x92008c001032e 0x1ad418b802593aa 0x8c008845708b6)) (q (w 0x1c001801b002a 0x4a008c009006e 0xea2008c0110052 0x127c1e4805106aa) (w 0x65c441845b0132 0xdc00480050966 0x4001801b000e 0x4435a85408047)))) (q (q (q (w 0xea2008c0050012 0x5c1e4831b0cc2 0x401b849f0942 0x5c22b8024802f) (w 0x6c0118011062e 0x1c0cb88830006 0x88c3eb4011800a 0x8e3e787d30e8a)) (q (w 0x21b411e804f00c1 0x8c21081eb06aa 0xf2400983a90092 0x2d2c1e18b49005e) (w 0x140cb88830022 0x54001801b0192 0x8e0008007006e 0x28b40108aa90241))) (q (q (w 0x27245b3802d021a 0xc00d80230056 0x1c01b84b3002a 0x400480050022) (w 0x6fc35a8902800b 0xc2b0801b0192 0x440028037002a 0x17c1508248800f)) (q (w 0x1c18b85670392 0x6c00a80c9037e 0x2400285610006 0x10d2002c011006e) (w 0x1bac2b1835515d2 0x128a003c00105e6 0x44d540098002 0x60008ae08023))))) (q (q (q (q (w 0x4a010c1a90025 0x260c009402383a2 0x9e4b88012804b 0x4a014c89d0025) (w 0x3ac009402b9656 0x4e0388012805b 0x247a017c0030035 0x1bc0cb403385c6)) (q (w 0x2a4c011807a8073 0xee0028287022a 0xa1c01d83211601 0xf603a803b800a) (w 0x141421882f10001 0x20b441785230a62 0x7bc1f980070952 0xc44374811d15ae))) (q (q (w 0x600282f30dd6 0x20ec416845d1085 0xfe0a88018800f 0x64c02980a10002) (w 0x203c08c849c8003 0x10e15680048083 0xf400080a1007e 0xe7c002400180ea)) (q (w 0x60098000807b 0x1201fc0411021 0x8400240418506 0x11608e80048043) (w 0x12023c26d0009 0xdb4002404984d6 0x9e0138004809b 0x12014c0290009)))) (q (q (q (w 0xf04002404f8dce 0x1560db800480a3 0x1202cc4610009 0x12c002402d805a) (w 0x11401581f6800b 0x1d405080550092 0x1db400f40018002 0x2ac43bb876f0eba)) (q (w 0x1402181510e02 0x5400080030142 0x601b801300ea 0x23641e9816f1059) (w 0xea00dc01b0752 0x92c00080270052 0xd7451a8038804f 0xc017801b07a6))) (w 0x65c4418053000e 0x64c125802d007e 0x1e01e8001004e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126458871373870),(1,215),(2,2072790),(3,74961887327287297650352174),(4,15101264080),(5,12214198298),(6,856692290581895072427087708175),(7,38217840479632735867136576248271822874),(8,123709823754385),(9,16711942190),(10,1490998),(11,103371644092755577966559319),(12,1135043456009134108),(13,846825948758527412922716266578),(14,76171476909912113487249437),(15,309521583996816497659385143330),(16,15771983918),(17,131403519189038),(18,16040878126),(20,1058470171876868142),(23,86),(24,569488991877797961465457819674),(25,136904634466513),(26,36574249258405229039902754),(27,183),(28,8486484121852985401366),(30,1392794),(32,189),(34,14698127515),(35,12013887643),(36,12684976283),(38,16711958642),(39,1515674),(40,15101288605),(41,15705309290),(42,1261682),(43,117659959230487),(44,1392754),(46,74961887331810686205321242),(52,309521583627868101537618477082),(58,1925166),(61,238),(64,74962034928281274018439255),(67,206724829847640),(73,1892398),(101,1187886),(203,428),(223,1745010702),(224,47834259308566),(242,15101296856),(255,1711436585663037532),(293,15436898419),(295,62476251402708055010567876863376818210),(312,48384350666807),(313,124257230536818),(359,413),(377,420),(386,203417369329699),(392,424),(395,10470228112),(449,199018853261347),(561,136903694426248),(705,7261716727097430492021553269448794),(819,3514715),(871,126451354099783),(884,3481963),(885,3449203),(1084,3481959),(1089,3514711),(1120,16040943662),(1176,1071985919098314891),(1202,136904298930380),(1205,123709890977992),(1213,176),(1344,113652604392412726822567977),(1373,1135033558256771143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2498365 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x152013c0030009 0x24c40144007800e 0x160c40240299182 0xa6125835d0052) (w 0x6c014802100b1 0xc4443c81971106 0x200200dc003005e 0x148c1c1801f001a)) (q (w 0x32413881bf1576 0xc4437481970cce 0x2012006c02f07a6 0x343c588290062) (w 0x14c04083d3010e 0x3e416786f90036 0xc00a8005005e 0x3a006c0070002))) (q (q (w 0x9c40c8069006a 0x20343c287fd005e 0x344098817101e 0x4c000800701f2) (w 0x8c4bd4001806e 0x5a003c03d00f6 0x32c18b801d0862 0x65c44180450032)) (q (w 0x40018005005e 0x2a04127400d800e 0x15e4218833b03fe 0x1b3c55d81e50012) (w 0xc140e083c9079a 0x3402e80290072 0xc00080050192 0x1be436c8015005e)))) (q (q (q (w 0xc4443c82cf0e0e 0x1c07c82f30dd6 0xa6a003c055000b 0x164023804904e6) (w 0x1c00280750966 0xd442318316800b 0x240f2896b05ce 0x4418b400780a2)) (q (w 0xfe41fe896512d6 0x22003c051000e 0x2600080050066 0xf241fe80570071) (w 0x40028009000e 0x132000c003005e 0x14000807b004a 0xa6a000c093006e))) (w 0x2001c041009e 0xdc00180f90016 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h96 h97 h114 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2498365 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4127,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u90 Z1267 90),Z2271,Z3403⟩,⟨(R Z400 u80 80),(R (R Z1526 u26 26) u32 32),(R u127 Z2414 127),Z3697⟩,⟨Z626,Z1886,(R (R Z2721 u55 55) u61 61),Z3863⟩,⟨Z963,Z2117,(R Z2989 u26 26),Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1341,Z2313,Z3524⟩,⟨(R u65 Z447 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2485 u80 80) u128 128),Z3745⟩,⟨Z664,(R u98 Z1942 98),Z2753,Z3898⟩,⟨Z1043,Z2170,Z3087,Z4028⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1404,Z2339,Z3578⟩,⟨(R u15 Z525 15),(R u39 Z1764 39),Z2594,Z3795⟩,⟨(R Z723 u80 80),(R u39 Z2016 39),(R (R Z2855 u103 103) u120 120),Z3922⟩,⟨Z1129,(R Z2219 u123 123),Z3197,Z4048⟩⟩,⟨⟨(R u39 Z310 39),Z1464,Z2363,Z3633⟩,⟨Z565,(R u98 Z1828 98),(R Z2646 u123 123),Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨Z1189,Z2250,(R u63 Z3269 63),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1277,Z2281,Z3464⟩,⟨(R Z405 u80 80),(R u90 Z1532 90),Z2446,Z3716⟩,⟨(R u15 Z632 15),(R (R Z1901 u97 97) u103 103),Z2727,Z3874⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z2994,Z4007⟩⟩,⟨⟨⟨Z172,(R Z4154 u120 120),Z172,Z172⟩,(R (R Z1363 u31 31) u59 59),(R Z2325 u125 125),Z3539⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),Z2499,Z3762⟩,⟨Z671,(R u98 Z1949 98),Z2761,Z3907⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),(R Z3094 u59 59),Z4032⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1423 90),Z2344,Z3591⟩,⟨(R u15 Z531 15),Z1781,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u15 Z735 15),Z2025,Z2873,Z3929⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,(R Z3201 u61 61),Z4055⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1473 u31 31) u61 61),Z2368,Z3641⟩,⟨Z594,(R u98 Z1839 98),Z2654,Z3835⟩,⟨Z917,Z2089,Z2948,Z3951⟩,⟨(R Z1203 u32 32),Z2255,Z3318,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u90 (R u82 Z1322 82) 90),(R (R Z2297 u47 47) u61 61),Z3488⟩,⟨(R u1 Z421 1),(R u96 (R u90 Z1539 90) 96),(R Z2456 u47 47),Z3722⟩,⟨Z638,(R u34 Z1911 34),Z2736,Z3881⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),(R u90 Z3001 90),Z4015⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4158 u120 120),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1375,Z2329,Z3550⟩,⟨(R u90 Z501 90),(R u98 Z1736 98),Z2525,Z3773⟩,⟨Z706,(R u39 Z1971 39),Z2778,Z3912⟩,⟨(R (R Z1072 u81 81) u86 86),Z2197,Z3117,Z4039⟩⟩,⟨⟨Z244,(R u96 (R u90 Z1432 90) 96),Z2354,Z3596⟩,⟨Z547,Z1799,Z2626,Z3810⟩,⟨(R u16 (R u15 Z781 15) 16),Z2055,(R Z2883 u55 55),Z3934⟩,⟨Z1159,Z2228,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z353,(R (R Z1496 u95 95) u125 125),Z2374,Z3665⟩,⟨(R Z613 u80 80),Z1852,Z2665,Z3847⟩,⟨Z934,Z2102,(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1247,Z2259,Z3327,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u90 (R u82 Z1329 82) 90),Z2303,Z3495⟩,⟨Z429,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2472,Z3737⟩,⟨Z652,Z1929,(R Z2748 u125 125),Z3885⟩,⟨Z1032,(R u98 Z2158 98),(R Z3012 u114 114),Z4023⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4162 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1392 u95 95) u123 123),Z2333,Z3560⟩,⟨(R u15 Z519 15),(R u39 Z1751 39),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R Z719 u80 80),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R Z2805 u86 86) u114 114) u120 120),Z3916⟩,⟨(R u18 Z1083 18),Z2207,(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1447,Z2358,Z3604⟩,⟨(R Z560 u79 79),(R u34 Z1811 34),(R Z2641 u123 123),Z3826⟩,⟨(R u16 Z788 16),Z2067,Z2922,Z3938⟩,⟨(R Z1181 u95 95),Z2233,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4064⟩⟩,⟨⟨Z385,Z1509,Z2378,Z3682⟩,⟨Z618,(R u39 Z1867 39),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3858⟩,⟨Z938,(R Z2111 u97 97),Z2966,Z3960⟩,⟨(R Z1259 u26 26),Z2266,Z3337,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1268 90),Z2273,Z3445⟩,⟨(R Z401 u80 80),(R u96 (R u90 Z1527 90) 96),(R u127 Z2420 127),Z3703⟩,⟨Z628,Z1888,(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2119 34),(R Z2990 u26 26),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1343,Z2315,Z3525⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u80 80) u128 128),Z3749⟩,⟨(R Z665 u79 79),(R u98 Z1943 98),Z2755,Z3900⟩,⟨Z1044,Z2172,Z3090,Z4029⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1414,Z2341,Z3579⟩,⟨Z528,(R u39 Z1765 39),Z2597,Z3799⟩,⟨(R u16 (R u15 Z725 15) 16),(R u39 Z2017 39),Z2870,Z3923⟩,⟨Z1130,(R Z2220 u123 123),(R Z3198 u61 61),Z4049⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1469 u31 31) u61 61),Z2364,Z3635⟩,⟨(R u16 Z571 16),(R u98 Z1836 98),Z2647,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,(R (R Z2938 u59 59) u61 61),Z3945⟩,⟨Z1192,Z2252,(R u63 Z3270 63),Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1280,Z2283,Z3465⟩,⟨Z406,(R u90 Z1533 90),(R u16 Z2448 16),Z3718⟩,⟨(R u15 Z633 15),Z1905,Z2730,Z3875⟩,⟨(R u18 Z974 18),(R u34 Z2131 34),(R u90 Z2995 90),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z174,Z4155,Z174,Z174⟩,(R (R Z1364 u31 31) u59 59),(R Z2326 u125 125),Z3540⟩,⟨Z486,(R u34 Z1720 34),Z2511,Z3763⟩,⟨(R u16 Z674 16),(R u98 Z1950 98),Z2762,Z3908⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),(R Z3096 u59 59),Z4033⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1426 96),Z2345,Z3593⟩,⟨Z541,Z1792,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2028,Z2876,Z3930⟩,⟨(R (R Z1153 u31 31) u55 55),Z2224,(R (R Z3224 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R u39 Z319 39),Z1481,Z2369,Z3644⟩,⟨Z599,(R u98 Z1840 98),Z2655,Z3837⟩,⟨Z922,Z2091,Z2958,Z3952⟩,⟨(R u96 Z1216 96),Z2256,Z3319,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4137 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u90 (R u82 Z1323 82) 90),(R (R Z2299 u47 47) u61 61),Z3489⟩,⟨(R u1 Z423 1),(R u96 Z1542 96),Z2462,Z3724⟩,⟨Z643,(R u34 Z1916 34),Z2738,Z3882⟩,⟨Z1023,(R u98 Z2151 98),Z3003,Z4017⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,(R Z1388 u95 95),Z2330,Z3551⟩,⟨Z512,(R u98 Z1739 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩,⟨Z715,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2779,Z3913⟩,⟨(R (R Z1074 u81 81) u86 86),Z2198,(R (R Z3118 u123 123) u128 128),Z4040⟩⟩,⟨⟨(R Z268 u2 2),(R u96 (R u90 Z1433 90) 96),Z2355,Z3601⟩,⟨Z548,(R u34 Z1801 34),Z2632,Z3813⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z2060 u103 103) u120 120),(R Z2884 u55 55),Z3935⟩,⟨(R Z1177 u95 95),Z2229,(R Z3229 u128 128),(R Z4061 u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z1497 u95 95) u125 125),Z2375,Z3670⟩,⟨(R Z614 u80 80),(R u39 Z1854 39),Z2670,Z3848⟩,⟨Z935,Z2103,(R Z2963 u125 125),(R Z3957 u120 120)⟩,⟨Z1248,Z2261,Z3328,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 (R u82 Z1331 82) 90),Z2306,Z3496⟩,⟨(R u65 Z437 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2482 u128 128),Z3738⟩,⟨Z653,(R u98 Z1932 98),(R Z2750 u125 125),Z3886⟩,⟨Z1037,(R u98 Z2160 98),Z3071,Z4024⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4163 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1393 u95 95) u123 123),Z2335,Z3574⟩,⟨Z521,(R u39 Z1752 39),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R Z720 u80 80),Z2011,(R u127 Z2843 127),Z3917⟩,⟨(R u18 Z1087 18),Z2209,Z3177,Z4045⟩⟩,⟨⟨Z300,Z1452,Z2359,Z3613⟩,⟨(R Z561 u79 79),(R u34 Z1813 34),(R Z2642 u123 123),Z3827⟩,⟨(R u16 Z790 16),Z2070,Z2932,Z3939⟩,⟨Z1182,Z2235,(R u63 Z3265 63),Z4081⟩⟩,⟨⟨Z391,Z1510,Z2379,Z3683⟩,⟨(R u15 Z621 15),(R u39 Z1868 39),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3859⟩,⟨Z940,(R Z2112 u97 97),Z2968,Z3981⟩,⟨(R Z1260 u26 26),Z2267,Z3339,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1271 90),Z2275,Z3462⟩,⟨(R Z403 u80 80),(R u96 Z1529 96),(R (R Z2430 u79 79) u103 103),Z3704⟩,⟨(R u15 Z630 15),Z1898,(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2122 34),(R Z2991 u26 26),Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1344,Z2320,Z3536⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2487 u80 80) u128 128),Z3756⟩,⟨(R Z667 u79 79),(R u98 Z1944 98),Z2756,Z3901⟩,⟨Z1046,Z2174,(R Z3092 u59 59),(R Z4030 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1415 u26 26) u32 32),Z2342,Z3582⟩,⟨(R u15 Z529 15),Z1770,Z2598,Z3800⟩,⟨(R u16 (R u15 Z726 15) 16),(R u39 Z2019 39),Z2871,Z3924⟩,⟨Z1135,(R Z2221 u123 123),(R Z3199 u61 61),Z4051⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1470 u31 31) u61 61),Z2365,Z3637⟩,⟨(R u16 Z572 16),(R u98 Z1837 98),Z2652,Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),Z2086,Z2946,Z3947⟩,⟨Z1198,Z2253,(R u63 Z3272 63),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u90 (R u82 Z1316 82) 90),Z2285,Z3467⟩,⟨(R u1 Z417 1),Z1536,(R u16 Z2450 16),Z3719⟩,⟨(R u15 Z634 15),(R u34 Z1906 34),Z2732,Z3877⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z2997,Z4011⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3542⟩,⟨(R u90 Z497 90),(R u34 (R Z1729 u2 2) 34),Z2512,Z3765⟩,⟨(R u16 Z687 16),(R u39 Z1962 39),Z2767,Z3909⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),Z3111,Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1427 96),Z2348,Z3594⟩,⟨Z542,(R (R Z1794 u97 97) u103 103),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u16 (R u15 Z778 15) 16),Z2031,(R Z2880 u55 55),Z3931⟩,⟨(R (R Z1154 u31 31) u55 55),Z2226,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1490,Z2370,Z3651⟩,⟨Z607,(R u98 Z1841 98),Z2656,Z3840⟩,⟨Z924,Z2093,(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z2257,Z3321,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u90 (R u82 Z1325 82) 90),(R (R Z2300 u47 47) u61 61),Z3491⟩,⟨(R u1 Z424 1),(R u96 Z1643 96),Z2463,Z3733⟩,⟨Z650,(R u34 Z1917 34),Z2739,Z3883⟩,⟨Z1025,(R u98 Z2154 98),(R u90 Z3004 90),Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3553⟩,⟨Z516,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3784⟩,⟨Z717,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2787,(R Z3914 u120 120)⟩,⟨(R u18 Z1077 18),Z2200,(R (R Z3119 u123 123) u128 128),Z4041⟩⟩,⟨⟨Z275,(R u90 Z1436 90),Z2356,Z3602⟩,⟨Z554,(R u34 Z1802 34),Z2633,Z3817⟩,⟨(R u16 (R u15 Z784 15) 16),Z2064,Z2912,(R Z3936 u120 120)⟩,⟨(R Z1179 u95 95),Z2230,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩⟩,⟨⟨Z382,(R (R Z1499 u95 95) u125 125),Z2376,Z3677⟩,⟨(R Z616 u80 80),(R u39 Z1855 39),Z2673,Z3849⟩,⟨Z936,Z2106,(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨Z1251,Z2262,Z3333,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 (R u82 Z1332 82) 90),Z2307,Z3505⟩,⟨(R u65 Z441 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2483 u80 80),Z3739⟩,⟨Z654,(R u98 Z1936 98),(R Z2751 u125 125),Z3895⟩,⟨Z1038,(R u98 Z2161 98),Z3085,Z4025⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4164 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1394,Z2336,Z3575⟩,⟨Z522,Z1754,(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R Z721 u80 80),(R u39 Z2013 39),(R u127 Z2847 127),Z3918⟩,⟨(R u18 Z1089 18),(R Z2217 u123 123),Z3194,(R Z4046 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z1453,Z2361,Z3620⟩,⟨(R Z563 u79 79),(R u98 Z1826 98),(R Z2644 u123 123),Z3828⟩,⟨(R (R u16 Z803 16) u32 32),Z2076,(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨Z1186,Z2240,(R u63 Z3266 63),Z4083⟩⟩,⟨⟨Z395,Z1520,Z2380,Z3684⟩,⟨(R u15 Z622 15),Z1872,Z2700,Z3860⟩,⟨Z961,(R Z2114 u97 97),Z2971,Z3983⟩,⟨(R u90 Z1262 90),Z2268,Z3341,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1274,Z2276,Z3463⟩,⟨(R Z404 u80 80),(R u96 Z1530 96),Z2435,Z3706⟩,⟨(R u15 Z631 15),(R (R Z1900 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z2992,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1355,(R Z2323 u125 125),Z3538⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),Z2488,Z3758⟩,⟨(R Z668 u79 79),(R u98 Z1948 98),Z2757,Z3902⟩,⟨Z1063,Z2185,(R Z3093 u59 59),Z4031⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u90 Z1421 90) 96),Z2343,Z3589⟩,⟨(R u15 Z530 15),Z1780,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u16 (R u15 Z729 15) 16),(R u39 Z2021 39),Z2872,Z3926⟩,⟨Z1141,(R Z2222 u123 123),(R Z3200 u61 61),Z4054⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1471 u31 31) u61 61),Z2367,Z3639⟩,⟨(R u16 Z584 16),(R u98 Z1838 98),Z2653,Z3833⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2088,Z2947,Z3950⟩,⟨Z1201,Z2254,Z3317,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u90 (R u82 Z1319 82) 90),Z2294,Z3472⟩,⟨(R u1 Z420 1),(R u96 (R u90 Z1538 90) 96),(R u16 Z2453 16),Z3721⟩,⟨Z637,(R u34 Z1910 34),Z2733,Z3880⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),(R u90 Z2998 90),Z4013⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4157,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1367 u31 31) u59 59),(R Z2328 u125 125),Z3543⟩,⟨Z498,(R u98 Z1735 98),Z2513,Z3769⟩,⟨Z690,(R u39 Z1965 39),Z2768,Z3910⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2196 u47 47) u59 59),Z3112,Z4036⟩⟩,⟨⟨(R u65 Z239 65),Z1430,Z2351,Z3595⟩,⟨Z546,(R (R Z1795 u97 97) u103 103),Z2623,Z3809⟩,⟨(R u16 (R u15 Z779 15) 16),Z2052,(R Z2881 u55 55),Z3932⟩,⟨(R (R Z1155 u31 31) u55 55),Z2227,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),Z2371,Z3661⟩,⟨(R Z612 u80 80),Z1850,Z2664,Z3842⟩,⟨Z926,Z2096,(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨Z1235,Z2258,Z3325,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u90 (R u82 Z1328 82) 90),(R (R Z2302 u47 47) u61 61),Z3493⟩,⟨(R u1 Z426 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2466,Z3735⟩,⟨Z651,(R u34 Z1922 34),(R Z2747 u125 125),Z3884⟩,⟨Z1027,(R u98 Z2157 98),(R u90 Z3007 90),Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3559⟩,⟨(R u15 Z518 15),Z1746,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3787⟩,⟨(R Z718 u80 80),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R Z2802 u86 86) u114 114) u120 120),Z3915⟩,⟨(R u18 Z1081 18),Z2203,(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u96 Z1439 96),Z2357,Z3603⟩,⟨Z558,(R u34 Z1810 34),Z2636,Z3823⟩,⟨(R u16 (R u15 Z786 15) 16),Z2065,Z2920,Z3937⟩,⟨(R Z1180 u95 95),Z2231,(R u127 Z3260 127),Z4063⟩⟩,⟨⟨Z383,Z1500,Z2377,Z3680⟩,⟨(R Z617 u80 80),(R u39 Z1866 39),Z2681,Z3854⟩,⟨Z937,Z2109,Z2965,Z3959⟩,⟨Z1254,Z2265,Z3335,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4145 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1337 90),Z2309,Z3506⟩,⟨(R u65 Z443 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2484 u80 80) u128 128),Z3741⟩,⟨Z663,(R u98 Z1937 98),(R Z2752 u125 125),Z3896⟩,⟨Z1039,(R u98 Z2163 98),Z3086,Z4026⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1403,Z2337,Z3577⟩,⟨(R u15 Z524 15),(R u39 Z1763 39),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z722,(R u39 Z2014 39),(R u127 Z2850 127),Z3920⟩,⟨(R u18 Z1094 18),Z2218,Z3195,Z4047⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1455,Z2362,Z3632⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),(R Z2645 u123 123),Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,(R (R Z2934 u59 59) u61 61),Z3943⟩,⟨Z1188,Z2242,(R u63 Z3267 63),Z4085⟩⟩,⟨⟨Z398,(R (R Z1521 u26 26) u32 32),(R u127 Z2411 127),Z3686⟩,⟨Z625,Z1877,Z2707,Z3861⟩,⟨Z962,(R Z2115 u97 97),Z2977,Z3985⟩,⟨(R u90 Z1265 90),Z2270,Z3375,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
