import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136353267253326) (lf 155655) (lf 155655)) (lf 1450033) (lf 16443416725) (lf 3227907)) (node (lf 96216999387275) (lf 35737953558581) (lf 14899970264) (lf 3162439)) (node (lf 972861642219094152) (lf 4362543153) (lf 1071986469458690218) (lf 3416479)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 66528306159701) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 16174817457) (lf 14564368537) (lf 3490079)) (node (lf 792713258540826760) (lf 136902151184567) (lf 893029) (lf 3178841)) (node (lf 50031738707979) (lf 14228750536) (lf 16980517101) (lf 113259361976336)) (node (lf 7046832169) (lf 5302214727) (lf 2039929) (lf 138550143057966))) (node (node (lf 1812062219) (lf 133603213631667) (lf 121510733439131) (lf 3440943)) (node (lf 14161207443) (lf 103916399648923) (lf 1071983720075411622) (lf 3359079)) (node (lf 86322065875085) (lf 5973286983) (lf 70926084186217) (lf 113259898847256)) (node (lf 129204361715851) (lf 7583932433) (lf 136905573990584) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 31339772698647) (lf 14832853197) (lf 3391803)) (node (lf 3691175955) (lf 11658630518499585720348) (lf 1925227) (lf 3482023)) (node (lf 532509) (lf 58829979639883) (lf 63228563054643) (lf 119857237147676)) (node (lf 26941189316623) (lf 133055135768722) (lf 139104597410012) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 188022394601542) (lf 3326211)) (node (lf 113811198713999) (lf 35737953558553) (lf 1802456) (lf 3490127)) (node (lf 972878684850651272) (lf 106115490054320) (lf 1941613) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 68727597867093) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 16711884953) (lf 3178789)) (node (lf 1204243) (lf 136352328261814) (lf 57731273482279) (lf 3473755)) (node (lf 102814874558603) (lf 6912860231) (lf 16175194347) (lf 128652524994576)) (node (lf 58827831894059) (lf 1504245711217672206) (lf 66528305946681) (lf 113261912113206))) (node (node (lf 5033385995) (lf 133053390700723) (lf 999920078253867210) (lf 3162419)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 66527500754985) (lf 3506535)) (node (lf 990878240020267148) (lf 7047159881) (lf 7584161841) (lf 128653061865496)) (node (lf 1548459) (lf 1728595) (lf 70926889492573) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 139103053766813) (lf 3522875)) (node (lf 100615582834823) (lf 139101174472891) (lf 58830516477995) (lf 3178869)) (node (lf 1946361873) (lf 99740291179273090748661770) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 1360113478899384334) (lf 6241853525) (lf 3129472) (lf 15435874371)))) (node (node (node (node (lf 2617368583) (lf 138553095848026) (lf 2617368583) (lf 2617368583)) (lf 11216124835161333628944) (lf 1777753) (lf 3514795)) (node (lf 927837190414786698) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 50029725442059) (lf 581699) (lf 68727060930637) (lf 3539327)) (node (lf 127005338427527) (lf 14832738507) (lf 112434676557187076642734132) (lf 113261375242286))) (node (node (node (lf 7305658333200028598407) (lf 133057014022256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439284424723) (lf 51133398278219) (lf 3309861)) (node (lf 3422773267) (lf 33539064487963) (lf 1612345848116068390) (lf 3244381)) (node (lf 981870491076804746) (lf 127007486189767) (lf 16040943847) (lf 138548129792016)) (node (lf 12550791339) (lf 1071970524325265550) (lf 13872528070710125068344) (lf 128655075131446))) (node (node (lf 11476770955) (lf 4094074931) (lf 1810525) (lf 3408183)) (node (lf 116558702747794) (lf 1548349) (lf 136905372803303) (lf 3391851)) (node (lf 990895282651824268) (lf 15638143177) (lf 132507057856689) (lf 138548666662936)) (node (lf 1450125) (lf 6107586579) (lf 68726792364093) (lf 12885450816))) (node (node (lf 3154255887) (lf 101717107859607) (lf 14832738461) (lf 3375425)) (node (lf 3825410071) (lf 12953559197) (lf 1630361895557480490) (lf 3252619)) (node (lf 352291) (lf 129206375243915) (lf 133605898215603) (lf 11677319203)) (node (lf 96218744414351) (lf 14832804051) (lf 8658067569) (lf 16643981379)))) (node (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 5973286937) (lf 3244315)) (node (lf 139279) (lf 66524279021593) (lf 16242229475) (lf 3424599)) (node (lf 3959644171) (lf 11953940565911115726914) (lf 139104127639757) (lf 95667175669776)) (node (lf 126456052375686) (lf 14832738445) (lf 139104933028053) (lf 128654538260526))) (node (node (node (lf 110511187435657) (lf 138554706460786) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 1558296054712582170) (lf 3309863)) (node (lf 12013707411) (lf 1414163272303001626) (lf 1071984270166999238) (lf 3162467)) (node (lf 1286173) (lf 126457260597382) (lf 16040911023) (lf 100065759117336)) (node (lf 15772115115) (lf 5302231057) (lf 136905641107641) (lf 138550679928886))) (node (node (lf 13624270987) (lf 7852236853) (lf 68725718491165) (lf 3522871)) (node (lf 204823) (lf 68723570860061) (lf 136355549880550) (lf 3539307)) (node (lf 1812127759) (lf 1663051) (lf 132507124957360) (lf 102265050841116)) (node (lf 1941645) (lf 133604958691475) (lf 14020102025498287898684) (lf 126456722931776))) (node (node (lf 5301723147) (lf 828762948696850582) (lf 1827035) (lf 3227973)) (node (lf 119307280490633) (lf 1581121) (lf 130307900334251) (lf 3187075)) (node (lf 1368103) (lf 129207314768011) (lf 1099011914909499570) (lf 13825064995)) (node (lf 8781442908838841073806) (lf 16443449557) (lf 8657969217) (lf 126457662455886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622121) (lf 5973368903) (lf 3260675)) (node (lf 113809185431691) (lf 31339772813337) (lf 14899970264) (lf 3162443)) (node (lf 972878684850667668) (lf 11806492703664571351088) (lf 1071986469458493610) (lf 3539325)) (node (lf 56628003266567) (lf 1053962173398212746) (lf 66528306159669) (lf 16241279011))) (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 136903762026649) (lf 3522847)) (node (lf 96766755192972) (lf 136901614297241) (lf 958565) (lf 3359067)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 16175177933) (lf 119856431841296)) (node (lf 7046897705) (lf 5302214671) (lf 70926621122665) (lf 102266795671606))) (node (node (lf 2885804043) (lf 133602945163411) (lf 121510733373595) (lf 3457327)) (node (lf 12013756563) (lf 103916399583387) (lf 1908841) (lf 3408231)) (node (lf 121506572181645) (lf 7047028807) (lf 7584194665) (lf 119856968712216)) (node (lf 129205167022219) (lf 7583899665) (lf 136904768684216) (lf 12483076154))) (node (node (lf 112709673787531) (lf 30239992635415) (lf 16980353243) (lf 3440955)) (node (lf 188423) (lf 11658900734477227950108) (lf 59930565173323) (lf 3391859)) (node (lf 204817) (lf 50033081278475) (lf 1666395641519816786) (lf 10469810204)) (node (lf 25841409253391) (lf 1744981) (lf 139104597409980) (lf 138551351017536)))) (node (node (node (node (lf 9799024774) (lf 131956025983066) (lf 9799024774) (lf 9799024774)) (lf 62125695688721) (lf 188022394601494) (lf 3350935)) (node (lf 113811198697611) (lf 66524816023607) (lf 1859683) (lf 3539279)) (node (lf 1269787) (lf 12953551032) (lf 68727060930667) (lf 3441023)) (node (lf 88859811120682653817520134) (lf 761933) (lf 68727597867061) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 133056611369066) (lf 11208417415) (lf 11208417415)) (lf 32439284441139) (lf 136903761928345) (lf 3195173)) (node (lf 1812127763) (lf 136351858475160) (lf 56631493189671) (lf 3490139)) (node (lf 120409073885339) (lf 5302181895) (lf 16175194343) (lf 131951059927056)) (node (lf 58827026554891) (lf 113813078204559) (lf 66527500640313) (lf 119858981978166))) (node (node (lf 5033517067) (lf 133053122240658) (lf 999920078253867162) (lf 3277107)) (node (lf 86321931657363) (lf 103366643761306) (lf 66528037642313) (lf 3539303)) (node (lf 990895282651873428) (lf 14564270279) (lf 8657969201) (lf 131951596797976)) (node (lf 1400973) (lf 6107603027) (lf 68727329366109) (lf 133053390143546))) (node (node (lf 13758603405) (lf 1396146124410372118) (lf 16980353237) (lf 3178813)) (node (lf 83573018345606) (lf 12685107357) (lf 1630362445917470794) (lf 3277173)) (node (lf 4362313753) (lf 120410416455883) (lf 134706483716307) (lf 133051376877596)) (node (lf 1360112928808026126) (lf 7852466261) (lf 1958111) (lf 15704342595)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 12953460911) (lf 8120901717) (lf 3547567)) (node (lf 927837190414786694) (lf 66524816023605) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 50031738724379) (lf 614467) (lf 139104396091627) (lf 83572547584016)) (node (lf 127005875298439) (lf 15906480331) (lf 139104933028083) (lf 119858445107246))) (node (node (node (lf 13745036271623) (lf 136355548954736) (lf 13745036271623) (lf 13745036271623)) (lf 63225878470707) (lf 50033349713947) (lf 3326245)) (node (lf 5570256915) (lf 33539064422427) (lf 1612345298024710182) (lf 3342685)) (node (lf 981886983818403986) (lf 113812943986823) (lf 16040943823) (lf 85772107743256)) (node (lf 11745452171) (lf 1071978770998050958) (lf 13872528070709319761976) (lf 131953610063926))) (node (node (lf 13624254603) (lf 7852171315) (lf 68725718605909) (lf 3424567)) (node (lf 1237015) (lf 35738222026781) (lf 132506789404873) (lf 3441003)) (node (lf 221207) (lf 14564270217) (lf 132507124990184) (lf 10469269532)) (node (lf 1941681) (lf 7718199315) (lf 14020102025498824900700) (lf 113262583201856))) (node (node (lf 5301739535) (lf 100617327796375) (lf 16980353181) (lf 3522881)) (node (lf 5972893719) (lf 16980123837) (lf 131407546245347) (lf 3375481)) (node (lf 417827) (lf 129207314800843) (lf 134156727894226) (lf 12214255651)) (node (lf 131403384971431) (lf 16443416787) (lf 8658067521) (lf 16912449603)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132504104607919) (lf 8120901657) (lf 3408159)) (node (lf 401425) (lf 94298575369917379513745432) (lf 16242262243) (lf 3473751)) (node (lf 6107127819) (lf 1679561) (lf 16980484331) (lf 100065222246416)) (node (lf 3288670247) (lf 15906480269) (lf 136355885498580) (lf 131953073193006))) (node (node (node (lf 109960827576454) (lf 138555109113976) (lf 109960827576454) (lf 109960827576454)) (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3326247)) (node (lf 14161191059) (lf 1414163272302936090) (lf 1071984270166999206) (lf 3260771)) (node (lf 4093878299) (lf 126457663250566) (lf 16040714415) (lf 102264782405656)) (node (lf 15771984011) (lf 7583948873) (lf 136904835801273) (lf 105565599039546))) (node (node (lf 11476885643) (lf 1499191) (lf 12839352759550854397980) (lf 3211577)) (node (lf 1677910023) (lf 68723839311925) (lf 131957033582792) (lf 3285391)) (node (lf 157231907782670) (lf 50033081294923) (lf 132506990739632) (lf 105563585773596)) (node (lf 1062952877965000844) (lf 133605361344659) (lf 139104664527069) (lf 128655746220096))) (node (node (lf 3154239495) (lf 101167352037526) (lf 1827023) (lf 3260741)) (node (lf 119309428007061) (lf 35738222010417) (lf 130307900137643) (lf 3219847)) (node (lf 30239724216359) (lf 1053962173398221003) (lf 133605831098546) (lf 14630469667)) (node (lf 1071953480082866318) (lf 14564368533) (lf 3162371) (lf 128656685744206))))) (node (node (node (node (node (lf 1138823) (lf 14630559834) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 5973368855) (lf 3285391)) (node (lf 96216999387271) (lf 66524279136309) (lf 1818844) (lf 3440975)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 1062978719843958954) (lf 3359103)) (node (lf 56628540137479) (lf 1679437) (lf 68727329415253) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 16711885001) (lf 3244321)) (node (lf 96766755192968) (lf 136902151184537) (lf 1892455) (lf 3391835)) (node (lf 102814874558611) (lf 5302198343) (lf 16980484301) (lf 9664503824)) (node (lf 1400875) (lf 5302181903) (lf 66528306077785) (lf 105565330604086))) (node (node (lf 5033287691) (lf 133603213598867) (lf 122610245066955) (lf 3522863)) (node (lf 14161240211) (lf 102816351084699) (lf 66528037642343) (lf 3424615)) (node (lf 121508719730837) (lf 729161) (lf 62129722695729) (lf 10201374744)) (node (lf 1053944579064422538) (lf 1513252360850833424) (lf 2072701) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 14832853149) (lf 3473723)) (node (lf 450583) (lf 12953559227) (lf 59930565173291) (lf 3424627)) (node (lf 532505) (lf 58829979607051) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 1360113478899417126) (lf 6241820755) (lf 139104597278908) (lf 13825065027)))) (node (node (node (node (lf 1105927) (lf 133055537627226) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 188022394503190) (lf 3449251)) (node (lf 113811198697607) (lf 31339772715033) (lf 63229100089443) (lf 3178833)) (node (lf 3959660571) (lf 12953551024) (lf 62129722712141) (lf 3473791)) (node (lf 100617059360903) (lf 893005) (lf 112434528969722038816768052) (lf 105564793733166))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 63225610018867) (lf 1117012018828214424) (lf 3227941)) (node (lf 3422740499) (lf 136352328261784) (lf 1612345848116297798) (lf 3539291)) (node (lf 120409073868947) (lf 6912794631) (lf 16175194319) (lf 133050571571216)) (node (lf 58827831861259) (lf 1071978770998051014) (lf 13872528070710125199448) (lf 12214640694))) (node (node (lf 9597722763) (lf 133053390676114) (lf 999920078253801626) (lf 3309875)) (node (lf 117108525703317) (lf 846779546229620890) (lf 66528037642281) (lf 3309929)) (node (lf 990895282651873420) (lf 15638012103) (lf 13577380161132188991536) (lf 133051108442136)) (node (lf 1941675) (lf 7718215763) (lf 68727329366077) (lf 136351925076026))) (node (node (lf 1171471) (lf 101717107957927) (lf 14832803997) (lf 3326269)) (node (lf 100065692762246) (lf 16980091067) (lf 1630362445917470762) (lf 3309941)) (node (lf 1297071878934036496) (lf 129206509478091) (lf 134706483716275) (lf 136349911810076)) (node (lf 97318524510375) (lf 7852499029) (lf 1949918) (lf 16107044931)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 5973385241) (lf 3383707)) (node (lf 927837190347636870) (lf 66524816023593) (lf 133606435250403) (lf 3359063)) (node (lf 3959644179) (lf 680003) (lf 132507057873101) (lf 85771570872336)) (node (lf 100067236438150) (lf 13758980237) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 63225610002451) (lf 1558296054712647754) (lf 3162407)) (node (lf 10134659219) (lf 32439015923739) (lf 128108608643239) (lf 3318163)) (node (lf 981886983818403978) (lf 127007486173319) (lf 16040943791) (lf 10200834072)) (node (lf 15772016811) (lf 1071978770998018190) (lf 136905641238745) (lf 133053121708086))) (node (node (lf 10403045515) (lf 4094107701) (lf 68725718605901) (lf 3473719)) (node (lf 1677910035) (lf 68723839311931) (lf 136904835915977) (lf 3457387)) (node (lf 221199) (lf 15638012041) (lf 1085498367919587504) (lf 95667980976156)) (node (lf 1548429) (lf 102158438020455122562727954) (lf 14020102025498824900668) (lf 119859653066816))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 139103053652125) (lf 3547567)) (node (lf 5973155865) (lf 139101174472861) (lf 131407546245323) (lf 3424633)) (node (lf 811043) (lf 120410416439435) (lf 134156727894194) (lf 12482723875)) (node (lf 792729753094504590) (lf 14295916693) (lf 8658034801) (lf 119860592590926)))) (node (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 12691900403601361141784) (lf 3440927)) (node (lf 97316511015053) (lf 94300641436780481642561560) (lf 827491) (lf 3490135)) (node (lf 6107389979) (lf 1745097) (lf 15906726093) (lf 102264245534736)) (node (lf 3825541159) (lf 1062970472097464460) (lf 138554908754132) (lf 133052584837166))) (node (node (lf 109961364447366) (lf 92487031319405306755432466) (lf 122610379350227) (lf 3309867)) (node (lf 10403111059) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3309923)) (node (lf 6241361947) (lf 1646665) (lf 8855513644349823500462) (lf 105563317338136)) (node (lf 102816082649227) (lf 5302198289) (lf 136905574121688) (lf 12482797626))) (node (node (lf 13624369291) (lf 31339772796967) (lf 12839492372788570325020) (lf 3309881)) (node (lf 3691192343) (lf 68723839311901) (lf 136355080093896) (lf 3375473)) (node (lf 237593) (lf 58829174317131) (lf 1990771) (lf 10469531676)) (node (lf 1433647) (lf 133055538430163) (lf 139104664527037) (lf 131954281152576))) (node (node (lf 5301723143) (lf 100617260679318) (lf 14967070927) (lf 3293509)) (node (lf 119309428007049) (lf 4362575929) (lf 131407411962027) (lf 3375485)) (node (lf 56628003282983) (lf 981897982156300426) (lf 2007157) (lf 15435874339)) (node (lf 1071953480082833550) (lf 16443482325) (lf 3187075) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 5570617367) (lf 3293443)) (node (lf 113809185431687) (lf 35737953558569) (lf 1818840) (lf 3457359)) (node (lf 972878684850667656) (lf 106115490054320) (lf 1071985919098699946) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 630859) (lf 68727329415221) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 1080969475564880016) (lf 14564270233) (lf 3277089)) (node (lf 96766755176584) (lf 105565532897432) (lf 57731273482311) (lf 3440987)) (node (lf 120407060603027) (lf 6912811079) (lf 1135039063399416012) (lf 126453501706256)) (node (lf 32438747488267) (lf 43435743043599) (lf 66528306077753) (lf 12214362166))) (node (node (lf 2885902347) (lf 102266796662930) (lf 120410684874907) (lf 3244337)) (node (lf 14161436819) (lf 103366643826858) (lf 66527500755017) (lf 3457383)) (node (lf 846763051944411276) (lf 860233) (lf 7584194609) (lf 126454038577176)) (node (lf 1450155) (lf 1513271052548505616) (lf 70926889558125) (lf 128655343566906))) (node (node (lf 10537279629) (lf 1396146674501828630) (lf 121510733389981) (lf 3506491)) (node (lf 100615582834835) (lf 106115557187741) (lf 59930564976683) (lf 3506547)) (node (lf 532497) (lf 99739700883462732043010058) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 1360113478899417102) (lf 7852433491) (lf 139104060407996) (lf 14630469699)))) (node (node (node (node (lf 1543626759) (lf 136354072559706) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 188021991850006) (lf 3482023)) (node (lf 927820697673220230) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 6107144219) (lf 12953518256) (lf 68726792478797) (lf 3506559)) (node (lf 127005875364007) (lf 7315628109) (lf 112434676543674628493180980) (lf 11677491246))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 1794139) (lf 3260709)) (node (lf 5570224147) (lf 1531963) (lf 1612345848116297766) (lf 3178845)) (node (lf 120409073868939) (lf 98531217785703672605851654) (lf 16175194287) (lf 136349106503696)) (node (lf 10994736881380117200906) (lf 999912930287337614) (lf 13872528070710125199416) (lf 126456051843126))) (node (node (lf 10403029131) (lf 3825639475) (lf 999919527894007962) (lf 3359031)) (node (lf 116558434312338) (lf 102816283967642) (lf 108807751488355205353373736) (lf 3359083)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 132507192074417) (lf 136349643374616)) (node (lf 1548465) (lf 7718264915) (lf 68727329235005) (lf 138550948364346))) (node (node (lf 25839664226311) (lf 101717107957911) (lf 16980353229) (lf 3350935)) (node (lf 1253401) (lf 139100906021021) (lf 1630362445917274154) (lf 3342709)) (node (lf 319523) (lf 129207314784459) (lf 134706483585203) (lf 138548935098396)) (node (lf 97318524510351) (lf 14564368595) (lf 8658067577) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 16174686383) (lf 8120901705) (lf 3522823)) (node (lf 1187857) (lf 66524816023577) (lf 15705358563) (lf 3408215)) (node (lf 6107127827) (lf 811075) (lf 16175177963) (lf 9663963152)) (node (lf 126455515504774) (lf 15906611405) (lf 139104664576213) (lf 126455514972206))) (node (node (node (lf 110510650499207) (lf 136355683172466) (lf 110510650499207) (lf 110510650499207)) (lf 63225878437907) (lf 1558296054712647706) (lf 3211559)) (node (lf 10403094675) (lf 1414163272303001642) (lf 131407143526567) (lf 3514795)) (node (lf 981886983751221386) (lf 113263121064070) (lf 16040911055) (lf 95667712540696)) (node (lf 12550758539) (lf 7583948877) (lf 136905641238713) (lf 136351656640566))) (node (node (lf 11476787339) (lf 7852204085) (lf 68725718605853) (lf 3506487)) (node (lf 3691192343) (lf 68723570860085) (lf 136905372803273) (lf 3506539)) (node (lf 188431) (lf 1044953874296258696) (lf 132507124990128) (lf 100066027552796)) (node (lf 1941693) (lf 133605361361107) (lf 14020102025498824769596) (lf 12885729344))) (node (node (lf 3154239499) (lf 101167352135830) (lf 9298154428528259072156) (lf 3178821)) (node (lf 119309428007063) (lf 16980091037) (lf 130307900334283) (lf 3449251)) (node (lf 1315106070263562274) (lf 129206509461643) (lf 134156727763122) (lf 12885426211)) (node (lf 1071953480082866342) (lf 14832836821) (lf 8658034753) (lf 13825253454)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 12953460881) (lf 16711885013) (lf 3473695)) (node (lf 79724123619464) (lf 106115288719513) (lf 860261) (lf 3539287)) (node (lf 50031738707987) (lf 1745101) (lf 139104396091597) (lf 105562780467216)) (node (lf 3825606697) (lf 1695823) (lf 138555110105300) (lf 136351119769646))) (node (node (lf 1138699) (lf 102816619585683) (lf 121510733439179) (lf 3408175)) (node (lf 12013723795) (lf 103916399648939) (lf 1071984270166769830) (lf 3342691)) (node (lf 51131384569883) (lf 598087) (lf 1974385) (lf 10201096216)) (node (lf 129205167055019) (lf 7583948817) (lf 136905574121656) (lf 113262180548666))) (node (node (lf 13624500363) (lf 31339772796951) (lf 14832853205) (lf 3359035)) (node (lf 188435) (lf 68723570810909) (lf 136355549880520) (lf 3457393)) (node (lf 237585) (lf 58829979623499) (lf 64329148424243) (lf 113260167282716)) (node (lf 26941189349415) (lf 119860996235410) (lf 139104664395965) (lf 133053792796736))) (node (node (lf 5301985295) (lf 1515577) (lf 14967087321) (lf 3342661)) (node (lf 828746454143238280) (lf 4362575921) (lf 1071986469458690250) (lf 3391869)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 68727597867123) (lf 15704342563)) (node (lf 1071952929991475342) (lf 14832803989) (lf 3195139) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e105820f0f19 0x83c38c82090e3d 0xc4418b84ac841f 0x5bc0ba84ae907b) (w 0x210603881e6907f 0x1902360c7070d81 0x2241d948438dee 0x19ce3098672908b)) (q (w 0x1bd2423c10b0591 0x125425c46f58dee 0x212e26285ac9093 0x2136403811d0f89) (w 0x185630a87050bd1 0x1c12427c7070de5 0x1c1c32f48518e0e 0x19f435a86308cbf))) (q (q (w 0x1b1a429c31902ee 0x215e25988558c1e 0x17a4428c8510de5 0x193a42dc84b10b3) (w 0xdcc224464f909e 0x217619183ac909f 0x188a42fc0550765 0x6fc0ff48618c26)) (q (w 0x21960c081e490c7 0x219e074818d04f5 0xb2a434c0270769 0x904163486b8216) (w 0x21be38785e890db 0x9da438c3230769 0x5e413e487381ce 0x21de0d481e690eb)))) (q (q (q (w 0x2a43cc191097d 0x1be4324487b848a 0x19260bb823b0c52 0x175243ec2d50605) (w 0x21fe2f7858b05ae 0x220610284cd0a99 0x145c0fd80590a05 0x211a441c1b5042e)) (q (w 0x7342f1488585a2 0x118c3f148878392 0x144c2a948898faa 0x223623c84849117) (w 0x1ac433cc6f10cf1 0x12ea358c45b0632 0x1f6429584d1031e 0x1f843ee878d0f4a))) (q (q (w 0x1f8c17387ce911f 0x224e21384869123 0x224417a82ef0f75 0x225621484869123) (w 0x9aa44bc6e10d0d 0x1adc34442b5856a 0x183630686529133 0x199a351c7070d45)) (q (w 0x1c04330489b8c22 0x1aaa44ec61b0cc3 0x1a8c37e489b9136 0x22860e7830e913f) (w 0x182c33f48a38616 0x229e38585e8914b 0xc84454c46f0909 0x22ae24384270842))))) (q (q (q (q (w 0x11ac19048ad88f6 0x74c18648af88de 0x22ce17985e71163 0x190a45ac4631119) (w 0x22e60f488b78c1e 0x4ce09a80090265 0x4d63e9853b0f19 0x121245dc6110cad)) (q (w 0x1bdc34c48bd88c6 0x1a52460c61d117f 0x1872461c6f30e0e 0x1b8438648c58c1a) (w 0x190e2f48643118f 0x184c32248c983d2 0x232e34f81e90c8b 0x7ea466c8bf0d09))) (q (q (w 0x84c18648cf8366 0x63c13e48d185e6 0x235638086fe91a7 0x9da308c6110c41) (w 0x181432548d78546 0xc62302c62f047a 0x182c31948d98cee 0x1540ff460b82ee)) (q (w 0x236e2c985c08c67 0xb9418481c7058d 0xb2402d82c691bb 0x23860df850291bf) (w 0x1942471c53b0bd9 0x239613582b90cc2 0x17b2473c4950a01 0x1c0435248e988f6)))) (q (q (q (w 0x1f82476c69711d7 0x16f2477c5f30bde 0x17e43f048f18b26 0x22bc24248f38bea) (w 0x23de42a869a91eb 0xc32329c8430ca5 0x23e617988438442 0x23ee3a885f10e95)) (q (w 0x5161ff814501a1 0x12141d683910641 0x51605a814491fb 0x1122342c6f70d09) (w 0x14e425f437586ea 0x63c0ff48ff831e 0x208c1e788069203 0xb54169876e9207))) (q (q (w 0x1f541e787de920b 0x1d5416e87a0920f 0x242e26284b09213 0x17ac0de86330595) (w 0x243629185528c67 0x243e3e2810d0ec9 0x9da387c6b70e1d 0x1562488c0e7047e)) (q (w 0x183c36f491386a2 0x7240eb85028dbf 0x1b3e38386ce922b 0x156248bc3350769) (w 0x6a415d49198986 0x1bdc372491b85b2 0x201a48ec6630dcb 0x1bf248fc7ab0302)))))) (q (q (q (q (q (w 0x1c0432849218d9e 0x16ca492c6e31247 0x194c0f549278de6 0x24a637c85fa8ca7) (w 0x24ae0bb80030c52 0x1c04371492d8356 0x24c64928266925f 0x1b0a499c5090aa5)) (q (w 0x1f6a371c6e30e02 0x13aa49ac82d0516 0x17ec001493786b2 0x15fc2b345fb8bfa) (w 0x9a432785b28bfb 0x24e6380863e8c9f 0x24ee144828b0e9d 0x24f63e681a90f3d))) (q (q (w 0x24fe3c4828b0f19 0x175a309c6130cd1 0x60425946698afe 0x197e32f86fc9283) (w 0x141a307c60f0ca9 0x141a4a1c05b00ba 0x249a4a2c05700b2 0xfe42cd4927898a)) (q (w 0x252637086d4928f 0x252e0e481cf03f5 0xae2307c60f0d8d 0x6a4277494d8466) (w 0x254638086d0929f 0x1b424a9c613056d 0x130c25646d19272 0x1a0e37c86829273)))) (q (q (q (w 0xd9e18c83670cee 0x29a4aac57f1005 0xba42f2495786a6 0x1e6c103872a92b3) (w 0x256e0ee8209040f 0x1762103c20f040d 0xfbc240495d8a16 0x258614887e092bf)) (q (w 0x12024b1c5e70fc5 0xc844b2c3ef07e2 0x25a61df87dc92cf 0x12024b5c6f70d89) (w 0x1184190496d88c2 0x25c6230844892df 0x1f824b9c3f70641 0x25d62be857f0b7a))) (q (q (w 0x1f744bbc3bf0e3d 0x25ee26e855292f3 0xc824bec52d0bd9 0x248c352497f884a) (w 0x26060d487ba9247 0xc824c1c5030fb5 0x16742de498587e2 0x25be22f896e930f)) (q (w 0x15fc4c4c41b0b61 0x263624687da9317 0x183c134498f8fb2 0x136c2de460f8962) (w 0x264e4a484ee9323 0xeb2254c4a90a99 0x22dc0f349958a5a 0x26660cb827c932f))))) (q (q (q (q (w 0x19da4cdc201061d 0x19de18c80031252 0x24a629c8535092d 0x267611582311255) (w 0x11da4cfc5df0b3d 0xc2a4d0c2e905ce 0xefc40549a38556 0x90413e49a58e46)) (q (w 0xc7c2168486934f 0x90416749a98636 0x26b617282ca9357 0x17824d7c2d10bcd) (w 0xd4424349b187f2 0x26d61a583369367 0x112c4dbc3fd0ae5 0xdcc1d649b987ae))) (q (q (w 0x118c2f249bb8a66 0x18163028176937b 0x112a473c53111cd 0x15ea4dfc44f0722) (w 0x21442d849c18482 0x270e2bf88518bd2 0x10d44e2c8eb0e11 0x248c13349c78bd2)) (q (w 0x248e1e78233086e 0x27261ad83630ced 0xdfa4e5c4950ae5 0x2736225844900ba) (w 0x16b24e7c1d70bc1 0x13aa4e8c4c30afa 0x11ec4ca49d38a16 0x8c1a7803c932b)))) (q (q (q (w 0x275626885588047 0x19e434749d78bd6 0x121233cc3c50632 0xf2c33b468f8bd6) (w 0x103420480df13b3 0x27661e889d893b7 0x277621384210641 0x25fa48cc2011231)) (q (w 0x43c21c497f883e 0x74c2a949df86c2 0x1b8435449e18ab2 0xd8427884350daa) (w 0x278e0d9800a8dab 0x57c39949e58322 0x7401e49e78e26 0x217a4f4c0a70146))) (q (q (w 0x1adc373485f80ba 0x13fa4f5c6ab0ac6 0x9042ba49ed8a32 0x27c628d859e93df) (w 0x15ec0ca826d0b86 0xd341ef84bb0ae6 0x140419b89b5063a 0x137a4f9c4950bd6)) (q (w 0x27de2ca89f58a2e 0xfbc13685c113e9 0xc844fb85730aea 0xf7c4f8857293eb) (w 0x6544fa831d09aa 0x12542f584b90982 0xddc1bc837113e6 0x12542f585070a02))))))) (q (q (q (q (q (q (w 0x70c12343778012 0x2424a83770af6 0x27ce114857693e3 0x99c45dc8bb0d39) (w 0x40c1ff848893eb 0x245445849f98842 0x27ca458c2a90bd6 0x195c2d882670afa)) (q (w 0x1a7438386b70de6 0xca420d840d0d2a 0xa444f8879701ae 0x1e2a34ac7890e6e) (w 0x22c44fc49f38592 0x27e646282669163 0x22c24fdc5130f41 0x1a542d0800901da))) (q (q (w 0x145c4c840ed8f22 0x16fc13f82668d2b 0x195c36484ad0986 0x1e24206869d0d6e) (w 0x37439b48b18452 0x104419488b10846 0x15cc2bb848b0d2a 0x22c63cb87890b2a)) (q (w 0x17d42f789fb0f35 0x22c43cf80ed13f7 0xec2076c9f10f22 0x11ec07648b180da) (w 0x27241c5843881db 0x105c1e889f193b2 0x56c206840f00fa 0x27fe0e189aa93fb)))) (q (q (q (w 0x1a52500c1bb06ed 0xc7c501c59512fe 0x12b2503ca01140b 0x1af424989c9098e) (w 0xc1d486070d6a 0xca407180df02ae 0x1b1434389fd1413 0x1b8431186a50d32)) (q (w 0x1c3433a87010dee 0x47438887090e16 0x1e7c23c87930bd2 0x11ec3c88329140e) (w 0x1dc43c789ff0f16 0xf8c270855d0f2a 0x3b45008797007e 0xec62f583b093fb))) (q (q (w 0x24541634a0b80aa 0x283e2f58241141b 0x1034508c4110911 0x1a7437b86c51412) (w 0x11b435b870b0d12 0x1e4c099886f0bd2 0x281c3cf8479141e 0x16c50587910652)) (q (w 0x1dc43c7833913fa 0xf8c270855d0f2a 0x3b45008797007e 0x27ec501879e807f) (w 0xc7c500803f01db 0x27f638485e8807f 0x1d52500c6ff0e02 0x115c1688a03829e))))) (q (q (q (q (w 0x1bf4503c5d30baa 0x27ec2f487050e0e 0x10041fe879f0f42 0x15cc2be85950b2e) (w 0x14c02e84f70f26 0xfe284803f06f2 0x125434a831f12fd 0x1a72504c5950ae6)) (q (w 0x1034387c5e90e1e 0x15ec27c82ce9417 0x105c4f84a0f90f6 0x1034207807900fa) (w 0x188c352869902b6 0x1c2c33a87010dee 0x39408e87110e12 0xca423c87930bd2))) (q (q (w 0x283c3c5847b0f22 0xf8c3ca87710f1e 0x1e5c3cf800b0152 0x174c22a89d88c47) (w 0x1bf403c807d082e 0x1c1c0ad840d081e 0x1adc38286210d3a 0x1e4c072886f0bd2)) (q (w 0x11ec3c8832908f2 0x15dc2be85970f42 0x1e5c311810b0186 0x14243ca87710f1e) (w 0x28243cf803f0016 0x188e0e685068c43 0xc7c07649f18bd6 0x106c34e840c81db)))) (q (q (q (w 0x39c43787370d6e 0x2c12180c901a6 0x282405e89989413 0x1e7c23d87910652) (w 0x90c2bb85950802 0x1e5c07686210f12 0xfc00589f1092a 0x11ec23c837c8c43)) (q (w 0xfe01f831f0c42 0x174a310c2ef0ea9 0xb9c18549f19402 0x1bfc38087089413) (w 0x90427c8a0c8dff 0x19fc18c4a0f9382 0x284e28b879a8cff 0x284a50ac0e51415))) (q (q (w 0x280a509c4ad098a 0x24540ec85d505b2 0x165c20083fd0f42 0x284a501c5090afa) (w 0x1b1450185730916 0x1c2c38386f70dfa 0x1e2c09b85e90e0a 0x280e0038005141e)) (q (w 0x1c6401a81d9013d 0x27241d4806d00e6 0x105c20d83d10e6e 0x1a2434e840d081e) (w 0x1e24072886f0d6e 0xca423c87931406 0x28143cf847b0f22 0xf8c3ca87710f1e)))))) (q (q (q (q (q (w 0x1e5c01f800d0bd6 0xc7c23d837c8d13 0xfc002868908f2 0x12e401784ba8d13) (w 0x27de24a857313ee 0xfc4fb80ed0d11 0x14cc2f6403f8bd6 0x17a446386c681db)) (q (w 0x1e6c2628689895a 0x15cc27985ec8d8f 0x1a7635b869c89e7 0x38c463c07d02b5) (w 0x17a437f85d893ef 0xfe41fe84808dff 0xfe01f84f31407 0xaf4279c6130e21))) (q (q (w 0x19d432c4a058bd2 0x17a413387110cb3 0x284e06e8291141f 0x1d5250bc2d90ea9) (w 0xfe42404a19821e 0xecc01483ac9437 0x287e16c82b8943b 0x1202510c27f061d)) (q (w 0x19641354a238822 0x289e4bf8990944b 0x28761d68a1d0671 0x9d413b802b032d) (w 0x28ae5088a149453 0x17a2516c11d1409 0x14741904a2f8e1a 0x264201fc03f1463)))) (q (q (q (w 0x28ce190897f07e6 0x121251ac8590b65 0x28de01f8967072e 0x122c51cc4c50959) (w 0x10444c885750f3e 0x1b1450384090afa 0x1c1c37b86fd0d32 0x2ec2f487050e16)) (q (w 0xf7c3d080c5018e 0xc7c28c83970736 0x1e6c01f83c90a12 0x1e4419484790f26) (w 0x281e3cb8a3708f6 0xc841f783f10911 0x28ca503c03f140e 0x17c43cf87a10a32))) (q (q (w 0xfc3cd8a0713f6 0x28ce3878408940f 0x27241d481590875 0x1a1c20780e301be) (w 0x1bdc37086a50d32 0x1c24385870d0e02 0x28cc20b85e90d0f 0x1e4419486950f3e)) (q (w 0x1e543b8878f08f6 0xfbc1f18a370792 0xc841eb879307e6 0x1e5c01f8a070a2a) (w 0x27ec34a879e8dc3 0xc841f783f30dc2 0x1a5601f8a070a2a 0x1b86260802d04f9))))) (q (q (q (q (w 0x28c2386c5310bd9 0x273c2f249fb87e6 0x281e0728266939f 0x125406389fb0ae9) (w 0xdf4002837693f7 0xf7c18f81cd0a0e 0x1254217847b13f6 0x28dc01f86950a62)) (q (w 0xdde23c8792807f 0xcda01fca37007e 0x12e434ac4bb005e 0x1302518c4c313f7) (w 0x137c25c4a37866a 0x28f626f89fa9477 0x9ea51fc4d10b79 0x164c2f04a418542))) (q (q (w 0x291608e82bc9487 0x290a523c2a304f5 0x29262f887a1115e 0x292e299836d1439) (w 0x10442434a4d8642 0x1e5c1948a15149f 0x25c61b7897094a3 0x46c21c4a538f26)) (q (w 0xf2c07189db1392 0x1a94204840d07a2 0x1bdc34c87090e02 0x1e3c1dd8a4f0e16) (w 0x1e6c1c287950ee2 0x29242f487970652 0x12124edc03f0f36 0xc844ed8a5588a2)))) (q (q (q (w 0xc845298a4d0f22 0x26442be85d293b7 0x285425684110a86 0x1b1438287070dfa) (w 0x294e2f4870b0dee 0x28aa52bc48b0959 0x1af42498a5308a2 0xeec18c867d0d6a)) (q (w 0x1bdc34c840f0796 0x138407285e90e16 0x36439b4a2b8652 0x10a452cc40d14a7) (w 0x47421c4a5b8822 0x27041ac878b14bb 0x12b252fc5eb09fe 0x174c52f848b0a86))) (q (q (w 0x1c1c37e87890652 0x1c2438086a50e0a 0x297e38586f70d8a 0x297c530c4510911) (w 0x1a6452d89910afa 0x28ac2f4870b0dee 0x1e3c23d87910652 0xe142ae87950ee2)) (q (w 0xfc3cd8a490642 0x276c1bb89db0f2e 0x1e842378a4293b7 0x276e190803f13b6) (w 0x15ca515c67d0631 0x212c256857d0916 0x1c1c37b86f30d8a 0x13142fa87050e16)))))))) (q (q (q (q (q (q (q (w 0x1c1e2cf85728e0b 0x1c162fa87050bd1 0x229431d4a5f8f3e 0xca434448a58632) (w 0x17d4526879114c7 0x1e5c3cd879f098a 0x276c2e287070916 0x299e42c85ac94cb)) (q (w 0x1e441948a2314bd 0x29943d08a4d115e 0x297e3cd89db0f2e 0x1ad435e84930d11) (w 0x105c20983190cfa 0x11ec3c883290e0a 0x15743ca87710f1e 0x13142fa838509c2))) (q (q (w 0x297c3cb879b0f3e 0x17b233ec32113b6 0x1c1633e86898a52 0x290c2f183911229) (w 0x14024edc5290b26 0x297e256848b038e 0x17a438586f70d8a 0x130c110878d0be6)) (q (w 0x1e442a985570652 0xfc4ed87a108f6 0x19f429483210f2e 0x18843c547058e0a) (w 0x25ea310c11d021e 0x19f4294803f0e0a 0x1c160e385568cfb 0x2642355c6b70d55)))) (q (q (q (w 0x165418f897f0d12 0x13cc2f446b78cfa 0x2646382850289e7 0x16f43c884c314c5) (w 0x122c18f897f08f6 0x1adc33e85950ae6 0x8842ab49db8f2e 0x298e2f585f30f1a)) (q (w 0x298c3d0846b1485 0x276c2ca831f144e 0x1ade33e803f0d6e 0x25ea4edc85b0f35) (w 0x1b1c3cb4a278a52 0x276e4ed879694c7 0x1b1a532ca030cf9 0x1e7c363c7970652))) (q (q (w 0x1e4429485730916 0x17b453286b70a66 0x13fc02f837c94cb 0x13cc15c4a698a02) (w 0x1e5c51c879a94d7 0x1a1634286c494db 0x165c537c46b0bc1 0x298a538c5ef0f42)) (q (w 0x25ec3cb87910652 0x11e423d8a690916 0x299418f85eb0f3e 0x19f435b879f14e2) (w 0xb44184467d807e 0x17a44e284368d6f 0x121a531c113138b 0x1782532c48507ee))))) (q (q (q (q (w 0x11e42404a71915e 0x29d602f837d14e7 0x29d453bc47b0901 0x15cc18f83f907fa) (w 0x29e62da848894eb 0xdb42f3870713f6 0x15cc53a83210722 0x125429884ff0392)) (q (w 0x19f601f867d11ce 0x259253ac4d10aa5 0x10da53dc67d0bd6 0x1c2438086a5021e) (w 0x9dc3c446a58bd2 0x1e442f58a508e03 0x31c4cc87890a66 0x29ec1ef80070182))) (q (q (w 0x276c3cf47098cfa 0x9dc015827494a3 0x25b42088a3294f7 0x1c241eb83210652) (w 0x17ac3cb867d0792 0x1e7a384c5330f22 0x1c244b6ca490bea 0x1c2601f85290f36)) (q (w 0x29a2519c0730e31 0x1c2401f857111d2 0xd242564a498cfa 0x1bdc34c86c50812) (w 0xca42f486870e16 0x122c4b3847b0f22 0xf8c1f98a490aea 0x1e543b8878f0642)))) (q (q (q (w 0x1e4c3cb867d0792 0x1a1e05c80d087c7 0x267a103c2f9040d 0x17d4425469987fa) (w 0x163e251858e8d8b 0x6ba1b4c31306d1 0x127c26741af82e2 0x16462518590899f)) (q (w 0x8f22c6c4a30b19 0x5cc11d423d82e6 0x8e60b982388477 0xf520c3c16f030d) (w 0x5bc0c543d5862a 0x6260b781888317 0x1242197c311065d 0x5d4247449182ea))) (q (q (w 0x124e0ba8492891f 0x213a1bac47d06e9 0x14bc44146f788fa 0x212e2fa88808e17) (w 0x1922427c47b090d 0x11b4240464982e6 0x220e0b8892c9103 0x2762496c3131391)) (q (w 0xc6c47e4967862a 0x181e303800291fb 0xa304c6090005 0x180400145ff8bfe) (w 0xe30180028c03 0x5da00dc6170035 0x18ac0bb46038c52 0x18a631681768c2f)))))) (q (q (q (q (q (w 0x5da315c62f02ed 0x19ec18c41778c62 0x17a638885e88633 0x1ae200dc6750035) (w 0x1be4340462d8df2 0x18c637c86348c5f 0x185a2ffc6fb0bfd 0x1bc430046178df6)) (q (w 0x18a637886288c03 0xa31ac6db0d75 0x1b6c31540038db6 0xc6636d83188c57) (w 0x181a33ac6b50d25 0x1ad451546078d6a 0x18ee337863a8cf7 0x1822336c66f0cd9))) (q (q (w 0xc5c24846098cde 0x123e18b848e8923 0x1242249c3170925 0x12742474491893a) (w 0x124e24e8492891f 0x12b2337c5f310f9 0x374207868191ee 0x1cdc3c483290916)) (q (w 0xa94150879114d2 0x16f42e08a770986 0x17bc2f9879f0f1a 0xfc41e4870907c6) (w 0x1e843cb83d707de 0x19f419083f314e2 0x11e42f643e3807e 0x1e7c4bd8a6c8d27)))) (q (q (q (w 0x12b420884c30b7a 0x229c45f896b0812 0xf2401f85750916 0x1ad63cb867d0e12) (w 0x19ea35cc7090bd9 0x1e2235dc4170826 0x5641d4427984f2 0x225c36dc43b081e)) (q (w 0x229c51788eb117e 0x13fc1ac86f193fa 0xf2401f86b50ad6 0xf7c06387930e12) (w 0xca433e83e3063e 0x1e5c35c847b0f22 0x1a6c42a8a5e8ad7 0x9f43c480e5081e))) (q (q (w 0x155c2a984c3032e 0xca42b5896d0f36 0x1e4400380c1018e 0xfc35c847b07be) (w 0xc7c3cb867d0792 0x1c24349870907c6 0x15ae06383de87c7 0x179a35ac70d07c5)) (q (w 0x9dc2db859f0392 0xcdc2ba84c1032a 0xf7c00380c1018e 0x27ec1be831f0722) (w 0x17c35a847b08f2 0x1254473853109fe 0xfe01f867d07c6 0x15ca1f1c113143d))))) (q (q (q (q (w 0x280c35ac03f092e 0xbec2d746b98642 0x1bcc2a685d505f7 0x27f430a86df11aa) (w 0x259435c46f9945e 0x286c2b946b98642 0x1c2601081968df7 0x1d54388c4710909)) (q (w 0x27f433083e310fb 0x259645487a091ef 0x125c2ba831f0ad5 0x1ad635a86b9007e) (w 0x11c421b81130ea9 0x23ac4fe499f88a2 0x27661b089c69393 0x15d2501c3970aad))) (q (q (w 0x287e2b983df018e 0x1c1a515c34510a5 0x1ae418f84971152 0xc9c4294a49807e) (w 0x10341e5819d0506 0x3742058a0f04d6 0x1a7432c82410f12 0x23dc43785e90f16)) (q (w 0x121c20884290e6e 0x1e3c3ca857b0452 0xe143cb84970ee2 0x1e8401f87930d72) (w 0x23de35a8a490b26 0x11442388a170bad 0x2926457859e942f 0x266600380c11331)))) (q (q (q (w 0xb3c52fc1c90591 0x292253ec0c514db 0x1ad42408a49863e 0x221421b4a7f8d72) (w 0x1bf447588858bae 0x1e4c540c61513fa 0x2a0e22887a10792 0x285c37e86a3133d)) (q (w 0xf243c98a830f16 0xacc277499f8f42 0x164c4cf8480942f 0x15bc2be86b914fe) (w 0x12124cfc6b511ee 0x292635c86b51492 0x102c06e89990f11 0xf7c39b886f0d3a))) (q (q (w 0x267c2088a490852 0xc7c47b83c90ade 0x259247bc6b50d72 0x259635c879f0bde) (w 0x121c4cfc5b91145 0x164c3d085f30f1a 0x181c326496592ca 0x1ad44b288f69493)) (q (w 0x23de0bc827a8d6b 0x1ae44b2c4610909 0x230c20546b58d6a 0x43415c46b98b62) (w 0x102a53fc2d31187 0x2a163878a8381b2 0xea2543c36b1439 0x147c4bd48cd919a))))))) (q (q (q (q (q (q (w 0xfc44db4a898f36 0x15d41f9857a936f 0x2a2e1fc848887e7 0x26dc37883c90ae6) (w 0x1d52546c32906c2 0x1e44228847113be 0x2a3e23c879308f6 0x1cda548ca7d07bd)) (q (w 0x3640bc879f148e 0x12c42d6878901a6 0xd141a38a15081a 0x15f403c807d12ce) (w 0x215434e85730752 0x21bc1e486f3112e 0xe143788615145e 0x1dc43ca8a8d0642))) (q (q (w 0x1e441948361092e 0x11e43c9879708f6 0x291e01f87990d6a 0x16543d085ef0f3d) (w 0xfbc2444a8d8b2e 0xc844db8a8d0ae6 0x2a4e523803f092e 0x28ce1d482251465)) (q (w 0x17cc44b85570f1a 0x25b43d086a90f36 0x17ac1cb88af151e 0x1e6423c879306c2) (w 0x11ec3c88329007e 0x291c54987970d6a 0x17d45448706952b 0x28ca544c31f0b42)))) (q (q (q (w 0x16d434d8559112e 0x1e6c3c6848914b6 0x164c3d085f10be6 0x125c2b98a890f3e) (w 0x11e43c983610bd6 0x1e44194803f0f32 0x2a4c3cb86b508f6 0x10ea519ca95148e)) (q (w 0x39408e840f11da 0x266453e87890f16 0x28cc1e483df018e 0xd841948a93063e) (w 0x11ec23c87910f26 0xfc3cc87970d6a 0x266629585ec8d6b 0x2524519c9d30f36))) (q (q (w 0xe02523c361145e 0x2a261da83ad00b2 0x1e44549c5370bd9 0x122c3d08a47152b) (w 0x11ac4db87990f26 0x28cc3d04a4788be 0x2524275850914de 0x286c1b0848b145e)) (q (w 0x1e641cf89cd0f26 0xfc35a8321148e 0x274c4a48a2e9467 0x2a5254bc7990f36) (w 0x291c37d86b51466 0x1bee01f86b50642 0x28ce53781d70bc9 0xc84523895f0df5))))) (q (q (q (q (w 0x274a37dc03f0d6a 0x227c21c49219242 0xb6422b81130bb2 0x291e2ca8a3e92bf) (w 0x2a6619583250ced 0x277a54dc2f10619 0x11b43aa8a9d9392 0x115c4ef4a9f88a2)) (q (w 0xc8454f84889543 0x11e43c9847b0f22 0x2a7e01f87990df6 0xae43d085d10871) (w 0x14243c58a6f023a 0x25443c484eb0482 0x27f4509866111d6 0x1cdc3cf848b0452))) (q (q (w 0x25fc1fc85730aee 0xd8454f83ef0842 0x11ec23c87910f26 0xfc3cc83210df6) (w 0x29be4e48a8e8df7 0x28c2547c4571539 0x29bc3cc4a318916 0xfc37d84870912)) (q (w 0x1e64547887c94df 0x2a7630486be90fb 0x235418582d10bb1 0x37450789fd04fe) (w 0x2a7e11482410f12 0x2a5401f887d0df5 0xc8c378487d8d6a 0x122c3838a3b0792)))) (q (q (q (w 0x1e641b085c5152e 0x27ec2458a96952b 0xe9452d4aa38b76 0x21bc308869d02b6) (w 0x474214873701b2 0x2a8c18582e70f16 0x1e64547875506c2 0x17ac23d8791152a)) (q (w 0xfc35a86fb063e 0x1e3252dc87d14de 0x1cdc52d8aa382ca 0x11ec3c88a950852) (w 0xc7c35a887d0bd6 0x296e537803f0df6 0x8a454ac3c90aed 0x167c08e82b90876))) (q (q (w 0x210c16882e70f16 0x2a964fe866111d6 0x89439b81630e31 0xd8455289d70852) (w 0x11ec3c88a8f0eaa 0x1bec18f85c514de 0x1e6435a8a5b10fa 0x5e425f4aa5807e)) (q (w 0x9a419184c3154f 0x24fc0728a150b66 0xc944b3493f8f12 0x2aae2cf85769553) (w 0x2a4621782411522 0x10ec11483c91555 0x1e2c08e82d50572 0x1bcc306893f1522)))))) (q (q (q (q (q (w 0x1854453866111d6 0x1e342e2879f13fa 0x2a460b28736927f 0x2a943c6893f0852) (w 0x21f423d879106c2 0x29bc2088a5b0a56 0x1e6437d831f0d6a 0x22a437d487d807e)) (q (w 0x214a454c87d0f42 0x132c15c83e5049e 0x1e2c21c843b0346 0xba431088510b5a) (w 0x29c42f3857d05a2 0xe143b8878f0f2a 0x19843cf836108de 0x185437989fd11d6))) (q (q (w 0x1e4437d887d0f42 0xfc3cc88a908f6 0x13ac2458a3c849f 0x1044127893f8a12) (w 0x25441b085eb0d6a 0x22a423d879113fa 0x93e3cd803f0f32 0x147c53889d10aa5)) (q (w 0x11bc2448411049e 0x1854379879f0bd6 0x1bec454887d0f42 0x132c1f28852849f) (w 0x10e421d82950526 0x15f431088510b5a 0x1e3c3ca8a710bce 0xd8423783850ee2)))) (q (q (q (w 0x1bcc4fe88eb0f3e 0x1bec43e87a10c2a 0x1e64454847b0f22 0x24fc127878d007e) (w 0xd842f586b50822 0x11ec3c889fd12a2 0x1e6c01f88a90f32 0x21f43d0846f0912)) (q (w 0x73c2ab403f8df6 0xfc28f824f8bce 0x1e8445485eb08de 0x1d5201fc6fb10fa) (w 0x2a8c310c2f502ba 0x179424484290e6e 0x1bec237803f0b26 0x1bfa01fc87d0f42))) (q (q (w 0x21f63cc879b0a16 0x9d2454c9c90871 0x13444f0493f896a 0x28f6285879a93a3) (w 0x223235bc27f0d6d 0xfc3c98a5b88c2 0x297c4d5403f8df6 0x291c3cf46fb8482)) (q (w 0x1e842f885ef0f36 0x291a52fc3f708d6 0x1e6c3cf8a47883e 0x1222537c5f10bde) (w 0x297c5194aa393ba 0xc8453787a1151a 0x1e7a52fc6b5007e 0x1e6c2f7852b13a2))))) (q (q (q (q (w 0xe5c457896d0f42 0x25b601f8a5f0d6a 0xbcc2f34a6f890a 0x1e843c6879b0a3e) (w 0x297c2f785f70bea 0x1222546c96d007e 0x188439b8aa58852 0x1e843c685930bca)) (q (w 0x25b401f85f10bf2 0x1cda310ca8d0f3e 0x1c64244842902c6 0x1e842f9878d044a) (w 0x13444eb85530a3e 0x2a343cf86210f36 0x297c35a8a6f0bd6 0x175a01fc96d007e))) (q (q (w 0x14242e946219402 0x25b644f84368e33 0x122c4ebc50914d1 0x1b9437e85630ba6) (w 0x297e21b86a70d46 0xc2a35cc0dd0d71 0xf3c3524a6f84fe 0x11b43aa84510d4b)) (q (w 0x1e74190845f0f26 0x1aac3644a8d807e 0xd8419484ad086a 0x28861008a20955b) (w 0xb64089896d0bad 0x188616c862092db 0x10d42b184e30ba5 0x145c2ab44e391aa)))) (q (q (q (w 0x2ac62af85d6955f 0x24bc559c2290acd 0x13fa540c9fd1502 0x28ec3cb4ab58c46) (w 0x2ae65468488956f 0x2a1255dc0270015 0x2afe39b8abd8822 0x24b235cc2910d71)) (q (w 0x19ec3664ac1864a 0x2b0e49785628d9b 0x28c62b18a310b59 0xfc3ce83cf1579) (w 0xc8455c84210e6e 0x2a7654e848e9573 0x102427589490d35 0xf3c1b08329091a))) (q (q (w 0xc8c1948ab6957b 0x15fc38689da956f 0x2ae44468792958b 0x115c4b64a8d951a) (w 0x2ae6288885292db 0xc32563c2d10615 0x3b2564c22105ca 0x16644e74acb88f6)) (q (w 0xdce1b98ab4959b 0x12b2567c57d0b81 0x210c51e4ad18652 0x242427f878d0f32) (w 0x174c2eb848b05a2 0x1a8c37286fd0ac6 0x43c2bf84370d4e 0x11c445787550f42))))))))) (q (q (q (q (q (q (q (q (w 0x2a3422883970722 0x1a8e01f879d079e 0x28f60878457086d 0x121c2f586a30911) (w 0x23ac4ef46a38f3e 0x1e4a569c9fd0f32 0x8a416446a38d46 0x1b943534ad58216)) (q (w 0x27ae4f5843495af 0xb9c56cc29f0615 0x53405b80ce95b7 0x2a043c54add82a2) (w 0x1d54228857f12da 0x2a3424283cf08e2 0x28c24b6c03f0f3a 0x276c45386e50dea))) (q (q (w 0x154c2618a6695bf 0x1e5a533c57f0a2a 0x1b9437a83291462 0x1e641b088a70de2) (w 0x17ac1e78adf14ce 0x10443c88a8d12da 0x1e7c01f879d0afe 0x22fc55b840892db)) (q (w 0x126c24288a70bd6 0x11bc01f85190a3e 0x166c2f04a31951a 0x1e741e78a3094cf) (w 0xfc18f8a67007e 0x25b43d08a8d08de 0x1a8c20887930f22 0x25b621885628d47)))) (q (q (q (w 0x10d2518c07d0ced 0xd6421a4ab78792 0x14c41e48adf89fe 0x26c2570c67d092a) (w 0x44c4f949b187ee 0x26c453349f38216 0x2b9608e843a95c7 0x29a2573c50b0ba5)) (q (w 0xd342a94ae98636 0x2126298884895d7 0x14c424a8ae915c1 0x8942ac4ae1885e) (w 0x2bb624a870695d3 0xcac206800f0751 0x2bc624a84fe95df 0x95c2c74af38a62))) (q (q (w 0x27822c7c5ad0b66 0x2bde2958af589a6 0x102420680af07a9 0x1ba4261858e815f) (w 0x1e5c248862d0972 0xcf418c46e98916 0x2bc1e486910cfa 0x1e743c787950812)) (q (w 0x102c1e48572815f 0x8a412f87008633 0x97e13f80d30ace 0xc3a348c6bd091d) (w 0xe5404f4701844a 0x222e294888a95f3 0x2bee1c7838909d5 0x19f212fc25f0815))))) (q (q (q (q (w 0x2b9a33ecaed063a 0x188c5784afd8afe 0x2bfe2988623892a 0x2c06260834d0975) (w 0xb22581c2e90595 0x29a2582c5770bbe 0x12545788b078722 0x2c2612582ce95e3)) (q (w 0x99a585c3511115 0x4a41654b0d8452 0xf82588c1c3161f 0x25c4589c44d018a) (w 0x11e418f846106de 0x11943108754962b 0x22343cf857f08a2 0x2c5e3d086218f3a))) (q (q (w 0x10442138a850e6d 0xca4071840e950b 0x10ec2478237125a 0x1b9447585630ace) (w 0x1af445389fd117e 0x297c22a84530cf6 0x1a8c18d833d023a 0x1e3c3ca84850bd6)) (q (w 0x15fc270839f0ee2 0x1e7c3c983cf0f42 0x10dc15885d694bf 0x1b9447588d50ace) (w 0x297c22888a713fa 0x15fc58b8793079e 0xac63cf87a10f3a 0xf3c52fc36115c9)))) (q (q (q (w 0x23ac3108793162f 0x1e74158879913fa 0x19ba158c78b0f42 0x154a310c20d052a) (w 0x23542ec85091366 0xb6423c852913fa 0x26cc4f04b19807e 0x8a427282b69367)) (q (w 0xca42648575095a 0x26cc2958797092e 0x162c2c4867f0c16 0x17642eb850f0afa) (w 0x27f4309896b11aa 0x2c643cc85e9114e 0x1e7c3b8878f0f2a 0x114423c803f067a))) (q (q (w 0x2234232875505b2 0x143e3c587a10562 0x1af4249870d0d8d 0x175c28885890cf6) (w 0x13844fe88d50bb2 0xb64287879b10fa 0x223422884650eaa 0x1e7c3c7879508f2)) (q (w 0xcf42ae878b0f42 0x29a2287c2b1007e 0x14a418d84950a2e 0x10442138a589367) (w 0xd8c4fb896694b3 0x27de21c843706b6 0x23ac52c848908a2 0x229c4fe8861117e)))))) (q (q (q (q (q (w 0x26cc3cb83290bd2 0xe7c3b88795023a 0x143c3c9833d0f16 0x1c1a4d9c2b1007e) (w 0xf2457b8b19892e 0x1e4c242845113b2 0xac401f831d0a1e 0x1c1a58dc9b30f32)) (q (w 0x125c21d8b1d8792 0x17ac4f084d3023a 0xd844fe88eb1636 0xc743c589b30f32) (w 0x143c3c982b1007e 0x19f41ac8ab69367 0xd6c35d4ab795fe 0x1c1c1e48409086a))) (q (q (w 0xca424584930d7a 0x138455b87970d8e 0x15743cf878f0f2a 0x1e4c158803f063a) (w 0x23ac45388bf0a1e 0x10e258dc9b313fa 0x21f41b0850b142e 0x1e2c3d08b1b0f32)) (q (w 0x2544475850f0f26 0x285e4d9879b13fa 0x19f41be800907bd 0x138424986c715fe) (w 0xc6c2ae879f073e 0x19ec35e89b3063a 0x11543c7879508a6 0x143c3c987a1142e)))) (q (q (q (w 0x19f6158803f067a 0x10ec50bc48b1639 0x1e6408e836113a6 0x27f447589510cfa) (w 0x143c3c989b30f36 0x1e2c158803f063a 0x114454042b18f42 0x104413f88508a1f)) (q (w 0x1e3433ec4870616 0x11942eb82d11212 0x1e742bf888d08a2 0x27f446a87a10f3e) (w 0xf3c52a89d89367 0x1a243cc89b30f26 0x11e435149b38f3a 0x2c6e071892c8d47))) (q (q (w 0x1a8c542850f0911 0x26cc23c8793079e 0x1e7c1cf879d0afe 0x1022287c2b10f42) (w 0xf2420449b38652 0x1e5c24b83290e0e 0x121c18e841115ee 0xfc34488a7117e)) (q (w 0x9045554a858a1e 0x10243c483c91557 0x45c58d4b1d942a 0x2c7e21b840f086a) (w 0x130c2d287190aa5 0xf24383848b095a 0x114458e8413163e 0x23ac46a8a590912))))) (q (q (q (q (w 0x229c4fe88bf12d6 0x1dc43ca87970652 0xc7415887a10f3e 0x17ac287803f067a) (w 0x2bd454284790f26 0x143c01f8a850bd6 0x2bf456287988a1f 0x121424384510822)) (q (w 0x27f446a87a10f36 0x2a160638a7c8e33 0x270a38cc7190f39 0x1b9445f841104be) (w 0x1c6212fc57f114e 0x1d5238cc79f0a1e 0xb442eb4ac582d6 0x19f64fe88d50cfa))) (q (q (w 0xb1c57ac1c70619 0x142c1688a9f163b 0x2a7e3cd879910fa 0x1e5c19483b7015d) (w 0x16242f68a9f0a62 0x1cdc562878d0cfa 0x1e7c2438411084e 0x229c45f82b10f42)) (q (w 0xfc2ae850f0f36 0x119421784510e32 0x18b424840af890a 0x1e641b08603152e) (w 0x13342c58797156e 0xa5c2d98851098a 0x1e5420884270e6e 0x1bd43d0879f0ee2)))) (q (q (q (w 0x1e6c4fe88eb114e 0x1e34243803f0aba 0x2b1642487968cfb 0x16cc39b84c5153e) (w 0x1044213834b06a2 0xfc45386f50f36 0xb9c185827f090e 0xac43d0879f0cfa)) (q (w 0x121423b84510a1e 0x1c6401f831b063a 0xc0a057c0af0f26 0x162455c8295041a) (w 0x19f62ec85d70b16 0xd844ec8a1713a5 0x141a38cc9fd12a2 0x1b1c1be848b0372))) (q (q (w 0x1c643cc8ab71622 0x12242138a90942f 0x1e34057839f0d46 0x15fc1e78a809523) (w 0x2a0450b879c9503 0x114423b867d05a2 0x1e3c3ca878d1522 0xac43d0879f0ee2)) (q (w 0x235447585e90ce6 0x17ac287879b13fa 0xc7418d84790f26 0xe7c05786a3067a) (w 0xf3c12f8488942f 0x274a12fc7930f42 0xf443cc848b125a 0x102c42484b90796))))))) (q (q (q (q (q (q (w 0xca419580d90f2e 0xd2c1a88a590e6e 0x1dc43ca8411084e 0x97c3ce8489067a) (w 0x229c45f87a10f3e 0x143c3cd89fd12a2 0x1e4c1cf86a30bd6 0x153212fc0af08f2)) (q (w 0x1b1c262848b13ae 0x1c643cc8ab70f2e 0x2a04186879d0402 0x285c12f84511342) (w 0x23ac15887a10f3e 0x1e6c51786df13fa 0x11e43c985eb0a1e 0x2bc351831d0636))) (q (q (w 0x51408440af873e 0xb2a0a2c30b020e 0x121a12fc2e50372 0x1a943c942b19616) (w 0x11cc23187550a1f 0x1e74057848508a2 0x1c6628f8a668d4b 0x3144ebc37f0899)) (q (w 0x285e4e683e10012 0x10442138a530815 0x11cc50c843694a7 0x1aac529848908a2) (w 0x2bc351886f0d3a 0x11e43c983cf073e 0x2b4a351c79d0d4a 0x11cc3aa84510562)))) (q (q (q (w 0xfc24284630f26 0x61a158c0af0d46 0xa6414880db0c76 0x16cc258840d0d7e) (w 0x1b1c26283290926 0x1e7c27088490f2e 0x25ac45f86a30aba 0x18ee3cd88a70dea)) (q (w 0x10e41db811112cd 0x1e641b089d915de 0xd2c1a887370c76 0x225c2438411084e) (w 0x27f451788bf11d6 0xcf43b88795114e 0x1e4c239875508a2 0x1a8c01f848508c6))) (q (q (w 0x446158879b015e 0x295a158c24104e9 0x13fc26187970656 0x144c4458ae1125a) (w 0x1e641e583d106b2 0x43c4ef84370872 0x1e5422884730eaa 0x17ac19e839f0ee2)) (q (w 0x1a9601f84790f26 0x14241b086e909d5 0x154c3cc83cb0652 0xd445858a5314b2) (w 0x1a9424484110696 0x25ac37a88eb12a2 0x1e7c45389fd117e 0x1e4c2f5855d0b8a))))) (q (q (q (q (w 0x1a8c01f811108f2 0x1e40ad46a5815e 0x14344b3811b0d8f 0x1ba4496879909d6) (w 0x101c194832b0c76 0x296439b83cb07a2 0x109c1a5835114a6 0x1e7c3b887950822)) (q (w 0xcf42ae80af0b8a 0x1e4c2f586a3007e 0x229c37a88bf08f2 0x21bc30889fd12a2) (w 0x18ee08886a50f36 0x11cc3aa810f13ed 0x184431d848908a2 0x1e544fe886f11d6))) (q (q (w 0xfc19e80af0ee2 0x44423c87930d46 0x42405a80d0815f 0x1a1c5824109820e) (w 0xb409883df0202 0xd5c19d8005000e 0x652088c31d0072 0x18ee25d84b9005e)) (q (w 0x2742351c24d04f9 0x14542a946a58a56 0xf4c06f840e8dd3 0x274626b83209117) (w 0x27ea4fbc4d50971 0xc8250cc4b90696 0xc3a529c42b0846 0x1e45184a57854a)))) (q (q (q (w 0x29661fe89869463 0x261a51fc4d1147e 0x261a540c31d09ae 0x2c4c2244a9189aa) (w 0x146c48a85e6953f 0x2b4e152830a956f 0x27b2582c2a50b85 0xbb42f349ed86de)) (q (w 0x30c1254b138a36 0x1262590c2c70596 0x11e42434b238a62 0x158a593c793164b) (w 0x24e2594c8a70dca 0x25fa595c329091a 0x2c9c3c98a5b94b6 0x145c2a94b2d815e))) (q (q (w 0x2cc611f827c965f 0x179a599c4c30961 0x2cde28d8b3585ee 0x144c29487050a01) (w 0x1aac5308ade9673 0x261c268849910de 0x2a04546831f0a2a 0x1e741e780af0a52)) (q (w 0xc7c5464adf965a 0xe5c2444b3b863a 0xeec1d08b1e967b 0xf3c21a87710f2a) (w 0x13fc24585630b0a 0x14c41e7843506b2 0x1aac5488a8d167a 0x1a7445386e514c2)))))) (q (q (q (q (q (w 0x2b7c3cd8b3b10de 0x1e7459680af0f42 0x16141dd892c8743 0x17ac2434a918ba6) (w 0x2a4428484ff163f 0x103c25880ab002a 0xe843cb84990652 0x298421b843506b2)) (q (w 0x1bf434e86ab12d6 0x130c30a886f114e 0x1e5456f89870f36 0x1e8459d80af0ee2) (w 0x2ae596879d079e 0x14021d0c4510901 0x15f42b181c90916 0x22bc28c85e70bc2))) (q (q (w 0x29a2548c531151a 0x158c28d8adf8916 0xc6c26a85bd0afa 0x14c445386e51522) (w 0x2ac057842f073e 0x2a46596879d079e 0x159c114826304f1 0x5e4069857d0b6e)) (q (w 0x221c1ac850484c7 0x98c2f08451086a 0x130c25883cf0a36 0x44c1ac843a84c7) (w 0x7243aa878b0a0a 0x146c2f38b371626 0x10dc4f9875484f3 0x9e422884730bbe)))) (q (q (q (w 0x16f42be85670452 0x1b942078263079e 0x229c34e86ab12d6 0x1e5c24c832910de) (w 0x1e7459683cf1522 0x1222055c0ab015e 0x29844ec4263915e 0x1e64596879d079e)) (q (w 0xf3c4d940ab8156 0xf3c2148abe84f3 0x1e7405580af13e7 0x1c3c13c40ab965a) (w 0x9040dc82c69523 0x2cb61ed857a957f 0x2cf629182230ab5 0x2b1259fc2410591))) (q (q (w 0x287a562c3230652 0x25ac19484ad0916 0x2cec2178b41914e 0xfc26a87970986) (w 0x109459380af0156 0x2c9e05780ab007e 0x122c3cc8b1f14d1 0x174c25685090a16)) (q (w 0x185445386fd12d6 0xc6c1cf842f0652 0x1e5c26187a1084a 0x2bc055803f09aa) (w 0x14125a1cb270afa 0x1e6412f81b90886 0x142c245878d0f16 0x12b448482d90a12))))) (q (q (q (q (w 0x1bf44b585d70ba6 0x1d541948615114e 0x1e4c23c848108ca 0x1094593857d1686) (w 0x13543cb84c30f42 0x97e05780ab007e 0x28a2221c2e50611 0x2b7c256478b8482)) (q (w 0x2b8424387970bd6 0x142c2a18799158a 0x1aac4b585d30a12 0x185443788a70dfa) (w 0x1e8418d839f0f26 0x109412f85bd0afa 0x2c9405780ab007e 0x2bc055803f084a))) (q (q (w 0x135c58f89e084bf 0xfc212825f0f36 0x298212fc0af0156 0x2ac01f80af084a) (w 0x1094243425f84be 0x2ac562c03f1213 0x11e45a04adf815e 0x13543cb84c31676)) (q (w 0x109412f85930b7a 0x2b7c05780ab007e 0x2be0a984368157 0x13b42c2804b06cd) (w 0xd2c50e425f8ba6 0xfbc37b4367875a 0x287624684ac8def 0xda256fc19b10a5)))) (q (q (q (w 0x16421b4c8d90d06 0x16462b1856904a6 0x155a341c51b0bc5 0x18ea570c5170446) (w 0xc82592c5c30546 0x142c12f4acd959a 0x2ac3c78795152e 0x27f44a886150dfa)) (q (w 0x97e1c3879b0f32 0x102c2048017065d 0xc8428c8a66964f 0x1bde1fb86f694cf) (w 0xb1a106c20d0c15 0xa841854b4185d2 0x2d161c889729687 0x12fa5a3c57d143d))) (q (q (w 0x1a7418c4b498986 0xc664ed886f0afa 0x287a5a5c12f13fd 0x135c4f04b4d8b6a) (w 0x292e18d8a4a969f 0x144c58589b10641 0x155c0eb830c9363 0xb3a5a9c22116a3)) (q (w 0xe444c24b55848a 0x2d5e3258238930b 0x1bb25acc4d50b79 0x11f42f646ed8cf6) (w 0x12e41a88a3a96b7 0x1b9e34e86e696bb 0x1c625afc57d0acd 0xcc44fb4719863e)))))))) (q (q (q (q (q (q (q (w 0x11f454949f78a6e 0x15f42c98a5096c3 0x2d8e19983b494a3 0x10225b2c3cf0815) (w 0x15fc4ed4b67879e 0x2ac474879096d3 0x249e30a892696d7 0x19da44dc89b0575)) (q (w 0x5c193858501aa 0xf3c5b385630816 0x1e5420884290e6e 0x2b7a5b6c7710f1e) (w 0x153412c8585067e 0x21f42e984ad095e 0x12044c384510986 0x1b7c1b2835f16da))) (q (q (w 0x1a744b586e511aa 0x229c4fe8a2f152e 0x1e543ce848d10de 0x2cec23d87710f1e) (w 0x1e6428585370f2e 0x2dac296879b0a66 0x2b143d080ab0f22 0x1e4c055879108f6)) (q (w 0x2bf44b68a968ee3 0x14b43cd848d0afe 0x235445386e50f26 0x1e5c3b8879f13fa) (w 0x1e4429987990a6e 0x1e565b587a10156 0x2cec2088b4713b5 0x14cc29b84970a5a)))) (q (q (q (w 0x1e7c055879116d6 0x121c3ca879d0ee2 0x1dc6055879108f6 0x1e564bf8461153d) (w 0x10443ca8b690f3d 0xd643b8847b1676 0x1e5c3ce848d152e 0x1e8429987990a6e)) (q (w 0x2ac3c88b6b0a5a 0x2a3419e825e8f2b 0x1e54240845108c2 0x11ec3ce848d152e) (w 0x14cc3cc85370f2e 0x2ac3c88b6b0a5a 0x97e3b8842f0f42 0x1e7c39b80d90631))) (q (q (w 0x125c2088425084e 0x2dac299852d0a6e 0x97c01f80ab0f22 0x2ac3c8847b090e) (w 0xc664578a6684bf 0x1e443b8c47b0909 0x11444e347958156 0xeb41e783590f2a)) (q (w 0x2cec23d83190696 0x27cc12f80ab0f22 0x11ec47a47958f3a 0x21f612f80ab0f22) (w 0xc6c4b6c34b1511 0x1e4423d879510fa 0x9d23cac7930156 0xa442b487890452))))) (q (q (q (q (w 0x21f42138737079e 0x12bc2d9817904fe 0x1b9437a848d098a 0x229c3cc879712d6) (w 0x1e7c3ca85330a6e 0x2ac3c8879b13e6 0x1e5620887930f3a 0x11ec43ec42511e9)) (q (w 0x271e055879104be 0x97c54688af0e31 0x2c2c54449c7938e 0x271c4edc31b0696) (w 0x1e4423d87950a5a 0x143a3cac25f0156 0x11cc3aa879d08a2 0x1e4423d87950902))) (q (q (w 0x2a22287c25f0156 0x2ac3c8847b1596 0x143c01f834b0636 0x125c5288a1e8f2b) (w 0x10443ca85330a6e 0x97c59d80ab0f22 0x2b2c3c847958a1e 0x1e5424349c78156)) (q (w 0x1e56055879108f6 0x287a4edc52d13b5 0x2bac24b89f38bb6 0x12044e38a890662) (w 0xc6c3ca852d13b6 0x2cec23d850f007e 0x22f412f80ab0f22 0x2ac3c8847b04be)))) (q (q (q (w 0x145455e87988157 0x17c43cd841112fe 0x97e28485ef0f3e 0x1782287c87d090d) (w 0x17244f545198a32 0xf3c55e848d0b8e 0x1044212803f0f3a 0x121c1b085ef0f3e)) (q (w 0x14ac29487970f32 0x171e05585f10f36 0x1e823cacac30d2d 0x27aa4e3c5c70a1e) (w 0x12341e78aad0b46 0x8842ad45a386c2 0x168c3ce8a1f0bb6 0x114423588af06a2))) (q (q (w 0x1e5c3cc8497090a 0x1e343cd852b0a52 0x271c3cf85f70bea 0x2ac2f685c70f42) (w 0x168e24387930f22 0x9a22e3c6130575 0x25f43cd49c78cb2 0x2ac3d085a30be2)) (q (w 0x154c2da85e093d7 0x21f44f54a518a3e 0x23d64ed88f490fb 0x21f43cf85f50f36) (w 0x213c4f585a30156 0x25944bf45a38b46 0x1e8243ec5ef0f3e 0x168c055887d117a)))))) (q (q (q (q (q (w 0x22cc3c645a3890e 0x17c42fc887d8f42 0x276e110830e92cb 0x28643cb49eb8b76) (w 0x154c374825f0936 0x1e442f9878d13d6 0x1e744b2879b12fe 0x17ac23f8425007e)) (q (w 0x1e8212fc0ab0b46 0x25943cd825f14a2 0x2ac2f5847f12fe 0x17dc43e425f8b46) (w 0x11fc12f879f0bde 0x168c1bb85a30156 0x2aa12fc5a308f6 0x74c2f1437792ca))) (q (q (w 0xc3418585b710fb 0x57439b496585e6 0x11cc3aa8965160a 0x17e43d0878d06ee) (w 0x97e12f80ab0be2 0x16721bbc2210ab1 0x1d562e0873787fa 0x1e842f98b530f19)) (q (w 0x1e6c2d185eb0156 0x1aac36d496584be 0x12b436488990d3a 0xf3c3cc8361091a) (w 0x1264194879d1672 0x134426b87970d6a 0x1e4c23d87910986 0x97c3cd896508f2)))) (q (q (q (w 0x14842a946b58b46 0x97c3cd89650d6a 0x1e8212fc5a30bd6 0x17dc3c685ef11f2) (w 0x97c3cf85f50f36 0xfe42ce40ab8156 0x168e1a884de84bf 0x1ad62c585891571)) (q (w 0x28ea364c113086d 0x30400546db892a 0x6f416547938056 0x1e6e1df87b28f2f) (w 0x1c6a3cfc1a503cd 0xa5c3db4965877e 0x29460df82ce93d7 0x1762533c4950a0d))) (q (q (w 0x133455c4a8d85b2 0x2c43244a978996 0x45408c8608953f 0x80e1018602955b) (w 0x2b0e08b811b0c0d 0x2b16238846d0641 0x22c256fc12b0595 0xfbc2b948b186b2)) (q (w 0x2140fe4aeb87f2 0x2cee0df82ca9673 0xf7a5b4c49515d5 0x71c0ff43ef87de) (w 0x1ba44bf4b6b83fa 0xca4466827896db 0x10ec4768408919b 0x14041c9837c96df))))) (q (q (q (q (w 0x1bb42c74b718a0e 0x2dce10f8a9a8ddb 0x27a5bac71113b9 0x2dc0a840238046) (w 0xd544f440b7829a 0x74c2f34b77814e 0xd441904b79839e 0x14c45b48b7b9432)) (q (w 0x30c1634b7d892a 0x7540a54b7f8596 0x25943d9414b8292 0x2e0629d83b492cb) (w 0xb6448d865f12b9 0x2e160bc84c09707 0x158a52cca590b79 0x249413446e38dc6))) (q (q (w 0x170c2be827f0ac6 0x14ec42f4b878b7a 0x2e2610b855690bf 0x15ea5c5c0bf0015) (w 0x6f45844b8d848e 0x2e460c68b6a971f 0x13025c9c18f04f5 0x14dc48b4b95832a)) (q (w 0x2e5e1a884be922f 0x60e0c1817d1255 0x159a495c20b0e39 0x24bc2b34b998466) (w 0x2e7632281e49737 0x16725cfc23304c9 0xa426045df8bbe 0xb42604ba1804e)))) (q (q (q (w 0xf841f8844c9747 0x2e9e20d86c4974b 0xada5b1c52d16c5 0x179a5d4c22b05ae) (w 0xcc44574bab8a4a 0xce61a58338975b 0x154a5d7c48d0ac9 0x11142f64bb189ae)) (q (w 0xbb42f1444589ea 0xe4c28344f58a36 0xefc38e43938a02 0x1c43904bb38f7e) (w 0x2ede0528bb580fe 0x23225dcc64303d5 0x39420548c98302 0x2bac52d8a1e9777))) (q (q (w 0x1efc086875e977b 0x1f240868768977f 0x14a428b85009783 0x1740a881309787) (w 0x7640eb85070596 0xfd41eb89b70a02 0x91c0dc83930642 0x2f162b98575018e)) (q (w 0x11162b98445143d 0x11125e3c5f91069 0x141c2808bc5063a 0x15cc06382470372) (w 0x2ef424344458aea 0x1f4a222c4450bd6 0x75c1654bbd8412 0x254c2f44bc58a02))))))) (q (q (q (q (q (w 0x2f2603f87d292a7 0x6625e5c1c903ed 0x2f360fd81f50a72 0x7ec0fb80551575) (w 0x6c455dc2cb16fe 0x178c1fe859a979f 0xefc3e94bd18bce 0x3a413e4bd38e3e)) (q (w 0x14bc5c44bd5831a 0x15d41f9859e97af 0x2f6e29781f697b3 0xc2154c26d0551) (w 0x2c0419b4bdd866a 0x2f8624a84c097bf 0x12ea5f1c3290fb1 0xbb45904be5892a))) (q (q (w 0x2fa61f883de97cf 0x6d45f5c51b0a01 0x2ecc3e44bed8a6a 0x2fbe29685589767) (w 0x2fc630586bf0921 0xdfe22789bf06fd 0x12fa4dfc53516e1 0x25543ff4bf38a62)) (q (w 0x1cc42bf872c97eb 0x14a4295849697ef 0x2fee2c985e297f3 0x259a5fec3290f51) (w 0x1d025ffc36306b6 0x6fc4df4c01877e 0x218e29a8862937f 0x1da254ac57d1529)))) (q (q (q (w 0xc7423b4c03877e 0x301e2428c058636 0x288a604cc050911 0xba41864a2388a2) (w 0x303623c83de9817 0x303e5d0819103f9 0x7f2608c08503e9 0x17ac609c0250056)) (q (w 0x305613d82751716 0x136a5e1c1b51785 0x305e2df85c106a2 0xfe418e84db0b85) (w 0x28aa60ccc170b3a 0x174c0cf82550716 0x28ae2f8854d0baa 0x17ac0e681d303ed))) (q (q (w 0x3076262854c9837 0xe40804c1f8412 0x308e1ac89149843 0x155c2ad852b09b9) (w 0x309e23d897c984b 0x112a614c3610871 0x1a142564c2b8256 0x1b8e37184ac8d0b)) (q (w 0x13b2616c5bb0b45 0xd2c4244c2f8352 0x1c1ef4c3186a2 0x106c35c4c33866e) (w 0x30d613d82468d73 0x1354580826d0b85 0x30e622885e6986f 0x211261dc05d026d))))) (q (q (q (q (w 0xec41d7484588f6 0x123442b8a2e875f 0x215e08988a88763 0x30f63e6841b0e75) (w 0x30fe3db841b0e71 0x1202620c3cf0d91 0xd844174c439112 0x240629c8900988b)) (q (w 0x311e10982f30611 0x93202bc05703ed 0x93613d8275017e 0x7f2624c5350bd9) (w 0x2774243405780ae 0x2d9437385689897 0x14e42f646e7879e 0x313e232888c989b))) (q (q (w 0x177a628c07f0f51 0x14d447045df87fa 0x29d62958a7491c3 0x19a2422c53b1089) (w 0x17c44ae46698bde 0x307e2fa8c1e92bb 0xda247ec31f11f9 0x14a45b643698626)) (q (w 0x2e0e2f88b8296db 0x270a42dc5f510b5 0x11ec52649c38bde 0x2a1e18d8a86949b) (w 0x2ae2374c5290dd1 0x127c54b4ab98942 0xdce2998372952f 0x60a35ac4a10d69)))) (q (q (q (w 0x14bc2f6418382de 0x1be62f786f898a7 0x24a088c1111809 0x25c2048c091000a) (w 0x11f44dd409388f2 0x23f623d88fc92e3 0x2e3a4ddc5f515f9 0x11f45434afd8012)) (q (w 0x2bc62988af0950f 0x1a5236dc5310db5 0x12ba34ac849092a 0x7340fb4b8f891a) (w 0x315e19484b098ab 0x124a62cc17903f9 0xca44134c5b8d7e 0x31542ab4c5d9006))) (q (q (w 0x3186012827a98bf 0x278a60bc18f182d 0x2c0426f49e38486 0xefc3fc4c638976) (w 0xefc3974c658e4e 0xa6a634c80118cf 0x121214dc6170cb6 0x72c051465b968a)) (q (w 0x131441d4c6b83f6 0x11ec4714c6d904e 0x31be16c866891c7 0x31c640f84c51059) (w 0x31062288c411111 0x1302639c2130fb1 0xd844c14bdf97be 0x98386b2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(13,130868802688602808906743815),(17,896299898462388364),(31,133604085973038),(43,1071953480082833547),(72,113261375783055),(73,129207314825421),(85,1425454),(87,1558296054712647703),(91,990895282651816076),(118,15772401871),(132,7969948304129068834952),(136,2709856361877761173736568870559492469167431825),(153,119859250954395),(154,1076465869292830766),(162,8154433764214355206280),(165,120956816408724),(187,1819509228529057826),(193,255045873673483133110011969546),(195,10846928735012546469894),(196,10847144907794660253702),(197,10847144912192706764806),(215,1342130966965346314),(257,117269494144196338226946082),(259,1080959577744744497),(262,123616834470152191827386402),(263,864786795631353905),(284,11289668611578937106450),(285,11289920813158069854226),(286,11289920815357093109778),(294,1089973376754573478),(295,1139543212849725660),(303,138554908754137),(305,16980312264),(316,12618090917005437370447),(333,247607352773361936419373989912),(340,1116998273120755879),(344,1094477526137757862),(346,93693927983656080322551830),(381,930969599633468175431185702961),(396,9335169527061300281544),(407,12027736546106405347334),(412,126458401448070),(435,8781686129060396785866),(436,262473514573395310948597170186),(441,129207784661199),(442,990912328639307915),(443,132507124957377),(447,70730351788228314701971594),(457,1071985919098724522),(464,14899937373),(471,113813011087502),(472,4722884455657577693222),(490,12470512453668838203410),(497,11585118278274758623261),(503,119861331779730),(505,133605831123122),(545,106115422945456),(546,9187577560622870315190),(583,194620672491619),(584,194621209362531),(585,194621209395299),(596,911162558709718156508953706535),(615,13282196226605859799080),(625,567652471836961082712777695863899983405138),(633,2580608),(634,139104597401787),(647,16980582622),(652,1139544861915709645),(693,119860996235443),(710,13724918087124272185396),(711,7627107077052457967525339046019156),(712,921139219441970303187357958226),(721,136355549880537),(739,1950091627960025114),(751,134706416558269),(756,3539072),(765,14351864145614343323654),(766,13651153631026661179442),(767,14499438098204019736582),(768,14647012050793696149510),(769,1747451634491129890),(770,282280554242613596177530372114),(771,14942159955973048975366),(772,15089733908562725388294),(773,1842027226665910306),(774,3449143),(775,31435871654542306642804758),(776,3514655),(777,3547451),(778,3383424),(779,1769969632627982370),(784,96718677800186443045756969),(785,1094505567107211466),(788,1787984031137464354),(789,1805998429646946338),(790,3187043),(791,3187015),(792,3186983),(793,8228094636420488282251),(794,3285347),(797,8781695141208057626798),(801,2482304),(802,3547439),(804,34458075451054643992657938),(807,316949223900419807795522879510),(809,1400645325454360590),(812,3547447),(813,122060354969800),(815,3121467),(816,3416379),(820,14020088512500852293692),(822,3350845),(823,11806479192865622130736),(825,3547457),(826,3318099),(827,2028448957264014187361744988487686),(828,30226244894692669781458960),(829,14942313105852063088706),(830,34714232180086052712446159812967899255549509206050),(831,15052993570294320398402),(832,1544791853705740358),(833,139104597401788),(834,1508763056686776390),(835,116560246309013),(836,16175161566),(839,1958108),(840,222108463186019),(841,1949915),(842,73451025250241279394693320),(844,136355885326525),(846,3514711),(849,8929061901822569136274),(850,16712081639),(853,3514715),(856,247616118703174372530829410332),(858,2535600817311215543840439949131810),(859,106114683740217),(860,4722911482201734832153),(861,14942407690241203339330),(864,3383655),(866,13872496542763753201752),(867,1288072925882269707),(868,12765561280206010277917),(870,13318999627365622546498),(871,3383659),(872,2973999),(874,32342381650910976496230442),(877,74962367014719950362837190),(879,3481969),(880,71939609680746622754275463),(881,35063091988392191936053318),(882,3449203),(883,4243192539750364233750),(884,132506923630797),(886,4192714342501109059612010883309064809450373186),(888,4722776355521014874182),(890,3449209),(891,1058466323519676623),(892,37783396497502685851615297),(893,133603213631642),(895,576529479028670524),(896,132504104665233),(898,132507124990123),(899,9298276039463033012434),(900,126455515504777),(901,132506923163787),(902,15772475614),(903,2809984),(904,14899847325),(908,9335169527061703000269),(923,138554908754141),(938,9298280542512569057464),(952,1802447),(965,8966153550553824026798),(969,116009685147786),(970,1544798451580813394),(971,846779546028163211),(973,1080963971429089297),(975,1360181098931675150),(1054,196819561537603),(1055,196819561537571),(1056,1360113478899417105),(1057,16174817468),(1058,113813010899089),(1059,103366643826715),(1060,1094503917638443206),(1061,13577348635934796931113),(1062,1035947773545725979),(1063,1769679),(1064,576527280542253112),(1065,247613398103517356856889901090),(1066,3481959),(1067,4722780864068108902429),(1068,3088512),(1069,544999334170386520),(1070,1071978770998050887),(1071,999912928475046027),(1072,3547423),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,828762948495417479),(1076,8781650092015765217415),(1077,103366643761179),(1078,1094478076094898346),(1079,3506304),(1080,1071978770997559367),(1081,828762948696744083),(1082,100617260548135),(1083,11142315338119512449038),(1084,8781695141206178521223),(1085,1094477525801844870),(1086,139104597016753),(1087,14020088512500382261301),(1088,122060287942813),(1089,2170465435547780508135207559380998),(1090,63145347976549744055532091523723911250),(1091,16980541611),(1092,995401079087382592),(1093,188024206442515),(1094,1802459),(1095,559606930624056423382736355374),(1096,851266649557827642),(1097,14899814553),(1098,16711925913),(1099,3481935),(1100,3514703),(1101,1562782060006162458),(1102,2580767),(1103,3121499),(1104,12953559224),(1105,1581240),(1106,10884029409635961733186),(1107,3440768),(1108,576511335945814042),(1109,16980361369),(1110,16980238489),(1111,16980353224),(1112,1071970524055822351),(1113,16980345025),(1114,2072795),(1115,3481903),(1116,1914056233065955342),(1117,2810167),(1118,16980361435),(1119,3449175),(1120,2810143),(1121,1414163272303001629),(1122,2547999),(1123,1288072925882269703),(1124,4722830383871055749134),(1125,1544761063621574670),(1126,34760417753075722844979214),(1127,1071953480082636939),(1128,16980123823),(1129,1040432131183337622),(1130,3416445),(1131,1121496924475826326),(1132,14315123807345938333762),(1133,1139547611231617208),(1134,106115422945458),(1135,103366643826827),(1136,1062978718233223343),(1137,1695919),(1138,18136064257745605194104854),(1139,1094504467595583658),(1140,1949903),(1141,3416411),(1142,2842967),(1143,136352327803005),(1144,1139547611231748312),(1145,136352327802993),(1146,9335137990867651600591),(1147,101167351906343),(1148,16980517057),(1149,1135039057694302232),(1150,130855776919750),(1151,1044962120432017583),(1152,1040432130981970062),(1153,1089997568291422291),(1154,1134992872366907451),(1155,1089990969476669504),(1156,16711925961),(1157,13208413754460270542886),(1158,132507124957389),(1159,1035930179346415643),(1160,842274297670213779),(1161,1085498366644265136),(1162,130857655943357),(1163,1040453573605965959),(1164,132507123916849),(1165,94905289007684416478355482),(1166,3039547),(1167,8486484158686758821927),(1168,14056981996249688064074),(1169,284754017687061764280986845206),(1170,3039543),(1171,4722911480553876947000),(1172,16040878255),(1173,6862837375892594237487),(1174,2028466290842674116885172300431366),(1175,3416435),(1176,1670866251771428886),(1177,132507124957293),(1178,9150639008432972570679),(1179,1630414672786972770),(1180,1612416766616289350),(1181,1116976274834137143),(1182,9150422825756194070571),(1183,8597223194669492920498),(1184,13208332681418425950255),(1185,1071985919098314891),(1186,1071985919098216587),(1187,136355885498585),(1188,3481963),(1189,130854568714382),(1190,11585073225236054728730),(1191,13355929156954310008879),(1192,3416427),(1193,576493741612089386),(1194,9298086821201158496334),(1195,977391631870337164),(1196,1139544860908855483),(1197,1080943079768596527),(1198,14020088508102268911676),(1199,38690238400125353480118301),(1200,9150449786876590481433),(1201,8707854100274663620672),(1202,1080963975791370294),(1203,247615513981974117185715519494),(1204,1080969468987310097),(1205,3449191),(1206,589330189051624739415415947465),(1207,14832853192),(1208,129207314800838),(1209,121510599164104),(1210,70125667395848190443806784),(1211,864770300876283968),(1212,1080969473349509184),(1213,9150670558927857172680),(1214,16175055055),(1215,16711885004),(1216,7084387452663326171179),(1217,589330792407513660247492878400),(1218,121510196502728),(1219,9298280542513307254996),(1220,13872528070710124806169),(1221,113643749973274493660364825),(1222,8633940980853356912704),(1223,8634112159971199967296),(1224,1085498367919612106),(1225,1914089222441615402),(1226,132505044336838),(1227,1914056233065988110),(1228,16175128798),(1229,12953518129),(1230,2028404386284037923460473700827142),(1231,136905641107649),(1232,66801195268999683409158331),(1233,1116998823077920920),(1234,1080983767000760399),(1235,1094477526070509718),(1236,136354341691544),(1237,1094477526070542490),(1238,106115422830746),(1239,139104060407869),(1240,1139543212648243404),(1241,1540287703315791951),(1242,119310837670022),(1243,133605831188693),(1244,8966135555399117086874),(1245,114852565094406983399596124),(1246,139104597270716),(1247,71032730812578761746538634),(1248,1094498968359362743),(1249,563016481593032760),(1250,576511335945879578),(1251,1950089428668301334),(1252,2842752),(1253,1099011915513651410),(1254,70730351792736862400528588),(1255,16980541660),(1256,1121528814004502732),(1257,13356005721448725102666),(1258,1121528814340202672),(1259,579423041886100374585972310154),(1260,4722848418613416312911),(1261,16174817464),(1262,14564294809),(1263,12765628834750780792861),(1264,16175186152),(1265,8965941876972687024262),(1266,1040427732666998930),(1267,85772108693528),(1268,900816692699078796),(1269,9150404751430072582169),(1270,9335124487216131956941),(1271,1099011914909311159),(1272,576529479565672540),(1273,76473524275722489475842260),(1274,1544765462205054998),(1275,1121523315976560841),(1276,1292563883072307222),(1277,8781695141208057823432),(1278,3408000),(1279,8966176068551893532811),(1280,3121280),(1281,1085498366912733360),(1282,576493191252230170),(1283,170428060852274),(1284,106115422945437),(1285,70374650331158),(1286,8781708636061403857066),(1287,576491542320398358),(1288,1802329),(1289,576527276448301081),(1290,70374650331191),(1291,599233709365916789913710870732),(1292,8781695141208057913550),(1293,134705074372821),(1294,13208386729564038815814),(1295,1099011914909565140),(1296,12952477745),(1297,14898929753),(1298,1950088878576943126),(1299,9150670557828278436040),(1300,1035929081647349934),(1301,34714767393885933500583382057903757640672481845282),(1302,576510784042319914),(1303,3473536),(1304,2028448958170856153064497570005007),(1305,139104597278933),(1306,576527279736946744),(1307,8781690634858375987335),(1308,13208413754460270772294),(1309,74962256325246109491986630),(1310,1558314196654506013),(1311,76171514204273961841959128),(1312,1121502422369616022),(1313,1139547611231781084),(1314,1414180314733232170),(1315,1121529914053157077),(1316,11326598117525976858630),(1317,1058472371169124557),(1318,1058472370498035912),(1319,1818713),(1320,1058448728716075162),(1321,136903761952921),(1322,1818717),(1323,136902151110809),(1324,9298280542513307295960),(1325,16711901401),(1326,1558296054712582203),(1327,12765628834200420999227),(1328,1769565),(1329,4722780864068645773341),(1330,1818837),(1331,8966189605742276329642),(1332,71939794188743398680805580),(1333,576493741612089370),(1334,12550815898),(1335,12953550905),(1336,139104597409992),(1337,14765744344),(1338,136905372827879),(1339,14765719759),(1340,136905641238748),(1341,101167352135815),(1342,116011027546259),(1343,1414166021082071069),(1344,9298280542513911234761),(1345,188022394601497),(1346,14161502355),(1347,1071983169849909453),(1348,71939720343215909902057670),(1349,16443474133),(1350,114852675792881974466011165),(1351,4722929491653046165533),(1352,4722884453457749278799),(1353,15503966415),(1354,133602609111123),(1355,2535600816102142132265419658395682),(1356,2028448958170856148560897942634506),(1357,12953452701),(1358,262474119589653374185372729350),(1359,34458075451054643992657947),(1360,12765709907790410670109),(1361,14765621401),(1362,16711909529),(1363,1071984270166769703),(1364,2028466290540442666484564878245894),(1365,76171477315273469722058935),(1366,15089733922307694616582),(1367,132507124981936),(1368,940873120095320660024565923891),(1369,1666430276203339858),(1370,130857656139978),(1371,1139541563380826314),(1372,2535581007851665260734022372622370),(1373,8781496958631842013354),(1374,34760602292582301121052751),(1375,1094503914685292727),(1376,2028466290842674116884622544617478),(1377,14942272563556993163270),(1378,14832697501),(1379,12953518141),(1380,16174817467),(1381,1925327),(1382,1139547609688015048),(1383,136903694680181),(1384,1612345848116297807),(1385,136902151209113),(1386,103366642786331),(1387,3039579),(1388,106115490046105),(1389,869297544701911193),(1390,8117522258917835604108),(1391,986391685037899933),(1392,132507124981905),(1393,9335169527061367455961),(1394,1558295504352788539),(1395,114852675792886373922201692),(1396,1085498367650832529),(1397,133605831155925),(1398,76171477315286115515269330),(1399,12619077197076688879623),(1400,73450951463264434129682638),(1401,1094504467595583690),(1402,12953551019),(1403,16175128777),(1404,923349533773119624),(1405,1630361895557636173),(1406,8929066404873044705419),(1407,133606435250378),(1408,1071983720075436198),(1409,1139516821147566234),(1410,1121523865061171353),(1411,589330793994185923643232075979),(1412,8929066404872709161106),(1413,1139543212648243401),(1414,1396214294534086678),(1415,846779545692643467),(1416,1058449279075721355),(1417,139103993299131),(1418,133056679338189),(1419,12765664871794136965179),(1420,76171477315285565692346578),(1421,2028466290842674116885172300472338),(1422,106115490078898),(1423,1958104),(1424,1089974476467519658),(1425,133056947904739),(1426,616566079210716153310124294297),(1427,103375185313602399072010312),(1428,576524531696156754),(1429,13208918158718316372047),(1430,1094498968963268755),(1431,132507124981992),(1432,842273746773524627),(1433,1612416766616059942),(1434,139104060407965),(1435,139103993299101),(1436,8781442908838572466311),(1437,1058449279075868826),(1438,132506722082961),(1439,1094478076094898330),(1440,1139516821147631786),(1441,136902151209143),(1442,121510599155912),(1443,1094498968896438389),(1444,1071983718196101225),(1445,8966176086144348250251),(1446,75264598438093461590319316),(1447,136905372844233),(1448,132507124637872),(1449,16175186113),(1450,1094477525197996179),(1451,14757656497436332810258),(1452,1121530463137759433),(1453,15973703887),(1454,74962256325246109492125894),(1455,1666466560019677234),(1456,15503941839),(1457,8892330556458223648903),(1458,1540294300586934294),(1459,1540294300586934342),(1460,1094503917571219669),(1461,130853629116558),(1462,1121528814138884313),(1463,3357703783267290365978),(1464,71939757254718455763255434),(1465,12953297041),(1466,122060354592921),(1467,1049435480402305164),(1468,16980345009),(1469,71939609680765316733976780),(1470,8966176092743431471308),(1471,103366643761299),(1472,999912930018713742),(1473,309519165923766777377276010522),(1474,1071983720075411495),(1475,5050894460773731803735194545209366),(1476,132507124990127),(1477,98416425255046),(1478,8966135548799832473746),(1479,13208386729564038815782),(1480,1071957328373334151),(1481,1040432681274695830),(1482,71939609680754869359984774),(1483,8781690629910171271334),(1484,13651113095329265180727),(1485,1878064824006098994),(1486,1950085030084952102),(1487,11437499272096421175334),(1488,1071983720074961031),(1489,8781690634855624401031),(1490,73148203427458122538762386),(1491,13872496542763753201689),(1492,11585118260682304167978),(1493,139102986543292),(1494,1139537714150498503),(1495,13651113095330943262770),(1496,1121528814340243657),(1497,1080977172750008378),(1498,113259361722383),(1499,7600851269977205235727),(1500,576486593645559822),(1501,188022394601527),(1502,7600923311624432263215),(1503,927843788289327131),(1504,1080966175620202523),(1505,132506923581615),(1506,8781708649255543324826),(1507,1135039056150757441),(1508,927847080649941007),(1509,1071960626975596710),(1510,6715407572583371096198),(1511,1071960077957988527),(1512,1139547061408858300),(1513,927847086019190848),(1514,824256600088977543),(1515,16175169711),(1516,1135043461848514738),(1517,1085464278964977830),(1518,69823103782471361639809159),(1519,8781690634858308878470),(1520,8966189605742276296870),(1521,1035933472713662528),(1522,8966189605742343676070),(1523,1139543759182545066),(1524,121510666330258),(1525,1139541563380875434),(1526,139103993348271),(1527,132506722099376),(1528,34458149445222360280268834),(1529,1058473471284658342),(1530,9298248997517256466510),(1531,9298248963432396005392),(1532,16175194339),(1533,1139547611231781052),(1534,927841585709244470),(1535,247615513981987629636415406086),(1536,927825093705531409),(1537,1080949677777715217),(1538,1135028616763613340),(1539,1135029166519427228),(1540,1135026967361953948),(1541,139101174456496),(1542,122609775304850),(1543,8781690634856295686279),(1544,6494042137350181625991),(1545,1071953480082710663),(1546,67404403669590202182320266),(1547,75264635363083714307678375),(1548,9298280542513844240568),(1549,130307094601894),(1550,111225898316026438285582384),(1551,111225640025577860217970735),(1552,7969898747490334834833),(1553,130857655836747),(1554,1117025214578360496),(1555,1974479),(1556,12765628834750780792858),(1557,8191345281055680061597),(1558,131957033476281),(1559,13355929156955920621615),(1560,1094503917571219657),(1561,8043735295270669844679),(1562,6863017556168821358738),(1563,616566079173800141666003640499),(1564,139104060145757),(1565,981896331680506002),(1566,1116994972370542650),(1567,1116992773347287094),(1568,856721307421125092376572289053),(1569,8191327251807991447616),(1570,9298212923638247186507),(1571,139101174431919),(1572,15772401839),(1573,14899839129),(1574,15503966383),(1575,1794205),(1576,927841582420713487),(1577,16175055023),(1578,1071987015254663334),(1579,1612345848116142118),(1580,1071953480082636839),(1581,224308023345251),(1582,1135033563760001095),(1583,1085498363892588710),(1584,828762947891355783),(1585,9150666055327894225062),(1586,1035941173657477222),(1587,1116971880479072335),(1588,1117005966950203505),(1589,1071953480082661518),(1590,9298276032309361516649),(1591,114852565094406981989916701),(1592,9150639029324163661929),(1593,1035925232819159104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176263ac3610875 0x13c263bc5d70d6a 0x14842ab4c7986c2 0x31f623c8c4c98f7) (w 0x175a63fc0bd0261 0x1132640ca3d113e 0x9b41634c8388f2 0x321e05e82c8990b)) (q (w 0x2f62644c5290aad 0x14842f34c8b8482 0x323e1e78562991b 0x2ae2648c1cd058d) (w 0x32140fa4c938786 0xefc3ff4c8580aa 0x84c2214c958e5a 0x20d42bf8830992f))) (q (q (w 0x1db422b880e9933 0x32761df87149937 0x1eda64fc97f0901 0x1740984ca18afe) (w 0x2d92651cb7f0596 0x123451c4ca581b2 0x32a626285ae994f 0x32ae0df85351575)) (q (w 0x1132656c0c50af5 0xbac1654caf8256 0x140c59185049963 0x32ce05e82ce9647) (w 0x904158802b04ed 0x32de470849a996b 0xb1a65cc3b70cfd 0x106c5b24cbb85a2)))) (q (q (q (w 0x32fe22083de997b 0x3182660c4730261 0x9042ce4c61804e 0x33160c681fe9987) (w 0x2f42663c5350a0d 0x74c2804cc983a6 0x33360c782749997 0x333e2f78a010cd1)) (q (w 0x2a5621b8a950bad 0x21bc30a86ab0dfa 0x16fc12f85c299a3 0x106c06e864e99a7) (w 0x14dc474464f8522 0x335e119826699ab 0x336643788990751 0x2dfa66dca850aed))) (q (q (w 0x6043d44cdd8362 0x4343b04cdf8ff2 0x338e179830a99c3 0x16fa672c10d0ecd) (w 0x1b342674ce78b26 0x1b3608e8ce0899f 0x156c2db84d714e1 0x178a670cce3060a)) (q (w 0x2c7c2a94ce98b6e 0x338467485e30b72 0x176c2444ce199c6 0x338428f897f0b7a) (w 0x33a426b826299d3 0x98e670851f12fe 0x3386268852b0c75 0x183a674c0750ffd))))) (q (q (q (q (w 0x6a43d8460f8302 0x36439c4ceb8f46 0x2e742f44ced81ca 0x1edc0c08824973b) (w 0x33c629584ba99df 0x28ba679c38b0ced 0x1fc1d44cf58be2 0x9a267cc32919ef)) (q (w 0x6e45f54cfb81ca 0x33f6118826a97d7 0x128c0ce825702ed 0x340603b860699ff) (w 0x1f725ccc3cf1731 0x1f6a107c95b041e 0x20ca4adc82f0cde 0x30ba681c5f90bee))) (q (q (w 0x241234d058a16 0x34260b287469a0f 0x3202685c2190619 0x320616e84570be6) (w 0xc32686c2410aed 0x226c21c4d0f843e 0x34460c78c1a9137 0x344e0ec81d30145)) (q (w 0x53268ac17918c5 0xb6c3054d1788a2 0x64c074827a9a33 0x34762ae824c9a37) (w 0x347e2bf858b17e1 0x62a690c9b90641 0x348e0f281e70022 0xa1614782850c15)))) (q (q (q (w 0x2972692c1250015 0x169c2ea4d2786b2 0x17342a64d298a9a 0x21c48b4d2b8b5e) (w 0x34be0e081fa9a5b 0x2f7a698c94909d9 0x6340fe4d339742 0x34de08c85fa9a6b)) (q (w 0x170269cc5150aad 0x34c467a4d3b8852 0x171c2f44d3d8a16 0x34fe4bf84868b8f) (w 0x14d46a0c5171711 0x351603380a69a87 0x7ec0ccc0270331 0x2dd44274d4797b6))) (q (q (w 0x10445304b7588f6 0x352e3888c4a9a93 0x213a6a6c411109d 0xfcc1ef4d4f8852) (w 0x5e413543f38af6 0x176427384389aa3 0x23544758a9489cf 0x354e4a5830c952b)) (q (w 0x12126aac17903e9 0x24a45ec4d5788ca 0x356e26985589ab3 0x51a0fcc1a503f1) (w 0x6b415d4d5d83a2 0x357e2398484835b 0x17926b0c4790895 0x8cc5354d638b26)))))) (q (q (q (q (q (w 0x359e1cb83209acb 0x156a489c5571226 0x47415c4b7796ee 0x2fbe1128bee9ad3) (w 0x35ae0f5815904d5 0x180c69bc1151a6d 0x2ea46b5817f02f6 0x184c32c8645140a)) (q (w 0x244c2424ba98bd2 0x35b61128d6b94ca 0x11ec427871112fd 0x35c6230897e9adf) (w 0x69c0bf817b1339 0x35ce1108aae933b 0x11844ee4d758a52 0x335a6bcc4851aef))) (q (q (w 0x6a44a94a6f94de 0x35ee2308d3e92a7 0x11c469f4d7d911a 0x144c6444d7f890a) (w 0x123c2c185649b03 0x7a26c1c6bd02ee 0x1ec6804d858402 0x361e24886bd1a03)) (q (w 0x213a563c27f158d 0x11ec2968d6b9ad6 0x362e1fb89129b13 0x125a6c6c4730911) (w 0x11ac50f897f16b2 0x26f428d8525115e 0x164c1798bfb1ac6 0x2d6623d850e937b)))) (q (q (q (w 0x12f65f9849b0979 0x140a5f9c36114b9 0x27426c7c1c703a6 0x27462ab85590a46) (w 0x28a6c8c1a9056d 0x304c5c54d9380ce 0x63c5c9827500ae 0x305602b8c149827)) (q (w 0x170a6cac48d0ad1 0x10ae15184d50856 0x365e4fe895109e1 0x244c2434d99891a) (w 0xe844ae491394ca 0x366e2288a5c8743 0x17dc26282fb1839 0x253e1b0894e85f7))) (q (q (w 0x12124a3c9470901 0x86c51449139226 0x343a6cec2a109a2 0xa2c3ab4d9f85e6) (w 0x368e1e785fc9b43 0x305211eca490479 0x6f45874a49831a 0x36960948cb0961f)) (q (w 0x48e30086190245 0x75c30cc1cd0595 0x36a60c78bde9b4f 0x36ae1888315081d) (w 0x5e40f081fd0155 0x8f20f0c20100da 0x250211ec1730162 0x15c422249418652))))) (q (q (q (q (w 0xa44da4dad8ade 0x110c0e389ac9b5f 0x36c61fe8cc28887 0x6c46d9c21503f5) (w 0x24ec4f587389b6b 0x24ec4b0873c93d7 0x48e3bd81229277 0x1cba46fc2ed11bd)) (q (w 0xbb4648496180e2 0x60419483b09923 0x36e617686189b6f 0x1c6a6ddc2ed1919) (w 0x1c7a6dec72f0516 0x2f426dfc7d300ea 0xbb416482411b72 0x37061048bc89b73))) (q (q (w 0x4c26e1c4010d0d 0x43c4054dc580aa 0x17ac2ab4dc78ed2 0x372e1148a6a9b93) (w 0x16b2646c2f71919 0x9ea6e6c4a3093e 0x79a6e7c17904fe 0x3943d54dd18566)) (q (w 0x375608b86769ba7 0x364a3cfc79f0595 0x6dc1654d938446 0x21c0c98bdc9baf) (w 0x34925eec03501d2 0x1c0984dd98252 0x6e42804ddb800a 0x1a1a6eec5eb1b4e)))) (q (q (q (w 0xfee08380ff07f6 0x1a1e097812d0015 0x29a6ebc2eb1bad 0xbac03382cb038e) (w 0xb24588887a9bbf 0x9ec01083fa9bc3 0x4da1fdc0e914f6 0x52209bc005000e)) (q (w 0x2dc61d4de380d2 0x30c4394de5873a 0xbdc23a8baa90e7 0x24f649e882c88eb) (w 0x379e0b8816f03d5 0x2b82318c6310315 0xbfc3cf4ae18bd6 0x194c135479f85a2))) (q (q (w 0x9dc07383f28ca7 0x6e428b81da9bd3 0x330c2e04deb80ce 0x37966f2814c9bdb) (w 0x2dc2699c5eb1a65 0xe6404f4b718bd6 0x37c60c9800a9bdf 0x17ac69c4df3892e)) (q (w 0x37d60c08c569a73 0x37de1fb83ff0201 0x170a6fcc3290965 0x142c3fe4dfb9272) (w 0x36843b64dfd8ff6 0x1ea414588009b43 0x108c06681029bff 0x205c3f68852819b))))))) (q (q (q (q (q (q (w 0x73c63d44238f02 0x17ac0e485009c03 0x2246448875a9c07 0x292702c5eb17d5) (w 0xf3433b4d859b0a 0x1eec0d48a2c8cef 0x2912516c2290482 0x2bc5b24a458352)) (q (w 0xd9421d40af879e 0xba418543658236 0x38260c08b8e9c0f 0x21da705c2e50591) (w 0x98c4164e0d976a 0x20b2707c82f1052 0x384640f88291952 0x246a709c07f19bd))) (q (q (w 0x20ec3b6891b821a 0x2540514e158f9a 0x386600380091c2f 0x386e3e481a91051) (w 0x1efa70ec07f03cd 0x24ac3e44e1f80fe 0x25400e80a69257 0x75448a80a300b2)) (q (w 0x388e1df87309c43 0xc2a712c2e70619 0x39c0054e2785ca 0x35ca714c27714f6) (w 0x3945864d738bd6 0x38ae1728d0e961b 0xa7c716c2f10615 0x38c619488209c5f)))) (q (q (q (w 0x38ce4178ae11069 0x1d4471ac15d0edd 0x38e66fe88029c6f 0x38ee4018dfd0bb1) (w 0xd641b086230fb5 0x5341ff80ce8c47 0x2a6c3b34e3d828e 0x390601289a69c7f)) (q (w 0x20426aec2f11ab9 0x20b2721c7cf023a 0x6a44174e159c2a 0xbcc3414e458f9e) (w 0x30e628d8c388d07 0x391e1748af510d9 0x34f45ce848b1a29 0x43c3e04d158352))) (q (q (w 0x13cc70a4e498eb2 0x3856017819689e7 0x20c44148c99175d 0x393628589f09c97) (w 0x1922727c95d1015 0xbc44214e5184a2 0x1cbc03a88009ca7 0x33a6674872c9cab)) (q (w 0x33fa107c1dd041d 0x14c45334cff82de 0x375e0948dd694cf 0x29226adc52b1ab5) (w 0x14c434a4a498bd6 0x321e05f8c868d2b 0x3072609c5391825 0x17ac60a4c1d8bea))))) (q (q (q (q (w 0x37ae1118dea982b 0x347a519c46b1465 0x91466d4d1f82ea 0x26760b9899c848b) (w 0x155a091c7e70245 0x37343764cdb8a5a 0x19f62fc867c8ddb 0x28ca6f5c2eb1bd5)) (q (w 0x128c68f4a338b2e 0x274611189d09a3f 0x208272bc3af0a79 0x275a725c8331c96) (w 0xdfc1f083f1063e 0x162414c8c9293af 0x16b42d9854d0b16 0x23ac49784e28533))) (q (q (w 0x324e20d875089c7 0x39663898c010e95 0x6a470d820b0e51 0x121c532842c9cb7) (w 0x333c51189c2885b 0x1f341e78a629447 0x2142531c80f1936 0x298c41d4c9b8836)) (q (w 0xd442164a638eda 0x39760eb84870ab6 0x1cbc72fc1630e9d 0x398e0b187509cc3) (w 0x58c3a64e659386 0x10444288bf71cca 0x3984185827f090e 0x1d0a732c30d043e)))) (q (q (q (w 0x1daa733c72302c6 0x1c52734c74d02ba 0x115c3998e6b82c6 0x39847338e69199e) (w 0xb947324e6d9c6e 0x1cc40af876e9cdf 0x1cb40af876a9ce3 0x39bc1728ad89ce7)) (q (w 0x39d652789c29cdf 0x39d473bce630e61 0x39e60b1872c9ceb 0xbc47364e7b8e9a) (w 0x288a736ce6505a2 0x2dcc1878e3704fe 0x298a73ec2d1043e 0x39a2531ce7d05e2))) (q (q (w 0x39947368a6305e2 0xa7c4514a639cde 0x1da2531ca631ccb 0xb9c56f4e6d82ba) (w 0xc2c13f8e7495bf 0x39d64508e6f9cc2 0x9fc51182f11c6d 0x398473782d11cea)) (q (w 0x288c73e8d0e9447 0x5745b9876c9a1f 0x288e5118d0f0e9e 0x1d340ae8d570ed5) (w 0x312a511ca631446 0x298c687c48508c2 0x5747354a239446 0x73c5a149e793ce)))))) (q (q (q (q (q (w 0x3986150830f14c7 0xca44034e6b9446 0x1d2a737c40d16ca 0x39f63958e7582c6) (w 0x11ac73fc59b10f9 0xbcc735830d090a 0xbcc5a14e819cd6 0x21b2735ce6b1d02)) (q (w 0x14dc68a4e81838e 0xe1c18b88a49a2b 0x6a468284ef1a46 0x25b421648a58a16) (w 0xf04429496d890e 0x162c2c484cd0996 0x1c744c482991a47 0x1ef43ba87c9187a))) (q (q (w 0x1cec3e687cf0f86 0xa6630a86f30dba 0x131426585891149 0x21446e68c6d099a) (w 0x254430a86f3146a 0x293c51788b713fa 0x142c2548d04914b 0x2e74452883b104a)) (q (w 0x254430a86dd0352 0x106c49344a993fa 0x12a44168749103e 0x21fc24e8bf08953) (w 0x22962858d051096 0x1b7445280710e61 0x27f44a886150dfa 0x28bc45b8877094a)))) (q (q (q (w 0x2fc60d48b9d02de 0x2fc441d8d151ca9 0x2fc651788b710ee 0x106c4c48d231469) (w 0x1dfc3f58749102a 0x2fc4416882f0e52 0x1854379825b0952 0x319214cc2991cfa)) (q (w 0x1c4a5f8ca35098a 0x106c5f84c019802 0x108a5f8cc691802 0x13242c585890772) (w 0x1ff420d8a3510a2 0x20d43a5872b1042 0x10b419e8bf11066 0x87c14c870d01da))) (q (q (w 0xa7c74082010aba 0x39ac186830b04fe 0x25b64d4896c8773 0x20a21dcc8430771) (w 0x31da600c7c912a6 0x319619e848508a2 0x1cea634c1cf0771 0x1d6414f8c7782ba)) (q (w 0x31a418782e505e2 0x5cc4524d158772 0x31944f448a592a6 0x1d2420d8a35099a) (w 0x1b74452877f0fd6 0x27f44a886150dfa 0xa6427984a9094a 0x75413f855d04b6))))) (q (q (q (q (w 0xb9468a82f11c6e 0x31a4187829f1cd6 0xaea14cc3b905a2 0xbc414c8e1b1782) (w 0x34544fe866105a2 0x192214cc3b905ca 0x341443f80b1093a 0x142c4a981a90576)) (q (w 0x19ec22c8a8c8953 0x28d40bb84cb152e 0x262420d858b0b12 0x1fac40a8e3f0e92) (w 0x1bf437984a90efe 0x27f44a886610c2a 0xb9417884f28953 0xaec1298a9e89e7))) (q (q (w 0x39143a8898912a6 0x13cc254881d105e 0xb442ae825b040a 0x1854379829f04fe) (w 0xc3c17289fd0cc2 0x1922254ce6b0772 0x162c0588a350342 0x1d2c4c482bb0836)) (q (w 0x20d440b8e1b1802 0x198414c84a91066 0x345430a89fd0de6 0x9fc168855d04b6) (w 0x31a418782e5053e 0x27a20d0ce6b0772 0x2fc414cc48712ae 0xc3c14f827f03aa)))) (q (q (q (w 0x1c3407683b918d2 0x75414c44a98342 0xf541b1885689e7 0x36c33a84590bf6) (w 0x5dc301842301aa 0x162c2c4840d0812 0x214445f84c9098e 0xca44538769146a)) (q (w 0x20843fe82f10836 0x1e0440b87c90e96 0x12a441988350fda 0xb940d0870d01da) (w 0x31a4187827f053e 0x3561dc8e6b0aba 0x397206dc8a10771 0xee406d829f060a))) (q (q (w 0x106c3a440d581aa 0x1f3464d873a81b7 0xc3443e857d04fe 0xc2c14f8e6b1c8e) (w 0x21444b041a181aa 0x384443b884f0822 0x185451786f3116e 0x9fc0ee853d043e)) (q (w 0xc3443e857d0402 0x68406a830b0bda 0x28bc45b8e0c8773 0x20b406d885087ab) (w 0xee4549821f07aa 0xc2c14f827f0342 0xc3443e857d0402 0x68606a82f301aa)))))))) (q (q (q (q (q (q (q (w 0x20043fc8ba70e81 0x319c41943b98ffa 0xf544c48e5887ab 0x15f430a86f30772) (w 0x9fc14f821f0d06 0x1c34076830b061a 0x35417980d50342 0x2a06ac0d511f2)) (q (w 0x14e463141a1847e 0xc5ab43b9831e 0x108e20d874687ab 0x30f420d82d90e65) (w 0x35462980aa88b3 0x131e29a85008953 0x1caa264c0d50155 0x57c393467582be))) (q (q (w 0x356405546838eca 0xe8243fc5ed0482 0x36c649841108b2 0x295454643a1924e) (w 0x1f34416876d0a16 0x2296109830e88b3 0x2aa4abc2131535 0x2a3606a8961914a)) (q (w 0x5a40ea82990e4d 0x31cc3a38765061a 0x312417c84590742 0x21fc05586150dfa) (w 0x2a3413f8a2301aa 0x20ec1d0882688b3 0x185437e8c4908b2 0x288c06a887f0156)))) (q (q (q (w 0x1d2a1d0ca8d04fe 0x255c1d084599cda 0xc321d0c0d50156 0x84c0c785391796) (w 0xe8414f88a490ff 0x12a406a80ab10fe 0x1d3c0ae876c81ab 0x1c9c0b187468743)) (q (w 0x21fe0d282ba8953 0x28aa452c1b503f5 0x58c3954a239572 0x230e16c88c29457) (w 0x20aa546cc770eb1 0x246e3b587cb1236 0x31ba2c3c5870471 0x35b42434a9388ae))) (q (q (w 0x18dc000818a953f 0x60b986170c92 0x424e84a1185d 0xaec0f582510336) (w 0x60d48877148a 0x187c3308951116e 0x1d620c5c11d0c36 0x87c4f3419b82ba)) (q (w 0xb440d282b6948b 0x132446880d496af 0xc347238cc881ab 0x20469744c985d2) (w 0x7946e081ea974f 0x2f2e0cb89a69783 0x2cc25f8c3fd0aed 0xbb41654b31832e))))) (q (q (q (q (w 0x319609a85ec9803 0xb22600c1b71801 0x21c45b74c698342 0x112a438c3b306b2) (w 0x31d43e9446988d2 0x2cb25b7c7db0faa 0x14d45d34b2d8486 0x31be19487fe974f)) (q (w 0x31ce0b981750ad1 0x1f6a63bc3cf1b29 0x324e3ec87df0762 0x2d942068c6f1045) (w 0x326e14b898898df 0x1f4a3cbc79718d1 0x30c6564d1597c6 0x348e04483b4995b))) (q (q (w 0x33e21e9c3d30ced 0xdac4bf467786c2 0x64c29b8a3686d7 0x34be0b28740946f) (w 0xeba6acc1b103fd 0x6f41674d6d888e 0x370669583029b2b 0x1532227cba5089d)) (q (w 0xde42244ba58412 0x24744a64449939a 0x273624686e2923b 0x32ee0d28cbb0ba9) (w 0x26dc38389851569 0x20245c187c0930b 0x383620d87409707 0x292708c497136d)))) (q (q (q (w 0x257271fc09f03a2 0x134450c4e4785ba 0xfc41fe85789cab 0x3966155830e8af3) (w 0x40272ec2910e95 0x144c53440d181a2 0x2a7618b8a9c9cd7 0x20d2736c93b0f49)) (q (w 0x204273ec5f50bde 0x3a0641788031852 0x20221bdc39106f5 0xefc3894e4f9c9e) (w 0xa443a44e838e96 0x3a1e5da80aa9d0b 0x3a262f785f11065 0x3a2e0b381610e29))) (q (q (w 0x1cc2746c11d086d 0x87438f4e8f80e6 0x3a4e4e48c289d23 0x1d6c74ac15d0e79) (w 0x3a660b287329d2f 0xd8408982d91135 0x30a4159895c9d37 0x252435586fd09de)) (q (w 0x17c467a886f0c2a 0x393a159c3610a16 0x202a727c7d505aa 0x372c6684bf397e6) (w 0x2ee60c08bb89b97 0x289a74ec9c91d19 0x363c5014e9f872e 0x44c6e54ea18722)))))) (q (q (q (q (q (w 0x227c6144ea385b2 0x17cc3ee489f92ba 0x39f441d4ea58be2 0x3a660b08e989d4f) (w 0x274a5f9cbf31051 0x5ac3b74ea986c2 0x1f4c0b387209d57 0x1f4c2fb88009d5b)) (q (w 0x203c2fb87d49d5f 0x23cc68187dc9d63 0x340e10e81fc91e7 0xc0a6adc21d1ab5) (w 0x17d43fe4eb38412 0x17d44144eb59002 0x17d44054eb7905a 0x17d44104eb9901e))) (q (q (w 0x17d46334ebb904a 0x20ec2fb87e298cf 0x3a6474b48ef91de 0x1dbc0b087e29d2f) (w 0x3a9e7448ea69d7b 0x1d7c75fc15d0e81 0x1dbc4ef882e9d83 0xa444934ec39006)) (q (w 0x20043a087f90f52 0x3b1e0ae87429d8b 0x1c7c1b080750751 0x1f52764c7d30fb6) (w 0x1d7a765c8110be6 0x28f43b34ecd947a 0x3b3e21a8ecd06c2 0x37f43fe85f10ba5)))) (q (q (q (w 0x3b4e03f8bb89da3 0x3b5639381810e35 0x2f243ec8bb90f49 0x3b6657b83209daf) (w 0x2fc276dc46d08e2 0x6c41654bf187e2 0x2ce60c88b389dbb 0x349276fc87b14d9)) (q (w 0x34964368b3f00b6 0x200c3fd8dfd09d9 0x3b8e0b287429dc3 0x2f1e7528bc70fc5) (w 0x79a772c48b1569 0xff46864ee7976a 0x23544424ee987e2 0x6043d9488591d6))) (q (q (w 0x3b4c3d94eeb9042 0x14a47504ed39042 0x3bb60b087a49d43 0x1d84777c1610fa9) (w 0x2cfc02d886c9de3 0x2fd65fa88009de7 0xf8e549865f07c5 0x9cc005802503fd)) (q (w 0x94662465f847e 0x3316085843a9527 0x2d3c4578521049d 0x4e42148e689deb) (w 0x1d541528e689def 0x1f7c09c8ef70912 0x3bde77a88390be6 0x1f7c77b8e530ed5))))) (q (q (q (q (w 0x3bd677a88390be6 0x1ffa77bc1fb0155 0x198448d4ef980fe 0x6040d481eb0c7e) (w 0xa8417287b50f96 0x20ac729830f061a 0x20e429588230a52 0x14bc3ce8ef904c6)) (q (w 0x2c1248dcc271dea 0x39a42a78b058852 0x153e77a8e531236 0x17cc41c85eb0a1d) (w 0x153e77a854f0fbe 0x147e521851f0641 0x60406e8a250d95 0x1cf43d287d9095a))) (q (q (w 0xa24307491b9a2a 0x31743dc882701ba 0x246e48d85f30ea2 0x33c61d814f1d2d) (w 0xfc48d878b0486 0x73c0e88d8f042e 0x8a4212851f0852 0x246e24b8bf90916)) (q (w 0x246a613c69d0819 0x16ec0498a4d0442 0x29d42a984970986 0x25fc5fc85230aae) (w 0x246e21285770ae6 0xd641d483290951 0x7a40d28cdf0a06 0x1a6c322889703ce)))) (q (q (q (w 0x33b45da840b0d3e 0x89410d8d9d007e 0x80421484250822 0x12a63408408807f) (w 0x1f62340cc5d104e 0x1a042f98d150952 0x14542618557007e 0x104424b8b6d149a)) (q (w 0x25fc5fc848b084a 0xfc2918a74807f 0x109428f857112fe 0x1e9201fc91b0792) (w 0x102a254c7b90be6 0x17cc3a8451f93ea 0x17cc3ec46818e7a 0xca43fd491b904e))) (q (q (w 0xfc4468a1e93eb 0x2db60b1871e807f 0x24344bf4c3b8e7a 0x604465840c921b) (w 0x1a3c48648cb81ba 0xfe244803f0b6a 0x1a1619486850751 0x243640185f30fa5)) (q (w 0x155c38582231d0d 0xd6427b837d0d0a 0x264227bc48b0bd6 0x125c27b86858a2e) (w 0xa8c34044f78bd6 0x1c2e07280d90952 0xfe01f841f0911 0x13dc4db49918a9e))))))) (q (q (q (q (q (q (w 0x277c3ad44f788ee 0x243476185f30fb6 0x3b242f98e709b3b 0x274410b88970156) (w 0xca47658d9d0d52 0x280c750890d1236 0x17ac22884f7063e 0x359a27bc90d1236)) (q (w 0x359e2de85530b2a 0x359c26184d109ed 0x11ec23f8b4f158a 0x26442a785eb08f2) (w 0x1eec16c8d9089ef 0x359e3f187db0eb6 0x3aaa6cec4f7090d 0x8a46b34e718be6))) (q (q (w 0x12a43098a290f16 0x36fc76488cb0d16 0x156c1008e71167a 0x2ac19485b50b72) (w 0x2fe4297890d143e 0x1044765852d0a52 0x1a042f68a751236 0x107c2128ac50852)) (q (w 0x25fc1cb854f09ee 0x226a254c9911b3a 0x2304207468b8226 0x13dc6bd84a88f17) (w 0x2d3c45744a99322 0x11ac2318a1f17f2 0x2abc24b44f78b26 0x12a41108a47136e)))) (q (q (q (w 0x226e4c8854f09ee 0x280c44d8e5308ed 0x264427b84a90442 0x1a4e58f86930a9e) (w 0x17b45fc899f143d 0x107c2a784f70952 0x35c44c8869308fe 0x35f227bc9910d26)) (q (w 0x25bc240469388f2 0x1fd41e78ecc9137 0x28f43b248c19006 0xf3c4608c5d0652) (w 0x6fc6518cc69197 0x246e6a5876a921b 0x12224c8c1b103b5 0x6d424d499f958a))) (q (q (w 0x85459c81f717be 0x32dc5ef4a478a72 0x2404549865f00b2 0x9d412681c703a6) (w 0x63c29c8b931826 0x2abe67481e8849b 0xcd4386849b0981 0x19c4c843358326)) (q (w 0x11444ae499185d6 0x1400480ea967b 0x328e0ce81e4969f 0x32c24eac52b13a9) (w 0xc8c2064cb78216 0x359e085815a99d3 0x56c6b8c8610bd1 0x35f65ff84389af7))))) (q (q (q (q (w 0x39a43a68b731cf1 0x87c3888e729b3b 0x1cb26dfcd9d13ba 0xbc43b5815f014e) (w 0x3f46df830d03aa 0x36762438d9d1146 0x19f26dfc61102b5 0x17a430a86730dfa)) (q (w 0x246a734c5f305aa 0x246e6ce87df02c2 0x39c618186150ce1 0x39ce0ec81d702a1) (w 0x1f7c48d81650e99 0xd4c01e4d9d9b3a 0x3a1e0d48a049cf3 0x21024b8c34b12e1))) (q (q (w 0x63c24c48418416 0x3b0e5b287d49d43 0x36d2764c1d5014d 0x8fc6594ecb8102) (w 0x3bd60b1873c9967 0x10ea77cc8eb0875 0xb4459e4efb95ae 0x3bf60c784c0967b)) (q (w 0x271277fc3231a2a 0x11bc2f34f01879e 0x11ec23c85eb14d2 0x26fc587890c9e07) (w 0x3782486c47b08f2 0x2e1468a4de19bb2 0x22dc20781eb0646 0x56c30e861f117e)))) (q (q (q (w 0x39412582c90216 0x1f7c1e785eb0f4a 0x2ac5e484790faa 0x1b8230ec1a508f6) (w 0x56a30fc5eb0326 0x155c73e46e18f16 0x71c3f08c9317a2 0x5e415181b9039a)) (q (w 0x34c06c827d0e7a 0x187c0858be30dc2 0x1f4c2f582c914f6 0x1f543ef83cf08f6) (w 0x114436a461f88f2 0x72c3ed814d091a 0xf3c23d87d30372 0x1f640d284790faa))) (q (q (w 0x2f2430f82c50fbe 0x1c30e847b0156 0x2b140e5814c8dab 0xb1436a81931602) (w 0x1c2f5861d0c3e 0x187623d80ab1792 0x8046c0854b0fb9 0x1e940c087d88a97)) (q (w 0x13e430e8c6917be 0x2f1c51e875b1b92 0x8040bc854b0fc6 0x2ac5e481e703d6) (w 0x19042f58b3b0386 0x11ec16581a50d4e 0x1f7c23c87d5079e 0x11442e489628a97)))))) (q (q (q (q (q (w 0xd8427784350a12 0x1f4c1e7854b0fb6 0x1f7c23c847b0faa 0xb2c0d286a70da6) (w 0xc8c25c8be28a97 0x22ec20645c98bd6 0x103c24585c88c3b 0x1f6468a89cc8c3f)) (q (w 0x47408788908da7 0x1e2e67c80aa8dab 0x31ea448c3cf0875 0x154412748bb8bd6) (w 0x154623f85eb1176 0x33e40398e910f19 0x372427f8359119a 0x12b424687db0a2a))) (q (q (w 0x102434d889710aa 0xf3c3ec8d150932 0x12a4268897f007e 0x1f542f5855111de) (w 0x130c23d87d308f2 0x178201fc47f0822 0x2f1c2da897f0a4a 0xfe23f803f11e6)) (q (w 0x15f426a83cf0da5 0x17943ed8acd0fbe 0x75c28d85251ac6 0x130c23c87d508f6) (w 0x25da2a8cbc711e6 0x1b4e0e981d9014e 0x1b4a45dcd7d086d 0x1f4c2a888af06aa)))) (q (q (q (w 0x15465e387dd08f6 0x1b8a369c1cf1d91 0x12641e78a69131a 0x178c5fd857d0fbe) (w 0x34541df871f0da6 0x11bc26a83550fb2 0x11e43ea85eb115e 0x1f74261847b0fa6)) (q (w 0x23364798bc70aa2 0x2dbc4b1cc230875 0x3bfc3c649778faa 0x34c3ed840f0352) (w 0x8a424582770a02 0x35a415d85630f4a 0x184c45f86e5129a 0xf3c4bb86ad0d4e))) (q (q (w 0x15f42db87df0f76 0xb4417681c90daa 0x23342f385e11486 0x23cc5e38ea50aa2) (w 0x11e43ea847b0bd6 0x17862f5824e8aa3 0x88c36ac15f0e3d 0x178423985570eb6)) (q (w 0x1f7a2f0c5510bd6 0x1aa450f8855143a 0x277c3ec8d15092e 0x22bc2ed875b09a6) (w 0x1f54228847308d6 0x130c23d87d308f2 0x15442f085130fb6 0x1f6a269c03f0912))))) (q (q (q (q (w 0x15f4371848d1bba 0x34543ec83cf0986 0x12a42ae849908f6 0x154426988ef09a2) (w 0x1f5408e87bb0216 0xbac2a5451388f2 0x1704385840f117e 0x42c08e87bb0a26)) (q (w 0x12a41e7855d007e 0x134468a84790faa 0x11ec2a884d311de 0x12c410e8c588a27) (w 0x2f2442a871f0f1a 0x1b8434d806d00e6 0x130c3e985eb081e 0x11e43ea84a9079e))) (q (q (w 0x23bc2688d150fb2 0x152e23d855109a6 0x1cf42e080cd0b39 0x152c06980d90e16) (w 0x12a42ae803f0a26 0xfe26988ef0aa2 0x1c2c25888f70f49 0x152c42a80d301ca)) (q (w 0x1d6c51e810f0d52 0xf3c3ec8d15007e 0x1f8c47784a909a2 0x11ec261855109a6) (w 0x187a01fc4790faa 0x25d42e185630e16 0x1b940ae873d0852 0xf3c21b86a7117e)))) (q (q (q (w 0x2f1c47784a908ae 0x1f4c23c87d50fc6 0x3a52066c03f08f6 0x134e5c387a50546) (w 0x11fc4bf85b90a31 0x122c2ae849b09a6 0x12fc0bc87d30b92 0x11ec68a803f0646)) (q (w 0x22fc20544d38bd6 0x16f45b784110d4e 0x134c3ef85931092 0xc8c066803f08f2) (w 0xa9a269c47b1a2a 0x15dc2de826d0852 0xf241e787df0b26 0xc8c68a84bf09a6))) (q (q (w 0x11e43ea847b0bd6 0x3a5a269c0cd007e 0x25dc61c45138852 0x1a5c4758b6f086e) (w 0x164c3ef83cf081e 0x17ac26985130b7a 0xfc23c87d508f6 0x1e92269c75b019a)) (q (w 0x364072873d0546 0x154a269c4d30a27 0x1466290803f0bd6 0x334269854b91e6) (w 0x23b45b744d38eb6 0x126c1e785c9081e 0x1f4c23c87d50fbe 0x3322a8c03f08f6))))))))) (q (q (q (q (q (q (q (q (w 0x3a52066c75b0a32 0x33447985c30852 0x33601f875b09a6 0x170c269c47512fd) (w 0x2cdc28985508a33 0x146426985bd0b26 0x152c0668473007e 0x1c2c5978550819b)) (q (w 0x23bc254855d19a6 0xfc2f580cd178e 0xb2c0e38554819b 0x17ac5e382eb1b4e) (w 0x4743dd810b007e 0x1f54066810f0eb6 0x18642f3403f88f2 0x1d6c01f847305ee))) (q (q (w 0x42c08e810f0f76 0xfe23c87d5019a 0x20c41e78efb0acd 0x202c3fe83611ac6) (w 0x2cdc290882911e6 0xb2c648810b0452 0xfc2fc847b08f2 0x179c0e685e50afa)) (q (w 0x344441040cd88e6 0x2e6424680ab0f66 0x252437284eb129e 0xf3c21d86a90d4e) (w 0x358c414883106c2 0x23cc3fe87c9166e 0x142401f85f908f6 0x11cc2f2857d0bce)))) (q (q (q (w 0x202c3e4811d019a 0x33401f85f908f2 0x134e4bf8488819b 0x11cc2f385210199) (w 0x144e0b2874a819b 0x33228cc91d1731 0x5843b640cd85ee 0x38022a8c5f70a97)) (q (w 0x2ec445745558bd6 0x14842e4c5eb0bce 0x33401f85550aa2 0x15560b087688aa3) (w 0xfc2fc80cd0aa2 0x15466e18102819b 0xfc2f981610edd 0x2a044cf45e1819a))) (q (q (w 0x187e0b287508c33 0x15742f086190852 0x23bc2fc88350952 0xfe01f85f3019a) (w 0x1a0475588ef1afe 0x3363f188ef0852 0xfc0ae8d7f0eb5 0x17cc47784290d02)) (q (w 0xfc2f640cd819a 0xe441be44a98a5a 0xfc06684868bc3 0x1f7c2fb8836819b) (w 0x1a6e5d68a888d03 0x1b8e5cc8ad70d91 0x1f6a385c3591121 0x23ca466c82d0bee))))) (q (q (q (q (w 0x33401f84a90a1e 0x23be01f84848953 0x30a247bc03f0a1d 0x153c340491d8d56) (w 0x17dc4bf88248a9f 0x2fe42f645f78fb2 0x2b8a340c03f15d6 0x3341fb86810a42)) (q (w 0x27ac73643f7883e 0x25d62318a168d03 0x23ac57184510869 0x2af41e786970a12) (w 0x25d4758836104f2 0x1044066803f0bee 0x9e646684a91d5e 0x2dea2fbc46f0e31))) (q (q (w 0x26c413c849b0a56 0xfdc25480cd0bee 0x23dc06642798a9e 0x8cc28f427984f2) (w 0x147e01f89988953 0x176c2ad822313cd 0xd4428f8497143e 0x118c23984271616)) (q (w 0xfdc13c88ef115e 0x23dc4794279819a 0x1f72066c0cd04f2 0x334243427982ca) (w 0x8cc135403f807e 0x310456b8b98819b 0x147e2318a7287ef 0x27ea2a7cad7086d)))) (q (q (q (w 0x1fc05545f789a2 0x23361e784368e33 0x28a2477c3cf081d 0x26bc2e348f38b6e) (w 0x30bc0d488030a12 0xc9c25648f79a0a 0x25de66f8cfa92eb 0x63c3d48dff19f5)) (q (w 0x6c43c8498d82f2 0x26c623d8209135f 0x1efc08e82ff0575 0x26340fb81a51362) (w 0x1fd42f582090f22 0x229c306820108f2 0x263623d89fd0cc2 0x5e40c78cfb0f51))) (q (q (w 0x3a8c78087fe9363 0x1efc3af8bbf08ae 0xbcc17282f11006 0x3f44cf49cd8fea) (w 0x277e03380a70072 0x15f42e685e31005 0x27ca4f5c2d10a12 0x11e423d8af108d6)) (q (w 0xe408449f3892a 0x44475f4a17915e 0x11fc23988af0ebe 0x1ffc26c847b08f2) (w 0x11cc3af810f1e02 0x11ec75a84790fea 0x1f4a088c4a508a2 0x1764168830d05fe)))))) (q (q (q (q (q (w 0x200c22882010a8e 0x2aaa50ec9fd11aa 0x2ac0038cdf07be 0x126447084af1bc2) (w 0x2c4453485e10916 0x11e42f5847108da 0xda2555c4a508f6 0x2ac19f81e700ee)) (q (w 0x140c47084ad034a 0x10e44c283590916 0x301408787ff0796 0x1fdc3af88c11d9a) (w 0x21bc35584c508a2 0x142445b88a712d6 0x30746fe850b071a 0x3ad43fa8a2f0dbe))) (q (q (w 0xda640188010ffa 0xb444d0867d0fa5 0x11b45628aab067a 0x14246fe836908e2) (w 0x1b7c3388a1d183a 0x28bc30a896b11aa 0x44440188a713fa 0x1f943fb85eb098a)) (q (w 0x200423c87fd0ef2 0x446228847b1d6a 0x17643ff850915e1 0x3ad44008ccf1c76) (w 0x22121b4c80308a2 0x1ffc5fa83cf1566 0x2cfc3d448859006 0x261621b8bbb0216)))) (q (q (q (w 0x34341148a070f51 0x169c4c283c90aee 0x3b442a6857d0b4a 0x3ad440087fd1bfa) (w 0x26dc5a389f08b4f 0x169c57884950a12 0x1b7c1b482d1110a 0x1aac30686e511aa)) (q (w 0x27f45178a1d0d3a 0x1ff4401886f114e 0xda62288eb50fea 0xf2c21c835f0cf1) (w 0x1fec43789c50d56 0x43c78087ff13e6 0x11cc457875f067a 0x1fdc08887f906d2))) (q (q (w 0x3ad423c87f50fca 0x446228809708f6 0x22bc3af8ea31005 0xe1c33c833d158a) (w 0x271421c87ff0796 0x21bc08e86ab1e02 0x1fdc22881110f7e 0x3ad423c87f50fca)) (q (w 0x1f4a088c09708f6 0x1fe4185854d131a 0x29ac48582d113d6 0x343411481790f7e) (w 0x34c2be827704f6 0x9fc3d4840d0b5a 0x1a7437a896b0dbe 0x229c5178a35142a))))) (q (q (q (q (w 0xf24400843310de 0x11e43fa83cf0ffe 0x1794401436988f6 0x297453585cf05a2) (w 0x343411487bf023a 0x16b4069857d04ee 0x1bd413f87a9081a 0x28d450a869d0d56)) (q (w 0x1ffc1e4886f114e 0x11ec23c87f5079e 0x22166ff87d28b9f 0xd1c19f83690b9d) (w 0xda623d8801068a 0x15dc3d482291425 0x1efc24483f91a1a 0xf2443786ab14ba))) (q (q (w 0x11e43fa83cf0ffe 0x2a9c67d45cf88f6 0x106c3d48ec50522 0x167a4c2c8010e82) (w 0x26146868b3f05de 0x42c3df848906a2 0x10e452e875f0646 0x1aac306815d081a)) (q (w 0x17ac43788a70d3a 0x200420d84790fea 0xc8423d874101b2 0xe2c55187410b9e) (w 0xda433c8385070e 0xf241e783cb0ffe 0x11e43fa87e50fee 0xda604b847b1002)))) (q (q (q (w 0x27122e7c41b1505 0x2c9c08d885b07da 0xf14346862f0bf6 0x37c071833f0cf2) (w 0xe14208840b0812 0x173c3a08aa30912 0x4441b4886f0d3a 0x1de43f287f7012e)) (q (w 0x200423c87f50ffa 0xc2a088c47b1d6a 0x249c13f8ead139a 0xfb446c862f164e) (w 0x1fd43f287f7138a 0xda639083c30782 0x23642c48db91005 0x47408d87bf0bf6))) (q (q (w 0x1f943fb83690216 0xf0440087f50ef2 0x2eec3d487210786 0xda620580e301be) (w 0x2ac0bc8bb503d1 0x9fc2a48b9304f6 0x216c42885ad0ff2 0x28bc45b88a70dea)) (q (w 0x1ea4400847906d2 0x11ec20580d31776 0x1efa1b4ca110e1e 0xea1e0c7f51d3a) (w 0xfec0a282e9180a 0x11e414f8ad915b6 0x42c705403b88fe 0x9fc50789c50452))))))) (q (q (q (q (q (q (w 0x1d7c3d48a0901ca 0xf04756815f0076 0x11e43fa836908a2 0x25da0a2c47b0e42) (w 0x8042d380ab1396 0x255c2cf87a904fe 0xec5048e2505ce 0x21bc355869d08a2)) (q (w 0x27f446a88a70c1a 0x11b44018a2f0dbe 0x5141e787ff0792 0x1fd43fe8eb50222) (w 0x3ab201dc47b08f2 0x57c3af436988f6 0x1c841b4803b0783 0x1c8201dc47b0222))) (q (q (w 0xf0e3af836982be 0x44401d847b08e6 0x11ec23983c08077 0x3941148a0e8783) (w 0x167c3d4827f0aee 0x11b43e98ad90616 0x372c3af82d105aa 0x4741e088031d46)) (q (w 0x1c84228803b0f7e 0x5141e787ff0792 0x1ff475a81110e82 0xee23d84790fea) (w 0x3ab45da89570f21 0x1fd43df811d02b6 0x24021e0c86f0c22 0x6943c888ff1b5e)))) (q (q (q (w 0x1fec77084df11ee 0x1ea451c87f915da 0x122c1e080e5080e 0x122421384210e0e) (w 0xf3c3ff83c91002 0x1ff40888741028a 0x1fd43df811d0076 0x27f44a888a712d6)) (q (w 0xf0623d8eb508f2 0x1d7c1e2c4571d45 0xf3c3ff88030782 0x3ad40888741028a) (w 0x1efc23c87f50ffa 0x11ec1b4414588f6 0x122423a89dc86d3 0x5141b4875f0783))) (q (q (w 0xec23d81110e82 0x3ec5048eac828b 0x2774175806b02a2 0x5141e1847b0912) (w 0x11ec08887410076 0x11ec088872102c6 0x243402c894a8077 0x17ac24a8a6716e2)) (q (w 0x3ee0df847908f6 0x1aac5b28d491d19 0x200a088c3cf0d3a 0x34bc3e941458be2) (w 0xda615082a302a3 0xfc2f888b31005 0x8cc4918a0f08a2 0x9fc1b487a901ca))))) (q (q (q (q (w 0x1fd4088886e8787 0x11ec3ff87bf08f2 0x17c467188028223 0x11ec3fe83fb807e) (w 0x8a45af8d3a8b4f 0x34c06c82770e82 0xec45381110dca 0x11e43fa87ff079e)) (q (w 0x4422d3c5a708f6 0x169c3d480e507f6 0x1ffc1e1847b0ffa 0x1efc08e803b0ffa) (w 0x44623c847b0fea 0xfc2f889bd1005 0xf0e01d847b0ffa 0x1c821fdc9cd0619))) (q (q (w 0xfec2d3c21f02c6 0x11ec01d82a50e82 0xfee08883c308f2 0x358a47bc1b51b65) (w 0x19bc168880308e6 0x33ec0f086730606 0x35c40ad85e90cb2 0x1d7c15187a901ca)) (q (w 0x1f4c0b281610e82 0x47401d85eb07f6 0x11e423d87f50f7e 0xfee08883c304fe) (w 0x11ec0778e2d1d81 0x2284569490d87f6 0x228448687409143 0x22861fd803b08f6)))) (q (q (q (w 0x2284486c1650fa5 0x29846e5492388f6 0x10a42c9880305aa 0xec49187411a76) (w 0x11e43fa87bf023a 0x1f4c01f83fb0222 0x1d7a088c47b1142 0x3ab40b0820113be)) (q (w 0x10a42e1827f0606 0x19cc23d81650e82 0xc321fdc5e905f2 0x5743af82e70b4e) (w 0x1d022d3c11108f6 0xec23d85a7160a 0x337c4d782c69143 0x3945078cfb0452))) (q (q (w 0x170c13f82a30f52 0x11ec2f486590852 0xfec1688d2f1247 0x44401d88a10fa6) (w 0x2c821fdc3c308f6 0xc2c150897795ea 0xfc2f8880305d2 0xbb4491498588f6)) (q (w 0x248e23d81650e82 0x10a45b280d90e81 0x29a43fd498d8822 0xc7c200848d1ce6) (w 0x167452c88c10ac6 0x26342de89230afa 0x24bc34e88a10fa6 0x26144fe886f11d6)))))) (q (q (q (q (q (w 0xfec3ff8499079e 0x1fd43fe85eb0ff2 0x44401d847b08f2 0x122c0bc8b8687f7) (w 0x10062f584b9097a 0x158c0bc848b0975 0x1a5c32c892f19f6 0x1004191840f0d3e)) (q (w 0x16f43d4857d01ca 0x9fc2f584290546 0x11ec3fa87ff079e 0x1c3c207440188f2) (w 0x17ac25c83230b3b 0x248c2458b289247 0x2632491c7ff0afa 0x248c2de89a18e1e))) (q (q (w 0xf3c200874101b2 0x1fd43fe87ff130a 0x44401d847b08f2 0x9141f7440187f6) (w 0x10445dd87a91a1a 0x8a450787a8848b 0x9141e485771a1a 0x16e43a080d90e1e)) (q (w 0x44423d84790852 0x10041e1803b04fe 0x11ec450890c848b 0x248e65d8ee0921b) (w 0x200c6fe86d90e06 0x261634e840e8e07 0x12fc4e983230862 0x21bc726817912a2)))) (q (q (q (w 0x1ea40728cfb13fa 0x196448687410546 0x12542b687fb0e06 0x1fd43fe85eb0916) (w 0x9fc1fd811108f2 0x200c2de857d0786 0xec200824511e2 0x19642f4470388f6)) (q (w 0x9fc23d8b251362 0x91420083c30076 0xfec2f587030976 0x96c45082a6848b) (w 0x2a141f94245848a 0x1ea41e1c2411382 0x11ec2008703048a 0x3b7a122c11108f2))) (q (q (w 0x9dc5a780eb017a 0x2632200c56d196a 0x2eea381c3cf0f2a 0x254434e89d30862) (w 0x17c472689fd10de 0x100440187fb0f52 0x1c0c3ff8ce70d2a 0x109450c857d0916)) (q (w 0x170c2df84110852 0x1ff42f583fb048a 0xec23d84790fea 0x169c3e942458222) (w 0x11ec06c8a0f0512 0xfec713803e87f7 0x15dc11484290e82 0x16d40888d0d0f52))))) (q (q (q (q (w 0xfee23d803b048a 0xfec1f7857114f9 0x248a1f7c11108f2 0x37f44fe895111aa) (w 0xfee3fe88030be2 0x218c528806d1acd 0x1ea466f80e50f22 0x25ac25781790562)) (q (w 0x1fe42f488a710c2 0x200c2f883fb092a 0x170446d857d0ada 0x130c01d87fd07de) (w 0x11ec08882450916 0x11e420f8b4c87df 0x2f144a18b7087f7 0x11ec23c85eb0372))) (q (q (w 0x3932200c3ef0222 0x16fe2f8857194c2 0x1fea381ca010ba9 0x15f440184010b7e) (w 0xfbc1fd85c111b6 0x91401d847b0ffa 0x17042be857087df 0x17c4437869d131a)) (q (w 0x1ffc01d87fd1006 0x1fec23c87f507de 0xbb45d543fb88f6 0x13544578acd0803) (w 0x15c612281110076 0x12345948e07007d 0x4442be85710ff2 0x1fd41f787ff079e)))) (q (q (q (w 0xfec23d87fb08f2 0x1e4601f886e8b7f 0x11fc4c689590d3a 0xec1fd85bf0b82) (w 0x1ffc23c87f50222 0x9121fdc47b07de 0x381439b803b14f2 0x16fe08883ef07f6)) (q (w 0x16fc39bc9a10b81 0x1ff470288030be2 0x11e43fa81110076 0xfec23d83ef0ffe) (w 0x1fd439b803a8b7f 0x11ec1f787ff08f2 0x1cdc2be8b288e6f 0xf3c3fe88030be2))) (q (q (w 0x11e423d87f50ffe 0x1cde2df83ef0916 0x135439b88af1625 0xfbc1fd85bf0932) (w 0xfbe12281110076 0xfee15285a70e81 0x169e23d83ef0076 0xbac2dfc1610ebd)) (q (w 0x281c1b487a88e6f 0x1f4c39b82c70452 0x9fc453860d0b4e 0x13d440185f10372) (w 0xfbc01d87fd0b6e 0x13d6088847b048a 0x6c46fe8ba50155 0x1cdc2b882c71006)))))))) (q (q (q (q (q (q (q (w 0x91426181110ffa 0x1f4a2d3c47b09ea 0x8a436e85a707f6 0x9fc01d8a0f0c2a) (w 0xfee23d80e507de 0xfec2f885711005 0x2f9a1fdc47b0ffa 0x15c62f88803110e)) (q (w 0x23642c8835f13a5 0xcb400185fb0dd6 0xd94637840f07d6 0x23ac4a8892f0d3a) (w 0x27f44378b29046a 0xf3c2468571141e 0xc7419e8a1f0ffe 0xfec3fc849709b6))) (q (q (w 0x1f943fb87a901ca 0x16843fa87fd0ef2 0xfbc2db827f0222 0x1fec23c82450076) (w 0xfbc1b4847b09ea 0x10da01dc47b0076 0xb242f3810b08a2 0x3af2122c2ed1922)) (q (w 0xbb41b4c2eb05ca 0x914622843a87df 0x2712122ca6d0216 0x179c5fd84511d6e) (w 0x1aa44a48c79105e 0xb1c0d281cd048a 0x29b4085803b07de 0x2f02122c48b0482)))) (q (q (q (w 0x269c414879902f2 0x6c42648c7f18f2 0x2fec1638473034a 0xbb446f8c910bce) (w 0x29b423d803b08f2 0x252435686450482 0xda416343ef8d52 0xfbc4178c79034a)) (q (w 0x90401d86a91292 0x101c1d443ef8916 0x21841fdc89902b6 0x1e8436c86d700fe) (w 0xb1c0d281b118f2 0xd84536810b06d2 0xda6245803b105e 0x13243b381610c45))) (q (q (w 0x11442398c290872 0xbb464885e717f6 0x17ac12283ef06d2 0x904536810b0076) (w 0x13247784245892e 0x32442f38bfb08e6 0x90423c881105da 0x91465683f286d3)) (q (w 0x11e41208a6d06d2 0x2ac1078b9c848b 0x25415080a3007e 0x2f440d281c70396) (w 0xbb46488b7f19ba 0x9dc004800708f6 0x29b405e827d02f2 0x1cc4715803e86d3))))) (q (q (q (q (w 0x10ec47583bf13fa 0x20bc41c8361079e 0x42c01d8369106a 0xa8446e436994da) (w 0x23ac4fe803f1d4e 0x20e41b083cf0876 0x29b4085803b105e 0x324466085e687df)) (q (w 0xda41f782ed11be 0xda6536824508f2 0x2f442398b431de1 0x20441768c910bce) (w 0xda6122847906d2 0x11e45e88b431ddd 0x74c6058eee87df 0x11e43b082ed07de))) (q (q (w 0x594551874287df 0x74c18684790faa 0xfbc23984750bce 0x22ca1f7c2ed048a) (w 0x2d0c264447588e6 0x17ac61b44c985da 0x83c01b80a689eb 0x72c055807f03ce)) (q (w 0xb2c0d281b1038e 0x20aa2b8c00b0262 0x30040858c291e02 0x23ac32288af0ae2) (w 0x114423989fd0bd2 0x11e4176803f0076 0xfbc1228369047e 0x134c2cd42458b8a)))) (q (q (q (w 0x2a2c1904369863a 0xbb42f385250bca 0x134e5cd89fc87df 0x114c21d83651ba9) (w 0xcac19288eb08aa 0xd8437889fd13b2 0x128c24e8b288ae3 0x5c40ba84f08b23)) (q (w 0x1644188857089e3 0x254427883cf0de2 0x56a278c36113fa 0xe9c207457180fe) (w 0x2922c8c43b02b6 0x2a8a2cdc085006a 0x264c51745a7958a 0x1b5e2388de28c47))) (q (q (w 0x40236cc1c70595 0x29c0528141004a 0xb9c1654141806a 0xb941098aba8f2b) (w 0xa9c2e147998362 0x142c2f88702854f 0x75c0e98caa8e07 0x7ec0cc81f68f43)) (q (w 0x92e063824a8333 0x71c0e98bfb1641 0x236e01f86149143 0x17042cc8a171549) (w 0x23c6148885091bf 0x32fa311c3610c45 0x2436164857b195a 0xfc422080c507bd)))))) (q (q (q (q (q (w 0x241e4838b6e8883 0x31d2491cdd302b5 0x1ea43d88959879e 0x16a45cc498d8f56) (w 0x19640728bbb19ae 0x1a9c37288bf0d5a 0xe441d64993879e 0x7ac72d892a9343)) (q (w 0x28e43ec492b83d2 0x26c61dd8cb8935f 0x282a4decb650f55 0xb5437f49cd8652) (w 0x27ae2bf89f08dff 0x2d124f9c9670811 0xecc1da8a018696 0x12145008486942f))) (q (q (w 0x3a9a500c3b3076a 0x11d401f4a199b3e 0x57c6cf872a943b 0x29e6256882094a3) (w 0x28743b48a51007d 0xa944514a1d9d4e 0x287401f845914a3 0x28ac5b9803e94fb)) (q (w 0x29443a54a2b94fa 0x287601f8a1d1456 0x2dc2515c8a3007d 0x11ec4844a7d892a) (w 0x1b941e785689213 0xfc41488a7091a 0x1746238cc71016 0x9b44188499025e)))) (q (q (q (w 0xb1c436800b0452 0x1e5c0c7882116fe 0x2a0e17681b1031a 0xb94545c1610fb9) (w 0x1f72552c2eb0ed2 0x6343cb4aa78aaa 0x30647534aab954a 0x202c3b484571e02)) (q (w 0x9b4005812f0252 0x2aac08588350186 0x21b40c78831031a 0x3a9a541ca83154a) (w 0x2a0a555c03f0542 0x2a940d882c70362 0x1caa552c27b1507 0x8040b381f50102))) (q (q (w 0x2ace3ee803f0606 0x35255dc1cf03ed 0x18543388ab30542 0x2aec2f582d104fe) (w 0xfc1748aaa9567 0x6f45418ab31577 0x1aac4484abd954a 0x202c4378361159b)) (q (w 0x1ff4414810b025e 0x20c429d85350f2e 0x2af45418005134e 0x1cac0b387dc8f2f) (w 0x2b6e040821315af 0x6f43cb81ff03ee 0x321458147979506 0x1e5c01f8aab0426))))) (q (q (q (q (w 0x1e5e55281bd157a 0x3a9a555c5eb0f31 0x84c55580d51816 0x392a520ca831482) (w 0x2af666488a70dca 0x2b8e04281670e55 0x1e5c11f800b1ab2 0x2c0e5418a410fba)) (q (w 0xbb455e8ae303e9 0x229c3728e4b0362 0x269c58185390a6a 0x8fc00582291506) (w 0x29043ee803f0f2e 0x14e45d089008f2f 0x1d2c520827895c7 0x9f455287970546))) (q (q (w 0xa8413c47979506 0x2a520c2a30e96 0xb9415680e91566 0xb1c6598a411576) (w 0x1e5c138826f0362 0x2a2a520c27504e3 0x6346ec876911ba 0x237613882cf1482)) (q (w 0x290606a82e91d4d 0x1b9472582ef154d 0x290401f8535114e 0x90411485eb0a72) (w 0x2b6c32f4a4191ba 0x9cc52081ff03ee 0x197a46ec79711ba 0x197e13981ff00aa)))) (q (q (q (w 0x1da40fa82131515 0x29061658b0f00aa 0x7d4109803f1579 0x14d45208b8b004a) (w 0x8a4139865f0a72 0x2374163886d0596 0x125c4e0465f8f2e 0x6fc158818f0f26)) (q (w 0x9e43a548dd837a 0x2a2e278880a9507 0x37ea32fc1b10cbd 0x229c4e6896b0822) (w 0x15ea552c329091a 0x20c412082b10f26 0x24a43fe8821154a 0x1e5c069853b0a72))) (q (q (w 0x2a3c9c65f04e2 0x1e5c65a88dd1966 0x2e8c5ef48dd84e2 0x1ff45528821031e) (w 0x197c138879701a6 0x1e5c0748512954b 0xf3c5ad880a8a27 0x20842be848d1652)) (q (w 0x2e2c13a818f182e 0x9c43cb8aa50a26 0x2374418849b0cbe 0x2a289c8290f26) (w 0x14d40df8cb31526 0x144c3ee465f8f2e 0x325a289c65f007e 0x27f2289c51304e2))))))) (q (q (q (q (w 0x325c553465f807e 0x144c0de82c11962 0x29023c9c27104ea 0x1e4e2898793037a) (w 0x6f416781290aa9 0x1e4c3cb82730a26 0x9c61388c970fba 0x224289ca17109d)) (q (w 0x121423d853b0f27 0x5843ed479788f6 0x374c20648dd8ece 0xa2c3dd4a1796ce) (w 0x109c32d4a418f9a 0x1d62552c47b0cb7 0x213a559c76114ba 0x35e44274aa5954a))) (q (q (w 0x1c345254abb88f6 0x2af623d884f13ba 0x1a7477880af1235 0x246e4fe886f11d6) (w 0x259a56dc451007e 0x28545dd817f0686 0xac46d08757146a 0x21bc34e81610eb2)) (q (w 0x1bd46e6816f02f2 0x3943d24b03914e 0x1eec08782b102b6 0x2c0c3b64b058eb6) (w 0x5e40d58b0502c2 0x21840f481e710ee 0x2c0e01f85e90c8a 0x23722a5c54b0fc1)))) (q (q (q (w 0x1044581cef11606 0x2af456d80ab0852 0x10445ba8abb0402 0x121442789dd070a) (w 0x2af63cb806d08f6 0x132c70d8d0d0f65 0x540d583c913e6 0x1024206855302de)) (q (w 0x128c26181e903ce 0x214451a86450d3a 0x152c50a85e910de 0x11ec1d683231de2) (w 0x2ac2148411007e 0x125c50f401591ba 0x11ec56d80150a6e 0x2bcc48d40158822))) (q (q (w 0xfc23d80151496 0xe5c1c284510822 0x1b455e827f0b3e 0x2a943cb8201115a) (w 0x10a45328b751576 0x11ec242884f13ba 0x14dc01a8338802b 0x541d9809f075e)) (w 0x213c24289dd0732 0x5610f8aa508f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14794586003383372562438),(10,113811332997265),(13,130868802688602808906743815),(17,896299898462388364),(29,16107954254),(31,1572993),(43,1071953480082833547),(72,113261375783055),(73,129207314825421),(85,1425454),(87,12766687193307663786072),(91,990895282651816076),(102,11437499272096353927190),(104,65289816381322892860866696),(106,1117014766332076160),(109,1053925883809448025),(118,15772401871),(125,8966176092743833968815),(132,7969948304129068834952),(136,131956362133582),(145,539769060099315557196938428422),(153,119859250954395),(154,1076465869292830766),(155,119859250946183),(160,65288488220254285113467015),(162,1135020364452995150),(165,120956816408724),(168,113262583808078),(187,1819509228529057826),(193,255045873673483133110011969546),(195,10846928735012546469894),(196,10847144907794660253702),(197,5821333838919515698717910599327758),(204,8781686107067412504746),(205,102265050841113),(208,842273747645841542),(214,11585037196439035527179),(215,1342130966965346314),(240,130845172359183),(252,8781442908838572441643),(257,117269494144196338226946082),(259,1080959577744744497),(262,123616834470152191827386402),(263,1080969473349263407),(284,11289668611578937106450),(285,11289920813158069854226),(286,282270278373146871828672757766),(290,626470204061659947571334308023),(293,133055068422323),(294,8929264576451392757935),(295,1139543212849725660),(303,138554908754137),(305,139104932995265),(312,1080966727188471920),(316,131954281152537),(322,15089981642828732096546),(332,999895884501229708),(333,247607352773361936419373989912),(339,9187523502581048852632),(340,1116998273120755879),(344,1094477526137757862),(345,37783101309053563839307835),(346,93693927983656080322551830),(381,7627097171416228316220263823319101),(396,9335169527061300281544),(407,12027736546106405347334),(410,73148793777317724422594695),(434,1558304301049856011),(435,8781686129060396785866),(436,1103514964378353865),(437,1121516718302814411),(441,129207784661199),(442,990912328639307915),(443,132507124957377),(445,1053963823470985419),(447,70730351788228314701971594),(457,1071985919098724522),(464,136349912072312),(471,113813011087502),(472,4722884455657577693222),(476,9150666051479267631279),(480,139102986150041),(481,1094498968896233655),(482,8965694149300729634845),(489,2332724717515814161207132285911046),(490,1338782651207984607975840436797446),(497,37783396492986988307562525),(503,139102986502331),(505,1094498968896159890),(507,36723817913246394944393200041160269853),(509,129667846065121345598078990),(512,139102986543291),(529,1035911485299933273),(533,1121523314298642585),(534,136354341650584),(544,14832787611),(545,106115422945434),(546,9187577560622870315190),(548,67103500542408132340056203),(551,8929224051202779725970),(556,131951865561200),(564,9335052420824926757018),(570,16980123805),(583,194620672491619),(584,194621209362531),(585,194621209395299),(596,34759864310205170449834006),(606,1089998668676251814),(611,1062978719843737770),(612,139101174456503),(615,2434166482744992868098160277864488),(617,576524531696025650),(625,8458081755156015649691427482067026),(627,63145347830456800377835441619514777626),(632,4722929496052166516815),(633,999903032937480337),(634,616563963369134864528970277043),(635,136905371951218),(647,16980582622),(649,1071978771937616014),(652,35063091929821754662772762),(655,16980336856),(677,136352328024184),(679,1670886045396910106),(680,74054676273596627674144918),(682,131951865233473),(693,119860996235443),(696,1288072927291588630),(700,1094498969097773234),(707,757657087291571744494617780242),(710,13724918087124272185396),(711,7627107077052457967525339046019156),(712,856757880895007683837864132630),(717,792729751953481863),(718,70374247677974),(721,136355549880537),(723,112163609092249),(735,113260167282753),(739,576493741612023834),(740,9335174030111239037116),(743,188024609194009),(751,134706416558269),(752,995415378242396298),(756,3539072),(763,75264524673637914204815560),(765,14351864145614343323654),(766,13651153631026661179442),(767,14499438098204019736582),(768,14647012050793696149510),(769,1747451634491129890),(770,282280554242613596177530372114),(771,14942159955973048975366),(772,15089733908562725388294),(773,1842027226665910306),(774,3449143),(775,31435871654542306642878486),(776,3514655),(777,3547451),(778,3383424),(779,1769969632627982370),(780,9298280542513911234717),(782,170979964272662),(783,138548666662977),(784,96718677800186443045756969),(785,4722852930459380867114),(788,1787984031137464354),(789,1805998429646946338),(790,3187043),(791,3187015),(792,14352026286197521571846),(793,8228094636420488282251),(794,3285347),(797,8781695141208057626798),(801,2482304),(802,3547439),(804,34458075451054643992657938),(807,4722911475602852986905),(809,16624574905800796888285198),(812,3547447),(813,122060354969753),(815,3408064),(816,3416379),(820,14020088512500852293692),(822,3350845),(823,11806479192865622130736),(825,3547457),(826,131951059927069),(827,12322906983029065506863),(828,30226244894692669781458960),(829,14942313105852063088706),(830,4237577169922119083631047376055497164277121058),(831,15052993570294320398402),(832,1116998272919207993),(833,126454307356774),(834,132507124981962),(835,120409073868934),(836,16175161566),(837,27808651491857247890653213),(839,1958108),(840,222108463186019),(841,2040027),(842,8966176093294126809288),(844,136355885326525),(845,5132038959913256301407995034198220),(846,3514711),(849,8929061901822569136274),(850,16712081639),(853,3514715),(856,247616118703174372530829410332),(858,2535600817311215543840439949131810),(859,106114683740217),(860,4722911482201734832153),(861,14942407690241203339330),(864,3383655),(866,13872496542763753201752),(867,1288072925882269707),(868,12765561280206010277917),(870,119857236893723),(871,3383659),(872,2973999),(873,12684763272),(874,105562780467229),(875,923324245609709713),(876,103366643818650),(877,74962367014719950362837190),(879,3481969),(880,369333654096363534),(881,287236849126132926577954447389),(882,3449203),(883,4243192539750364233750),(884,132506923630797),(886,511805950012342414503419243233543486767170),(888,4722776355521014874182),(890,3449209),(891,1058466323519676623),(892,37783396497502685851615297),(893,133603213631642),(895,4722929492202868973627),(896,132504104665233),(897,563013732679901244),(898,132507124990123),(899,9298276039463033012434),(900,126455515504777),(901,1558357079218675738),(902,15772475614),(903,2809984),(904,14899847325),(908,11677589519),(923,927845439637143617),(938,9298280542512569057464),(952,1802447),(965,1504297939966222410),(968,3506368),(969,8781650099712950657169),(970,869297543829495962),(972,130854837248175),(973,1080963971429089297),(975,91280799156778150899605518),(976,130307900006575),(1054,196819561537603),(1055,196819561537571),(1056,1360149213027319825),(1057,16174817468),(1058,113813010899089),(1059,103366643826715),(1060,1094503917638443206),(1061,13577348635934796931113),(1062,1035947773545725979),(1063,1769679),(1064,576527280542253112),(1065,247613398103517356856889901090),(1066,3481959),(1067,4722780864068108902429),(1068,3088512),(1069,544999334170386520),(1070,1071978770998050887),(1071,999912928475046027),(1072,3547423),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,828762948495417479),(1076,8781650092015765217415),(1077,103366643761179),(1078,1094478076094898346),(1079,3506304),(1080,589326561720421230467705618458),(1081,828762947153240211),(1082,100617260548135),(1083,11142315338119512449038),(1084,8781695141206178521223),(1085,1094477525801844870),(1086,139104597016753),(1087,1414224295265525786),(1088,122060287942813),(1089,2170465435547780508135207559380998),(1090,9150512907648506642489),(1091,16980541611),(1092,995401079087382592),(1093,188024206442515),(1094,1802459),(1095,559606930624056423382736355374),(1096,1558308699096301594),(1097,14899814553),(1098,16711925913),(1099,3481935),(1100,3514703),(1101,122060489294024),(1102,2580767),(1103,309519165923766794971609792538),(1104,9335174000970892230833),(1105,1581240),(1106,1071985915743035534),(1107,3440768),(1108,576511335945814042),(1109,16980361369),(1110,16980238489),(1111,16980353224),(1112,1071970524055822351),(1113,16980345025),(1114,2072795),(1115,3481903),(1116,1914056233065955342),(1117,7017961338679986557122570189225990),(1118,16980361435),(1119,3449175),(1120,104581381537576552160452686),(1121,1414199006430904349),(1122,2547999),(1123,1288072925882269703),(1124,4722830383871055749134),(1125,7018337714164556134428905877233735),(1126,1558308699163549722),(1127,1071953480082636939),(1128,16980123823),(1129,1040432131183337622),(1130,3416445),(1131,1121496924475826326),(1132,14315123807345938333762),(1133,3383488),(1134,128655746629738),(1135,76473745542052687708889233),(1136,1062978718233223343),(1137,1695919),(1138,18136064257745605194104854),(1139,1094504467595583658),(1140,1949903),(1141,3416411),(1142,2842967),(1143,1540294300586786838),(1144,4722911482202137485337),(1145,75264672225071953102651566),(1146,9335137990867651600591),(1147,1071985915675680910),(1148,16980517057),(1149,1135039057694302232),(1150,130855776919750),(1151,1044962120432017583),(1152,1040432130981970062),(1153,1089997568291422291),(1154,1134992872366907451),(1155,856727655831627959772683698202),(1156,16711803081),(1157,13208413754460270542886),(1158,73450582465322117580153010),(1159,1035930179346415643),(1160,842274297670213779),(1161,132507124875440),(1162,130857655943357),(1163,1040453573605965959),(1164,132507123916849),(1166,15827788350986566361114),(1167,8486484158686758821927),(1168,14056981996249688064074),(1169,10552519494942228430862),(1170,3039543),(1171,4722911480553876947000),(1172,16040878255),(1173,747788327911460538984306098190),(1174,2028466290842674116885172300431366),(1175,3416435),(1176,1670866251771428886),(1177,132507124957293),(1178,9150639008432972570679),(1179,1630414672786972770),(1180,1612416766616289350),(1181,1116998270905163831),(1182,9150639005139001606187),(1183,8597223194669492920498),(1184,13208332681419029930031),(1185,1071985919098314891),(1186,1071985919098216587),(1187,1117027414004449500),(1188,3481963),(1189,130854568714382),(1190,11585073225236054728730),(1191,109411771653779054783848495),(1192,3416427),(1193,4722848401019082522671),(1194,9298086821201158496334),(1195,12953444509),(1196,12765664871794136965146),(1197,792357796103220073476047437872),(1198,14020088508102268911676),(1199,38690238400125353480118301),(1200,12953518126),(1201,104580865105294331747123226),(1202,1080963975791370294),(1203,247615513981974117185715519494),(1204,1080969468987310097),(1205,3449191),(1206,74962182520250467805159576),(1207,14832853192),(1208,1058466323519627465),(1209,121510599164104),(1210,1612345848116297801),(1211,1089977225313738934),(1212,1080969473349509184),(1213,9150670558927857172680),(1214,16175055055),(1215,16711885004),(1216,7084387452663326171179),(1217,589330792407513660247492878400),(1218,235850747658262),(1219,9298280542513307254996),(1220,13872528070710124806169),(1221,113643749973274493660364825),(1222,856725237389638863760793190426),(1223,8634112159971199967296),(1224,8707705472689995227281),(1225,12802585385937366638647),(1226,132505044336838),(1227,1914056233065988110),(1228,16175128798),(1229,12953518129),(1230,247607957310063223079140941863),(1231,14497153181),(1232,8781650099712950902982),(1233,1116998823077920920),(1234,1080983767000760399),(1235,1094477526070509718),(1236,136354341691544),(1237,1094477526070542490),(1238,106115422830746),(1239,886434588447054839993682411584),(1240,15053052125886106165314),(1241,1540287703315791951),(1242,119310837670022),(1243,133605831188693),(1244,8966135555399117086874),(1245,114852565094406983399596124),(1246,103371201177185291807932438),(1247,71032730812578761746538634),(1248,1094498968359362743),(1249,563016481593032760),(1250,576511335945879578),(1251,1950089428668301334),(1252,2842752),(1253,1099011915513651410),(1254,576517383058481174),(1255,16980541660),(1256,1121528814340046993),(1257,13356005721448725102666),(1258,136905372786864),(1259,599233709365912279163365113994),(1260,4722848418613416312911),(1261,16174817464),(1262,14564294809),(1263,833262698624131217),(1264,16175186152),(1265,8965941876972687024262),(1266,1040427732666998930),(1267,10470228112),(1268,900816692699078796),(1269,4722929499351238410332),(1270,9335124487216131956941),(1271,1099011914909311159),(1272,576529479565672540),(1274,1053955569616740423),(1275,1121523315976560841),(1276,1292563883072307222),(1277,8781695141208057823432),(1278,3408000),(1279,8966176068551893532811),(1280,130856783569038),(1281,1085498366912733360),(1282,576493191252230170),(1283,170428060852274),(1284,106115422945437),(1285,70374650331158),(1286,8781708636061403857066),(1287,576491542320398358),(1288,1802329),(1289,576527276448301081),(1290,70374650331191),(1291,12618554831199376441414),(1292,1117024661936414849),(1293,134705074372821),(1294,16107184240),(1295,1099011914909565140),(1296,12952477745),(1297,2329668603827925542803029412029136331589442111276283396130),(1298,1950088878576943126),(1299,9150670557828278436040),(1300,1035929081647349934),(1301,1507457),(1302,4929100957977402257311998371430447),(1303,3473536),(1304,2028448958170856153064497570005007),(1305,16980533461),(1306,576527279736946744),(1307,1040455772629557383),(1308,13208413754460270772294),(1309,74962256325246109491986630),(1310,1558314196654506013),(1311,76171514204273961841959128),(1312,9150449853946866901047),(1313,1139547611231781084),(1314,106114751627416),(1315,8929264576450788638865),(1316,8228076619823022727303),(1317,1058472371169124557),(1318,1058472370498035912),(1319,1818713),(1320,16711688345),(1321,136903761952921),(1322,1818717),(1323,136902151110809),(1324,9298280542513307295960),(1325,16711901401),(1326,1558296054712582203),(1327,12765628834200420999227),(1328,1769565),(1329,136902151168177),(1330,1818837),(1331,1094503917571096746),(1332,71939794188743398680805580),(1333,576493741612089370),(1334,12550815898),(1335,93698872310086168750776342),(1336,139104597409992),(1337,14765744344),(1338,136905372827879),(1339,14765719759),(1340,108207716328554185647472710),(1341,101167352135815),(1342,601709892007997357696298074250),(1343,1414166021082071069),(1344,9298280542513911234761),(1345,131954281480304),(1346,14161502355),(1347,1071983169849909453),(1348,71939720343215909902057670),(1349,594277110037081025294103306319),(1350,102265051611194),(1351,4722929491653046165533),(1352,4722884453457749278799),(1353,8781474434036232544391),(1354,8458366497383761163934009743867930),(1355,2535600816102142132265419658395682),(1356,2028448958170856148560897942634506),(1357,12953452701),(1358,32040297801453765893636102),(1359,1085498366979743889),(1360,12765709907790410670109),(1361,14765621401),(1363,131954281513072),(1364,2028466290540442666484564878245894),(1365,122608500039855),(1366,15089733922307694616582),(1367,747788931341163510494201765926),(1368,940873120095320660024565923891),(1369,104580127014836859749089308),(1370,130857656139978),(1371,1139541563380826314),(1372,2535581007851665260734022372622370),(1375,1094503914685292727),(1376,2028466290842674116884622544617478),(1377,14942272563556993163270),(1378,14832697501),(1379,12952510521),(1380,16174817467),(1381,1925327),(1382,1932107468168052762),(1383,136903694680181),(1384,1612345848116297807),(1385,136902151209113),(1386,103366642786331),(1387,131954281414768),(1388,106115490046105),(1390,8117522258917835604108),(1391,986394433816969373),(1392,132506923557009),(1393,8523413676186657964167),(1394,1558295504352788539),(1395,114852675792886373922201692),(1396,1085498367650832529),(1397,133605831155925),(1398,76171477315286115515269330),(1399,12619077197076688879623),(1400,73450951463264434129682638),(1401,1094504467595583690),(1402,12953551019),(1403,16175128777),(1404,923349533773119624),(1405,1630361895557636173),(1406,8929066404873044705419),(1407,133606435250378),(1408,1071983720075436198),(1409,2765623197962785339163892241584405571975897102),(1411,589330793994185923643232075979),(1412,8929066404872709161106),(1414,170436315250743),(1417,139103993299131),(1418,133056679338189),(1419,12765664871794136965179),(1420,76171477315285565692346578),(1421,2028466290842674116885172300472338),(1422,106115490078898),(1423,1958104),(1424,1089974476467519658),(1425,1090000867967975594),(1428,576524531696156754),(1429,13208918158718316372047),(1430,1094498968963309715),(1432,69520134534379144305860742),(1433,1612416766616059942),(1434,139104060407965),(1435,139103993299101),(1436,8781690607368437637255),(1437,1058449279075868826),(1438,14020520895449146466411),(1439,1094478076094898330),(1440,1139516821147631786),(1442,121510599155912),(1444,1071983718196101225),(1445,8966176086144348250251),(1448,132507124637872),(1449,16175186113),(1450,1094477525197996179),(1451,1414234198319259698),(1452,16980582607),(1454,74962256325246109492125894),(1456,15503941839),(1457,8892330556458223648903),(1458,1540294300586934294),(1459,1540294300586934342),(1460,1094503917571219669),(1461,130853629116558),(1462,105562780467225),(1463,856725237389638869256136818714),(1464,71032730835103358228185226),(1465,12953297041),(1466,13892821145),(1467,8892393589807288295564),(1468,16980345009),(1470,8966176092743431471308),(1472,999912930018713742),(1473,38884340902553863061991737743418564634),(1476,132507124990127),(1477,98416425255046),(1478,8966135548799832473746),(1479,13208386729564038815782),(1480,1071957328373334151),(1481,1040432681274695830),(1482,71939609680754869359984774),(1483,8781690629910171271334),(1484,13651113095329869160503),(1486,576487143736950822),(1487,11437499272096421175334),(1488,1071983720074961031),(1491,1058442681200550027),(1492,21270183481367067735327128900281384994),(1495,13651113095330943262770),(1497,1080977172750008378),(1498,113259361722383),(1499,7600851269977205235727),(1500,4722830383870988599310),(1501,188022394601527),(1502,7600923311624432263215),(1504,91281500304216125042147366),(1505,132506923581615),(1506,8781708649255543324826),(1508,927847080649941007),(1509,73450729886136376067539078),(1510,6715407572583371096198),(1511,1071960077957988527),(1512,1139547061408858300),(1513,927847086019190848),(1514,824256600088977543),(1515,16175169711),(1516,1135043461848514738),(1517,1085464278964977830),(1518,8523328107792261324935),(1519,8781690634858308878470),(1520,8966189605742276296870),(1521,1035933472713662528),(1522,8966189605742343676070),(1523,1139543759182545066),(1524,121510666330258),(1525,1139541563380875451),(1526,139103993348271),(1527,1085495067438227601),(1528,133605495578802),(1529,856727051368718100774339076155),(1530,9298276038911934242894),(1531,9298248963432396005392),(1532,16175194339),(1533,1139547611231781052),(1534,927841585709244470),(1535,247615513981987629636415406086),(1536,139100771532939),(1537,1080949677777715217),(1538,1135028616763613340),(1539,1135029166519427228),(1540,1135026967361953948),(1542,122609775304850),(1543,8781690634856295686279),(1544,6494042137350181625991),(1545,1040432681274704047),(1546,8228076619823022727334),(1548,9298280542513844240568),(1549,130307094601894),(1550,13577348635934797389872),(1551,111225640025577860217970735),(1552,7969898747490334834833),(1554,1117025214578360496),(1555,235851150311446),(1556,12765628834750780792858),(1557,8191345281055680061597),(1558,131957033476281),(1560,1094503917571219657),(1561,8043735295270669844679),(1562,6863017556168821358738),(1565,105563317993536),(1566,1116994972370542650),(1567,1116992773347287094),(1569,8191327251807991447616),(1570,9298212923638247186507),(1572,15772401839),(1573,14899839129),(1574,15503966383),(1575,1794205),(1576,927841582420713487),(1577,16175055023),(1578,1071987015254663334),(1579,1612345848116142118),(1581,224308023345251),(1582,1135033563760001095),(1583,1085498363892588710),(1584,101167351849095),(1585,9150666055327894225062),(1586,999904675627532334),(1587,1116971881083052111),(1589,1071953480082661518),(1590,9298276032309361516649),(1592,9150639029324163661929),(1593,203417369329699),(1595,13651108587333000847410),(1596,13355924648408021327914),(1597,139104396099760),(1598,15503941807),(1600,4612208486017445404701),(1601,120960977551514),(1603,103366643605651),(1604,132506990764208),(1605,9298276039463032807607),(1606,139104395952285),(1607,1666395641519816795),(1608,139104127246514),(1610,1089984369185931377),(1612,9298249016208954138736),(1613,13872528070710124879897),(1614,702640714290946076),(1615,136904097628364),(1616,9150404784419448447030),(1617,11142090152090762821673),(1618,1540294300586934297),(1619,108203325485551235583762502),(1620,113643749955257346237980728),(1621,1058449279075877039),(1622,133605830647955),(1623,8191345281055143190685),(1624,102815746990234),(1625,842273747041968275),(1626,1094477526137757831),(1627,102815746990107),(1630,12618117945200270843926),(1633,9298262511619103187123),(1634,1558330689328922698),(1637,1071985919098495146),(1638,1040432681274720431),(1639,563016481593065532),(1640,601692661014597148005957599258),(1641,1135044011537268920),(1642,1892559),(1643,11437499272096421175318),(1644,576504187979350030),(1645,132506990534832),(1647,8486430115490425069607),(1648,9187564043226314096814),(1650,1053928081825685531),(1652,188029843734550),(1653,8633913996085943459883),(1654,12215058455),(1655,9150620988537844391975),(1656,1085495069049110694),(1657,2028471242602572963435951522136070),(1658,28455182449),(1659,1504245711217672239),(1660,1504258905692782639),(1661,170428060852262),(1662,11437247068317056942099),(1663,222109201014823),(1664,14942159963120948363279),(1665,8892402596457726746766),(1666,109412398870107956040917039),(1667,102266796662923),(1668,126454038577217),(1669,106115489980561),(1670,1099011913835569335),(1671,14899962009),(1673,15905988750),(1674,1035941176878358592),(1675,846763051944345693),(1676,123617277192009961460531234),(1677,1040432681274515591),(1678,837770698042949747),(1679,4612231018310575874088),(1680,73450582469829566572069018),(1681,8781650092015765282961),(1682,8965964399369407144070),(1683,1558357077675171899),(1684,63145794043468081231188187460934246448),(1685,62481180045575623294736281731837919280),(1686,1040453573605990535),(1687,113259898847297),(1688,1914089222441812010),(1689,8523413698178970861711),(1690,8781474434586323828871),(1691,14351864159359312551942),(1692,1085496717779509424),(1693,136905573728409),(1694,563012083009732650),(1695,16711925964),(1696,132507124981935),(1697,16175161519),(1698,96767560523912),(1699,72846562317888475188551850),(1700,761945),(1701,14899454105),(1702,1695833),(1703,16711803033),(1704,1396207697397170198),(1705,1071962825998852238),(1706,792729753094307879),(1707,14899962013),(1708,1071959527396786318),(1709,1085494517279613073),(1710,869292045398917268),(1711,16980361373),(1712,120960977617050),(1713,1139547611231649980),(1714,4722884429816101527578),(1717,1085498366979858608),(1718,8080624277618901082254),(1719,16711803037),(1720,2351232),(1721,132506923557057),(1722,16175161537),(1723,121510733488281),(1725,70370489188366),(1727,16711925917),(1729,67133518578307852735244229908847984674),(1730,91279249576271795492012046),(1731,282281160218219465731658104847),(1732,16174932144),(1733,1085498366912831664),(1734,16980312221),(1735,130857655943345),(1736,11585037196439035723823),(1737,132501688426638),(1738,842270998598467723),(1739,576519582752784426),(1740,4722884455657577725994),(1741,1558366973212573755),(1742,16242163826),(1743,16980123793),(1744,9150404801458388541468),(1745,13651153631026661253170),(1746,102815746990219),(1747,15906332826),(1748,71939609680759267473612934),(1749,22951780374),(1750,9187573052623585460403),(1752,9298262516566905512115),(1754,1071959527396614286),(1755,38689869460746877066993711),(1757,139104395952315),(1758,9150404794861318774800),(1759,235846989168654),(1760,511845830827585578781057061702583154311216),(1762,981870491076804751),(1763,1080983767806246939),(1764,132506990665904),(1766,1693423836756484184),(1767,100615380738087),(1768,91276150149420264703877134),(1769,119858981978135),(1771,12550643851),(1772,102814874558598),(1773,119857237680263),(1774,1058470172212813978),(1775,842259452317016200),(1778,584374197506482051784547475596),(1779,166029410197518),(1780,73450582451795925199634585),(1781,1085496715363197073),(1782,623997043402050974995499638963),(1783,995408227322675336),(1784,1040432130444902538),(1785,8634098644228005576842),(1786,13208337187767436369967),(1787,995412625906122888),(1788,1612345298024783910),(1790,8855491110951476633678),(1793,1062978719844131005),(1796,108203104088588605979025455),(1798,927825094242934862),(1799,8633945489401927565418),(1800,1094503367748329685),(1801,8486430115488344629263),(1802,126457193283751),(1803,62266173747773407411388550),(1804,7600851287570130280588),(1805,8855491099955487432747),(1806,1360130521396797482),(1807,927843781712404495),(1808,71939757164630518284009617),(1809,1134986279256989775),(1812,828762948696744074),(1813,12953542801),(1815,106115154288793),(1816,1080990361922953287),(1817,9298163395589433065578),(1818,138548935098393),(1819,138548935327868),(1820,9298240005716868702286),(1822,6936682921528885657740),(1823,9731948680),(1824,8965959893569615552647),(1825,1135026965348057115),(1826,9298212957725321977899),(1827,114852565058373786924490781),(1828,981886983817609243),(1830,4722929496602325114972),(1831,7707909931336695836263705259753531),(1832,34458075482580940895879186),(1833,16174817437),(1834,75264524673637914204905678),(1835,594283460808816671519097077902),(1836,1116998822675218584),(1838,8855121769051915231287),(1839,136349643374609),(1840,16711688375),(1841,138548666662929),(1842,12953510041),(1843,119856969154650),(1844,20771641885506027784754795814830170146),(1845,626470506440742849764356899020),(1847,103371644061172647422713878),(1848,576496490458316848),(1850,131951596797969),(1851,138548666826876),(1852,119307213283462),(1853,133051108687986),(1855,9335169527059756581041),(1856,856730678146176996341057290266),(1857,1080947483116953624),(1858,8633760840166997958711),(1859,4722848400468722704410),(1860,136355549028477),(1861,10470162497),(1862,1558296054712647739),(1863,1134986279256711183),(1865,4722848418613416288282),(1867,12886179992),(1868,10470228033),(1869,309517351981630540618521722909),(1871,74962293205222907937661128),(1872,1089995916675768487),(1875,138555110064257),(1876,109412398870107956041179215),(1878,113262583742542),(1881,96718788444595699669467183),(1882,1117024662808698958),(1883,1117024664687747178),(1884,1117024663614005338),(1885,1117024664419311718),(1886,138551351279740),(1888,113260167888974),(1889,103371201222221288081719318),(1891,119856968712221),(1893,1071959527396614283),(1895,856725236946691794672770834514),(1897,594280738806801738289658585130),(1898,8486322008206566809616),(1899,569514684835354529665783291946),(1900,132506655031500),(1901,132506655105181),(1902,103366643802266),(1905,119856968712257),(1906,130857655943267),(1907,11142761241211866308650),(1908,1094496219781619895),(1909,8855473083357954695207),(1910,105565330522141),(1912,119859653607514),(1913,1094478076094898315),(1914,105563317338129),(1915,1071953479747092526),(1916,1878051077896093722),(1918,8781690634857772146863),(1920,576523980396781594),(1921,9335115480016877248700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae405811d0f91 0x281219cca250bd1 0x8240f247978466 0x1c4c148872e83cb) (w 0x27ce0b287129237 0x230c086889d02b5 0xc5c27587ea913b 0xfb42c64a258626)) (q (w 0x1bf416a86ff0baa 0x13dc41b458d8c2a 0x2a962f885ef1062 0x240968a8506fd) (w 0x2aee1fa814e825b 0x25ca55ec0c31b89 0x3fe07f810306a6 0xc6621084270631))) (q (q (w 0x37b21a9cd3b01d5 0x334c26d831d06a2 0x85c5ed49738482 0x904126897295b7) (w 0x9cc0de826f15b6 0x71c549424d8116 0x9bc2f581a11492 0x132412284889493)) (q (w 0x135c26a849917d6 0x25fc2e085c31986 0x17ac120831b063a 0x83c773424584de) (w 0x56c65b8e968993 0x2c1601f8bb51ae2 0x318400f81b9014a 0x9bc23d8a490156)))) (q (q (q (w 0x2c2e06981a101d2 0x2c2c6c78af906f9 0x34c05581b9160a 0x17ac00f80e918c2) (w 0x684524847908f6 0x1fe257cce6104de 0x1fd43ff87fb18ee 0x2c2e5088e6e960b)) (q (w 0x208c41586771019 0x2c1474b8ac51616 0x2ac49788bf1132 0xfc32f88a710de) (w 0x2be424d84c11cc2 0x904114847908f6 0xb4074827301a6 0x91452485eb0342))) (q (q (w 0x298c137830e848b 0x2b143888c9e8cef 0x298e0b287489493 0x23ba57ccd7f1d2d) (w 0x72c05048ef8652 0x2c3e0b287e29617 0x19dc12280e915f1 0x3b0c3ef42458342)) (q (w 0x100623784008cef 0x2252177c2ef1d2d 0x4a41318e970b92 0x91429082ed1802) (w 0x294e52980ea8b93 0x1412fc25f06a5 0x9042e4823f048a 0x36c42444b1184de))))) (q (q (q (q (w 0x172458885c1164b 0x2ebc40445c984de 0x27343934b11901a 0x2cbe6138790964f) (w 0x159e2b383cf1621 0x3aa588ce6f0fe9 0x2d0e11f8245000a 0x9bc126890112e5)) (q (w 0xbb412281bd0b92 0x18cc24341bd8156 0x2d0c0558429037a 0xda20dec24504e6) (w 0x16640ed83210bb6 0x3a5c46f85c1044e 0x1004027812914a6 0x8fc1208c01036e))) (q (q (w 0x6f40ee8245000a 0x13e137830b0b92 0x5340328a530911 0x1960028129158a) (w 0x3a5c69d84291649 0x334c4b984d500ca 0x91411f8241009e 0x13e137830b0b92)) (q (w 0x19641a82090fc5 0xd4a0decbbd0ff9 0x13c24480050bbe 0x8fc122800504be) (w 0xb04600826f0482 0x1542027c245009e 0x13c74b8d3b0852 0x76e6eb826d1cc2)))) (q (q (q (w 0xa8c1508dd71d2d 0x76e02781db04f6 0x287a122c1bf098d 0x9364db8573087a) (w 0x2aa12fc3f507c1 0x4446bf426f842a 0x10a42e14111873e 0x86418743538546)) (q (w 0xfd606e840c87c3 0x35221ec97f0b85 0x164c43e44c79cc2 0x131c7308a188aa3) (w 0x5160a287fc8b33 0x3a9c39588ad1ce9 0x1cbc4568e5e8b93 0x3ad475385c90bea))) (q (q (w 0x131e7308599098e 0x3854434459992fa 0x2a9441c45c9832e 0x213c45e88f48bb7) (w 0x18ce47c84c68bbf 0x21a606a85ef1001 0x200c43482a113b5 0x131e2cc84c70c66)) (q (w 0x88426385eb16a1 0x4c2263c4c70076 0x13c13d459988c6 0x2f6420089dc809f) (w 0x121c51485b9055a 0x314c4cc8bf90aea 0x18ce12084c70bda 0x21a6017802d134d)))))) (q (q (q (q (q (w 0x321a43ec0271c81 0x2a45eccb30392 0x12dc5e548df990e 0x9f437d8cad1252) (w 0x22f61208007117a 0x13f43e9873710d9 0x131c25b849701da 0x12de120827d0bda)) (q (w 0xfcc22385051cad 0x1bec45e82c303ae 0x64c43e88691382 0xfca223c24104fa) (w 0x21a412089c11ada 0x111c55f853d10fa 0x1bec2f688bd0326 0x1d7a223c24104fa))) (q (q (w 0x1fd43e988031902 0x4a4097853705da 0x111c0058bcb1de6 0x17b445e8633098e) (w 0x15f44e083c90df6 0x111e12084b70aea 0xbb43fa8c811005 0x21b46ec86870ebe)) (q (w 0x7cc0c6853b026a 0xf242be844703ba 0x1bec25b89c10aea 0x17b412084c704fa) (w 0x111e2df87d283e7 0x376a25bc4c705d6 0x2704434887d1ada 0xa8c07584fd892e)))) (q (q (q (w 0x14dc24b8a291916 0x22f425b853b0a66 0xbb412082eb14da 0xfca075c5ed03e6) (w 0x14dc27e84970256 0x2afc0a888bd0482 0x2cfc77988df01d2 0x131c2f681f301d6)) (q (w 0x1f7c63b87d481d7 0x2be20f9c7db0fb2 0x2f9a25bc4c70546 0x13c13a44fd839a) (w 0x14161048e1a809f 0x1a1e74586d50eb5 0xfa36ac53117c9 0x14e459c47379432))) (q (q (w 0x237e77988de90d3 0x112247ac0071661 0x291474b437586ea 0x25ce22b8e9a8893) (w 0x262a342c5290d09 0x1e84122498b8bde 0x177e23d85de848b 0x351a3d0c31b1d3d)) (q (w 0x73c4504a198a5e 0xc6621483189143 0x149a479c4d511e5 0x17c472644fd89fa) (w 0x294e2978c5e948b 0x24321e9c31507a5 0x17d469545798af2 0x249e2fa8926921b))))) (q (q (q (q (w 0x27aa552c5291cd5 0x17cc37f49eb8bde 0x1bfe10a8c6a8be7 0x28b257cc03f1dad) (w 0x10bc4654a2d807e 0x608e8000885f 0x3652465c92907e5 0x244018412f825e)) (q (w 0x18a432382108063 0x228c182855a8423 0x3a9c0eb848706a2 0x210c753430581aa) (w 0x118422f8321060a 0x121423c80d508c6 0x319c50e430588f2 0x1cbc2fa872a8c53))) (q (q (w 0x210e2558c788c8f 0x2aa592c52b0aad 0x2296036807f114a 0x2cc639885ef0e5d) (w 0x2cc459cc8f90c8d 0x1cdc297894a9687 0x1cc0558b431a16 0x2d0e03684c700fe)) (q (w 0x2ac5a3c2131aa5 0x2d3e20d8926969b 0x17ac5a3c06d168d 0x131c38c8b4301aa) (w 0x7540eb8b768e33 0x30942f58c069687 0x75c47c8e530aae 0x1f3a5a8c221061a)))) (q (q (q (w 0x2d425adc7cd0bde 0x2c8c4164b5f860a 0x10ec2fe835906c2 0x262c3a14b77879e) (w 0x39ec73b8b77101e 0x229c475892f0dea 0xb1c085822913fa 0xa7c5e88ea70596)) (q (w 0xc2c43681d304fe 0x38ac1728af5061a 0x262e5af8305098e 0x345a5bbc15f0ec1) (w 0x2dee21d84350216 0x1c74437811d1b7d 0x3a2406c8e6702c6 0x2d7c38c8e651d06))) (q (q (w 0x2dfe26383051316 0xe7c10f8e210619 0x7473c8c08970b 0x75436980a313d2) (w 0x228c14f821f061a 0x2e1e5bf85c5060a 0x2dfe5c38b7316fd 0xbcc2358e7f0619)) (q (w 0xa7c71b4b879166 0x2e1c14fcb7f1146 0x225c67c8000970f 0xd843308951116e) (w 0x204441789fd145e 0x7aa5cdcea70f9e 0x210e0d480011086 0x43c0ad84070875))))))) (q (q (q (q (q (q (w 0xea41b088430eb2 0xb4456c484386c2 0x1b340d487430b8e 0x210c3e0876102ba) (w 0x262c38c830504b6 0x23ac3308b870aba 0x225c45b89fd12a2 0x131c4378611145e)) (q (w 0x57c6cf872895b3 0x15745cd8ad90ece 0x1c645af898b16fe 0x2e1c12d84c7060a) (w 0x1db42fa8768860b 0x1cde39b86288e33 0xc162638b5f060a 0x279a4c5c15f1805))) (q (q (w 0x7745c24ad99cca 0xc1456c84c70bd6 0x2ac468829e860b 0x38bc3a8429f860a) (w 0x2dfc23a873102c6 0xa7e14f8b73053e 0xc163e485f50f99 0x2d7c14f873701a9)) (q (w 0xa8451540d5898e 0x17c43b4429f81aa 0x17c471142a18ede 0x398406a4475943a) (w 0x131e0dc8b7081ab 0x134c49785671205 0x29f46838bd88acf 0xee40da824517da)))) (q (q (q (w 0x7ea39bc4951786 0x1c12481c9451996 0xb2a382c3930a2a 0x2b662f58b711286) (w 0x1f325afce431d01 0x89a5bfc73b052e 0x36d40554227813e 0xbb464885e6970b)) (q (w 0x1fd408e87be970f 0x29f60da8a7c9737 0x17ac5d1c1b50331 0xe6c1ca84fe974b) (w 0x240c5b843958bd6 0x1641c1439b8bd6 0x2eae10b8a529207 0x2eb60038009011d))) (q (q (w 0x26b64d682e515e9 0x1b45da8d590155 0x2ec66228810975f 0x1b45d7807f1709) (w 0x290652087a2970b 0x1ecc3ee828b1065 0x2ef617a89a2975f 0x2c72552c7051549)) (q (w 0xfe42cf4b1d85ca 0x358c0eb8a4287f3 0x2e9e10a8ba6977f 0x2f0e64484f91431) (w 0x1f3a5e3c07f0ff9 0xb76482875905ba 0x13fa482c25502ed 0x121c2f58489160e))))) (q (q (q (q (w 0x15a411488d2960f 0x2f2e2ae848b0932 0x1eba5e8ce310ff9 0x2eec5fe8bdb81ca) (w 0x1f4a5f2c40b0812 0x2fae01f87d9139a 0x1ac2177c2e905dd 0x196c427438f871e)) (q (w 0x343a32dc47b108a 0x15f45224bed88f2 0x2ff606a865e97f3 0x3a5a311c1a50c45) (w 0x8cc1f14c019a9e 0x300e1518d3a87c7 0x141a603c52d06cd 0x22b44f34507834a))) (q (q (w 0x11cc23d853b0f26 0x178c2db84d88f27 0x29c19d81d906ae 0xe42cd86d30212) (w 0x8542358473115e 0x3a5a2cdc46f13ba 0x1e4c239859b11a2 0x166c46886868b37)) (q (w 0x394307459b88e6 0x1cac39784c50652 0xec4c5871b0e4e 0xa9434380d5090e) (w 0x2ac4ee88a304fe 0x11bc23989e70d0e 0x1c4323459b8b36 0x27642db8a2a8c1f)))) (q (q (q (w 0x191e243803b0bc6 0x11bc23584d50641 0x135c323479396f2 0x74c5bc8451115e) (w 0x3c02323c3cf039e 0x178c2db810f1456 0x191c239876708a2 0x191e5bc81cf03a6)) (q (w 0x5743a18ad31de1 0x191c23981cf0ec2 0x1f2a323cb7908c6 0xfc14f811317ce) (w 0xa7e3548a2f0872 0x225c64a82150f15 0x71c1cf8361053e 0x118c406883108a2))) (q (q (w 0xa7e5bc84730ed6 0x20ac14f803b1b39 0x73c0e98bfb1046 0x1e4c45784d70c8e) (w 0xf3c371429f96f2 0x1fd43df875f0f52 0x126478184868c8f 0x2fec14f88af09aa)) (q (w 0xa7e5bc81cf03a6 0xd641b08b231055 0xfc10f8aae8d53 0x1b8e100818110ae) (w 0x27f40558213007d 0x1ab447586450dc6 0x74c1cf86a90872 0x3672356c113038e)))))) (q (q (q (q (q (w 0x2fec371c7ff08f6 0x2ff23c5c1cf03a6 0x1ab421c87b511d6 0x71c089878b0d52) (w 0x1dac231880d08a2 0x2fec4118b7908e6 0x1d32356c1cf03a6 0x1f7c3da835302d6)) (q (w 0x5ac12d8b2082d7 0x1e2e06a8be682d7 0x71c35687cb02d6 0x73c0e98bfb0ed6) (w 0x1ab65bc829f08e6 0x71c0b581c70f15 0x5ae0e781d317f6 0x27f401f821f1929))) (q (q (w 0x1f2c089843911d6 0x20c43ff86a902d6 0x22bc3568a751212 0x11440e3880d0ed6) (w 0xa7c5bc846308e6 0x5ae0e781d317f6 0x37411989311731 0x1aa639987610eae)) (q (w 0x1a9c3728b9912c9 0x191c4d283cf0d92 0x16f42be86a916b2 0x114413f82a5055e) (w 0xa7c5bc846308e6 0x170c10f826301aa 0x39c2323c16b053e 0xa7c10085c304fe)))) (q (q (q (w 0xfdc44442d385a6 0x15f42e282d30f4a 0x73c0e9803f0bc6 0x8cc26942d396f2) (w 0xb4c3b08757079e 0x15f45bc846308e6 0xfc0e781d30bc6 0x2de4239844885a7)) (q (w 0xa7c16983f786a6 0xfda0b5c16b0c8e 0x2f9c3ac429f853e 0x1c740b4873a85a7) (w 0x5843dd821f15a6 0x74c5fd82d31142 0x73c0e38b7908e6 0x329a0b5c16b053e))) (q (q (w 0x11cc778429f8652 0x260c45442d388f2 0x3a4c3b343f7807e 0x170e01f83f702c2) (w 0x43c08e82cb0eb1 0xec28185c30216 0x76463d86d30396 0x17ac026809d0bc2)) (q (w 0x11cc228847908f6 0x1d6417686d8809b 0x276085810f023a 0x170e1658abd058d) (w 0x1c00482150129 0xd6455945e381a2 0x1d9c0e385c31b1e 0x56c30d88eb1852))))) (q (q (q (q (w 0xc0c16885e301a6 0x11442f5875f0eb6 0x804036827f007e 0x1642f045c3813a) (w 0x1f4c0e983f68bc7 0x2742e181c702c2 0x11ec2f5804d014e 0x11ac239845108f2)) (q (w 0x236c33882d308fe 0x11ac23981091c7e 0x136239868708fe 0x11cc3438039115d) (w 0x367c59c404d809a 0x4263668e48813b 0x1d9a169c10b135a 0x35ea1fbc72902be))) (q (q (w 0x2ed44b280e50c52 0x228c055803b054a 0xb4c4688d9f11f2 0x354239847908f6) (w 0x5ac4d1404d809a 0x11fc06a82f3061a 0x11cc0268e97009a 0x5ae0b08758809b)) (q (w 0x1d9a169c3190911 0x5843b0876b162e 0x1f1a18cc86f0d56 0xc643e087cb12b2) (w 0xec43786ab120e 0x11ec2f3851b0a42 0x11e4084803f009a 0x1dac1e7896288d7)))) (q (q (q (w 0x17ac18c81610ec2 0x11ac0b5886f0d56 0x16fc23c8109007e 0x2724483416b88f6) (w 0x5ac1698319807e 0x11e4084804d08f6 0x18441fd416b9d2e 0xfee1948a3885a7)) (q (w 0x2adc1ac82d310dd 0xfc2f581cf114a 0x1aac21d8ef088d7 0x11ac55b835910de) (w 0x42401f804d0bd6 0x2a8a235c03b08f2 0x16fe4a58903073a 0x1f6a2e1c1d703aa))) (q (q (w 0x39470d88430412 0x56c0f481eb1de2 0x1aac32286131292 0x17a451786111132) (w 0x1fc084803f10de 0x5e42e180ab0c37 0x1ec22e1c55d18c6 0x34c072827d1086)) (q (w 0x25240bc815b1de2 0x226435586450c26 0x17a4517861b0c22 0x42401f807f10de) (w 0x186c2df80aa8c37 0x7540eb85c30ada 0x1342f589cf177e 0x11e401d855d1d2e)))))))) (q (q (q (q (q (q (q (w 0x16fe23d846b02d6 0x3bda2e1c1611b41 0x186e2f5806d00fe 0x28c481839d13b9) (w 0x17740ea86870912 0x16fc24b8a1f039e 0x11e423d846b1466 0x5ae0b58e97009a)) (q (w 0x179c74b85251545 0x186a0b5c04d02d6 0x5aa235c1cd03a6 0x17ac0b5824f0a42) (w 0x6a42e3416b809a 0x148602688b2849f 0x5743ab416b82d6 0x16fe06a87908a4b))) (q (q (w 0x1eac06a81650fa9 0xc622eec479023a 0x17740b288b3166e 0x5ac026847908f6) (w 0x1c4c37f80aa8c53 0x56c0b3806d00fe 0x35439e8743023a 0x1ce406a803f1ae2)) (q (w 0x11ec2f586290e82 0x123c594462988f2 0xfb41f48a910c8f 0x181c35786bd08ba) (w 0x3a341ad83630bf6 0x16fc3558a5f0876 0x1d3401f811d079e 0x1d043a187350e7e)))) (q (q (q (w 0x38c06c80df01aa 0x11ec2e2862919da 0x16fe23c816b0272 0x2cd2314c0d51779) (w 0x164c31487d308d6 0x17740b2815b139e 0x5ac2df847b01b2 0x11ac1694593809a)) (q (w 0x1d242f38a5f06c2 0x4743558b3705ee 0x18442c987410e86 0x5ac23c847b10de) (w 0x358c3144593809a 0x164a2eec04d05ea 0x5ac2df85dd007e 0x1d244c4882c8b27))) (q (q (w 0x1d0c4c4880e8b7f 0x306c05585bf129e 0x196437a826902f2 0x17a4453850912a2) (w 0x24ec01d85e70cbe 0x323459b82f70afa 0x13423c89cf177e 0x177401f859301ca)) (q (w 0x5943a742f782d6 0x1f622eec7e10b7f 0x1f7a353c7dd124e 0x8cc354c74d02ca) (w 0x24ec356c03f141e 0x2ef417b859301ca 0x1b362c9825b02d6 0xc2c2f285b90911))))) (q (q (q (q (w 0x1ab22f2c04d05ea 0x1d3236cc0e504fe 0xa243ea46ff8512 0x2e6435442898e86) (w 0x197c356892f0512 0x164c23c857d01ca 0x5ac36685e505ee 0x19dc5b286fe8e9b)) (q (w 0x21bc356869d0512 0x1d3436c85c10822 0xbdc36685e5007e 0x5ac23c859301ca) (w 0x1cec0b287ba8513 0x179431442898512 0x2a8a144c16b0512 0xf0414442f780d2))) (q (q (w 0x1c6a0b5c04d02d6 0x1c8a144c7a502ce 0x1d0a1e0c7d502ce 0xfc3ea880f1936) (w 0x17065518e968b27 0x1d922f2c27f1605 0x5843b4876d10b6 0xc8c36d8d148c53)) (q (w 0x1b3644b8a2e8d5b 0x1b66163856d15b1 0x197c3c882d31df1 0x27e237fc07f06c2) (w 0x1eac6e989230516 0x1d3603f86ff101e 0x39450388c502b5 0x20b43d8807f0516)))) (q (q (q (w 0xfbc0b5474d8e9a 0x17ac5e743ef809a 0x5ac17685e703a6 0x1bfc3ed478b809a) (w 0x2ac290874d0faa 0x100423c84fd1ac6 0x8a45898dbb0076 0x179c6d3810b170e)) (q (w 0x1e2c0b5804d05da 0x9041b483ee89fb 0x273c5c3840109fa 0x327c026c04d02d6) (w 0x273c02689470802 0x202414f880686d3 0x2b5426943ef901e 0xbb427ec3cf1e02))) (q (q (w 0x15f406a803f08a2 0x42c780452186d2 0xbb429088870596 0xda406a803f08a2) (w 0x3b8a290c04d1b3a 0x171429088891156 0x3541b4804d08c6 0x179c239859886d3)) (q (w 0x3bcc59f88bd039a 0xbb41b485ed10da 0x74411342ed809a 0xda62d18486844f) (w 0xa5c3ab80d50eb5 0x13c441445218522 0x8243fe88311016 0x346a2ccc03f00ca)))))) (q (q (q (q (q (w 0x61425945e78546 0x23b43644185865a 0x1cca364c3cf16ca 0x157454045218a42) (w 0x1e2e57a82ca8e9b 0x2a3c2f88ac90e55 0x257c2688b308f27 0x155c2ac85091432)) (q (w 0x2ac395852f0436 0x44c0d281a9113e 0x1e4c38e897305b2 0x115c1b085c501aa) (w 0x115c0898e928f27 0x33f23c9c793007e 0xe3427540e181c2 0x6742574387870e))) (q (q (w 0x2f446948238346 0x125465648438486 0x19c412e866e90af 0x6a430a8953173a) (w 0x12343e2425d85aa 0x29c43f148878f8e 0x142442d857d067a 0x33fc5c748898a16)) (q (w 0x1f5c44486ed0cf6 0x229c4b586f50fa2 0x216c49384c5007e 0x61a286c50d0a16) (w 0x1e9431b89ef1302 0x12ac13086171b2e 0x1ddc3eb803f033a 0x151c5ce4017802e)))) (q (q (q (w 0x12bc2728c65007e 0x102c3e9847d002e 0x1f7c3ea89b30812 0xf9c1f68581086a) (w 0x22fc4fe88eb0a1a 0x131401f88a712d6 0x249c42d82570afa 0x25c419040178fb2)) (q (w 0x25ac4a041878dee 0xea45dc88a709d2 0x3362130c3290d9a 0x2f821f3c03f17c6) (w 0x60c25944ab8a62 0x56c24582d701be 0x69c68a8b710fc6 0x134430896b034a))) (q (q (w 0x229c5358a0508f6 0x1f443eb803f0bd2 0xb5e3ea811d0fb2 0x28143ee81a515b5) (w 0x23438f87d3077e 0x47416b80ab010a 0x269c13e87bb0452 0x94002803f00da)) (q (w 0x9c01484ab0faa 0xef45ff859c85af 0x1f4c68a86cd0752 0x1b4042808d0e3e) (w 0x343bb87d7007e 0x18f40d743bd8faa 0x35ec08d8ac3023a 0xef405584e59772))))) (q (q (q (q (w 0x1b416b87a501ca 0x1ddc3e8803f09c2 0x12ac3ec87d5001a 0x1eea16bc0270052) (w 0x56c3d2811d134e 0x21843bb87d109ca 0x1a1a1dec03f0bd2 0x1f8a272c0871a96)) (q (w 0x25c455816d078a 0x180431284e50122 0x37c3bb87d1034e 0x269c3dd80d90e7a) (w 0x341de80e50f4a 0x2ac036802509c2 0x9c01484ab0fb2 0x5f472844e5807e))) (q (q (w 0x139415d81eb057a 0x1e944d387bb023a 0x184c1de80e501be 0x1b405585e90c8a) (w 0x1f5c01f84e10aba 0x1f643ea8025001a 0xb5c01380290956 0x34216bc2d71892)) (q (w 0x11944b78e97084e 0xb5c23c848508be 0xb5e0038025003a 0x1f543ed836107cd) (w 0x13962628e08877b 0x13a6535899d0b8d 0x143638f8d4b1de9 0x5940b38d4b0e25)))) (q (q (q (w 0x151e343850d8a1a 0x16761e789931d19 0x18065b48c310641 0x2e3c2a18937075d) (w 0x2524017885502f2 0x1f7c246803f145e 0x21c06a87db0fba 0x19dc23189ce8c2f)) (q (w 0x15fc13d87e301a6 0x249c362827f0afa 0x14b43ee85370fb2 0xfc3ef86150de6) (w 0x12dc13d462581aa 0x274c62144b7873e 0x19dc1d7835906d6 0x12dc069802d16ca))) (q (q (w 0x185c6a686250fc2 0x21bc517869d1292 0x1f6c3ec87dd091a 0x23a429985370a5a) (w 0x11ec043803f0fbe 0x5a1b5c0d50016 0x13bc08887e10836 0xebc0ae83590eb6)) (q (w 0x21c074802d0e7a 0x6a429687dd092e 0x252409a87bb0fb6 0xfc1cf8533145e) (w 0x313c3ad401781aa 0x3a1c516810d0faa 0x1f6c00b827d0452 0xfc1cf8533026a))))))) (q (q (q (q (q (q (w 0x348200bc0d50f76 0x42c51687d5150e 0x2dac24b80ab1d0e 0x3ac3dd803f09c2) (w 0x9f411480d5073e 0x44407687da8223 0x5c1da8333005a 0x21c48b839f01d6)) (q (w 0x29200bc0d508f6 0x1f6c0d48b9d0402 0x8405585c90a66 0x245c00b8179031a) (w 0x3ac3dd8087007e 0x5e06a839f08f6 0xdaa010c6a70fc1 0x2e4200bc00b002e))) (q (q (w 0x21043ee4111811a 0x22dc0d4871f0a5a 0x23a406a803f145e 0xcce06a87db0f76) (w 0xccc05581350221 0x2b2c06a800b073e 0x4d609586868223 0x112c06a84650d0d)) (q (w 0x29b411485690792 0xfc4fe892f026a 0x126c51b87d9091a 0x11ec07587df0016) (w 0x1f6c1cf80170222 0x56a09ac0d51596 0xd941ea80b101be 0xf3c594825300e2)))) (q (q (q (w 0x123409a81f30faa 0x1aac4978a370fb2 0x126c3c889fd0c22 0x2ac23d80eb0fbe) (w 0x1f4401f825b073e 0x1c7c005800d0eee 0x1f6c00b8111055e 0x356209ac0d51596)) (q (w 0xcce0c6808d0a76 0x2c00b8111026a 0x4460958e8a802f 0x52a09ac1670e51) (w 0x97e232844b04be 0x35400b81110d0e 0x4461cf847d01d6 0x11f4075812b04bd))) (q (q (w 0xd471f425f873e 0x21c06a825f1d2e 0x71c58541118222 0x1c002811084bf) (w 0x3ac29b83348223 0x323c40c4335873e 0xd96251849d100a 0x1c8c3978da30e61)) (q (w 0x1cc4262890c86d7 0xf560b3872f0e4e 0x35fc1ea859b0909 0x1bcc1818ad70d0e) (w 0x17a430a86730dba 0x5c06a803f041e 0x9fc19a8005000e 0xf5419980aa87ab))))) (q (q (q (q (w 0x12762b389fc87ab 0x12de3938c770e51 0x1c00b83c102ce 0xfc4fe892f000a) (w 0x3674088833501aa 0x29ea19ac39f01d6 0x3b41ea83350452 0x3aa19ac47b12fa)) (q (w 0x1d3a1eac39f08f6 0x19e2277c80f194a 0x1b14193838d0b02 0x19e22b3cb67183e) (w 0x105c2098c1f071a 0x1d2c2b3873f0e96 0x16fc0b287430e7e 0xd9423d8d9d1a12))) (q (q (w 0x1a7436e86f3125e 0xfc3c8861513fa 0x14003801701aa 0xe7c0558335012e) (w 0x10b200bc11107aa 0xcd4043847b16c6 0x21c71f4017802e 0xcd400b8111806a)) (q (w 0x5c23d8916802f 0x5e1998335010e 0xcd401a8429020d 0x21e00b82a301d2) (w 0x5c06a8d6f1d2d 0x1a742054017810e 0xcce2dc8486810f 0x2f447a81bf1419)))) (q (q (q (w 0xf0c24a82410bd6 0x6340d88ada817b 0x3544498e96866b 0x17f4084854e871b) (w 0x9da1eac229047e 0x27741cc80a701fa 0x540738243090e 0x153e06a8e970d0e)) (q (w 0xf5406489110265 0x29c1e780f901fa 0xe641ee854b1de2 0x2774210842912de) (w 0x540738487071a 0x1a1c74b88ab1d7a 0x153c6ce845101aa 0x18c62540c9890a))) (q (q (w 0x2c04180150146 0x1a1c74b80c90222 0xe644ee406381aa 0x1ad2064c487090a) (w 0x242c60f83bb02fa 0x1d9431487690652 0x1d743a98af3144e 0x4ce51788550dbe)) (q (w 0x46c67b8aef1551 0x1d9c7678c2906c2 0x1aac0578d9d0266 0xfc3c888990d3a) (w 0x1d7c3a987630eb6 0x10a42a584111126 0x1ac2099ce97090e 0x122c5738ea915f6)))))) (q (q (q (q (q (w 0x1d9436a84bb0ece 0x32a420b84130986 0x1d743b188510b5e 0x37020bec8a70dea) (w 0x16941db867f041a 0x15dc1e48bbb082e 0x5f42be858b0b12 0x1bd445f826902f2)) (q (w 0x229c46a86730cb2 0x1d6c01f865f0bd2 0x3943ae87530ec6 0x197c4a88a070452) (w 0x17a432c8a2f0dbe 0x224c44d417d807e 0x134455438d88f2 0xf5604280aa8733))) (q (q (w 0x10443b0870f16c9 0x36743af884f17da 0x2c0c36a876487bb 0x1b44938369032a) (w 0x170c1c2820901fa 0x2ac05380a30a96 0x324208842913ba 0x4444278bed0cb6)) (q (w 0x18c74c8e8b002a 0x1d7c29f82f90076 0x18c3ab80e507ba 0x1d7c74c85f90076) (w 0xfa42e940c98a7e 0x346433f858910a2 0x185437e86710606 0x185436e854d0996)))) (q (q (q (w 0x9fc1588da081fb 0xc0c2a285d48563 0xa542d58a2286d3 0xa143ab43dd8526) (w 0x1d8c16e875b01aa 0x360a142c5c50ea6 0x32a42668a9704a2 0xfa62bf85f50b5e)) (q (w 0x95414282af05c1 0x19ec33683e907ba 0x1bf437285110cfe 0x229c66789eb0dba) (w 0x1d743a987630c2a 0xa162bf8a450bea 0x1afc24783cd1651 0x27ac12a8a970c16))) (q (q (w 0x1d743a98763199e 0x68c2bf8a450bea 0x216c2fa85b10b5a 0x1db42fa88590afe) (w 0xd14209828484ab 0x17d412a86150de6 0x115433f42558eda 0x121423c876108a6)) (q (w 0x1be426584cd1a32 0x1d743a987630ba2 0x28ec217428588a2 0xd6418d86f10646) (w 0x2ca424584ff14d2 0xec23c8761079e 0x1aac29f85eb08f6 0xb863b685f510de))))) (q (q (q (q (w 0xa4c3b08453152d 0x27744e185ad162a 0x142417084830822 0xa1438185d50ece) (w 0x15742e2875d0ea6 0x185437e86f308a2 0x1db42bf82550bea 0x1aec1948690850b)) (q (w 0xf3c5b2840f1652 0x1d84072845509e2 0x1d5c52a803b08f2 0x1d8c142875b01aa) (w 0x9542bf853f0eba 0x1db42fa886f0d3a 0x270c20d873284ab 0x9563b682550a42))) (q (q (w 0x10da142c1d70a01 0x21946c342e191da 0x12421a2c1a910ee 0x5dc3168d011772) (w 0x34141a282050c06 0xf3c25442058352 0xf760268484868b 0x1c521f4c04d0a1d)) (q (w 0x191a217c7230f26 0x181c49686bd0b0a 0x3bf2241c36306c2 0x1aac21a44a98a72) (w 0x5d463c877e8977 0x1bbc2c644cb82e2 0x54c13344ff841a 0x1964140822b14d6)))) (q (q (q (w 0x116a140c2d50bd2 0x8cc4a688c3023a 0x184c10684ff0d66 0x17cc1c582d50bd2) (w 0xd1c429445b8502 0x19bc2a682870716 0x17a43398cf50dbe 0x17cc16a870307da)) (q (w 0x1fc43c2845b0a16 0xfb429f8e891036 0x142c2f982d50e06 0x3a2414087cd105a) (w 0xf72140c7cd0a7e 0x114c614428788e6 0x124435e867b1586 0x1fbc3c1832b0652))) (q (q (w 0xf44518445b9032 0x116c37883a90796 0xd8475483b70776 0x20643f787830076) (w 0x252443786ab1132 0x20e441885db145e 0x114c1e589d888b7 0x14062d9883689ff)) (q (w 0x14861738af50f29 0x15160af8e2b0e59 0x15143b582e712ed 0x5ac6ce454581aa) (w 0x283a0b5c5450bb6 0x7a44ce84e9158e 0x153e2f4864503ce 0xb4413f84e904d1))))))))) (q (q (q (q (q (q (q (q (w 0x153c100830d061e 0x1ed2274c5e90cb2 0x13a22a7c0d501ca 0x1ed440c87ef00fe) (w 0x1f2c08e854f01aa 0x15143ce86e3101a 0x11e46ce416b82d6 0x13a6354816b82d6)) (q (w 0x122420884290a01 0x142426185d908a2 0xbfc41885570ab2 0x1bd43ce82010412) (w 0xfc4fe88d5114e 0x367402688390bd6 0x14060b587df09d2 0x243426686310c05))) (q (q (w 0x129441b8deb1062 0x2dc413d84990546 0x20ac06980e30f6a 0x8a437f815b140e) (w 0x1e7c163810b0252 0xb6c3e581a502f2 0x19bc0f381e905a2 0x1dac39685010606)) (q (w 0x20e40b0816700fe 0x11ec026880d0ffe 0x20643c18d9d08f2 0x184427487df0f3a) (w 0x229c30686f510de 0x19c451788b70dbe 0x4a60b5803f0c2a 0x130c2d58ce90979)))) (q (q (q (w 0x2ae4229867c85b7 0x126416d854d0776 0x42c08e87cb178a 0x1ed413d80d302b6) (w 0x1fbc3c182930516 0x1a7430887df1032 0x27f446a86df10de 0x20e413f86150ce2)) (q (w 0x6740bc81e7034a 0x22dc3ce807f03d2 0x20c40b5803f145e 0x15f453085d685b7) (w 0xb6c41b84291a76 0x27f446a845b1056 0xc0417e827f007e 0x17ac0b587df0252))) (q (q (w 0x1ffc2748479101a 0x3674026883908f6 0x12f6214861885b7 0x56c08e8da50f95) (w 0x9ec06980e91716 0x20dc14587b504ea 0x6940bc82db097a 0x1fc3b581e703d2)) (q (w 0x13440687ff02c2 0x3674180847908f6 0x184427487df0f3a 0xfc51788b710de) (w 0x4a6094827f02d6 0x121442780151b15 0x1841c0416b88f6 0xd242d584ce80c3))))) (q (q (q (q (w 0x14bc68142db8346 0x133e1488268897b 0x144a1fac41b07e9 0x1342f644e988f6) (w 0x8746d385568a03 0x17ac094882b08b6 0x144e0268479101a 0x1f2c28982eb1675)) (q (w 0x2034094810b023a 0x1cb40b0876b08f2 0x1b447b451382ce 0x2dc22a2c5eb0252) (w 0x6d45d381f71d42 0x56c07287b5042a 0x11ec2f581290a8a 0x176c23c886f0c22))) (q (q (w 0x255c3ef4545809a 0x1cb40af81670ed6 0x37c2c8454f8252 0x1424311456787a2) (w 0x8742ab82d30c36 0x20ac1b0845b0876 0x17ac094854f0a8a 0x23ac23d87ff101a)) (q (w 0x176c23c886f13fa 0x14843ef4129809a 0x474289876b0f96 0x2034094810b021e) (w 0x14ec691412988f2 0x4a60948d9c88b7 0x1f4a289c1471d2d 0x1f7438f83bf11c6)))) (q (q (q (w 0x6d40fb8217042a 0x1e3406a8539031e 0x303c4f1454581aa 0x153e29c818f03ee) (w 0x14e40c7855718c5 0x3543c685450936 0x1e3429c8da88b13 0x2245b6458d81aa)) (q (w 0xa8c39e858d0b23 0x126c29c8ba10b12 0x3543c68c130a8a 0x14e40c781ef18aa) (w 0x7f20f7c0d50f1a 0x63c0f78589838e 0x7be06a878d0a72 0x35400580e70559))) (q (q (w 0x166e0738ef48b1b 0x63c0fb821718c5 0x7bc2a2849b0a72 0x1cf22d5c0d50f1a) (w 0x3540738bdf0b22 0x2f4a2c8c539031e 0x1644005808b0102 0x96c2d585a1111e)) (q (w 0x151424d8ae3094a 0x3543c681ef1202 0x1c7c1518ef48b23 0x2e4c10b821518c6) (w 0x126c0f781f70b22 0x15143c68539031e 0x166c46941ef81aa 0x234045800b0486)))))) (q (q (q (q (q (w 0x22e06a878d03de 0x236047821700ad 0xd7433f4591804a 0x365c55684170826) (w 0x122c0068a05146a 0x7dc2a781a513c6 0x234c3dd8229042e 0xfc2618591134e)) (q (w 0x14e43eb87d10eee 0x22c3e985450fb6 0x1e340c781ef0e3e 0xd7613f80d50fc2) (w 0xd7447f80290119 0x22c3c6818f0a72 0x304a046c0d50e3e 0x1a94046435d842e))) (q (q (w 0x25a406a878d06ba 0x35438f808b0fa6 0x2362c489008117 0x1e3429c818f0116) (w 0x8543c6408b81aa 0x144a1aec08b01aa 0x39c42181c90396 0x2c12188d3016a)) (q (w 0x63c0fb805703de 0x22c1ae88690a72 0x56a045c0d50f1a 0x62e0c580b5823a) (w 0xb2a1aec41b165d 0xd640d2844d167a 0x113628589d309da 0x354292841111e1)))) (q (q (q (w 0x4f409d86688a27 0x153e16c8cce8a8b 0x2aa2c4c57f0e05 0x238c05545918a5e) (w 0x16ae2468ea88b37 0x8a255c4ab0251 0x17ca011c3b500d2 0x6a45d445c58a12)) (q (w 0x8ac11882048b93 0x172432289490466 0x268a102c5e9145e 0xba406a830d1142) (w 0x10040268c4a8b93 0x3544bb44018b92 0x1d2c06e87b28b93 0x118c026869a8ba3))) (q (q (w 0x1d0c20d880e8ba7 0x176e206840f079e 0x13dc2ae82630ea9 0x1224214803f054a) (w 0x1fc37042638852 0x33b41e78329023a 0xfc06a847b0ff6 0xb6406e88e48bf3)) (q (w 0x17e46bf87670226 0x33843a4881f0302 0x1a4c24d82631012 0x13dc707855d0466) (w 0x3543d881dd0b42 0x9a2131c829007e 0x207c0c083290c3a 0x1fec20880dd1332))))) (q (q (q (q (w 0x1ec414885df090e 0x17e6026803f01aa 0x1342fc88ab0e91 0x98c49e85ef1c8a) (w 0x2b2441481dd0f8e 0x20ba2fcc03f1052 0x14fc2f88eb707d2 0x11cc0cd45f98bf2)) (q (w 0xf7423789dd0e76 0x17e40d4804d090e 0xfa0cdc03f0802 0x1d54244460b9592) (w 0x1cc42f8872a8c2f 0x1ee42f887b28c33 0x398a30dc03f01aa 0x38ac30c82e515a6))) (q (q (w 0x39d230ec03f1d4e 0x2b4c30c861d0be2 0x182c75382e51c56 0x1efa305c19b007e) (w 0x1a744a08b651a9a 0x187632a865710aa 0x614196801b0d95 0x220c38e806f0066)) (q (w 0xa0c14682350e02 0x1874134826b04fe 0x1ef43e1803f01ba 0x185a00dc1810352) (w 0x6c39d82a50852 0x157434987c1007e 0x6a43e28b5b09ee 0x157424d8ce1110e)))) (q (q (q (w 0x2d6c2f887c909ee 0x66c3058ceb1c8a 0x6a40ee803f01aa 0x17d43db401b8bf2) (w 0xce01f80d50f66 0x1eda037c221007d 0x1d420c2c7b90bde 0x57422c819b8be2)) (q (w 0x183450342838542 0x186403881e70c82 0x8a4185827f043e 0xfc00d861b0402) (w 0x1544124428d80de 0x1c62196c03f01aa 0x2e46ae809d02be 0x35419682470186))) (q (q (w 0x1004146806f007e 0xfa037c28d007e 0x1be037828d861a 0xa62196c15f0c31) (w 0x208214cc4870852 0xa822f7c8270be2 0x386401f832d05e2 0xcb617281d5048e)) (q (w 0x33540ee803f01aa 0x17e617282488beb 0xfa305c0710c31 0xa6430c461785ca) (w 0x394329807103aa 0x186c2fa85ef0302 0x1bc114801b1d4e 0x73c037803f05e6))))))) (q (q (q (q (q (q (w 0x73c196429980de 0x35414c804d08f6 0xa6603781dd007e 0x35427b855d0bf1) (w 0xcb614c806f007e 0x15cc38386991435 0x2c9424b85570bd6 0x75c1238249018e)) (q (w 0x1bc01f80d505ca 0x61214cc32d0532 0xa620c2c03f01aa 0x358214cc06f039e) (w 0xbcc14c432d88c6 0x2e7a037c06f007e 0x22dc30688651442 0x8cc15b86650cc6))) (q (q (w 0x4a214cc181007e 0x17e614c85f597b2 0xfc52b818516b6 0x125c168806f0036) (w 0x17e40c2461d894a 0x129424b806f0036 0x25cc66d87a8830b 0x1a4c0eb87570f56)) (q (w 0x98c14c87b905e2 0x6c06a818509ee 0x61601f82d10a7e 0x1cec17881690eb1) (w 0x187401f81850e3a 0x1d920c2c03f05ca 0x36243fc897305e2 0x1f1440f8693100e)))) (q (q (q (w 0x157424d8ce1104e 0x6c01f80d509ee 0x6160ee81850c2e 0x2d42131c47b1ad5) (w 0xfc06a8e5917da 0x295c26e4185830a 0x155c2ad83550a56 0xfc0eb8b430da6)) (q (w 0x4a20c2c28d030a 0x8840c244f78af6 0x1b442764185807e 0x13b60c0848d03d6) (w 0x156e01f82210519 0x156a2bdcc4b13cd 0x61601f818505e6 0x29ba2adc1c71681))) (q (q (w 0x1544399812901ae 0x1c643ac875715a6 0x27206bc03f01aa 0x57c1858449054a) (w 0x18340c280d7007e 0x6c10081e70c82 0x357c037828d0ab6 0x20a204ec5eb007e)) (q (w 0xcca06bc82f0be2 0x2741858ea70bd6 0x11d2199c03f030a 0x15043e44449830a) (w 0x4a45c78b9f09da 0x125c2f785750302 0xccc22481450a6e 0x87c163830b04fe))))) (q (q (q (q (w 0x1904306896b038e 0x1bc00d820103ce 0x27406b803f0c36 0x27601f830d030a) (w 0x202a06bc1851439 0x35fc14143338be2 0x13da224cea70bd6 0x13b61e4848b0ac2)) (q (w 0x66a224c1850891 0xfc06a85d101ba 0x10a458f419b8c36 0xbcc0c28ea70892) (w 0x13da04ec03f013a 0x125c75d83c90532 0x3ad43558537086e 0x1a2c15d83610cce))) (q (q (w 0x11442318eb90226 0x1bc00d83050d1e 0x357c38c8eb70066 0x6e0c285eb1d4e) (w 0xfc174855b0519 0xa3410f860e8067 0x6c168809d007e 0x614753806f0066)) (q (w 0x1c45ac86188037 0x295c2794033976a 0xfc305821f061a 0xfc6cf803280df) (w 0x2742f5818500de 0xfa00dc5010036 0xbc4141403385e6 0x3a9c01f8a57061a)))) (q (q (q (w 0x2760c2801b00df 0x1d42141c21f007d 0xa0c30c816314a2 0xfc04e80d70be2) (w 0x6e0c2801b1d4e 0x2763e485f10f9d 0x33fa06bc3331021 0x5fc090811f0c0e)) (q (w 0xb4413582b91732 0xc2c32c8613125e 0x1a7c34b8175062e 0xd145b286e704fe) (w 0x146208fc233007e 0xc2c168811d159e 0x186c08f8411007e 0xc340e98b22823f))) (q (q (w 0xaf41688359034a 0x157401f894d1122 0x1aac330811d0466 0x9fc13386570ca2) (w 0x186c00d8233023e 0x2dcc23a411f8336 0x5a430c4121807e 0x13b420741698542)) (q (w 0x8a442a869d1282 0x9a447286550cae 0x239c2f781810652 0xc3416881c903ae) (w 0x4740908169043e 0x66c30d803f04fe 0x47c0948acb028a 0x35e515801b01ae)))))) (q (q (q (q (q (w 0xfc17285c9007d 0x19540c088b8823f 0x1d447382670bde 0xb1c30c81d30452) (w 0x2bd4100828304fe 0x51430b830d0616 0x35c04e811f1596 0x6c01f861b0336)) (q (w 0x6a03ac69307d2 0x276344803f1ae6 0x6a03ac01b00ea 0xfa447d409d813a) (w 0x21a03ac075013a 0x2bc4094409d8792 0x1d401989a281af 0x3a9a019c03f01aa))) (q (q (w 0x6c01f80331aea 0xe64753403380ea 0x13438640758066 0x6c1108c88823f) (w 0x6c28b8075007e 0xa94515401b80ea 0x6e01f80330036 0xa32019c07f0169)) (q (w 0xfc00d80ab0426 0x2d62088b6480eb 0x1d601f82f300e9 0x3a9c10d81d70519) (w 0xfc00d80ab00ea 0x2ac03a8ea717ae 0x3546a341218036 0x6c055821b0a5e)))) (q (q (q (w 0x86c09089d5007e 0x1bc01f801b0156 0x2ac01f821300ea 0x72457a401b8036) (w 0x35c400dc03f0036 0xb2c175854a807f 0xdfa037c2cb05ca 0x2bac440407588f2)) (q (w 0x2d5409441218e0e 0x1f6c2c487dc828b 0x11bc2e941698fc6 0x66e214838c830b) (w 0x1f520e9cbed1d2d 0xe643f181d3078a 0xa0e00d875b1d2e 0x29ac4e286fd1561))) (q (q (w 0x1f5422b801b0c2a 0x1f8c16c810d17da 0x4a43ad8e970732 0x232c76542838506) (w 0x244424a800b032e 0xf0c1208cb5009e 0x14d46da404f8546 0x35ec0368bc90156)) (q (w 0x1f6c02787a501ca 0x43c4fe88eb1542 0x66c3dd8ebd1de2 0x1d6c14187d30732) (w 0x1a1c74b8429109e 0x2fe4126428d8036 0x3aa4245848908a2 0xa6600d8a2f1292))))) (q (q (q (q (w 0x12542618ad10ec9 0x300c22285bd0916 0x25043ab42a18852 0x13c3b2848b0156) (w 0xb745788b0711c2 0x11dc2eb83970722 0x15f42ca848908a2 0x1bf414c87670542)) (q (w 0x121c453861512d6 0xe640cd8ebd1de2 0xa340b085550ebe 0x1a1c74b8429109e) (w 0x9471f404f8036 0x37ba0cdc0351bee 0x66c0688477004a 0x5f43ab40d1806a))) (q (q (w 0x152c0b085550b86 0x3a5c1cc8ebd009e 0x1d9a0bec03b0bd6 0xec0b085550532) (w 0x1d6c55087da8337 0x3af44fe88eb0336 0x3a5c1c68ef10732 0x12220cdc01b0076)) (q (w 0xe341cc800b01a2 0x82068ce970d0e 0x27142ec840505ba 0x9ec244827f08a2) (w 0x65c084815b0a12 0x2e9c55f88a50a06 0x13c48a8d8f0376 0x66c01d85eb000a)))) (q (q (q (w 0x21bc30886150dfa 0xe3477883991d7a 0x8600d8e970d0e 0x3946bd83a30871) (w 0x1d6c3d2810f08ae 0x27f4475803b02fa 0x6c74b83991d7a 0xa362b880aa8377)) (q (w 0x7060e181c10212 0x237c235810902b5 0x70428180d303ae 0x17ac002802101a6) (w 0x21bc308819b0076 0x3a5c1c68ef10376 0x298421c40218036 0xd6402e89ff0212))) (q (q (w 0x27f447581bb0042 0x66c74b838d1de2 0x344c53440218036 0xc6c19b86da8383) (w 0x8424a89450382 0x213c02785eb0336 0x1474b8687071a 0x2f40dd4021890e)) (q (w 0x121c66882d10592 0x2a8421c87db06b2 0x1eec43d89fd11d6 0x1d6c141810f08ae) (w 0xe3477883991d7a 0x1c42784471d2e 0x2f600d802101a2 0x122c24a83fb0ec9)))))))) (q (q (q (q (q (w 0x229c121896b17b2 0x1554243819b02fa 0x8406880bd02c2 0x13c2a58399088e) (w 0x8600d8e97109e 0x214426685cd01f9 0x1bd417f82fd121a 0x6c30a86dd114e)) (q (w 0xa5455c8d28817b 0x34600d83030526 0xc04106858b10a1 0x19f4229867f01a2) (w 0x1b7437e83bb017a 0x1d8c06486150ce2 0x5842aa87530eba 0x28543d240bd8036))) (q (q (w 0x34344e58a4d0d5a 0x175c4ae857d0fb6 0x259a0bec01b0fba 0x35ec19f8013008a) (w 0x34343d280e5142a 0xf243eb87770afa 0x2a5c2d6419b8036 0x5f416f819b13e2)) (q (w 0x1bd437e88eb0872 0x18544fe83c90796 0x115c3dd89c5114e 0x1f4414187dd021e) (w 0x3bc405e875b0eee 0x277475e838517da 0x1084213854b0732 0x13c74b80210822)))) (q (q (q (w 0x83406840218036 0x38444e8404f8cfe 0x10a424486a515c2 0x281c3ab40bd8bd6) (w 0x2fc4774822901a3 0x176419082dd05fa 0x1dbc4bd8509072e 0x5f600d845102c2)) (q (w 0x42477482b101a1 0x278446e84b51852 0x26dc2bb89cb0452 0x11ec22383f107fa) (w 0x5f422889fd11d6 0x183430a86fd180a 0x3bc42f580bd114e 0x3a5c1cc816117da))) (q (q (w 0x34600d80210d0e 0xea400c811b1551 0x1fc0f48c2906c2 0x2bc405588dd1d9e) (w 0x280c1cb8201043a 0x5f40688477070a 0x1d8c3a98451180a 0x2f423d84470bd6)) (q (w 0x185437e88a70c1a 0x23ac5178897116e 0x845f68ef113fa 0x3a5c34383990ede) (w 0xea2068c01b02c2 0x55408d8aef1552 0x23747678c2906c2 0x225c45388bf088e))))) (q (q (q (q (w 0x6c4fe88eb145e 0x17ac24a870482fb 0x28d403f85e48337 0x80410e84c30156) (w 0x17ac5f685570aa6 0x2f42a5847b088e 0x10442e083851d2e 0x8434380d10912)) (q (w 0x2b0c21d41bb8036 0x124438386bd0792 0x6ec28484eb0916 0x66c46e836115de) (w 0x1d743a9855d094a 0x22fc05e847b088e 0x28bc4a48897114e 0xe6477889fd11d6))) (q (q (w 0x10442e0831f02c2 0x845f680d10912 0x66e00d86871d2e 0x26cc28a83c91631) (w 0x10440cd876512f6 0x1704244831b063e 0xe6445388bf01a2 0x2f423d84470bd6)) (q (w 0x1a1c74b802102c2 0x4cc05540bd8036 0xe5c6128015043a 0x2d1421489dd070a) (w 0x224c242848708a2 0x2fb43b78ef1017a 0x8474b81610732 0x2bc43d040bd8d0e)))) (q (q (q (w 0xe5c612801502fa 0x104421489dd070a 0x1ddc4498485090e 0x2fb477884570fae) (w 0xe6475e875b0042 0x34605e8e970d0e 0x4ce2f582231405 0xf243748aed09b9)) (q (w 0x1f5c3bb89c502fa 0xc6c1cc8ebd08ae 0x10a42088385063e 0x34423d81330912) (w 0x2fb4778875b021e 0x3a5c0108687017a 0xb6c50341338036 0x34541148a15095a))) (q (q (w 0x15dc24587a50fb2 0x3ba43ed835b1396 0x2a8421c83fd136e 0xf241e58aa308ee) (w 0x4cc306896b11d6 0x111c45389fd138a 0x43c22b80d108f6 0x2fb43dd8ebd1de2)) (w 0x1f443eb82830732 0x8429f80bd0eb6 0x10c01b1d2e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,492781045625923436017268661065435742330894),(1,14794586003383372562438),(10,113811332997265),(11,113812004331655),(13,129),(16,16309026972),(17,589326561720704993532409159822),(24,510091144433862215064691474567),(25,10551947481162623344662),(29,16107954254),(31,287),(38,2072799),(39,2329668621640077112017333238393589183991879524110379155490),(43,1071953480082833547),(48,70730204146717879035895949),(49,122059683717276),(50,9298239982621621100591),(55,1116995523334848632),(58,8634062630277010899082),(67,235851150409750),(69,127005874454574),(70,8781690611216728506510),(72,113261375783055),(73,129207314825421),(78,235859404849174),(85,1425454),(87,12766687193307663786072),(90,1540350377290588182),(91,990895282651816076),(100,702623669511790620),(102,11437499272096353927190),(106,1581239),(107,71335294367430789385797746),(109,1053925883809448025),(112,1396148323769171987),(117,1094496767792570446),(118,15772401871),(125,8966176092743833968815),(126,11693407059937574635498351071363698453276128509986),(127,8154379716068944035988),(132,119859250954267),(136,113809722318983),(143,16980467943),(144,76171477315281167108948125),(145,539769060099315557196938428422),(148,1982578),(150,8634076146023695605907),(151,986391134678147211),(154,128652524994625),(155,119859250946183),(160,65288488220254285113467015),(162,842266599142613106),(165,120956816408724),(168,113262583808078),(180,623994323982949520452337795132),(181,1085498365972783249),(187,1819509228529057826),(193,255045873673483133110011969546),(194,9335124486666711703759),(195,1058466323519627468),(196,10847144907794660253702),(197,2312459644815663473045342135697422),(204,8781686107067412504746),(208,842273747645841542),(213,1080983769819512859),(214,11585037196439035527179),(215,1342130966965346314),(222,8855365002462174257199),(233,14698414236),(237,1121499123834839179),(240,130845172359183),(242,11142342363015744405542),(247,1089998115698114606),(249,916148777717380262760439873586),(252,8781442908838572441643),(257,117269494144196338226946082),(258,21270183513565901759080624585122897954),(259,1080959577744744497),(263,1080969473349263407),(264,277328794306833002862936866832),(275,8855301943827497074824),(284,11289668611578937106450),(285,11289920813158069854226),(286,282270278373146871828672757766),(290,129207784399023),(293,133055068422323),(294,1099011914909606109),(295,4722848401019082498074),(298,9150287690829002579996),(302,316950432936816305724792897583),(303,94017976123528),(304,38689574294814103454474254),(305,132507124752560),(311,11879456814),(312,1080966727188471920),(316,131954281152537),(320,614088988508747883508341940279),(321,105563585773627),(322,1071985919098593450),(323,2072733),(324,105565331259446),(326,1288125156241391638),(332,601706264676694781103000215631),(333,247607352773361936419373989912),(335,108203325485551235583762511),(339,9187523502581048852632),(340,1116998273120755879),(345,37783101309053563839307835),(346,93693927983656080322551830),(361,15827680257447542603790),(363,8966176071297988091968),(368,1544785255830536218),(374,16980074679),(375,139100906021016),(379,990878239953133709),(381,7627097171416228316220263823319101),(396,73148646144809542489735194),(406,139102919475354),(407,12027736546106405347334),(410,1085470326815842439),(412,576490992228941846),(425,136904768413849),(430,864757653606440982),(434,203425893269605),(435,8781686129060396785866),(436,63144820487807105766540395606845128760),(437,916151800548384049514617913360),(441,129207784661199),(442,8191345281055680200843),(443,132507124957377),(445,1053963823470985419),(451,199018786078797),(455,269901155141203033518137425948),(457,1071985919098724522),(458,1058470172212961421),(460,2072729),(461,71032730835103358228226218),(464,136349912072312),(471,113813011087502),(472,4722884455657577693222),(476,9150666051479267631279),(478,70730646931619990299213838),(480,119859653509210),(481,1094498968896233655),(482,8965694149300729634845),(489,284756435243629658348332335110),(490,79724190687278),(494,2072796),(496,106115221545105),(497,37783396492986988307603485),(499,8486367008470524755982),(500,2072825),(503,7261716727097430491967127309467727),(505,1094498968896159890),(506,1540297597712261145),(507,128653330612330),(508,138555110105305),(509,13208413754460270772303),(512,16980123835),(529,1035911485299933273),(533,1121523314298642585),(534,136354341650584),(535,539789010548616072404778049552),(542,136904768585912),(544,14832787611),(545,106115422945434),(547,113262583840846),(550,63145672581771598898732953907856498786),(551,8929224051202779725970),(556,131951865561200),(557,999912930018713745),(564,9335052420824926757018),(577,95792390568091402064855578647472985836203183930753030),(583,194620672491619),(584,194621209362531),(585,194621209395299),(590,599233709661055637859586695218),(596,1040455772025577647),(597,1058472919313989746),(603,916146359717779714712833245200),(605,1932094823784398922),(606,1085463728604979342),(611,71032730835103358228324490),(612,91282754745906969293742122),(613,1630431714076123171),(615,11437526291493953937430),(617,576524531696025650),(625,8458081755156015649691427482067026),(626,886401642377635721902182293551),(627,63145347830456800377835441619514777626),(628,130856716460174),(630,97863179329587),(631,103372308143979644079464536),(632,4722929496052166516815),(634,616563963369134864528970277043),(635,124258908258418),(638,56826413180695670279602267),(639,4722929491653046214735),(642,72544183090809514660061227),(643,1071985919098699819),(646,122058676871312),(647,16980582622),(649,65591346859938003349831705),(655,16980336856),(656,106115422724250),(658,100066027552793),(674,14020088512500851777563),(675,14899740816),(679,4612231017210392829981),(682,131951865233473),(691,104584702257691367454228499),(693,119860996235443),(696,1288072927291588630),(700,8966135554847280685234),(701,122059482169488),(707,757657087291571744494617780242),(708,4612231017211802509372),(710,9150418327106449653894),(711,7627107077052457967525339046019156),(712,16175194158),(713,113648177610725984444514394),(716,41875590804630882761850768610023579695),(717,1695790),(718,4464630030378501365815),(721,136355549880537),(723,112163609092249),(725,896306371617738378730550288463),(735,136349643374657),(738,1067421837338091579),(739,576493741612023834),(743,188024609194009),(749,103372308143979643743551510),(750,136352327991416),(751,16980517071),(752,995415378242396298),(753,995415378242396303),(755,1121523313090437255),(756,3539072),(761,563009333223759931),(762,1135043460707270770),(763,75264524673637914204815560),(765,14351864145614343323654),(766,13651153631026661179442),(767,14499438098204019736582),(768,1094503917571219660),(769,1747451634491129890),(770,282280554242613596177530372114),(771,14942159955973048975366),(772,15089733908562725388294),(774,3449143),(776,3514655),(777,3547451),(778,3383424),(783,138548666662977),(784,96718677800186443045756969),(789,1805998429646946338),(790,3187043),(791,3187015),(793,8966203109391379914830),(794,3285347),(797,8781695141208057626798),(801,2482304),(802,3547439),(804,34458075451054643992657938),(807,4722911475602852986905),(809,16624574905800796888285198),(812,3547447),(813,113811198779537),(815,3408064),(816,3416379),(820,14020088512500852293692),(823,11806479192865622130736),(825,3547457),(826,131951059927069),(828,30226244894692669781458960),(829,14942313105852063088706),(830,4237577169922119083631047376055497164277121058),(831,15052993570294320398402),(832,1116998272919207993),(833,126454307356774),(834,16175161546),(835,12886179984),(836,16175161566),(841,2040027),(842,8966176093294126809288),(844,136355885326525),(846,3514711),(849,8929061901822569136274),(850,16712081639),(853,3514715),(856,247616118703174372530829410332),(859,106114683740217),(860,4722911482201734832153),(861,14942407690241203339330),(864,3383655),(866,13872496542763753201752),(867,1288072925882269707),(868,34760011924706099892297750),(871,3383659),(873,12684763272),(875,923324245609709713),(876,4969792062786372080794997095882922),(882,3449203),(888,4722776355521014874182),(890,3449209),(892,37783396497502685851615297),(893,133603213631642),(895,7084031659497677512730),(896,132504104665233),(897,563013732679901244),(899,9298276039463033012434),(900,126455515504777),(901,1558357079218675738),(902,15772475614),(904,14899847325),(923,614091710400100373839918776495),(934,9298280541962477576307),(952,1802447),(965,106115490078874),(968,3506368),(971,4722884429266077171738),(972,130854837248175),(973,1080963971429089297),(1041,1612345298024603689),(1054,196819561537603),(1055,196819561537571),(1056,1360149213027319825),(1058,113813010899089),(1059,103366643826715),(1060,1094503917638443206),(1061,13577348635934796931113),(1062,1035947773545725979),(1063,1769679),(1064,576527280542253112),(1066,3481959),(1067,1094503917570711699),(1070,1071978770998050887),(1071,999912928475046027),(1072,3547423),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,828762948495417479),(1076,1040428282691068039),(1077,103366643761179),(1078,1094478076094898346),(1079,3506304),(1080,589326561720421230467705618458),(1081,828762947153240211),(1082,100617260548135),(1083,11142315338119512449038),(1084,8781695141206178521223),(1085,1094477525801844870),(1086,1094477526070321287),(1087,1414224295265525786),(1090,9150512907648506642489),(1093,188024206442515),(1094,1802459),(1096,1558308699096301594),(1097,14899814553),(1098,16711925913),(1099,3481935),(1100,3514703),(1102,4611951758295139794958),(1105,1581240),(1106,1071985915742248975),(1107,3440768),(1110,16980238489),(1111,16980353224),(1112,1071970524055822351),(1114,2072795),(1115,3481903),(1116,1914056233065955342),(1117,7017961338679986557122570189225990),(1119,3449175),(1120,104581381537576552160452686),(1123,1288072925882269703),(1124,4722830383871055749134),(1126,1558308699163549722),(1127,1071953480082636939),(1128,16980123823),(1129,1040432131183337622),(1130,3416445),(1131,1121496924475826326),(1132,14315123807345938333762),(1134,128655746629738),(1139,1094504467595583658),(1140,1949903),(1141,3416411),(1143,12618090917005437296662),(1144,4722911482202137485337),(1145,75264672225056010184048814),(1150,130855776919750),(1154,14905419605058984935458),(1156,16711803081),(1157,13208413754460270542886),(1158,7627097172625338603273428251639856),(1159,1035930179346415643),(1161,132507124875440),(1164,132507123916849),(1165,9150269686871960772624),(1166,15827788350986566361114),(1167,8486484158686758821927),(1168,14056981996249688064074),(1170,3039543),(1171,544997684231733304),(1172,16040878255),(1173,747788327911460538984306098190),(1174,2028466290842674116885172300431366),(1175,3416435),(1177,132507124957293),(1178,9150639008432972570679),(1179,1630414672786972770),(1180,1612416766616289350),(1183,8597223194669492920498),(1184,13208332681419029930031),(1185,1071985919098314891),(1186,1071985919098216587),(1188,3481963),(1189,130854568714382),(1192,3416427),(1193,4722848401019082522671),(1194,9298086821201158496334),(1195,12953444509),(1197,792357796103220073476047437872),(1198,14020088508102268911676),(1200,12953518126),(1203,247615513981974117185715519494),(1205,3449191),(1206,74962182520250467805159576),(1207,14832853192),(1210,1612345848116297801),(1212,1080969473349509184),(1213,9150670558927857172680),(1215,16711885004),(1218,235850747658262),(1219,9298280542513307254996),(1222,856725237389638863760793190426),(1223,8634112159971199967296),(1224,8707705472689995227281),(1226,132505044336838),(1227,1914056233065988110),(1228,16175128798),(1229,12953518129),(1231,14497153181),(1232,8781650099712950902982),(1234,1080983767000760399),(1235,1094477526070509718),(1236,136354341691544),(1237,1094477526070542490),(1238,12953542810),(1239,886434588447054839993682411584),(1240,15053052125886106165314),(1241,1540287703315791951),(1242,119310837670022),(1243,133605831188693),(1244,8966135555399117086874),(1245,114852565094406983399596124),(1246,103371201177185291807932438),(1247,71032730812578761746538634),(1248,1094498968359362743),(1249,563016481593032760),(1250,576511335945879578),(1251,1950089428668301334),(1253,1099011915513651410),(1254,576517383058481174),(1256,1121528814340046993),(1257,13356005721448725102666),(1259,599233709365912279163365113994),(1261,16174817464),(1262,14564294809),(1263,833262698624131217),(1264,16175186152),(1266,1040427732666998930),(1267,10470228112),(1268,900816692699078796),(1269,563016481593196636),(1270,9335124487216131956941),(1272,576529479565672540),(1273,83572547919888),(1274,1053955569616740423),(1275,1121523315976560841),(1277,8781695141208057823432),(1278,3408000),(1280,130856783569038),(1282,576493191252230170),(1283,170428060852274),(1284,106115422945437),(1285,70374650331158),(1287,576491542320398358),(1288,1802329),(1289,576527276448301081),(1290,70374650331191),(1291,12618554831199376441414),(1295,1099011914909565140),(1298,199027308986435),(1300,1035929081647349934),(1303,3473536),(1306,576527279736946744),(1308,13208413754460270772294),(1309,74962256325246109491986630),(1310,1558314196654506013),(1311,76171514204273961841959128),(1312,9150449853955188408377),(1313,1139547611231781084),(1315,8929264576450788638865),(1316,136904097464477),(1317,1058472371169124557),(1319,1818713),(1320,16711688345),(1321,132502963740838),(1323,136902151110809),(1324,9298280542513307295960),(1325,16711901401),(1326,1558296054712582203),(1327,12765628834200420999227),(1328,1769565),(1329,128653061865537),(1330,1818837),(1331,1094503917571096746),(1332,71939794188743398680805580),(1333,576493741612089370),(1334,12550815898),(1337,14765744344),(1339,14765719759),(1340,108207716328554185647472710),(1341,101167352135815),(1342,601709892007997357696298115210),(1343,1414166021082071069),(1345,131954281480304),(1346,14161502355),(1347,1071983169849909453),(1348,71939720343215909902057670),(1349,594277110037081025294103306319),(1350,102265051611194),(1352,4722884453457749278799),(1353,8781474434036232544391),(1354,8458366497383761163934009743867930),(1355,2535600816102142132265419658395682),(1356,2028448958170856148560897942634506),(1357,12953452701),(1358,32040297801453765893636102),(1359,1085498366979743889),(1360,12765709907790410670109),(1362,76473450493254742402875598),(1363,131954281513072),(1365,122608500039855),(1366,15089733922307694616582),(1369,104580127014836859749089308),(1370,130857656139978),(1373,66498779342142890883367052),(1376,2028466290842674116884622544617478),(1377,14942272563556993163270),(1378,14832697501),(1379,12952510521),(1380,16174817467),(1381,1925327),(1382,1932107468168052762),(1385,136902151209113),(1387,131954281414768),(1390,8117522258917835604108),(1391,986394433816969373),(1392,132506923557009),(1394,1558295504352788539),(1395,114852675792886373922201692),(1396,1085498367650832529),(1397,133605831155925),(1398,76171477315286115515269330),(1401,1094504467595583690),(1402,12953551019),(1403,16175128777),(1404,69520835551190734189486122),(1406,8929066404873044705419),(1407,133606435250378),(1408,1071983720075436198),(1410,916148777717380262761379512370),(1411,8707921672962785870030),(1412,8929066404872709161106),(1414,170436315250743),(1415,138551351017497),(1416,846820508149536170097108516886),(1418,133056679338189),(1421,2028466290842674116885172300472338),(1422,12953542834),(1424,1089974476467519658),(1427,69518547866643542013296656),(1428,576524531696156754),(1429,13208918158718316372047),(1430,1094498968963309715),(1433,1612416766616059942),(1439,1094478076094898330),(1442,121510599155912),(1443,130854837149711),(1444,1071983718196101225),(1445,8966176086144348250251),(1446,130854836879406),(1447,544997684231471129),(1449,16175186113),(1451,1414234198319259698),(1452,16980582607),(1454,74962256325246109492125894),(1455,856730678146176996345218302044),(1456,15503941839),(1458,1540294300586934294),(1459,1540294300586934342),(1461,130853629116558),(1463,856725237389638869256136818714),(1464,71032730835103358228185226),(1465,12953297041),(1466,13892821145),(1467,119857237147665),(1469,104579020079579251822182474),(1470,8966176092743431471308),(1471,9150422813657874776121),(1472,999912930018713742),(1473,38884340902553863061991737743418564634),(1474,8781578023424462807055),(1476,132507124990127),(1477,98416425255046),(1478,8966135548799832473746),(1479,13208386729564038815782),(1480,1071957328373334151),(1482,71939609680754869359984774),(1483,8781690629910171271334),(1484,13651113095329869160503),(1485,981897980947316763),(1486,576487143736950822),(1487,11437499272096421175334),(1489,8781708651454231085231),(1490,8671005665165546225839),(1491,129204361502859),(1493,16174669990),(1494,113259563843727),(1495,9150666030035837517881),(1496,9298212975317508284491),(1497,1080977172750008378),(1498,113259361722383),(1499,7600851269977205235727),(1500,4722830383870988599310),(1501,188022394601527),(1504,91281500304216125042147366),(1505,72846451637448772345528495),(1506,8781708649255543324826),(1507,1080977167783157775),(1508,927847080649941007),(1509,111834013960417611940257874),(1510,6715407572583371096198),(1511,1071960077957988527),(1512,1080990368231456839),(1514,824256600088977543),(1515,16175169711),(1517,126456051843095),(1518,8523328107792261324935),(1519,8781690634858308878470),(1521,1035933472713662528),(1522,12618608887593540714578),(1524,121510666330258),(1525,8486430120988654436374),(1526,1794201),(1527,1085495067438227601),(1528,133605495578802),(1529,856727051368718100774339076155),(1530,9298276038911934242894),(1531,9298248963432396005392),(1534,3408055),(1535,247615513981987629636415406086),(1536,136903090765980),(1537,136905573720217),(1538,1135028616763613340),(1539,8892366593502654095562),(1542,122609775304850),(1544,6494042137350181625991),(1546,8228076619823022727334),(1548,9298280542513844240568),(1549,130307094601894),(1550,13577348635934797389872),(1552,7969898747490334834833),(1554,1117025214578360496),(1556,12765628834750780792858),(1557,8191345281055680061597),(1558,131957033476281),(1561,8043735295270669844679),(1562,6863017556168821358738),(1565,105563317993536),(1566,1116994972370542650),(1567,1116992773347287094),(1572,15772401839),(1573,14899839129),(1574,15503966383),(1575,1794205),(1576,927841582420713487),(1577,16175055023),(1579,1612345848116142118),(1581,224308023345251),(1582,1135033563760001095),(1584,101167351849095),(1585,9150666055327894225062),(1590,9298276032309361516649),(1592,9150639029324163661929),(1593,203417369329699),(1598,15503941807),(1601,120960977551514),(1605,9298276039463032807607),(1612,9298249016208954138736),(1614,702640714290946076),(1616,9150404784419448447030),(1617,11142090152090762821673),(1621,1058449279075877039),(1622,133605830647955),(1623,8191345281055143190685),(1624,102815746990234),(1626,1094477526137757831),(1630,12618117945200270843926),(1634,1558330689328922698),(1637,1071985919098495146),(1638,1040432681274720431),(1639,563016481593065532),(1640,601692661014597148005957599258),(1642,1892559),(1643,11437499272096421175318),(1644,576504187979350030),(1647,8486430115490425069607),(1650,1053928081825685531),(1653,8633913996085943459883),(1654,12215058455),(1655,9150620988537844391975),(1656,1085495069049110694),(1657,2028471242602572963435951522136070),(1659,1504245711217672239),(1660,1504258905692782639),(1661,170428060852262),(1663,222109201014823),(1664,14942159963120948363279),(1666,109412398870107956040917039),(1668,126454038577217),(1669,106115489980561),(1670,1099011913835569335),(1673,15905988750),(1674,1035941176878358592),(1676,123617277192009961460531234),(1677,1040432681274515591),(1678,837770698042949747),(1679,4612231018310575874088),(1682,8965964399369407144070),(1683,1558357077675171899),(1684,63145794043468081231188187460934246448),(1686,1040453573605990535),(1687,113259898847297),(1688,1914089222441812010),(1689,8523413698178970861711),(1690,8781474434586323828871),(1691,14351864159359312551942),(1692,1085496717779509424),(1693,136905573728409),(1694,563012083009732650),(1695,16711925964),(1696,132507124981935),(1697,16175161519),(1698,96767560523912),(1700,761945),(1701,14899454105),(1702,1695833),(1704,1396207697397170198),(1706,792729753094307879),(1707,14899962013),(1708,1071959527396786318),(1709,1085494517279613073),(1714,4722884429816101527578),(1719,16711803037),(1723,121510733488281),(1725,70370489188366),(1727,16711925917),(1730,91279249576271795492012046),(1734,16980312221),(1735,130857655943345),(1736,11585037196439035723823),(1737,132501688426638),(1739,576519582752784426),(1740,4722884455657577725994),(1741,1558366973212573755),(1747,15906332826),(1748,71939609680759267473612934),(1749,22951780374),(1750,9187573052623585460403),(1755,38689869460746877066993711),(1758,9150404794861318774800),(1763,1080983767806246939),(1764,132506990665904),(1766,1693423836756484184),(1767,100615380738087),(1768,91276150149420264703877134),(1771,12550643851),(1772,102814874558598),(1773,119857237680263),(1774,1058470172212813978),(1775,842259452317016200),(1778,584374197506482051784547475596),(1779,166029410197518),(1780,73450582451795925199634585),(1781,1085496715363197073),(1784,1040432130444902538),(1785,8634098644228005576842),(1786,13208337187767436369967),(1788,1612345298024783910),(1790,8855491110951476633678),(1793,1062978719844131005),(1796,108203104088588605979025455),(1798,927825094242934862),(1801,8486430115488344629263),(1803,62266173747773407411388550),(1806,1360130521396797482),(1807,927843781712404495),(1812,828762948696744074),(1813,12953542801),(1817,9298163395589433065578),(1818,138548935098393),(1820,9298240005716868702286),(1822,6936682921528885657740),(1825,1135026965348057115),(1826,9298212957725321977899),(1827,114852565058373786924490781),(1831,7707909931336695836263705259753531),(1833,16174817437),(1834,75264524673637914204905678),(1836,1116998822675218584),(1838,8855121769051915231287),(1843,119856969154650),(1844,20771641885506027784754795814830170146),(1847,103371644061172647422713878),(1856,856730678146176996341057290266),(1858,8633760840166997958711),(1859,4722848400468722704410),(1862,1558296054712647739),(1863,1134986279256711183),(1867,12886179992),(1876,109412398870107956041179215),(1878,113262583742542),(1881,96718788444595699669467183),(1886,138551351279740),(1888,113260167888974),(1889,103371201222221288081719318),(1891,119856968712221),(1895,856725236946691794672770834514),(1897,594280738806801738289658585130),(1898,8486322008206566809616),(1900,132506655031500),(1901,132506655105181),(1902,103366643802266),(1905,119856968712257),(1906,130857655943267),(1909,8855473083357954695207),(1910,105565330522141),(1912,119859653607514),(1913,1094478076094898315),(1920,576523980396781594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc055818f0119 0xe6a046c5eb00da 0x86452b40bd836a 0x1c9c0b387d881a3) (w 0x5f62b6893e8267 0x3aca0cdc2830f75 0xb9401041bb8036 0x6e436c81c185d6)) (q (w 0x1f6a0e1c47908f6 0x20d2106c72902ce 0xa0e00d88291516 0xa560e881cf15b9) (w 0x1f8a150c16713e5 0xac639882a582ce 0x194a14cc2990251 0xaf60b8817302de))) (q (q (w 0x2ca216dcc711051 0xb7600d83cf0afe 0xba608e82d50571 0x6c22a851113e1) (w 0x46c1b1843a85e7 0xc1608b856685ff 0x24b2199c9af0fb9 0x1c9a19fc77d1026)) (q (w 0x78c19c434582ce 0x78e00d87970466 0x4a219cc8e70251 0x15dc094437f8ae6) (w 0xe5e24a8128871b 0x126a1cdc87b0251 0x15b409443a38aba 0xc0e00d83028777)))) (q (q (q (w 0x16c21f8c5970251 0x6c2d944378036 0x112600d85ac888b 0x4a2235c01b0b5d) (w 0xf6409443d787ae 0xf6e1ed812887b3 0x1532237c56f0251 0x6c2ea44758036)) (q (w 0x126e00d85d6892b 0x922120c2410251 0x90c09442498aba 0x12662ae84988487) (w 0x4a225ac55d130d 0x26e409444cd9382 0x13ce383812889d7 0x4a2280c01b141d))) (q (q (w 0x269c09445119486 0x146600d8a128a2f 0x4a22a0c01b1429 0x2124094454b95da) (w 0x154600d86f08a9b 0x21422a9c01b0c29 0x6c2f4455b8036 0x159e00d88a68ac3)) (q (w 0x21ba2b6c01b13f9 0x6c517456f8036 0x15d600d858e8ae7 0x28122bbc01b0d71) (w 0x26dc094458f8036 0x165e2ae8a3e8b2b 0x4a22d6caf30251 0x157458a45af943e))))) (q (q (q (q (w 0x16ce00d8a908b63 0x1a8a2e0caeb0251 0x2bfc09445c38aba 0x17362ae8afc8b93) (w 0x4a22e8c55d14b1 0x6c1d845d396fa 0x175600d8b288763 0x4a22ebc55d17ed)) (q (w 0x1a5409445d99916 0x17a62ae8c988bcb 0x4a22f7ccb50251 0x6c32745f190da) (w 0x182e00d89f08bf3 0x4a2307cd0d0251 0x6c5354615971a 0x6c66881288c2f))) (q (q (w 0x186e00d8cd88c33 0x254a273c01b09cd 0xfcc094461d8036 0x6c54a812887e7) (w 0x18962ae8c188c47 0x3662314ca670251 0x6c5ce46318036 0x191e00d8dcc8c83)) (q (w 0x171a327c01b1191 0x6c6db45c78036 0x194e2ae8b208ca3 0x3592331cde90251) (w 0x272c09446658036 0x19b600d8a348ccf 0x4a2271c01b09c5 0x32b40944677965a)))) (q (q (q (w 0x1a3e00d8bb88d17 0x4a2348cef30251 0x6c4e246959a4a 0x4a400d83c48d37) (w 0x1a8e00d8ed2878b 0x2fd2353cdad0251 0x6c78046a98aba 0x1ace4d581288d5b)) (q (w 0x291a35ac55d13ad 0x3ec09446b98aba 0x190e00d864281f7 0x13c2365c01b1399) (w 0x6c6cb44f18036 0x15e62bc81288d9b 0x35ea368cb3f0251 0x6c50546d58036))) (q (q (w 0x1b6e00d8b268db3 0x4a2075c0eb0251 0x15740f946338c66 0x936126812883e7) (w 0x4a236fc55d1609 0x157458446e18df6 0x134e00d84d28dc7 0x113a373c87d0251)) (q (w 0x29f4094444f8aba 0xc662ae83188dd3 0x3a1a2ccc55d0b31 0x6c57346ed8036) (w 0x1bc600d88f08ddf 0x93a27ec01b09f9 0x215c094424f8036 0x180630081288def)))))) (q (q (q (q (q (w 0x1272130c01b04c1 0xd9224ec55d0036 0x6c1b443658aba 0x1bee5a5812886d3) (w 0x120a07ec01b01f9 0x157412544838036 0x97600d825c8497 0x13fa1e1c3c30251)) (q (w 0xb5c09444ff8036 0x7be2ae81ee85af 0x4a2289c01b0a25 0x6c694455d97e2) (w 0x6e00d82048e0b 0x4a2090c1210251 0x1cdc09440218042 0x5f60be8128840b))) (q (q (w 0x4a20e0c1c10251 0x36f438f41298386 0x1c1e5da892a8387 0x15ba387c60d0acd) (w 0x15b2389c457123a 0x15fc235471591d6 0xb6427382ba8e33 0x1402089c11308ae)) (q (w 0x123469842d98466 0x154c338472d8ae6 0x2d941cc8cec8e6f 0x1eac208856f0d3a) (w 0x1d562148cec8ea7 0x1eaa3a9c8b50ea5 0x15bc34e8b6514b6 0x1eaa3aac7550822)))) (q (q (q (w 0x1d8e334845717da 0x5843b182df0535 0x1dcc3d68ced01b2 0x11240d186fd0eae) (w 0x270c65085530de6 0x1d4c3dc87550f6e 0x144c34042df8822 0x1edc4e18ca10e72)) (q (w 0x10443a987b90eaa 0x19ec48287628a27 0xf3428989dd070a 0xb7c36c840b0686) (w 0x32844e184490346 0x1bf434e87550f6e 0x1ee42a9856f0de6 0x1dcc3d687570ea6))) (q (q (w 0x1b1a16fc4110f4e 0xf3446c83d31a6e 0x1b6420583430656 0xf4e2b7869d0c22) (w 0x144e34e8bed142d 0x101c2fe822f0535 0x1ea43d183d30a26 0x1eb417c87711412)) (q (w 0x9fc2b787a70ee6 0x11240d185670dca 0x270c2bf85530de6 0x109c56280ef0822) (w 0x8be4ee838505be 0x17ec69b81ad091d 0x6b616a86030c5a 0x6b411c862b0c95))))) (q (q (q (q (w 0x101c2fe85d5094e 0x1b943d387730f5a 0x68c2b086130ace 0x15fc2a986f30892) (w 0x38c20889c30526 0x11e46a541ad81be 0x3464667429b942e 0x102c1e6867f0d62)) (q (w 0xa6c1a181ad16ca 0x27741c2822f0f4a 0x4e43d387730f5a 0x68c2b7869d05be) (w 0x15fc2a986f30892 0x12520d1c4111386 0x6b62bf8669071e 0xc3c11085430f65))) (q (q (w 0x1a0418582d1092a 0x1bcc37e84490346 0x15fc4e1855304fe 0x1c6a0d1c4110b42) (w 0x11e4524422182c6 0x15bc34e8b650f56 0x1edc212842919da 0x68e16f84110346)) (q (w 0xb7c0d182870f71 0x8be45f85668347 0x9fc4e1429b96ca 0x1ce4239852485bf) (w 0x1e8a1a1c3dd0732 0x68c3d583c51c56 0x1ce438d848917da 0xd0c3dc815d02be)))) (q (q (q (w 0x1ab41e2438f8eae 0xd0c3dc8e2b0f46 0x2fb43d5810f08a2 0x1ce40af871b071e) (w 0x1d5c776875702ba 0xf4e36b89dc871f 0xe321eecd4b071d 0x50c24444a78186)) (q (w 0x2b1407c84888287 0x2b1417b40f98072 0x11ec1ee42f78072 0x27740a181008a27) (w 0x394c3cd410180d2 0x1ea41c7871b0512 0xf3c25541438a26 0x33e45bd83230f5e))) (q (q (w 0x17ac6c783590752 0x73c0a1838f00ce 0x5e42b786ab1132 0x1eac2b0864503d2) (w 0x1ea41ee8c5108f2 0x1bfa144c2010a26 0xa243d88ceb10d6 0x158432281e7034a)) (q (w 0x87c10084790f56 0x144c62887a90286 0x87e3c481cf07ba 0x87a144c0c51819) (w 0x129a10fc143042a 0x10a42cf800b0512 0x122402a81a30842 0xd407c8ac50292))))))) (q (q (q (q (q (q (w 0x19c05380a30072 0xd0c1ee8143043e 0x2dcc3d24055871e 0x15439c838f02ca) (w 0x50e114838c81f3 0x15439c80f90441 0x2402e8e3c80ab 0x11ec23c8d8f0bc2)) (q (w 0x73c24384890bd6 0xf241bf405d83a2 0x5264ab82a681f3 0x32ba0d1c2450c75) (w 0x134626421f86de 0xe3e42a85728443 0x193a1eec3cf09a5 0xe3c25744a780e2))) (q (q (w 0x14bc0d8819889a7 0x144e1118d448333 0x1b52292c34b172d 0x16743b6454383c6) (w 0x1d0a2cec7610eb2 0x16740ae873b0d92 0x134243850f0822 0x100406a834301ca)) (q (w 0x11cc23184511d2e 0xa6c11987c08687 0x224c457450f8a02 0x2d921a1c04d0686) (w 0x1592170c3cf05c2 0x13da2cec48f19fe 0x15f40a1462b8176 0xf341f685d48287)))) (q (q (q (w 0xd1e1a38974879b 0x270a1f6c57f0aed 0xa6c408880f0522 0x1b942b3457781ba) (w 0x192e56084348c5b 0x34ca334c4110535 0x7dc0fe81bf0746 0x149415341bf8bd6)) (q (w 0x26142b7452589aa 0xc0e39b83028cf7 0x1d320b4c1690fc1 0x12d22fbc5f71caa) (w 0x233225ac31d09aa 0x142c396467f88ae 0x1b1e44b85728d63 0x1b2623c84651855))) (q (q (w 0x122238dc4110891 0x82c253472d88ca 0x129e20885408417 0x1f8223ec47d1aad) (w 0x2fa21aec73d06ba 0x2ed436a443f887e 0x148c2ab47378156 0x133e06e84ce8ea7)) (q (w 0xc2c10082d10e09 0xb22382c27f061e 0xb2616882fd161a 0x244a3aac2151321) (w 0x3946d547578436 0x17523b1c56f0d3a 0x1dae18a83170afe 0xc4c05581a90d99))))) (q (q (q (q (w 0x32aa0d4c7bd062e 0x15443f3477385d6 0x154623d84790fca 0x2b92363c6c719ed) (w 0x1b1a3c1c3150626 0x1f943c4c3130622 0xc54188867a8f1b 0x1e56079873e8f27)) (q (w 0xdca3cbc38f1471 0x1aac3c1479b872e 0x18b42b447838ade 0x1fcc16a86168c5b) (w 0x64c580832107e2 0x1ef4114810b0016 0x133427b844b06ea 0x3543e886670126))) (q (q (w 0xe5c33b853108f2 0x2ad2049c7630f4e 0x64c580832106de 0xe5c33b85310016) (w 0x320a1b7c7630f4e 0xf5c1b783791286 0x24e1cb85310126 0xde43de85c50b59)) (q (w 0x117c3f9836f0df6 0x1f44049845108c6 0x24e3b187a701aa 0x1d743f689211c8d) (w 0x118c23287f315ee 0xc5c189845112de 0x1d8c3d380d50fa2 0x8bc204436f8fd6)))) (q (q (q (w 0x29cc20883150622 0x1cfa049c09306de 0x10442228399052e 0x1bcc4e987f30a3e) (w 0x131436186c112a2 0xc5c18983111472 0x314c3f680d50fa2 0xdbe3b187a708f2)) (q (w 0x118c28885091449 0xc5c18989d30fe6 0x2ff43d343758fd6 0x1fc41ba89510ec6) (w 0x1fb43f5836f06eb 0x24c3f4847918a6 0x1e5a1b7c4791892 0xde63f483170622))) (q (q (w 0xc4c07686c70fc9 0xdbc188878f08f2 0x6a43c4863281db 0x1e3c3b187a708f2) (w 0xdbe07687eb06de 0xdbc3f6837906e9 0x16ba049c09301da 0x1e0c3de40ed8b82)) (q (w 0x23ac66286e086df 0x1e9c18a83130ada 0xdbc04987e70ec6 0x18b2049c0930fce) (w 0xdbe0498315062e 0x1c343f582ed0351 0x1d8c3d3876b0fe6 0x300c3ca41a98126)))))) (q (q (q (q (q (w 0x1e4c34e857d0812 0x6a43f8856f0baa 0x1e9c18a83170622 0x1e320d4c0930ec6) (w 0x6a63c781a908f6 0x169426185bd0fe1 0x25ac204883d0822 0x17542b3869d0afa)) (q (w 0xc5418b83110ade 0x31340d487e90126 0xc5418983110aa2 0x9f40698daa8127) (w 0x8a44b584b302f2 0x15bc1b785670d3a 0xc5c18880930fd2 0x91a049c7630f4e))) (q (q (w 0xdf455a41a98252 0xfcc0d485af063e 0xe5c2988acb0bda 0x1400384ab0326) (w 0xe5c6268b948353 0x812188c1a90a62 0xe5c30a83f30d4e 0x81400486e8840b)) (q (w 0x2e54188847b01f6 0x3ee0d483970a62 0x90c345862b029d 0x13ec00583951c06) (w 0x2ad45b8837d0bc2 0x303421f8aba829f 0x2b1426a859e840b 0x8141bf814d0b2a)))) (q (q (q (w 0x2ad4029805f050a 0x840a780091286 0xe5c298847b009a 0x3ec06a81a90a9a) (w 0x146c2a540fb8e1a 0x2c0419c826d087a 0xe5c29883930642 0x6a40d186148353)) (q (w 0xdf400483f307be 0x18a41908331069a 0x3ec1cb85310726 0xdf400283368347) (w 0xe4c300862914ee 0x165418e80fb0a62 0xc820d1c3970346 0x17920d4c33106da))) (q (q (w 0x30cc1bf854b0b6a 0x81608f80fb072e 0xbc01685b71869 0x179409484f7000e) (w 0x12042d78c33066e 0xb610280fb072e 0xb42a5856b0be9 0x6a453480d70636)) (q (w 0x47c07d83970a62 0x29dc534402d8b5a 0xb418f85c10b2a 0x1722016c3970a62) (w 0xb60d1802d09f6 0x35e0e283c30329 0x534562842b1c79 0x65406a81c90042))))) (q (q (q (q (w 0x1441ef84f313ca 0x146002800900b6 0x16e1e1818f0389 0xe7407dcac50041) (w 0x13542db83210886 0x16bc0e681cb0c76 0xafc76e802d00b6 0xf7c2798615058a)) (q (w 0x16c474838307e6 0x8202dc02d00a2 0xe742db8ac50612 0x11da08fc32113f6) (w 0x6a624481a3828e 0x2e40d441c58176 0xc6c21281c509ee 0x72c4a5859f023e))) (q (q (w 0x35c0f681f1039a 0xe0c02d80070d16 0x16bc01688e900a2 0x16e26a82a680a3) (w 0x185206bc2430642 0x2eb45e641a99be2 0x32c0d18c2103a2 0xc84003847f08f6)) (q (w 0xc8426a814908e2 0x1c05f8243032a 0x11fc27b84f30352 0x1a020a4c2cb08e2) (w 0x12e4185810309aa 0x19ec67d832304fe 0x1542b080e50cb2 0x16dc4fd4103958a)))) (q (q (q (w 0x8460288a30b3e 0x93423d84790bd6 0xb4424d8b5e8347 0x15b408186ab11aa) (w 0x2a0a081c4510ade 0x23ac46a8b5f0dde 0x294383820d0c7e 0x23cc25c834f044e)) (q (w 0x17d446b80ab012a 0x2bdc08180d5031e 0x1440a281a3158a 0x2405d8bdf02f2) (w 0x11bc0608289000e 0x165422883c907be 0x15f423f847b0bd6 0x25623c802d049a))) (q (q (w 0x35c4a58c21011d 0x255c2388ac50292 0x2f7c0ca81a300a2 0x1a2c05c80bf0486) (w 0x11ec23c80070012 0x165404a84f309ee 0x47a05dc47f0bd6 0x1440e381cb1602)) (q (w 0x11e42f582cb1b4e 0x376a028c1c108f6 0x2fe5808bdf158a 0x2b142db830b0041) (w 0x93423d85eb13f6 0x12e4017839a8183 0x30460284d51bae 0x70423d8479017e)))))))) (q (q (q (q (q (q (q (w 0xdec30a80510bd6 0x13cc12684f708f6 0x11e40168595012a 0x13d407d402f8176) (w 0x13dc279802f01aa 0xbe2ca847f012a 0x33a028c1cf13d1 0xbac2f84095820e)) (q (w 0xd84566856e8177 0x5440b287490e86 0x2fe06a80170632 0x1f22060c2151821) (w 0x3b8c3ea40cf84e2 0x3ee1508c3a81af 0x1502081c6cb1a11 0x11e4624411f8646))) (q (q (w 0x4941cb8df2828b 0x1a4436883c30a2e 0x39414d414981d2 0x68e2628444832b) (w 0x10d421d804119e5 0x105c209892d0c36 0x1df2020c093079e 0x6a60b781751bf2)) (q (w 0x35020e2c2eb0d29 0x13c441341cb8bd6 0x207c3fc8807009a 0x7c60498a9883db) (w 0x11540f88a110811 0x204c3be845108a6 0xbfc308869d060a 0x1f12102c56f0d56)))) (q (q (q (w 0x1ab4746810b1bba 0xf3c2b786ab040a 0x17ac5528827100e 0x2ad2102c499073e) (w 0x682106c5eb0932 0x2fb422c41db83b6 0xa22093c1270513 0xf6c093844b08ca)) (q (w 0xa8c41942a188f2 0x114423380ff199e 0x11a441a814b05aa 0x15b43308a7f0ed2) (w 0x2e2c05c8229024e 0x1f2406380070012 0x3fe06a87dd0542 0x3fe07f82490541))) (q (q (w 0x49c225846508b1 0x3fe23c80ff018e 0x31c07f86c90511 0x20a43218876818f) (w 0x49c53640ff8156 0xbdc08040c7818e 0x49e62782888203 0xc1a124c2d1056d)) (q (w 0x133a0fbc1f716ae 0xf240a142a18302 0x10442e786f10a32 0x1a746bf84871066) (w 0x352c3a542bf8ade 0x28a15fc2bf0613 0xbde00a80a505ee 0xafc3d980d504f1))))) (q (q (q (q (w 0xc8213ccd4b0e96 0xf6436b83d31842 0x32c56b838d018a 0xfe41fe8488818b) (w 0x7c425342bf8b3e 0x114422984550912 0x15041a48a788623 0xe9c5ff8493005a)) (q (w 0x3a3421c8c2917e6 0x1e430486bf0622 0x1f240d586d5118e 0x39440588170f02) (w 0x15bc355856110c2 0xc46049857310aa 0xc44092839b14d9 0x2a400480070f66))) (q (q (w 0x9e402688350076 0xafc0624313824e 0x5943a580e711ae 0x1f741218279009a) (w 0xc22062c31301aa 0x3543ee827982ca 0x12246108ac4857f 0x21cc0e789de8613)) (q (w 0xc2423f83d3016e 0x32c0738101057e 0x1f7456b81650e96 0x24bc5cc40b781aa) (w 0x376434b85e90f92 0x10a41e98bbb1066 0x2dc3d980070822 0x3141e783990196)))) (q (q (q (w 0x20ca065c1271016 0x122c24c84b505ba 0x122456285e1156a 0xec23d82830196) (w 0x49c40580090bd6 0x352c1cc8835018a 0x202c20881948197 0x31405b87b3024e)) (q (w 0x4942908ad6832b 0x114435640cb8196 0x6ac40580c5024b 0x65424481270196) (w 0x20cc25a84988197 0x2b142f083ed156a 0x1341418489106a 0x213c24387fd0bd6))) (q (q (w 0x202c00483cf032a 0x2dc3d980c5024e 0xb82004c0cb0e96 0x2f1c36a40b78822) (w 0x20cc1f187c8818b 0x2ac29a80d10f32 0x1ff438980c51052 0x20d422b80b7109e)) (q (w 0x57c3ee872b0732 0x1da4405855508b2 0x39409380091b8e 0x1ecc06a8aa6816f) (w 0x2a9a065c009016e 0xcac45d40d18012 0x150422b86ab064a 0x35441a87b30ade)))))) (q (q (q (q (q (w 0x1e04010803b009a 0x371c3b4880b102e 0x12242088485032b 0xafe06581270012) (w 0x1ff2184c32311f9 0xc8c1d78439074e 0x15bc2a0806d0d56 0x10442138b450daa)) (q (w 0x3543d980e5090e 0x246e3880b01a2 0x34615f8451024e 0x1ecc1888e2b0ce9) (w 0xec02680d5106a 0x1da405480d10042 0x116406581270012 0x24c35d40098012))) (q (q (w 0xe04980028153 0x1822065c0930c0d 0x24c46c40d18126 0xafe04985fa824f) (w 0x19f2189c0930bfd 0x24c54b43158126 0xc7e0498ac2862f 0x60a19bc0931559)) (q (w 0x24c68041838126 0x8f6049823c8673 0x19e21a4c0931cd1 0x24c4d8434f8126) (w 0x3f604980fc86db 0x6a1b7c0930905 0x24c027401b8126 0x24e04981ac809f)))) (q (q (q (w 0x2ac77589c70ac1 0x1c5451e41ad8f66 0xde6114850086eb 0x50e2ad81430a01) (w 0xf24129823d0875 0x8f628081430ab6 0x29920b5c52d02d5 0x14dc0c2437b88f6)) (q (w 0xdf629a8ba2830b 0x39621c1cbc3092d 0x64c2e1439381aa 0x1a1c32d8e96872b) (w 0xf4e2eb872e8737 0x1cea1ecc4610af5 0xf7e3ac815d17da 0x14821f1c0d90d95))) (q (q (w 0x174c5af8e810216 0x1ee42b6857711d6 0x200c365882701aa 0xfb641d841b01b2) (w 0x25b41f8c29b0059 0x20d449388270a6e 0x114440883ed17de 0xc841a88485189e)) (q (w 0x1ee4243829114ca 0x36441d80d50836 0x5943988d7f0fc6 0x312c3a881631c6a) (w 0x204472186fe8643 0xe3e1c78b8e87db 0x5221f9c5ef0389 0x125c36886950256))))) (q (q (q (q (w 0xa8c2fa81b90392 0x843a880bb07e6 0x3543f1824102ca 0x15bc2af80868293) (w 0xa4406e86f10a02 0x10dc2af8266810f 0x11ec50041b98516 0xa9606a82a484cf)) (q (w 0x5ac30f43f38f72 0x352a1fec0d50fc6 0x59475e87511c66 0x138429f80d50fc6) (w 0xfce12d83f30e62 0x130c25883fd18b9 0x2154529855902f2 0xa943988573043a))) (q (q (w 0x200a152c8270a5e 0x20bc40880d50dfe 0x390c1f982a50156 0xff42a341498292) (w 0x52606a814908f6 0x1f3207fc0ff0f91 0x1b7437982d5121a 0x1bfa152c5530606)) (q (w 0x1eec3ea87db023a 0xa941f6882e87e7 0x80405580ff07e6 0x1b413f89df010a) (w 0x1c741a4872e81ff 0xefc5af87170e4a 0x22c56b856f0d56 0x114407f809103ba)))) (q (q (q (w 0x30b426f8489067a 0x11ec23c804d0076 0xa42f584bf0986 0x170c0108c61055a) (w 0x3540038025004e 0x144c5d5809081ff 0x8400e847b01fe 0x1c01280270b86)) (q (w 0x13544cf40ff81aa 0x125c25f80ff0b76 0x8463080290bd6 0x1c01280270b86) (w 0x1b4c71e40ff81aa 0xfb607d82a580ce 0xefc39882e90e39 0x15b433089a515ae))) (q (q (w 0x10262cf824c87fb 0x1b4c0a3814d07fe 0xff41de414780ce 0x24460d8bd70076) (w 0x13041f682a3028e 0x13423d85eb01fe 0xa40368479026e 0x318413e8229003a)) (q (w 0x9401385c30042 0x363a014c0d5000e 0x277c369814d0bc2 0x11e42f5800500ce) (w 0xff401d40ff88f6 0x3fc048c0910396 0x4dc23d804d055a 0x318413e8229003a))))))) (q (q (q (q (q (q (w 0xa416b84790042 0x1c01280270b86 0xa9404840ff81aa 0xa416b80ff0546) (w 0x11e409b847b009a 0x318413e8229003a 0x9401385c30042 0x1d4200ec0d5000e)) (q (w 0x249c20d8c3d05d2 0x2a0c2df80d71a12 0xa62b6866101aa 0x89a048c101013d) (w 0x35401a80a5042a 0x1314486875081ff 0xc0c2df8d0902ca 0x51e2a986f30dba))) (q (q (w 0x8041048d350155 0x2d3c3f04147828e 0x2a0c0a387d90e7a 0x2f54103414781aa) (w 0x1c8c174866f0452 0x3540b382b10e3a 0x15b433085530ce2 0x9fc0a380ff12f2)) (q (w 0xec00e85eb01aa 0x81a0a3c04d08f2 0x1fc0f48201014a 0x2ac13d81790e12) (w 0x81e01d886701d2 0x89e3a882e90e85 0xa45bf82d782ca 0x15cc45b801d040e)))) (q (q (q (w 0x13423c856d0cc2 0xa60a38a7b0452 0x69406981ff0519 0x4740bc858f04f6) (w 0x1f743f087d51216 0xa45f187bb0fb2 0x21540a38a7b0452 0x3542b785730c22)) (q (w 0xec00e84790bd6 0xe5406980328053 0xfcc2b7802d0c22 0x3543dd808b0faa) (w 0xa401d8479000e 0xba472280aa828f 0xb41148b6b0b1e 0x17ac003839504fa))) (q (q (w 0x198408e8193003a 0x81e02684790ada 0x2ac16a887f03fd 0x34c07485710ea2) (w 0x18443308165040e 0x1342f5856f0ada 0xa3608e8193003a 0xa60a380290076)) (q (w 0x1cec0b380ff0e39 0x51c00e802902ca 0x1c8c07f80d68053 0x11e406a802902ce) (w 0x542014c147003a 0x3fe23d80d5051a 0x3fe07f80e9040d 0xe5430880d302b5))))) (q (q (q (q (w 0xfcc08e802d0ade 0x35404587d31792 0x3fc23c847b000e 0x364c0b3871c81ff) (w 0x3fc3dd81610eb2 0x3fe014801d01aa 0x8a40a3c61d1011 0x3a41ca827d005a)) (q (w 0x64c00381650e86 0x204406a87d505aa 0xa3623c87c1009a 0x2ac1cac4bd0781) (w 0x3540c980ff051a 0x3fe014801d08f2 0xe5606a818d0729 0x9f41148685028d))) (q (q (w 0x7a448c84b0828f 0x1d0c074814702f2 0x33e403f816506b2 0x22dc42a83950156) (w 0xca42b785731132 0x1f543fa880705aa 0xd120a3c0d51022 0x294261872118ae)) (q (w 0x40422343958ab2 0x2ed403f809f1a5e 0xac1ca820103d2 0x7742f581790e12) (w 0x242015c16708f6 0x3ab40748035806a 0x11ec06a8d2f088e 0xe5611482e88123)))) (q (q (q (w 0x34c2e1827d0292 0x1c01580910066 0x17ac00e8029028e 0x22dc06a87910c22) (w 0x15b4330857310aa 0x13423c80ff08f6 0x33dc1ac86848057 0xac68a87d307e6)) (q (w 0x3fc06a87911132 0xa623c847b0052 0x17ac0148b910155 0xd438e4029803a) (w 0x3a40b081670eb2 0xa43dd81650e76 0x41a014c01d01aa 0x10a413d88670e12))) (q (q (w 0xa415185e701d2 0x3ec03f8d848053 0x15cc45b80d502a2 0xa423d8179003a) (w 0xd60b2873a8057 0x24601480d51d2d 0xae05587090055 0xac13e822905ad)) (q (w 0x11e42b68661006a 0x2e42015c029009a 0x81c01a40ff8bd6 0x3fc055802b051a) (w 0x24200ec029003a 0x35400e801f07da 0xa423c8137000e 0xdc0288e3c803b)))))) (q (q (q (q (q (w 0xae00382a500ce 0x1aac2448bff1b35 0x15bc33d84110832 0x1ddc68a87d90d96) (w 0x1f5423d87d30fae 0x15c201ac0d908f2 0xd40458037807e 0x1f5439e811d01b2)) (q (w 0xa400e87bb0fa6 0x11ec23c800d01aa 0x7c422a8434803b 0x3b0c33d84151582) (w 0x42c08d86e1079e 0x7400680d90ae2 0x1aac18287d70eee 0x1f542b786110d3a))) (q (q (w 0x22c02687e308f2 0xa606a847b0fa6 0x145c2bf822907b9 0x179c07487e104fa) (w 0x1f8c3ea80290e7a 0x7423c804d01aa 0x13c454e40298326 0xc1417f85690f0a)) (q (w 0x1a7435586e50afe 0x15bc2b383dd0c22 0x25541ee4035879e 0x11ec02680351002) (w 0x80c1718302807f 0xc1417f82bf0cd6 0x184434e86ab0b06 0x20ec0b0856f07ba)))) (q (q (q (w 0xfc40e87871006 0x346c13e827f0452 0x13400685e701d2 0x129400e82af08f6) (w 0xfe1e780290326 0x123c2b185870ad1 0x34406586bf0c9a 0x13c418282ff0e6a)) (q (w 0x1a7430883cf02ca 0x159c372856f0d56 0x74157800d04b6 0xa401f861f094a) (w 0x11ec01f8d2f009a 0x33c4631400d8052 0x1594235848b0986 0x9f413f857f0452))) (q (q (w 0x179c0748d1b101e 0x1bcc37281650e86 0x3440885530ace 0xa40c9804d0bd6) (w 0x1c2c1e0400d88f2 0x42c2b78d8f0d56 0x73c69982cb0746 0x6fc6ac81c7042a)) (q (w 0x17ac06a800d0156 0x64c00e847b08f2 0xa612f80fa801b 0x8405d801f01d2) (w 0x64c00685170dce 0x35a006c01d01aa 0x1f6201fc15111de 0x15bc34e803f1a12))))) (q (q (q (q (w 0xfe06980e901aa 0xfc01080290175 0x35400f802501d2 0x11ec006801d08f2) (w 0x7ac2ab8bc6803f 0x190432282011782 0x125c0d284f90ac2 0xf0c01080bb02f2)) (q (w 0x11e42f580d50a2e 0x7c23d800d003a 0x59c4ef83d2804b 0xb44165849d0262) (w 0x13400380050606 0x9ec156827f003a 0x7c13e822903e6 0x942b386e501aa))) (q (q (w 0xc2014c00d08f2 0x4c41a683550282 0x1d4c6d384dd13ba 0x1c00285570ab2) (w 0xc623d84790bd6 0x166401481a51c39 0x77400e804d0062 0x9ec15685610c8a)) (q (w 0x8a436f80d503e6 0x159c372801f04fa 0x3423d8479004a 0x7a402581828053) (w 0x1fc67c888b03ce 0xc0c24e832904b2 0x7cc36f80290402 0x9ec13e827f0452)))) (q (q (q (w 0x1584322801f01aa 0xd942b7869d1132 0x940f685670dca 0xa623d800d08f2) (w 0x7440f4809f1769 0x11ec2b086450402 0x19145db81e88063 0x372201fc47b0ac2)) (q (w 0x2f24050859903b2 0x11ec23c804d176a 0x298c04a810480a3 0xc741a882a90632) (w 0x1374163810b071e 0x15640eb8da70986 0x694052820f0aae 0xc401f805103d6))) (q (q (w 0xa40bc8709004e 0x17ac00380d503da 0x191400f81dd003a 0x3423c80250ac2) (w 0x11e400284c708f6 0x9424c801d08f6 0x9c12f4007801a 0xac74b40298e12)) (q (w 0x9ec13e82a3058a 0x7342ab84c90052 0x17ac06a81a5038e 0x1584322801f03ba) (w 0x11ec00e800d000e 0x32c408580be8053 0x9ec15180d51d2e 0x126400384c7003e))))))))) (q (q (q (q (q (q (q (q (w 0x11ec00e800d004a 0x1e014800508f2 0x130c1c789f50961 0xfc052820f0ab2) (w 0x5e438480270062 0x215426381ed000e 0x77401284990ae6 0x11e42f5800501aa)) (q (w 0x1e006801d08f6 0x269411483bf096d 0x33c54980c104fa 0x17ac19a81b10076) (w 0x1c055818d055e 0x125c1e185670dca 0x7e23c800d003a 0x1b9a012c0850979))) (q (q (w 0x7c4df88630932 0x3400380ab031a 0x1423c847b003a 0x26cc2be80f8800b) (w 0x11c15c40078d8a 0x9e42aa400d856e 0xa443a0401d8fba 0xe5c30a401f9002)) (q (w 0xa622889ea804f 0x186a015c47b1701 0x42c53640318652 0x1f5408e87ba807f) (w 0x24657a865280a3 0x140204ac2250725 0x2861198665158e 0x159415f84a30c05)))) (q (q (q (w 0x2960b88233034e 0x95205fc291124d 0x3062d08ccf08ae 0x3a649482d90241) (w 0x1da207cc33902ed 0x24207fc76f04aa 0x153c667871d05a2 0x3540af872f0e62)) (q (w 0x150c70f86d48123 0xf601e809e820b 0x2a04fc2811075 0xbf416c40b7816e) (w 0x7d405541218cca 0x2ad42f18d128263 0x2aa09bc489160e 0x22c3404141843a))) (q (q (w 0xda42354147852e 0x60e0b381c282ef 0xcba0c9c99b0c9d 0x1b32093c1270c5e) (w 0x328a023c0470092 0x6c40554049833e 0x6fe195864a834f 0x1e142ed83cf060a)) (q (w 0x1054079880f1002 0x13f461e41cd8836 0xf3c746857f05a2 0x1d3c3a18751199e) (w 0x114423d804d039a 0x1a7430884110912 0x24bc1b2856f0d56 0x1f520e6c4790ada))))) (q (q (q (q (w 0x1c720e8c0510d5a 0x335c0ebc75916e6 0x11440e880d500aa 0x23320ecc5610cb2) (w 0x143ea81db007e 0x1044244845101aa 0x73423c856f0d56 0x1ab458e80d6807f)) (q (w 0x14041148a6d0216 0x58c0ec803f00aa 0x114423c816502ba 0x3d407984110912) (w 0x2b1425a820c807f 0x10d4399874906b2 0x1d041e78a3d09e2 0x73401f87430ea2))) (q (q (w 0x11ec026856f0d56 0x1044244845108f2 0x73614c87c6807f 0x76602687cf0f92) (w 0x9040108dd914d9 0x13b20edc0d5000a 0x250413581f38452 0x6fc33d41f58302)) (q (w 0x1aac1c683050792 0x167c11486110d3a 0x30fc23685010ade 0x17740ae80d50eda) (w 0x203c40d88010f0a 0xfc23d804d08f2 0x3cc208848908a2 0x6fe20a841b01ea)))) (q (q (q (w 0x1f6c0ad805d1149 0x1f742b782990c22 0x1443f1846d13a2 0x840a880d701f6) (w 0x11ec02685eb01aa 0x11e407984110912 0x1760b281bf007e 0x3a3440a88c717fd)) (q (w 0xc44754811d14ba 0x1a945af848b03b2 0x11ec026802d005e 0x254423c848908a2) (w 0x184434e83050ada 0x1eea101c56f0d56 0x127c25641d783ae 0x100c0f9892d067e))) (q (q (w 0x47452e8e8d118e 0x104424484510406 0x15bc355861102e6 0x81e118856712d6) (w 0x399c106cb730ec1 0x2ba2107c47901ae 0x1c841c687010b6e 0x81c1e4803b02a2)) (q (w 0x1aac0eb820f1d1a 0x154280856f0452 0x5940ae816300ba 0x1224228847b0bd6) (w 0x106407a80f30822 0x1760df803f082a 0x122401085251589 0xfc0df805d03b6)))))) (q (q (q (q (q (w 0x19ea0ebc5eb0822 0x1f6468a84ad03e6 0x2c7415381d70986 0x19644b5826902f2) (w 0x14042b085670452 0x3d4079847b02ca 0x6fc02e81db00aa 0x231a02ec411007e)) (q (w 0x29747468bff080a 0xfc0ed40f3823a 0x184435580f3187a 0x1d043a784170ade) (w 0x1cd423c874308f6 0x1224228805d0e8a 0x3b6c39940f58822 0x122c7548aa10e96))) (q (q (w 0xfc016802f01b6 0x1d443a184110912 0x15bc355847b0e82 0x11e402e856d12a2) (w 0x167c1c640db809a 0x11b42808229037f 0x122401f80210d02 0x19ec1e48c3f0822)) (q (w 0x1d0406d84230652 0x3d4676874f08f6 0x126a0ebc04d00ba 0x9fc2d4830b05a2) (w 0x8a42ae81be840f 0xf240eb82070a02 0x36c21183290cf6 0x1bf407a8c3f19da)))) (q (q (q (w 0x114401f874f0aa6 0x1343a884110912 0x36e23d805d0e82 0x3cc399833d1589) (w 0x1224228803f078a 0x1d0c39a87450822 0x184423d87410ea2 0x11e402e856f0d56)) (q (w 0x3aa43a540f5809a 0xbc35287490916 0x1d0c2088489005a 0x36c23d87410ea2) (w 0x1742b68951007e 0x3ea06dc04d08f2 0x7043cc8bcf042a 0xca433d81f50156))) (q (q (w 0x33b402a80db0e8e 0x25ac07a873b03b6 0x1d042b085670cb2 0x17ac23d803f00ba) (w 0x33b404389bc807f 0x1762b7869d09de 0x50a06dcb65101d 0xa4404ec56f013a)) (q (w 0x6fe1758edc81eb 0x2044379857f0b25 0x17414d855301aa 0x20041f1882483af) (w 0x177406a805c83b7 0x270a0fac479007e 0x35458781d701e2 0x7d423c804d007e))))) (q (q (q (q (w 0x17623c803f00ba 0x3c60a8810317d5 0xb406a810381b2 0xfc23c847b00ba) (w 0x33b407a805483af 0xb40ed81d701eb 0x11ec23c803f00ba 0x20ec278880083af)) (q (w 0x1cba0edc80f105a 0x17741d0816316e6 0x81e0e283f283eb 0xa5c3408147000a) (w 0x54402e802103ea 0x11e423d81d701e2 0x81c0454147807e 0x8423c800502ca))) (q (q (w 0x81c04e8054840f 0x11ec0a880f1028e 0xfc0eb81f500ba 0x35407a414781b2) (w 0xfc02e81f5028e 0x1b2c1f8874680bb 0x8a401a40f58e86 0xfc2d982df04ee)) (q (w 0xd602e87510e9e 0x2ffc0688c5b068d 0x55c0188363028f 0x159c34e896b1366) (w 0xd401687470ade 0x34c67680df01c6 0x13423d874101ea 0x1cd43a2803f0e86)))) (q (q (q (w 0x102a01ac05d09c2 0x1bd430688bf0372 0xd623c803481eb 0x11ec3a184f10e81) (w 0x17401a874908f2 0x6e602e804d0ea2 0x1cea0ebc1e119f5 0x7d6307838d072a)) (q (w 0x1c0c24a89330e95 0x156c22482fd0986 0x1d4439e803f0bd6 0x1d242a986fd0de6) (w 0xd402e804d0e9e 0x1ce43408500840f 0xf241c681f50452 0x6e439e803f0816))) (q (q (w 0x1a7423c87430ea2 0x1342b686610ade 0x7d6103857d00ba 0x54c0ab82d30875) (w 0xd842b786ab03ea 0x11e423d874302a2 0xd602e80350e92 0x2740fac27f1145)) (q (w 0x6e439c874f007e 0xd406a8ced00ba 0xfc06c829a806b 0x62c3dd405d81ae) (w 0x364046808b0fb6 0x23612d84a502ca 0x109420f829513d1 0x2320c5c0670912))))))) (q (q (q (q (q (q (w 0x16c0168005038a 0x5440c5847f158a 0x35c74b80fb08f6 0x16e23c803500ba) (w 0x16c01f847b0205 0x17614d8b1080b7 0x122c0f98d510981 0x84c1be408d8bd6)) (q (w 0x399c0ae820c81af 0xa6c081c47900b6 0x35402a80dd007e 0x13441bb41b980b6) (w 0x17ac5a941f38bd6 0x35e06a80d6840f 0x38d40ca8ea90ecd 0x13401d815d08f2))) (q (q (w 0x1cc4754872a832b 0x58c0ca8b730e52 0x10342058323011a 0x159c4a88659117e) (w 0x7cc01d856d0ac2 0x37401f802d0206 0x13402d80d500aa 0x40e01a84790372)) (q (w 0x1b6c5b986cb0ec9 0x5740b182070076 0x35402a80dd0206 0x2b0202dc03f00b6) (w 0x2bc21d8b6708a6 0x38c0a9869d0d56 0xf3c14d856f01be 0x1d0c39a8745007e)))) (q (q (q (w 0x1d0423c804d0ea2 0x1bba06ec05b08f6 0x16f4367857d0dfa 0x1d2c24584d51d52) (w 0x114423f802f158a 0x1d2407d818b0d4a 0x1343a88743005a 0x374010847b0e82)) (q (w 0x40e01a847900b6 0x8a40c584510c31 0x47416a822701f6 0x198400281c50e76) (w 0x1d1c365856d19da 0x1cf406e80210206 0x1d443a18035007e 0x11ec3a08479009a))) (q (q (w 0x7cc3a5410380b6 0x19645dd808d1d52 0x1d24191869d12a2 0x15042b7856d0ac2) (w 0x1b2c3a380dd005a 0x40c06a873919da 0x11ec3a187510e82 0xd402d8479009a)) (q (w 0x32c31c4035807e 0x46436a403f8312 0x62431b831300f2 0x8cc66b826b051e) (w 0x24a02dc5610cb2 0x3d406d408d8592 0x22fc7618093917e 0x33607280cc81b7))))) (q (q (q (q (w 0x2f206ec2170331 0x112207ac47b08f2 0x1aa44008ac51422 0x11ec02684791182) (w 0x15f460186a88207 0x1fec1e7848d0ac6 0x11ec02680350fea 0x13c43ed418988f2)) (q (w 0x7a42cc80650faa 0x1584322806580fe 0x2f7c0bc818f0156 0x394477418b8bd6) (w 0x12220cac8110f72 0x19ec2088153024a 0xf3c2b7869d16ce 0x22441c4845c824b))) (q (q (w 0x20ec08e8e8d0b02 0x15f41298c030472 0x193424785690ac6 0xafc06586af0d7a) (w 0xbfc09283290656 0x1e1c1e783050272 0x184440888031d7a 0x24bc2b786ab0d3a)) (q (w 0xf1a0ccc25b0ada 0xdbc346843508aa 0x6e62b786ab057e 0x10d422a845303e1) (w 0x2ac03f8de706de 0xcac19281cb03e7 0xf3c182812505fe 0x15bc355869d0c22)))) (q (q (q (w 0x24bc1b285610c8a 0x83625284790ada 0x834107cae10781 0x13423d84e10332) (w 0x83a106c03508f2 0x8341028329024a 0x2b84756420588f2 0x1072102c47b040a)) (q (w 0x161414d82bf0d42 0x15a42b180d302e6 0x3d42458bcb05ba 0x15b4497803501de) (w 0xcac19281f3079e 0xf3c182812505fe 0x15bc355869d0c22 0x24bc1b285610c8a))) (q (q (w 0x7ce01d84790ada 0x83623d818f0d71 0x1f04337827f1a39 0x3764658420f88f2) (w 0x79c0bc81a5041e 0x2ac03f820903d2 0x3bc41e0880b041a 0x19c425281f30faa)) (q (w 0x142b086450aa6 0x13423d84e10332 0x81401d803508f2 0x49419481f2841b) (w 0x141c0f341f38076 0x202c67c820906b2 0x1fc0f987d5100e 0x83424c80f50156)))))) (q (q (q (q (q (w 0x13840cc82050076 0x11ec02680350bd6 0x1584322856f1132 0x19a424440f588f2) (w 0x10d4448845102a6 0x20444018bb1079e 0x6e20ccc56f0d56 0xcac19287db02ce)) (q (w 0x13c418282ff0652 0x1aac34e86110996 0xf3c2b689510ade 0x17dc26181028373) (w 0x6243fc84b915ee 0x1bcc2f5853f0372 0xd942b786ab0aa6 0x6641d1856d125e))) (q (q (w 0xc8c026847b01ea 0x2aa081c479024a 0x2f7c254817900ca 0xec2788329103e) (w 0x17ac09283230206 0xe8c00285610c8a 0x13423d80f50332 0x15fc38d406588f2)) (q (w 0x2b1440784c30912 0x17ac57b85f713f6 0x11e41d1847b009a 0x130c11185588207) (w 0x7b4194848d095a 0x154c37985eb0206 0x1fd4404856712d6 0x62a081c47908f6)))) (q (q (q (w 0x40c3fa83a3000a 0x6640328ef10782 0x3d423c804d08f6 0x123449c83528313) (w 0x6240f683ef0652 0x20243fa81030506 0x6640328ef10782 0x11ec026803501ea)) (q (w 0x19623c856712d6 0x10d42b183eb1581 0x122435e8451091e 0xbfc19584110196) (w 0xf3c092829b060a 0x20444018787032a 0x15bc355869d0c22 0x154072856d125e))) (q (q (w 0x23bc195836e81eb 0xa6c1a0856f0d3a 0x15b449783cf18e6 0x3ab4570803a8313) (w 0x1ab421a81170312 0xa6c208848908a2 0x15bc35583cf024a 0x138407a805501ca)) (q (w 0x15b4497836500ca 0x62e23c804d08f6 0x8746ad8d390b4d 0x165c2444195806a) (w 0x105c04641b98852 0xa2c2098cd70f82 0x42c0dc880f01b6 0xd40ca80ab0ae2))))) (q (q (q (q (w 0x18442a986fd0ace 0x3942b086590ade 0x19427080f500aa 0x1342b6892f06ca) (w 0x11ec3fa83c11de2 0x11e40c587d502c2 0x1d344f5880e811b 0x2c1c2288ac50a12)) (q (w 0x126473784110912 0x3942b7869d011a 0x19427080f500aa 0x1342b6892f06ca) (w 0x11ec0c587f51de2 0x12d44cf408d88f2 0x65602680350852 0x122411683170051))) (q (q (w 0x104c2088a0708d6 0x203c06d828b0afe 0x19642a986f30ace 0x1dec3ea80e50ac2) (w 0x65424c81368053 0x23440580290852 0x3d40c58ef10782 0x13401a85eb09c2)) (q (w 0x15b4497836508f6 0x236032805508f2 0x2b14271874d0d51 0x45c0c4803b0ff6) (w 0x114476786ad086a 0x49414d84110912 0xd942b786ab079e 0x11ec0cc856d125e)))) (q (q (q (w 0x174207ac479009a 0x65424481ed1656 0x40c14180290852 0x3bc41e088090fea) (w 0x394046819901ea 0x13401a806500aa 0x11e42b3896b08f6 0x1962a2867e8053)) (q (w 0x11ec2f580051b51 0x40e5628a10811b 0x39410988a50da9 0xec555810900aa) (w 0x17ac23c8957040e 0x194a0c4c02901aa 0xa406a82e50362 0x28407a87c08317))) (q (q (w 0x62c084898d01ca 0x11ec4ab856f0d56 0xa406a818908f2 0x62e10380288313) (w 0x122c3e082dd0f99 0xc3413f8ccb19ae 0xbc44518ad315ea 0xa42b086590bd6)) (q (w 0x4240268e43006a 0x2ac02a80e5020a 0x3540c4847908f6 0x6c3e041958052) (w 0x65407a81999012 0x6ac721892f06ca 0x41403f856d057a 0x11ec055818b0076)))))))) (q (q (q (q (q (q (w 0x3940c4804d08f2 0x3d601480d500aa 0x1fc36a810b1359 0x39407a82070076) (w 0x3540c480ab00aa 0x8541be40298052 0x163412188d281eb 0x15c60a88690016)) (q (w 0xa42f5818f042a 0x2c1218e2880af 0xd44338029174e 0x20410a88ce8313) (w 0x1c3c67d418b8bd6 0x11e41f987d2832b 0x2a435e41b188f6 0xedc2458493000e))) (q (q (w 0x1f1406783291472 0xec01487c30f9a 0x124c06886be800f 0x90c0c5800a819f) (w 0x7120c5c0050052 0x12220dcc029000a 0x114466688d301ee 0x23ac46a84e70452)) (q (w 0xb5432f85c70c2e 0xac438e8135023a 0x13401a80570782 0x59c0148479005a) (w 0x5f202bc1dd0116 0x15c60183530546 0x15e0148035011a 0x17cc14084a10629)))) (q (q (q (w 0xc140ec831105aa 0x1a7430880290996 0x2d7c2b086730ade 0x23623d804d08f2) (w 0x1f6a07bce4f0f81 0xc1404683110532 0x2d7c19e8af701ee 0x11ec228847f158a)) (q (w 0x2544475802d0042 0x1a74308865f11aa 0x11e401480550ade 0x30c0a5408d809a) (w 0xf241c682470172 0x122420883f90816 0x2e60148021009a 0x2b140468af70075))) (q (q (w 0x1a7407280210172 0x23601480550ade 0xcf407b84cb0405 0x1144562803b16be) (w 0x23421484890d4a 0x197c475895111aa 0x11ec01a805501ca 0x11e4016804d0042)) (q (w 0x73c6f2408d8052 0x2774291806b184a 0xd457b8ac50912 0x30e23c80290042) (w 0x15c401981cd0355 0x2ffa09ac4790052 0x30a421c869b102a 0x4d40a980e30297))))) (q (q (q (q (w 0x2b145af833d01ee 0x8423d845108fe 0x23544758029005a 0x379c2b786110cbe) (w 0x13423c85610c8a 0x23402b80ab00fe 0x7ac28281e8838b 0x26d42d184bf02f2)) (q (w 0x191406181c50912 0x11ec2f5807f0ac2 0x11e401681b1000a 0x23402b80ab0052) (w 0x1fec16a824e8187 0x30c3df8b9b1006 0xb4026847b0362 0x15c055802908f2))) (q (q (w 0x5f40174057811a 0x300c1a982a30912 0xd404680570852 0x182a02bc04d0052) (w 0x28e441a408d8a12 0x13462e883b104e 0x349c1e040c388f6 0xd5c0da80390a06)) (q (w 0x11e401a85eb09b2 0xe42f9897882fb 0x13640be83570a12 0x167c2d7848b0186) (w 0x11b456281cb000e 0x8401a845108fe 0x1a7432f88eb0052 0x25ac2a986f30ade)))) (q (q (q (w 0xcec02684790ace 0x138423d8057000a 0x17ac28a897a800f 0x5f601a842713ba) (w 0x252c04789df0311 0xe746f28371039e 0x11e42f5851d00d6 0x12244ee800508f6)) (q (w 0xa40108007006a 0x33e452e87c4800f 0x2b8434283c106b2 0xfec397406b88f2) (w 0x25e456b81670e4e 0xe426c8356811f 0x16bc245806b011e 0x11fc2368ac50b3e))) (q (q (w 0xa4010803508a2 0x15bc44c865f11d6 0x13423c856712d6 0x2ac23d80050676) (w 0x385a035c057000e 0xe746f28371039e 0x1a423d84790a3a 0xfe4076848b011e)) (q (w 0x1ac24489dd02fa 0xa40108035000e 0x11e402b856712d6 0x1022003c005009a) (w 0x1a6026802908da 0x1a424483f901d9 0x13423c802900d7 0x8a4228862281db)))))) (q (q (w 0x5f417482d50912 0x1fd43df8b9b1006 0x125c00387d30076 0xa4010847b01da) (w 0x11e402b865f0cc2 0x19bc38e4007809a 0x2faa0bec1670306 0x1f5c3dd80f381e6)) (q (w 0x8741e082b102fa 0x197c475847b0402 0x1584339856f0c22 0x6a4003805501ca) (w 0x15c23c856712d6 0x134562833d08a2 0x15c1c180290042 0x17d800e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,492781045625923436017268661065435742330894),(1,1805962143481282566),(2,14966775943),(3,1117015316020805815),(4,16107331696),(6,1414163272303001611),(10,113811332997265),(11,113812004331655),(13,309519165923802806174831992866),(14,131956295073904),(15,9150512885651294593079),(16,12886179954),(17,589326561720704993532409159822),(18,1085463728604979335),(19,71032915243979706371031154),(20,1826931),(21,113812742463630),(22,129208120197234),(23,9298199468923317624946),(24,56630151036942),(25,10551947481162623344662),(26,1826968),(27,43433863626774),(29,16107954254),(30,7379382256351304581254),(31,252553672137058329290067755014),(32,470970902724739800220033574077057443446790),(35,58830448975883),(36,1360118426701742121),(38,2072799),(39,284383376665048475588053373827342429686508180879081506),(40,981890284365807643),(42,1490998),(43,127008559857850),(45,164715775311175016414308963897685447950342),(46,103371644061222677013790742),(48,70730204146717879035895949),(49,122059683717276),(50,114860718573305260199862301),(52,1117016967368908957),(53,76171477238718323907338354),(55,1116995523334848632),(58,8634062630277010899082),(67,544998782736457753),(69,127005874454574),(70,130300517449820),(71,886440030384621472694265462863),(72,76171477090056098582069277),(73,1042420474522404676951280640022),(74,1117025211692286097),(78,4464625524577501896726),(79,623996741834561727563032961079),(80,7120961158848318750742),(82,503637012683250568798615480422418822086662),(84,1824024376250146892),(85,1425454),(87,12766687193307663786072),(90,1540350377290588182),(91,8855058725804159402039),(92,846825948500254969397914288150),(93,842273747042017394),(94,8670987650769452908719),(95,4464621029226359218201),(96,47152719195987749615919164),(97,108208011521560240446210146),(98,8855364958479628582934),(99,1080984319642722416),(100,702623669511790620),(101,1823976541990764550),(102,1396179110363324454),(103,34458297014635613919461382),(104,1841990940500246534),(106,1581239),(107,129208052883631),(109,1042420474522751468967538647062),(110,1085493966584332463),(112,1396148323769171987),(116,343045836772220907688396159766950180216854),(117,999901933895303246),(118,136354610274461),(120,8486430120992949600278),(121,258934064963077526060146948529060517637975036473393174),(122,1058472368484507793),(123,7707909931336695836297242579009626),(124,30225064163440570161840143),(125,12886147216),(126,170161290326085189071339062072786997805090),(127,9298276037809067155484),(128,707149264204210317),(129,13423059033),(130,62266542416893019322269718),(132,119859250954267),(136,113809722318983),(137,940939013525403961419945697309),(143,13355384887),(144,4243043903368260173846),(145,539769060099315557196938428422),(146,7718264902),(147,252569994259112268749202841606),(148,1103511116288843890),(150,8634076146023695605907),(151,986391134678147211),(152,792727004046802990),(153,126456723275878),(154,389322909344063183479156834905394944270358),(155,71939757254718456434638993),(160,132503030603822),(161,63473070155292609173970966),(162,15772377263),(163,32702370422052108453716445508745505549001374646278),(164,76171219002312939354947698),(165,7018293106610515039036243154518022),(167,323987863965486356697756022822833962926194),(168,113262583808078),(180,623996742056138868812214173756),(181,132505043935377),(187,63145956778113885530151118148204986424),(190,5030634337419318324819583070232655),(193,9150449851753615073337),(194,1139539364089143503),(195,1058466323519627468),(196,8670974118527744991377),(197,1004403334231482513),(201,7121271931411863298062),(202,3758546982),(204,38884340902553863062027766540974546978),(205,105565599793216),(208,842273747645841542),(209,13872496541113814548536),(211,12550758446),(212,196828017057827),(213,1080983769819512859),(214,72544035498902454085812246),(215,1342130966965346314),(220,122608097353885),(221,11806425149670160793647),(222,8855365002462174257199),(223,102816082534554),(224,12685107314),(225,9150449851753615007760),(232,8043645209528119296064),(233,14698414236),(235,11438053213201253146639),(236,4868357728220370734403621076197434),(237,76171477274744371341623411),(240,130845172359183),(241,34758794277445106273533967),(242,11142342363015744405542),(247,1040432126954569774),(248,247613398214215838445227622410),(250,1581113),(251,6369265933342784345085024506699826),(252,8781442908838572441643),(259,16175063233),(261,508963386433069073),(264,277328794306833002862936866832),(271,71032583247640519358505117),(272,16980435119),(279,343),(285,11289920813158069854226),(286,3858193634954732394810793207330336714675798022),(288,102816619585650),(289,100617327632498),(290,129207784399023),(292,1414234190802993194),(293,116010692010099),(294,1099002568859426930),(295,481918149437284378),(298,9150287690829002579996),(302,37782879758955350617096239),(304,3948067145969863876622),(305,132507124752560),(307,15973605518),(311,11879456814),(312,1080966727188471920),(321,76171182126839185881825359),(322,1071985919098593450),(323,2072733),(324,131956093452400),(333,63228026224662),(335,108203325485551235583762511),(336,11437526317883374034969),(344,138551351181436),(345,37783101309053563839307835),(346,93693927983656080322551830),(350,247723820377620494),(351,1751918947952836614),(356,11437823583496998199351),(361,15827680257447542603790),(364,517946396499173398),(365,9150666053128802877545),(366,563016481593114715),(368,4243165518152599814166),(372,11585118278275161350194),(374,16980074679),(375,139100906021016),(377,563013732679770189),(379,932331444797317262),(381,7627097171416228316220263823319101),(383,1558295504352829451),(385,35738154893360),(386,12766687287315840753683),(388,130855776919623),(394,517282369375258677201055587897399489036322),(396,70730204155719028157448218),(399,1824007879146037254),(400,138553364938876),(406,139102919475354),(409,886437612163876186140134916160),(411,1842004685469474822),(412,1823983689890152463),(417,16980353139),(418,126453501706305),(420,2535600816101810032318700593831970),(423,3689727159996663791632),(425,136904768413849),(430,9150449835255974592534),(434,203424281813093),(435,8781686129060396785866),(437,916151800548384049514617913360),(438,1837530777085706319),(439,1393953121746632990587091135090559083788517382),(441,129207784661199),(442,68725584314397),(444,98410049232918),(445,1745103),(447,134155586912370),(451,199018786078797),(454,134154512908402),(457,136352395296920),(459,129208120270962),(460,2072729),(461,113812339810460),(465,15705333875),(471,113813011087502),(472,517972787932479526),(476,9150666051479267631279),(477,134705409581170),(478,70730646931619990299213838),(480,119859653509210),(481,1017933375104016498),(486,63228496027733),(490,79724190687278),(491,120410819158130),(492,999920628009238672),(493,120410684416114),(495,120409006768186),(496,106115221545105),(499,8486367008470524755982),(500,2072825),(503,7261716727097430491967127309467727),(506,1540297597712261145),(507,128653330612330),(508,138555110105305),(512,16980123835),(534,136354341650584),(535,539789010548616072404778049552),(543,121510196502674),(544,14832787611),(547,113262583840846),(550,63145672581771598898732953907856498786),(551,8191340768106445422707),(557,999912930018713745),(570,1657386792527921200),(574,14698537117),(583,194620672491619),(584,194621209362531),(585,194621209395299),(586,1711436585663037500),(588,15436898419),(589,1711436585662906428),(605,1932094823784398922),(612,91282754745906969293742122),(613,1630431714076123171),(615,1396182408629633049),(617,57181517660198),(626,886401642377635721902182293551),(628,130856716460174),(629,8338928240844812271730),(631,103372308143979644079464536),(632,563013182521303119),(633,9298276030116244635762),(639,563008783401001039),(640,30790016974870),(646,122058676871312),(647,65893319875755049392463894),(656,106115422724250),(672,5906153527),(673,4243016879570935824406),(674,14020088512500851777563),(675,14899740816),(677,76171477279255118197964914),(681,413),(682,131951865233473),(688,432),(691,420),(694,416),(695,428),(696,1288072927291588630),(697,424),(698,931043344219167655751412547668),(700,8338923720201010036850),(701,122059482169488),(708,4612231017211802509372),(712,16175194158),(713,113648177610725984444514394),(717,1695790),(718,8195009662498524297147389449748519),(721,136355549880537),(725,896306371617738378730550288463),(727,1099002568523808882),(728,129207314784371),(729,517970588104065103),(736,124259378307186),(739,32989308600346),(742,6899902034917157068915),(743,188024609194009),(745,8671010165468249555058),(748,9298276030114566692978),(749,103372308143979643743551510),(750,136352327991416),(751,16980517071),(752,995415378242396298),(760,846779546565165170),(764,544992733207773209),(766,13651153631026661179442),(768,1058472920589369458),(770,282280554242613596177530372114),(773,68727262249052),(774,3449143),(776,3514655),(777,3547451),(783,138548666662977),(784,96718677800186443045756969),(786,9298280541413661147251),(792,517972787932512298),(794,3285347),(802,3547439),(803,206716307021912),(804,34458075451054643992657938),(807,463901001410535438),(808,4243233078743476396079),(809,846779546498056307),(812,3547447),(815,3408064),(816,3416379),(817,68312352417405634432147570),(818,517946946456313882),(822,66527433523256),(823,11806479192865622130736),(825,3547457),(829,5503500310),(831,12765709912188456771610),(832,1116998272919207993),(833,126454307356774),(836,16175161566),(837,124255217016946),(839,463901001343385614),(841,2040027),(844,136355885326525),(845,50583642456090),(846,3514711),(849,72544035498868367010684970),(850,16712081639),(852,9298276019114752237646),(853,3514715),(854,63228093358106),(856,4612203994514123972650),(857,842273747041992818),(858,579423041849148311052202623091),(859,106114683740217),(866,13872496542763753201752),(868,120410617634973),(869,56630755057686),(874,1745010702),(876,5906153494),(879,916146359718113031114648567858),(880,102816619380850),(881,6899902032168378056819),(882,3449203),(883,842273745229897842),(886,481917599077490714),(891,1058472916428152946),(892,37783396497502685851615297),(895,7084031659497677512730),(897,563013732679901244),(898,940945658153299783740753281081),(902,15772475614),(904,14899847325),(908,13872514559911175979064),(918,14698610845),(923,927837190413828118),(938,1062952328141971601),(939,1085498366979743919),(952,1802447),(953,1058448728581857437),(965,106115490078874),(968,3506368),(973,1058472920723611762),(1041,1612345298024603689),(1055,196819561537571),(1056,1360149213027319825),(1058,113813010899089),(1059,103366643826715),(1061,13577348635934796931113),(1062,1035947773545725979),(1063,1769679),(1066,3481959),(1070,1071978770998050887),(1071,999912928475046027),(1072,3547423),(1074,11142297321521979711530),(1080,589326561720421230467705618458),(1082,100617260548135),(1083,11142315338119512449038),(1084,8781695141206178521223),(1090,9150512907648506642489),(1094,1802459),(1096,1558308699096301594),(1098,16711925913),(1100,3514703),(1102,4611951758295139794958),(1105,1581240),(1110,16980238489),(1112,1071970524055822351),(1114,2072795),(1115,3481903),(1116,1914056233065955342),(1120,104581381537576552160452686),(1123,1288072925882269703),(1126,1558308699163549722),(1128,16980123823),(1130,3416445),(1134,128655746629738),(1141,3416411),(1143,12618090917005437296662),(1150,130855776919750),(1156,16711803081),(1157,13208413754460270542886),(1159,1035930179346415643),(1161,132507124875440),(1165,9150269686871960772624),(1167,8486484158686758821927),(1170,3039543),(1171,544997684231733304),(1172,16040878255),(1175,3416435),(1178,9150639008432972570679),(1179,1630414672786972770),(1184,13208332681419029930031),(1185,1071985919098314891),(1186,1071985919098216587),(1188,3481963),(1192,3416427),(1195,12953444509),(1197,792357796103220073476047437872),(1198,14020088508102268911676),(1200,12953518126),(1203,247615513981974117185715519494),(1205,3449191),(1206,74962182520250467805159576),(1207,14832853192),(1212,1080969473349509184),(1215,16711885004),(1223,8634112159971199967296),(1226,132505044336838),(1227,1914056233065988110),(1228,16175128798),(1231,14497153181),(1232,8781650099712950902982),(1234,1080983767000760399),(1236,136354341691544),(1241,1540287703315791951),(1245,114852565094406983399596124),(1247,71032730812578761746538634),(1249,563016481593032760),(1256,1121528814340046993),(1261,16174817464),(1262,14564294809),(1263,833262698624131217),(1264,16175186152),(1267,10470228112),(1270,9335124487216131956941),(1275,1121523315976560841),(1300,1035929081647349934),(1308,13208413754460270772294),(1309,74962256325246109491986630),(1310,1558314196654506013),(1312,9150449853955188408377),(1316,136904097464477),(1317,1058472371169124557),(1319,1818713),(1320,16711688345),(1326,1558296054712582203),(1327,12765628834200420999227),(1328,1769565),(1330,1818837),(1345,131954281480304),(1346,14161502355),(1347,1071983169849909453),(1348,71939720343215909902057670),(1350,102265051611194),(1357,12953452701),(1359,1085498366979743889),(1360,12765709907790410670109),(1365,122608500039855),(1369,104580127014836859749089308),(1370,130857656139978),(1378,14832697501),(1380,16174817467),(1381,1925327),(1387,131954281414768),(1391,986394433816969373),(1402,12953551019),(1403,16175128777),(1404,69520835551190734189486122),(1411,8707921672962785870030),(1421,2028466290842674116885172300472338),(1433,1612416766616059942),(1443,130854837149711),(1444,1071983718196101225),(1446,130854836879406),(1452,16980582607),(1454,74962256325246109492125894),(1455,856730678146176996345218302044),(1456,15503941839),(1459,1540294300586934342),(1461,130853629116558),(1463,856725237389638869256136818714),(1466,13892821145),(1467,119857237147665),(1473,38884340902553863061991737743418564634),(1474,8781578023424462807055),(1476,132507124990127),(1482,71939609680754869359984774),(1485,981897980947316763),(1487,11437499272096421175334),(1490,8671005665165546225839),(1495,9150666030035837517881),(1496,9298212975317508284491),(1497,1080977172750008378),(1498,113259361722383),(1501,188022394601527),(1506,8781708649255543324826),(1509,111834013960417611940257874),(1510,6715407572583371096198),(1512,1080990368231456839),(1517,126456051843095),(1518,8523328107792261324935),(1522,12618608887593540714578),(1525,8486430120988654436374),(1526,1794201),(1536,136903090765980),(1537,136905573720217),(1539,8892366593502654095562),(1550,13577348635934797389872),(1556,12765628834750780792858),(1572,15772401839),(1573,14899839129),(1574,15503966383),(1575,1794205),(1577,16175055023),(1582,1135033563760001095),(1590,9298276032309361516649),(1593,203417369329699),(1598,15503941807),(1614,702640714290946076),(1623,8191345281055143190685),(1624,102815746990234),(1630,12618117945200270843926),(1642,1892559),(1643,11437499272096421175318),(1647,8486430115490425069607),(1650,1053928081825685531),(1654,12215058455),(1655,9150620988537844391975),(1659,1504245711217672239),(1661,170428060852262),(1666,109412398870107956040917039),(1668,126454038577217),(1669,106115489980561),(1673,15905988750),(1674,1035941176878358592),(1679,4612231018310575874088),(1686,1040453573605990535),(1687,113259898847297),(1693,136905573728409),(1694,563012083009732650),(1695,16711925964),(1697,16175161519),(1700,761945),(1701,14899454105),(1702,1695833),(1706,792729753094307879),(1719,16711803037),(1723,121510733488281),(1727,16711925917),(1734,16980312221),(1735,130857655943345),(1736,11585037196439035723823),(1763,1080983767806246939),(1767,100615380738087),(1768,91276150149420264703877134),(1771,12550643851),(1772,102814874558598),(1773,119857237680263),(1775,842259452317016200),(1779,166029410197518),(1781,1085496715363197073),(1786,13208337187767436369967),(1790,8855491110951476633678),(1796,108203104088588605979025455),(1798,927825094242934862),(1801,8486430115488344629263),(1807,927843781712404495),(1813,12953542801),(1820,9298240005716868702286),(1825,1135026965348057115),(1838,8855121769051915231287),(1843,119856969154650),(1858,8633760840166997958711),(1863,1134986279256711183),(1867,12886179992),(1876,109412398870107956041179215),(1878,113262583742542),(1886,138551351279740),(1888,113260167888974),(1891,119856968712221),(1898,8486322008206566809616),(1900,132506655031500),(1906,130857655943267),(1909,8855473083357954695207),(1912,119859653607514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c0be80f5011d 0x15c2b3896b00d2 0x5f60148021000e 0x6c640380330f89) (w 0x604327830119f5 0x1fc2b880510362 0x50a0dac0e508f2 0x1b2c1e488250516)) (q (w 0x12242088be517d6 0x11ec0da80ab02fa 0x19642b7869d0c22 0x15407280570ac2) (w 0x19ba0bec029000e 0x200c44286d503ae 0x17ac3e987bf1736 0x158432c867308f6))) (q (q (w 0x154072804d08f2 0x1a405c41c5800e 0x3940e2817d092e 0x15bc34e800700aa) (w 0x1e02b80290042 0x9d40bc84d30265 0x2f424583bb0312 0x1a623d84790052)) (q (w 0x344c1f380310689 0x2ad4583894506b2 0x28a403f83bb029e 0x11ec2f580690156) (w 0x11e401484290042 0x130c1518c03000a 0x522034c03506a6 0x1342f58b89011a)))) (q (q (q (w 0x122422884790052 0xd4601857d0852 0x1cc4159871c811b 0x1b41de81670e52) (w 0xf0456b827303fe 0x2c0c581070366 0x17ac04684db06aa 0x14214848908a2)) (q (w 0x125c331824306a6 0x11e402b804d00d2 0xa400380350546 0x2d7c09a80f6811b) (w 0x15bc47588d50c22 0x34c56284d70cbe 0x234055819704f6 0x134010847b00d2))) (q (q (w 0x114423c802900ae 0xd4c00284290912 0x1600380350546 0x1401d84d71589) (w 0x1224014802106a6 0x1601a80070852 0xd640b38a5d0e39 0x3d46c783c112f2)) (q (w 0x11442f58ba51a86 0xd400384290912 0x6d4055865f11d6 0x18442b0865900aa) (w 0x15c23c80050ade 0x76416a80f280d3 0x14242508b8901ee 0x9342be849b0c16))))) (q (q (q (q (w 0x2ac034849716be 0x11ec2f581b50352 0xcf402a80e508a2 0x1c2148489158a) (w 0x23ac0148021006a 0x15bc308865f11aa 0x159c4b585610cb2 0x13423c8057000a)) (q (w 0xec4e88eac800b 0x1224236800500af 0xd42f580070852 0x16014802108f6) (w 0x70c397823d0781 0x1e403983a7004a 0x42c6ec86d50322 0x10442a0832b037e))) (q (q (w 0xabc57b8ac50912 0x11e432f88eb01ca 0x8400281b900aa 0x231c0a540078052) (w 0x9408581be804b 0xb407283c10996 0x184432f895111d6 0x6e402a84790ade)) (q (w 0xcf40148021000a 0x11c456285270eaa 0x14010804d08a2 0x960148479005a) (w 0x6fc2d188791bb1 0x10442a083230bd6 0x15400380250912 0xa401080050372)))) (q (q (q (w 0x1a6323881a800f 0x48a046c11b12cd 0x1a40468809008e 0xf2405984f30916) (w 0x2eec1c283250656 0x10444ee84210a82 0x15bc34e802d006a 0x11e402685530de6)) (q (w 0x70416540478052 0x191423d84c9034a 0x2ce0148af70ac2 0x2b1405980391bbd) (w 0x15c408580470912 0x1c055807f057a 0x3941578139006a 0x6e402a856f0c22))) (q (q (w 0x1e0148021000a 0x221457b81030139 0x11ec003803b1002 0x140dc805501ca) (w 0x23a003c0290042 0x3d4003856712d6 0x6e4122848b01ba 0x1c00280290042)) (q (w 0x23c24b806a811f 0xa4010804d08f2 0x10cc018406b800e 0x4cc194867b0daa) (w 0x15407284790782 0xa401080050372 0xb2418a408f80fe 0x209440987d91042)))))) (q (q (q (q (q (w 0x25ac08580c31282 0x1b5446a86730cb2 0x1c32f85610ace 0x1ac055807f057a) (w 0x140dc805501ca 0xcf424580290042 0x12242288ac5026e 0x37ac23d84790bd6)) (q (w 0x1c03580ab011e 0x2760148021000a 0x204c403808d17c9 0x1b2c34e83250656) (w 0x11e42b786d50a82 0x27741c280e508f6 0xaf401a809d0822 0x6e402a80e500fe))) (q (q (w 0x2ac0148021000a 0x3ab2035c00700d6 0x125c035803b1bd6 0x8423d800701da) (w 0x211a003c0050052 0x2ac2de85710776 0x1844562802509aa 0x134352802f0ade)) (q (w 0x12240dc805501ca 0x1c0e080350852 0x9601480050042 0x1dcc4ef808f0155) (w 0x17ac0948d8f1a76 0x840028dd70bc2 0x10a4244847b0052 0x9423c8035000e)))) (q (q (q (w 0x31745d883a8805f 0x2e141de82fd0936 0x1964280826b02f2 0x15f411488d51132) (w 0x15e432f856f0ac2 0x940178497049a 0x39423d804d0bd6 0x122422881b900aa)) (q (w 0x1c0e080350852 0xa400284790042 0x10a4244846d00ae 0x11ec01a85eb000e) (w 0x81c002c0290042 0x15c40368b4c800f 0x18442f581090daa 0x15407284790ade))) (q (q (w 0x1c01d800501aa 0xbe00d8808804b 0x1fc6f388050331 0x6ac72185610c8a) (w 0x944ab80ab0ae2 0x15bc3088029005a 0x35402a80e5009a 0x11e4003803b000a)) (q (w 0x4d4019804680af 0x15c46f38e4300ae 0x4e44ab80ab00fe 0x1844014802d004a) (w 0x11e42b086450ade 0x35402a80e5009a 0xa6003803b000a 0x6aa023c9570009))))) (q (q (q (q (w 0x1fc2b881e90a92 0x2ac0d881811bea 0xec0148025008e 0x15bc30880e5000e) (w 0x159c4b585610c8a 0x1406a805508f2 0x26940878c9c800f 0xec23c86d51b8e)) (q (w 0x1406a805501ca 0x2aac055807f1c56 0x9600282070076 0x94290810b0da9) (w 0x35402a80e500fe 0x81c01d8aab0156 0x145288005000e 0x1e4cc8005806a))) (q (q (w 0x314a012c0051891 0x352c3a14029800a 0x1f547788165006b 0xa4055403b800a) (w 0x11e002870c8053 0x1932026c00510e1 0x2a2202bc23b0672 0x111a035c0051342)) (q (w 0x23600281511a96 0x1dc2047cd4b0e75 0x1c00e409d88e6 0xcac5b340b3800a) (w 0x123c35e80a90196 0xb74179830505fe 0x1a74355857f09e2 0x15842b787cf10c2)))) (q (q (q (w 0x1efc3e6873b0732 0x2e61e787c30eea 0x123c16e83cd08b9 0xafc06886af0d7e) (w 0x114c0f88124817b 0xc1417f83991076 0x158443088010bba 0x31cc2b786ab0d3a)) (q (w 0x30e1e7865f125e 0x1abc0098045057d 0x117411b867b02b6 0xb741e6856901a6) (w 0x21841dc848b1796 0x10ec1c48c730ac2 0x1ab41e7856f0d56 0x104c0934045823a))) (q (q (w 0xa6c0ad83410026 0x158443085710cf6 0x15bc355843b0712 0x2f2009c6ad079e) (w 0x37c0f388770096 0x824009815701c6 0xe2406180450156 0x24bc21d836518e6)) (q (w 0x197c35686450d56 0x58400385610ade 0x2cc05c811d079e 0x3bc2022c4a502ca) (w 0x594022804b806a 0x4740904045800a 0x2f607281650172 0x1f04407828b05b1))))))) (q (q (q (q (q (q (w 0x11402a80e5017a 0x2a022c4a50166 0xbdc5ee80b38106 0x2f656b80090e96) (w 0xc8c05380391475 0x39c092848b0202 0x20c3e7800b05ba 0xbdc5ee8399002a)) (q (w 0x14dc3e6871d0e76 0x49200ac00500c6 0x1aac21d835910ba 0x4741e785370ade) (w 0x59c0b28045002a 0x2da00ac005000e 0x1d2c17b81110106 0x23a01ccad70aaa))) (q (q (w 0x24941b54063800a 0x3ec0c188ad19ae 0x267a053c0550466 0x1341da84110662) (w 0x150c05580a70112 0xe40648063023a 0xf3c00a805501ca 0x5940b08167000e)) (q (w 0x140228537073e 0x5600281650096 0xc31383bf02d9 0xf3c17f803301c6) (w 0x1aac2b08861060a 0x16a001c56f0d3a 0x7bc02a80e5118e 0x1aac18285cf0006)))) (q (q (q (w 0x15842b788610d3a 0x1443bb84a50fa6 0x4e43ea83cf0f76 0x11443b840038336) (w 0xc01cc1d10067 0x543f080070fba 0x560028c4c8007 0x11624f84a108e9)) (q (w 0x594001808f0041 0x1400e404b800a 0x16e6a585dc809b 0x352c3a4408f800a) (w 0x2de0028165014f 0x3aa43108d1f0e05 0x19cc75682b105aa 0x30e32f89510ac2))) (q (q (w 0x3260c7853916d5 0x2c069824304f9 0x1b4040808502b6 0x88405b80c30192) (w 0x158443084a5031e 0x474023804d011e 0x1c00180210096 0x34c6e7895a810b)) (q (w 0x1fc2b8839903d2 0x23e0b287fb0e92 0x54416a83991005 0x82404786ff049e) (w 0x218402680850156 0x11c2b086730c8a 0xd4003804b023a 0x140b280030042))))) (q (q (q (q (w 0x23e001802c810b 0x140b280a70041 0x3441f2836c816f 0x20745af807914be) (w 0x30e2b786ab1006 0x19bc2e3820103f1 0x19cc29c80c305aa 0x30e036811d0ac2)) (q (w 0x82403f825d1005 0x5e400880c30156 0x140467d81730462 0x2dc143809f0516) (w 0x12c08e86d5009a 0x15407280030042 0x21404785610cb2 0xc0108035000e))) (q (q (w 0x322025c00502ca 0x21d40f440858112 0x2c104824301ce 0x1b404180ab0c8a) (w 0xbdc0428bdd0ac2 0x82041c71d0e76 0x29a05bc0050a1a 0x14c1c040a7800a)) (q (w 0x8c1d98331007a 0x21dc03683b505ee 0x8242b08645014e 0x2dc04280ab1a5a) (w 0x1c02380bd0106 0x5940b380030042 0x14e002804b0a6e 0x1c7439d808905ed)))) (q (q (q (w 0x1b540f0866e8107 0x22b408e8cfb0e62 0x59c07d83c10306 0x1964339805501ca) (w 0x18401e40858ac2 0xed417b80230662 0x21442280891a5a 0x5940b380210106)) (q (w 0x12c29b8053011e 0x1812011c0050006 0x94403686d5022e 0x33ec0dd82f702f6) (w 0x290438e873b0a02 0x3943e087c30eea 0xf62b086590ce6 0x5ec40e80f910ed))) (q (q (w 0x256c0b982310456 0xa2c2808cfb0cde 0x82401e8287013e 0x191432c80230156) (w 0x59c01085610ce6 0x13402a80e502ca 0xc0258053011e 0x12447544023800e)) (q (w 0x34414386bf0fc6 0xd84169807d00f2 0xc1401687db16de 0x218434e86ab12a2) (w 0x1f4c2b0856f0cbe 0x1ddc0018021094a 0x1c3ee80510faa 0xf4402b403d8046)))))) (q (q (q (q (q (w 0x93c0ab82510816 0x96c04580010dda 0x15843098645094a 0x1cf2025c56f0d3a) (w 0x106c036871f05ee 0x22c025800100e2 0x1ddc01084a504b6 0x25442b086130c8a)) (q (w 0x26438f40018cbe 0x14e1fa873c8097 0x12c1da82f70646 0x15407286d500da) (w 0x1f6c2b7869d0002 0x1f8401e8537008e 0x8c3ea80510f76 0x600280030042))) (q (q (w 0x17b2001c0cb0c79 0x940554023800a 0x27b43008480807b 0x12e1cb853108c6) (w 0x117c55a843f0a95 0x9a02bc3970a62 0xe5c27583d70dee 0x140254027800a)) (q (w 0x18662781d28097 0x1e0200ac0150155 0x1202041c16f03ca 0x2bdc4b74085800a) (w 0x212c07e408b911a 0x313c07f408f876e 0x66a04cc8b502c2 0x40458099189e)))) (q (q (q (w 0x20cc682883a8117 0x313c0104099905a 0xe32000c0010116 0x8a45dd83c907f2) (w 0x3942b785010d3a 0x1422d408b8822 0x1d946a58746813f 0x1424240b7800a)) (q (w 0x30e0028688817b 0x1d62064c0050769 0x128424a40d19a96 0x38c02040d38946) (w 0x16cc194830511de 0x15bc355869d0c22 0x200419481248083 0x342206ec825101e))) (q (q (w 0x5843b280df9a96 0xea073c0050002 0x25ac0d480e70082 0x3742b386e506ca) (w 0x18a073c08d0002 0xea076c10902ca 0x1ab2076c0ed023a 0x39c076803b0066)) (q (w 0x140b5854681cf 0x1b2c20b896681db 0xc40ab807d00f2 0x105c58d40798876) (w 0x1e421889b30cf6 0x1a74182845508a6 0xca42b786ab0c22 0xd6c054857480fb))))) (q (q (q (q (w 0x1bcc34d84390796 0x1af42b786ab0aa6 0x26ca079c6350dd6 0xe2c03c80a90862) (w 0x1aac34e86bd01e6 0xe2c03c40f38ade 0x56a03ccc2906c2 0xc8c20383b500da)) (q (w 0x3b9451c40f5800a 0x1429983ad0646 0x259c008890a81ef 0x101420b840302b6) (w 0x172c1808c1c8023 0xd3a080c6c5124e 0x11542298101082e 0xa4c2c581768207))) (q (q (w 0x8400080de820f 0x8206fc00501ce 0x16e00280e700b6 0xca40188433081d) (w 0x59408e80628063 0x51a08bc0e70042 0x1e4365836301c6 0x25ac2b786ab0352)) (q (w 0x232090c3d10ace 0x1a41ac8121180e 0x1144208869b0872 0x154c37980bd090e) (w 0x48e002856f0d56 0x49e39d83990f9d 0x1aac03c80f30925 0x159c4b5883f0ade)))) (q (q (q (w 0x317451c881d00f3 0x13426282871006 0x3ce2b3896b0042 0x16c08b81230039) (w 0x1400080e701be 0xd8c0088120803b 0x131441f8611076e 0x10e434d856712d6)) (q (w 0x34ba008c56f0d56 0x45c01080111a96 0x407380df00b6 0x13a090c005003a) (w 0x1efc20b82d5020e 0x1154229807d0202 0x1bcc36e86710242 0x48c07985530dfa))) (q (q (w 0x131441f80e7022e 0x25ac06f805b003a 0x34a027c0010ace 0x34e25184a105f6) (w 0x1b74079801d009e 0x48c2a986fd0de6 0x39c06f805b022e 0x292c053401d8002)) (q (w 0x2ac10488770642 0x1d4417b806d0112 0x13409382870e62 0x1914010816502ce) (w 0x16c08b81230ac2 0x7400080e701be 0x2cc17b404f800a 0x2a0c56b80090222)))))))) (q (q (q (q (q (q (q (w 0x150432440098042 0xd240838327082e 0x18c16a862105d2 0x1bcc338869b07a2) (w 0x158430985530dfa 0x159c4b584c5107e 0x1b740b281670206 0x34c1cf85530de6)) (q (w 0x48c00e804f0012 0x39c010805b022e 0x1bf437986dd01be 0x59401a80010aa6) (w 0x2600280e70042 0x2200ec4110e59 0x74205400980c2 0x42c0a9844b0792))) (q (q (w 0x342200ec00508ca 0x4201ac1d316ea 0xccc262807900fa 0x159c091896b0fba) (w 0x1ddc3ea80510082 0x1f4c3ec87e10fae 0x313c00080091a2a 0xe4008c0090336)) (q (w 0x170427940398012 0x114419984890916 0x10ec21c83c901ea 0x14cc04e80f706b2) (w 0x1aac30880110336 0x1f742b3896b0ade 0x1443f080390246 0x2400087d50fb2)))) (q (q (q (w 0x142c04d84748083 0x3ec38f88ad0fc6 0xf2c1af834e809f 0x2b1434d8439067a) (w 0x1dc42b786ab08a2 0x1043ed804f012e 0xe409187dd098a 0x1f5402885530dba)) (q (w 0x1f640cd87e10fae 0x441cf80010012 0x240cd801108fa 0x1dfc69e87868003) (w 0xfa004c17102ea 0x121a008c19d02de 0x44c3af4039800a 0x2a843ac403f8ff6))) (q (q (w 0x454008826a8083 0xed2008c23319ae 0x1444a404f823e 0x1429b804e80a3) (w 0x5e45a4866c809f 0x18e742882c80b7 0x25b203cce0d1001 0xfa03ec0051a96)) (q (w 0xfe46a88eb0cc2 0x13044278411023d 0xe8c06681790a6e 0x35402a85670c1a) (w 0x1f3c01989ba8137 0x26c3e687c90f8e 0x26e2a986fd116a 0x3fc4058b831021))))) (q (q (q (q (w 0x352c1e784510212 0x176c33d8771115a 0x15bc34e80e50646 0x29e00280d500aa) (w 0x26c05388fd1511 0x26e00280ab0a6e 0x29e2d88187109d 0xbc4084409b8136)) (q (w 0x335c13f830b0142 0x15407285670c1a 0x293c14d40b381aa 0x2cc06fc7c101a7) (w 0x1406a805501ca 0x25bc242409b8136 0x39e48480b3800a 0x19fc3ac40f38136))) (q (q (w 0x1aac0f187c10f9e 0x424072856f0daa 0x26c0798b591ade 0x26e06a80550156) (w 0x313c446834301fd 0x15407280a1021a 0x1c144e140f381aa 0x1f3c36e86fd0a16)) (q (w 0x1f1c45a84110aa6 0x1f343e480a7109e 0x3ee05383a281ef 0x2ca079c0f301ed) (w 0x2ce07d80f313ee 0x4741f08d4b1ccd 0x335c050827f0212 0x159c306809b01ca)))) (q (q (q (w 0x1406a80550166 0x35402a80e501be 0x99a04dc0050166 0x57c07f40898112) (w 0x399c39188ad1a96 0x146a540b3800a 0x57c068873a81bf 0x346002871d02c6)) (q (w 0x2dda079cd6f0211 0x29207bc7231ade 0x1b940f38877091e 0x2962b086450ace) (w 0x8040ef8249060d 0x123c12b856481f7 0x1afc07d8877014a 0x3340bf817b066e))) (q (q (w 0x1914309827f057a 0x55408a860d0dca 0x4142b385610a02 0x15407284a50466) (w 0x1cea052c09b01aa 0xe45f68411010e 0x294043c0d500aa 0x1f0465e80b88203)) (q (w 0x12942b7869d0202 0x1f2406a805501ca 0x29605287cd0136 0x4146bf86930211) (w 0x35402a80e5014a 0x1b6204dc0050136 0x3340088019149e 0x159c050860d0232)))))) (q (q (q (q (q (w 0x1406a805501ca 0x1d62008c09b094a 0x1f3200cc15f12ae 0x143a043c0870d26) (w 0xf8413f8087149e 0x2ac00880190e3a 0x35402a80e50136 0x1afc2ce4011800a)) (q (w 0x3408a83370196 0x1b9411986651b22 0x5bc2b086130ace 0x5546e8400d82fe) (w 0x191407d800d0a86 0x140413f85610c26 0x1834066823301ca 0x3606a80550ace))) (q (q (w 0x34055821b03ed 0x184c13f80cd02f2 0x159c2b085010c1a 0x35402a823301ca) (w 0x26e08e82e0810f 0x399c44e8d4b0ec1 0x13a4036809b1022 0x1214208822508a2)) (q (w 0x39442785df04c6 0x1406a80550466 0x14ac25280868137 0x313c3ac40118022) (w 0x21e5f6873b02ba 0x35402a80e501a5 0x1400880870f82 0x34411282628023)))) (q (q (q (w 0x2e63ab80aa814b 0x390c15e8805005d 0x3940aa811d0356 0x1fdc00d8802805f) (w 0xbc06285710012 0x34e2b7861101ca 0x9ac13f817903ed 0x184c2b3860d0a02)) (q (w 0x1adc15d40fb8ac2 0x7ec0bc81a504d2 0x39436a806d03fa 0x158430985670c1a) (w 0x262080c0d500aa 0x18c2458d051cba 0x25fc0458b5d0642 0x104408f88fd13ba))) (q (q (w 0x254405588b5109e 0x35429b80550ada 0x3534027408b800a 0x39401786d500da) (w 0x1212027c0ab00aa 0x44045804f030a 0x3392027c00501aa 0xc8400485710036)) (q (w 0x10441448ec100d2 0x2fb4230846308ca 0x39444686930072 0x18442a986f30156) (w 0x13c06a80550ade 0x15c43fd4009800a 0x1844072802f01a6 0x15c4760401b8ade))))) (q (q (q (q (w 0xe64143802f8212 0x184402780090036 0x15407280ab0ade 0x2d1c36a400981aa) (w 0x14e407289570212 0x2406a805518fa 0xf6c02b84848013 0x9c02580510a96)) (q (w 0x9e002802d01aa 0x174a025cc4f0059 0x9c34980391352 0x44004802d0f36) (w 0x260028999000a 0xeb4285848b126d 0x61408f87cf172a 0x213c3b88d2d0822))) (q (q (w 0x243e3853701a2 0x35402a856d12a2 0x25743e7404f800a 0x1d6422884630276) (w 0x2eea02bcc4f111a 0x121c0f884110796 0xd8408d83b719ee 0x15c402b87c1060a)) (q (w 0x394055804f0f7e 0x243e387750f86 0x226430885530dfa 0x1542b786ab0d3a) (w 0x102027c00501aa 0x1f3c04487bf12ae 0x31f4110871d0f82 0x1aac02785390032)))) (q (q (q (w 0x243e487c70ade 0x9c0258a8c8083 0x4600480110082 0x4243888a651db1) (w 0x2e400287bf0ae2 0x21c052856f0c22 0x39400480110a56 0x2600280d500aa)) (q (w 0x15400681810199 0x159c306800d81aa 0x9e1ac86308023 0x64a020c0e50141) (w 0x9ac5cf815904fe 0x35408e884d123e 0x242b3860d0156 0x5d4067404b8466))) (q (q (w 0x4600880aa809f 0x15e0c082b50d1d 0x12bc41184c50539 0x8ac19c804f0cba) (w 0x337c135826901c2 0xbe406287f90ef2 0x159c4b5860d01aa 0x1ec2b786110ae2)) (q (w 0x13e07286d500ee 0x1a6072815500ad 0x5e42e386b704d1 0x18340fd81fd034a) (w 0x86c07d40778ace 0x4406a805501ca 0x1ee06a80550466 0x200400f80790345))))))) (q (q (q (q (q (q (w 0xa6a00fc7fd0ff2 0x2ca03cc7c11a9a 0x474079804b0112 0x15407280790a66) (w 0x29c03c80a101aa 0x12e06a805501ca 0x1b2c03cc4110071 0x15407287c50f7e)) (q (w 0x2aa045c00901aa 0x1964045800d028a 0x1efa045c04b0ac2 0x2663e287c111de) (w 0xf8408e89a51735 0x3413f80ab0082 0x1964045809919ae 0x12c2b785610d3a))) (q (q (w 0x35402a80e50012 0x29c04d80a48083 0x314c008404b8a52 0x460028041010e) (w 0x4403d822f0131 0x2402085290096 0x4606a805501ca 0x14cc4278a87030d)) (q (w 0x1cec26787cc8083 0x292c6258d3f0302 0x158404486590156 0x35402a87c501a2) (w 0x12e00285330012 0x399c3918d4b16ed 0x1a4403407b800a 0x10342058a5d01ea)))) (q (q (q (w 0xd9c208845106b2 0x154072884f0ee2 0x94055800501aa 0x184434e86ab0cb2) (w 0x104299856f0ac2 0x243a012c0090096 0x10443658571003a 0x2fb401c8693003e)) (q (w 0x1a74308805501ca 0x3542a986f30ade 0x106012803d0012 0x279a025c005153d) (w 0x14a45f6804b189e 0x6438e40418082 0x104436581b08033 0x3946a58487003e))) (q (q (w 0x154c379856f0c22 0x13c70f4087800a 0xbc08480ef0daa 0x4402a80e509c2) (w 0x942b786110082 0x21a008c00901aa 0x44027c0051afe 0x354012804100aa)) (q (w 0x35a008c03d0012 0x1a43e040878012 0x19644268b9b0062 0x15bc2b086d50d3a) (w 0x12c04380ab176a 0x9402080110a52 0x35402a80e50012 0x1a4c10c83928023))))) (q (q (q (q (w 0x16e4279402597da 0x22d41bf85c11146 0xf2423e83df001a 0x15442784111776) (w 0x15bc34e853b0156 0x4424b85610cb2 0x106011800901aa 0x8c02080250a79)) (q (w 0x2f2012c0090022 0x14627802507b2 0x279c3498094804b 0x960128bed189e) (w 0x1f2439d80bf0f99 0x3427940418f8a 0x2741bd809f0156 0x3b5448d8268801b))) (q (q (w 0x1b401580ab00e2 0x3403d811d0daa 0xc8c5dd83c90082 0x15842a0869d0cb2) (w 0x121c07284110ade 0x125c02a8d6f1a96 0x44004802501aa 0x2774763400d800a)) (q (w 0xd641c884391566 0x11442a08323075e 0x1b442787710822 0x39401281090daa) (w 0x3542b786ab00aa 0x3a4080400d801a 0xf24426827f05ea 0x1041f08d0b0432)))) (q (q (q (w 0x10440558be50d96 0x35fc243804f003e 0x1a7400680251a96 0x242a986f30ade) (w 0x1406a805501ca 0x2ed402b884c803f 0x158432c80ab0e6e 0x39400f8bb312ae)) (q (w 0x2401280d500aa 0x7246aa401f801a 0x342c10c827f04d2 0x6c70f402b87c2) (w 0x158432c802b0156 0x42407286d500da 0x6e00880d500aa 0xbc05582ab07c1))) (q (q (w 0x3400d83e90732 0x7c072856f0c22 0x6e06a8055004a 0xae3fa803f1005) (w 0xac039842f1d1d 0xfdc5d9873711a2 0x3942b686d50036 0x3400f810900aa)) (q (w 0x3601280d50022 0x146bf8d4b0129 0x35fc296807c8037 0xc45cd401f800a) (w 0x62015c155109a 0x2ac297821b00ee 0x1b540368019976a 0x15bc34e8e670056)))))) (q (q (q (q (q (w 0x352c072801b003e 0x354008800900aa 0x6e002800d004a 0x1ac27483ab06cd) (w 0x14296884f090a 0x28c0ea830c803f 0x1b540368019044a 0x2400f805501ca)) (q (w 0x42400680d50022 0xa82004c0250036 0x1c42006c69f0cb2 0x145444011800a) (w 0x6e0028d7e8033 0x32ba00fc0050859 0x1435a4025800a 0xbe002812c8057))) (q (q (w 0x2922018c00501d5 0x1442f403f800a 0x12e002844e8083 0x1132027c0050a8d) (w 0x144894057800a 0x1ae002857a80d3 0x17e2002c005043d 0x13143a54073898a)) (q (w 0x35dc3b840778542 0x1f622880bc80f7 0x2aa043c5350155 0x2040554089831a) (w 0x22e29d80aa8103 0x2aa04ac2130155 0x173405540999252 0x2765e680aa8137)))) (q (q (q (w 0x2aa04fc9bf0155 0x9c405540a19a16 0x29609780aa8147 0x2aa053c3e10155) (w 0x7740d640418082 0x2ae1cd80aa8167 0x1ec03189c31059 0x20bc42780e70822)) (q (w 0x16e191805a80c7 0x82000c0090001 0x2166c680850686 0x14a05cc0df0041) (w 0x2b400140539a2a 0x10c0078171035e 0x21945cf826504d2 0xe10481810c9e))) (q (q (w 0x10a44bf80111d2d 0x12ec2b7400f810a 0x10e10484748023 0x1f6a055cd6f0155) (w 0x1f743e987d50b56 0x2372056c7d90fc6 0x6c75e40bf8036 0x3360b88082818b)) (q (w 0x8202dc05b07e9 0x2ccc4f040cf850e 0x32629680c90646 0x1a2068c0df0e85) (w 0x133a034c5910282 0x158432c829100b6 0x3a5a02dc56f0d3a 0x3002069c287115a))))) (q (q (q (q (w 0x37f437c40d79ade 0x131414f86a91006 0x3a5a070c57310aa 0x4004801b00a2) (w 0x1f5465e873c8003 0x15bc34e805c8013 0x20bc62e83b080a3 0x1ac441d405d904e)) (q (w 0x24d438c40e9904a 0x1ec4416882f05b6 0x2075c5530de6 0x92c03a40ef95be) (w 0x1d600082cf0136 0x31c41080270095 0x4ac00040278002 0x31e16080008137))) (q (q (w 0x2079c2e70001 0xb2c00040f5858e 0x406166800081f7 0x2081c2cf0001) (w 0x69c00041058482 0x4261728000820f 0x2086c23f0001 0xbac0004111836e)) (q (w 0x45616180008227 0x208bcac90001 0x2f140004119950a 0x27e04f8000823b) (w 0x208fccb10001 0x38ac00041218be2 0x49e2ec80008247 0x2012c0250001)))) (q (q (q (w 0x194c00041298d66 0x28e05180008257 0x2017c02f0001 0x29400040318062) (w 0x4b63708000814b 0x2097c6e30001 0xbb400041338dce 0x4de3c58000826b)) (q (w 0x209cc2ef0001 0x5c00041418786 0x5162008000802f 0x202bc0570001) (w 0x1b24000406f80de 0x160028000828f 0x20a4c2c90001 0x2ec000414b8342))) (q (q (w 0x22409981308003 0x1ee2005c00b039e 0x402044c7af0d62 0x27a05dc22905a2) (w 0x202a043c0871286 0x21c04fc7f507de 0x1eca043c499079e 0x34a044c7b10112)) (q (w 0x5244c740d3828a 0x9c07480570b12 0x1d6083807480af 0x1d4074c07900a1) (w 0xf42cd805501ca 0x1a6034804e80eb 0xaaa099c3990271 0x242053c0a717da))))))))) (q (q (q (q (q (q (q (w 0x26c07f80a700fa 0x3a403a8145022e 0x1f62cd805501ca 0x1fe2048c09b03a5) (w 0x21407580e1074a 0x19ec36a841117a2 0x21c07280dd17ca 0x1f403480910632)) (q (w 0x1a7442a80750216 0x166c02a856f0ae6 0x42409b4069807a 0x37c20880f080eb) (w 0x8402a80e50072 0x1a42cd807500fb 0x1a64063838c814f 0x28644680a10882))) (q (q (w 0x28405e846100d5 0x1ae053809b00d2 0x2a6a050c11515e9 0x25404e40c7812a) (w 0x1b405080c71bb6 0x15bc30880e502b6 0x29c085805500d6 0x1a62cd806900fa)) (q (w 0x14436c808b0611 0x1044214897f19da 0x14603480390d26 0x2584035c01b1d2d) (w 0x107c21485af0b72 0x8c04c86930072 0x1f82011c06900a2 0x9b4312405180a6)))) (q (q (q (w 0x1a606a806080a7 0x4cc07d407d8046 0x30402e408b820e 0xb440948179023e) (w 0x2040a5405d81f6 0x9bc02e813107aa 0x8a436f83bf06d6 0x1b94045809f0206)) (q (w 0x1bc2b9856710aa 0x166c03e81070252 0x17601180a3007a 0xac02c80530261) (w 0x43409a81cf0096 0x12e09480fb0206 0x1094214803f0e65 0xfe01c816502c2))) (q (q (w 0x4d42b98949015a 0x17408381290096 0xf42cd802301aa 0x4d4011404b8052) (w 0x3fc08980f480a7 0x1f42cd80ad02c2 0x2524029810701aa 0x16601e80230ae6)) (q (w 0x12c00b80410295 0x2ec200bc02300b2 0x21c44880dd0bfa 0x5c048809f0dbe) (w 0x215437280590452 0x15bc2b985670d56 0x12c085802301aa 0x14c0938053007a))))) (q (q (q (q (w 0xa401e84970046 0xa601f8318802f 0x8c06a80ab0d26 0x5c025810b007a) (w 0x2e0058120807f 0x1a2c00580a50281 0x12c01e8497007e 0xa2005c1070046)) (q (w 0x2c082859b00fa 0x12c085803d01aa 0x2e00a8023002e 0x1f4a00ac3430179) (w 0x1f8c3ed87d509e2 0x8e13f8378802f 0xa6412820b0e5d 0x209c4178c6d1c11))) (q (q (w 0x2ebc67d403d8f72 0x384c0f3403f9dd6 0x1ff2020c20903ca 0x15cc45b80410d46) (w 0x2c24c837315f2 0x1b417b80fe8083 0x1a3c03280090e3e 0x1f8c3ea80e51082)) (q (w 0x1aac34e87d90fc2 0x22dc32f88d50f22 0x2602a800b0ae6 0x247c5ed81550025) (w 0x7940f3886519de 0x1542b988b70412 0x4c0048af88027 0x2c32f892f06ca)))) (q (q (q (w 0x183402a803f0013 0x1d400580410ace 0x15c01e4013834a 0x25440758089004e) (w 0x15cc42a865f11aa 0x9e00585670c1a 0x9c0048baf0165 0x2c009808901ca)) (q (w 0x2600a81a500ea 0x1f843d284e50fb5 0x92c08140138fb2 0x10440424015865a) (w 0x542b380e501b6 0x56004807500aa 0x8a429982850201 0x604485826b1a2a))) (q (q (w 0x1f643f0801301ca 0xfc2b988550932 0x472009c5670c1a 0x1fc44240278a66) (w 0xe104864f0006 0xa2c18180bb0a01 0x3940138003104a 0x18342b988b70932)) (q (w 0x138410480550ace 0x177417b80288007 0x2c3278c1d00da 0x201c22a80fc804f) (w 0xd414589bb1096 0x197c46a8027104a 0x2c2858209008a 0x2002013c5530dba)))))) (q (q (q (q (q (w 0x23a014c65101c2 0xa441287f90516 0x3ac01e850b004e 0x1140b0800301fe) (w 0xfc0098209019a 0x22dc42a860d00aa 0x154c2b985670dba 0x1d40058009002a)) (q (w 0x1a3c02480f88007 0x40a004c573116e 0x8b40048013834a 0x33ec1358229046a) (w 0x1f643bb87d70302 0x2607285670c1a 0x2c0c0801b0ec9 0x7941148012802b))) (q (q (w 0x240b0801504d6 0x15cc45b805501ca 0x13400585670c1a 0x322001c00300ea) (w 0x1b40c0857310aa 0x1f5c10840098016 0x4e3278301033e 0x1f640b08165016d)) (q (w 0x13c04b8012802b 0x14fc3278201061e 0x24046401384fe 0x8b4009807f13b6) (w 0x9a4135827f02e6 0x183402a80e50302 0x52004c00b0ace 0xe0018009022e)))) (q (q (q (w 0x1dda004c9970ae5 0x532009c1710106 0x114409f825500ce 0x25e40b489bb05a2) (w 0x42c3f087db0fba 0x20ec65e8750804f 0x10c40b40299022 0x74a01ac49f0942)) (q (w 0x6c778403d8036 0x1065f68750807f 0x7c2021cbed0e9d 0x46c33d8045876e) (w 0x15c420983cf060a 0x1f843ee80db0faa 0x184407287d30eee 0xd942b786ab0d3a))) (q (q (w 0x112024c5670dca 0xc1433d82ff0826 0x200c3c383cf0536 0x184440888351076) (w 0x1162b786ab0d3a 0x82414581490605 0x1964005880b101e 0x298421a404b8ac2)) (q (w 0x19ec1a0832b06de 0x42c02583cf060a 0x1aac34e86110ae2 0x158432280cd0ade) (w 0x2c2a986dd006a 0x3942b380930822 0x15c401387e28097 0x15407287d3116a))))) (q (q (q (q (w 0x154c37e856f0c22 0x44401540278016 0xbe017809b01de 0x15142b88bed1d81) (w 0x3fc0ae80410086 0x1a4c0138145005e 0x15bc308805501ca 0x2c02385530dfa)) (q (w 0xbe0078016804f 0x106408810f0edd 0x10e3b384f10ec1 0x4ec09e895d1011) (w 0x15c40208043021e 0x1aac30888c10506 0x1062a986fd0ade 0xbc0a280438036))) (q (q (w 0x2c023805501ca 0x71c095402f804e 0x51402080f31536 0x394013802f0092) (w 0x9e023800b00aa 0xbe01382f90079 0x94015805f025d 0x26c0a384650232)) (q (w 0x11c45a802f01fe 0x10a012c02702c2 0xbe400580e5001e 0x38e417980fc8057) (w 0x12c0de87fd0fea 0xa2c2bf8cfb02f6 0x104404281db008a 0xd4012802b0126)))) (q (q (q (w 0x1b7401382f9019a 0x154c2b386450cb2 0x39400580470ac2 0x9600384a500aa) (w 0x26c5f680371d81 0x42c005805501ca 0x394012800301d2 0x9e034802580aa)) (q (w 0x1d6c1cc8a3d0fc5 0x11c00b402b9d2e 0xa6a00bc0d5001e 0x1af406580a901c6) (w 0x15fc16e848f05e6 0x1f8414387e309e2 0xc1417f802b002e 0x1f4c3ee87d5079e))) (q (q (w 0x1aac34e8611094a 0x158432280130ade 0x1b941b2802501aa 0x5e013800b0ace) (w 0x2fc278801b088d 0xfc0078047018a 0x3e012802701aa 0x58474b839901fd)) (q (w 0x164c27887488057 0x187a017c57f01be 0x11c0ed802f01be 0xa1c0b285530de6) (w 0x5c06a800f0056 0x542017c025004e 0x3c015802f01be 0x1c012801701aa))))))) (q (q (q (q (q (w 0x9c092803a800f 0x1c00a808d0652 0x2d84003c02501aa 0x1d3c03b8e08801f) (w 0x3fc03d815d0e8e 0x25ac073884f00c6 0x26c2b085670cb2 0x3c24c800306e6)) (q (w 0x18406a814500aa 0x10ea007c0070016 0x15bc35586d51162 0x5e17e80fc802b) (w 0x3af407f83cf06e9 0x35c069800f1de2 0xc8c0924025800e 0xae5658006804f))) (q (q (w 0x16241c5884b002d 0x2024104850b1376 0x202c3ea8811101e 0x4c2a986fd0dba) (w 0x1b941b285610c8a 0xc6c00c40138ace 0x4c01385371476 0x3c005802b0746)) (q (w 0x4e00380d701a6 0x213a00bc12301ed 0x3940038017016a 0x1c8a00bc0d500aa) (w 0xc8c00a40198246 0x641e7810f0cf6 0x35402a80e502be 0x9fc4e184ee802b)))) (q (q (q (w 0x37c18584110052 0x5407f80f30072 0x3c2b7869d002e 0x39400380d30a6e) (w 0x4e00980d500aa 0x563ea816501a1 0xe42088033015d 0x542b786ab0d3a)) (q (w 0x560078007004a 0x6414d8d491199 0x39408586d500e2 0x5406a80550006) (w 0x3c009856f0d56 0xd6400840038016 0xd2c01d8995079e 0x3a5c00f845108ca))) (q (q (w 0x3b442780d7017a 0xc08b80070006 0x1e10480088007 0x1222004c003019d) (w 0x8423280050c02 0x142002c003005a 0x3639e87d9001a 0x195c34e80790819)) (q (w 0x34240c0832904d2 0x6c34085dd001a 0x8402a815119da 0x16001800b000a) (w 0x1cf468a80d906b9 0xc010801b008e 0x594003874a801b 0x694005803100fe))))) (q (q (q (q (w 0x8400680030002 0x600180050186 0x50c34e83c90b9d 0xc39e841b0ade) (w 0x7c42488386800b 0xc7c08d83a90d7a 0x1d0c0bf84ff06c2 0x2544058801d19f6)) (q (w 0x140444c869d0cb2 0x158432f82610daa 0x1d143a887490ade 0x177415e800502ca) (w 0x6c03f86810012 0x8402a815119da 0x1600580010006 0xda003c0030259))) (q (q (w 0xc4005873d01b2 0x14003810b0006 0x1d2437f87428013 0xc400581650122) (w 0x14003810b0006 0x1ca000c0090002 0x1f743ec87e10302 0x2002c73d0f4a)) (q (w 0x14dc02d400799aa 0x41cf803100aa 0x177439e841b0006 0x1b445c400980d6) (w 0x98c13386550402 0x140c082a10a5a 0x2c39e80090fb2 0x41cf803100aa)))) (q (q (q (w 0x1603585dd0006 0x1c68481810329 0x1ac34080550016 0xc000839f0062) (w 0x8c07a4001800a 0x279c0798af50616 0x35467680550246 0xc05c80018002)) (q (w 0x1d2002c1230007 0x33545da86d50216 0x1402a80e50016 0x33ea003c00301aa) (w 0x37c341818103ea 0x158432c8055000e 0x406a800b000a 0x6))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h43 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u98 Z2163 98),Z3321⟩,⟨Z329,Z1395,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3642⟩,⟨(R Z613 u80 80),(R u16 Z1623 16),(R Z2748 u125 125),Z3875⟩,⟨Z935,(R Z1903 u97 97),Z2968,Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u86 Z1223 86),(R u112 Z2262 112),Z3465⟩,⟨(R Z402 u104 104),Z1427,(R u34 (R u18 Z2560 18) 34),Z3725⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u86 Z2794 86),Z3906⟩,⟨(R u18 Z983 18),(R u40 Z1959 40),Z3071,Z4033⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2309,Z3539⟩,⟨(R u65 Z447 65),Z1479,(R Z2646 u123 123),Z3784⟩,⟨Z702,(R u34 Z1801 34),Z2870,Z3928⟩,⟨Z1065,(R u40 Z2027 40),(R (R Z3120 u123 123) u128 128),Z4055⟩⟩,⟨⟨Z275,Z1349,(R u112 Z2357 112),Z3591⟩,⟨(R u43 Z528 43),(R Z1521 u22 22),Z2700,Z3830⟩,⟨(R u16 (R u15 Z780 15) 16),Z1866,Z2932,Z3951⟩,⟨Z1135,(R (R Z2114 u97 97) u107 107),(R (R Z3224 u125 125) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3327⟩,⟨Z336,Z1400,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3686⟩,⟨(R Z617 u80 80),(R (R Z1654 u95 95) u128 128),Z2753,Z3882⟩,⟨Z940,(R u34 Z1910 34),Z2977,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R u112 Z2268 112),Z3488⟩,⟨Z406,(R (R Z1442 u84 84) u90 90),Z2598,Z3738⟩,⟨Z652,(R u43 Z1763 43),(R u127 Z2834 127),Z3913⟩,⟨Z1038,(R (R Z1984 u47 47) u55 55),Z3087,Z4038⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1283 u81 81) u90 90),(R Z2323 u125 125),Z3553⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2656,Z3791⟩,⟨(R Z719 u80 80),(R u34 Z1813 34),(R u40 Z2878 40),Z3935⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2064,Z3191,Z4061⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2365,Z3596⟩,⟨Z546,Z1530,Z2719,Z3842⟩,⟨(R u16 Z788 16),Z1875,(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1208 u22 22),Z2223,Z3337⟩,⟨(R Z350 u79 79),Z1404,Z2512,Z3703⟩,⟨Z627,(R u34 (R u1 Z1663 1) 34),Z2767,Z3886⟩,⟨Z962,(R u98 Z1936 98),Z2991,Z4022⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,Z1247,Z2281,Z3495⟩,⟨(R u1 Z423 1),Z1453,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨(R Z666 u79 79),Z1778,(R u127 Z2843 127),Z3917⟩,⟨(R u86 Z1051 86),(R Z2007 u104 104),(R Z3094 u59 59),Z4045⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),Z2329,Z3574⟩,⟨(R (R Z510 u66 66) u90 90),Z1500,Z2678,Z3803⟩,⟨(R Z723 u80 80),(R u98 Z1839 98),Z2898,Z3939⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u43 Z2077 43),Z3197,Z4065⟩⟩,⟨⟨(R u15 Z308 15),Z1375,(R u112 Z2370 112),Z3614⟩,⟨(R u16 Z571 16),(R u86 Z1540 86),(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,Z2958,Z3981⟩,⟨Z1167,(R u98 Z2148 98),(R u63 Z3266 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,(R u43 Z2232 43),Z3445⟩,⟨(R u40 (R u16 Z362 16) 40),Z1414,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u15 Z632 15),(R u34 (R Z1729 u2 2) 34),Z2787,Z3900⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1949 98),Z3003,Z4029⟩⟩,⟨⟨⟨Z185,Z4166,Z185,Z185⟩,Z1256,(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),(R Z2641 u123 123),Z3765⟩,⟨Z671,(R (R Z1796 u97 97) u107 107),(R u127 Z2850 127),Z3923⟩,⟨(R u86 Z1058 86),(R u40 Z2015 40),Z3113,Z4049⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),Z2349,Z3579⟩,⟨(R u43 (R u15 Z519 15) 43),Z1510,(R (R Z2695 u84 84) u114 114),Z3809⟩,⟨(R u15 Z735 15),Z1852,(R (R Z2910 u104 104) u128 128),Z3945⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2100,(R Z3201 u61 61),Z4073⟩⟩,⟨⟨(R u15 Z315 15),(R Z1391 u123 123),(R u127 (R u112 Z2411 112) 127),Z3635⟩,⟨Z606,Z1606,Z2733,Z3866⟩,⟨Z917,Z1898,(R Z2962 u123 123),Z3993⟩,⟨Z1178,(R u98 Z2157 98),(R u63 Z3273 63),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1187,(R u43 Z2172 43),Z3323⟩,⟨Z330,Z1397,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3661⟩,⟨(R Z614 u80 80),(R Z1628 u31 31),(R Z2750 u125 125),Z3879⟩,⟨Z936,(R Z1904 u97 97),Z2969,Z4011⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u86 Z1224 86),Z2265,Z3467⟩,⟨(R (R Z403 u80 80) u104 104),Z1430,(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨Z643,Z1746,(R u86 Z2795 86),Z3908⟩,⟨(R u18 Z985 18),(R u40 Z1962 40),Z3082,Z4034⟩⟩,⟨⟨(R u1 Z206 1),Z1277,Z2311,Z3540⟩,⟨(R u65 Z449 65),Z1481,Z2647,Z3786⟩,⟨Z715,(R u34 Z1802 34),(R u40 Z2871 40),Z3930⟩,⟨Z1069,(R u40 Z2030 40),(R (R Z3122 u123 123) u128 128),Z4057⟩⟩,⟨⟨Z277,Z1355,(R u112 Z2358 112),Z3593⟩,⟨(R u43 (R u15 Z530 15) 43),(R Z1525 u22 22),Z2706,Z3835⟩,⟨(R u16 (R u15 Z782 15) 16),Z1867,(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨Z1141,Z2117,(R (R Z3225 u125 125) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1192,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3328⟩,⟨Z342,Z1401,Z2488,Z3688⟩,⟨Z618,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2755,Z3883⟩,⟨Z941,(R u40 (R u34 Z1916 34) 40),Z2978,Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1236,Z2269,Z3489⟩,⟨(R u1 Z417 1),(R (R Z1444 u84 84) u90 90),Z2610,Z3739⟩,⟨Z654,(R u43 Z1764 43),(R u127 Z2837 127),Z3914⟩,⟨Z1039,Z1997,Z3091,Z4040⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1285 u81 81) u90 90),(R Z2325 u125 125),Z3559⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),Z2664,Z3792⟩,⟨(R Z720 u80 80),(R u98 Z1827 98),(R u40 Z2879 40),Z3936⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u43 Z2065 43),Z3194,Z4062⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1367 u31 31) u59 59),(R u112 Z2367 112),Z3598⟩,⟨(R (R Z560 u79 79) u107 107),(R u86 Z1534 86),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨(R u16 Z789 16),Z1880,Z2946,Z3958⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),(R u127 Z3260 127),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u86 Z1210 86),(R u43 Z2226 43),Z3339⟩,⟨(R Z351 u79 79),Z1407,Z2513,Z3704⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),Z2781,Z3895⟩,⟨Z963,(R u98 Z1937 98),Z2992,Z4024⟩⟩,⟨⟨⟨Z146,Z4163,Z146,Z146⟩,Z1248,Z2294,Z3496⟩,⟨(R u1 Z424 1),Z1455,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R Z667 u79 79),Z1779,(R u127 Z2846 127),Z3918⟩,⟨(R u86 Z1052 86),(R Z2008 u104 104),(R Z3096 u59 59),Z4046⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),Z2335,Z3575⟩,⟨Z512,Z1503,Z2679,Z3805⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1840 98),(R (R Z2906 u104 104) u128 128),Z3941⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u43 Z2080 43),(R Z3198 u61 61),Z4067⟩⟩,⟨⟨(R u15 Z309 15),Z1381,(R u112 Z2371 112),Z3619⟩,⟨(R u16 Z572 16),(R u86 Z1541 86),Z2727,Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z1168,(R u98 Z2151 98),(R u63 Z3268 63),Z4101⟩⟩⟩,⟨⟨⟨⟨Z113,Z4149,Z113,Z113⟩,Z1217,(R u43 Z2233 43),Z3462⟩,⟨(R u40 (R u16 Z373 16) 40),Z1415,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R u86 Z2788 86),Z3901⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z3015 u90 90) u114 114),Z4030⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4167,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1259,(R (R Z2302 u47 47) u61 61),Z3506⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),(R Z2642 u123 123),Z3771⟩,⟨(R u16 Z674 16),(R (R Z1798 u97 97) u107 107),(R u127 Z2852 127),Z3924⟩,⟨(R u86 Z1059 86),(R u40 Z2017 40),Z3117,Z4050⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R Z2351 u48 48),Z3582⟩,⟨(R u43 Z521 43),Z1513,(R (R Z2696 u84 84) u114 114),Z3823⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1854,(R (R Z2911 u104 104) u128 128),Z3946⟩,⟨(R u86 Z1126 86),Z2109,Z3220,Z4074⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),(R u127 (R u112 Z2416 112) 127),Z3637⟩,⟨Z607,Z1617,Z2736,Z3868⟩,⟨Z922,(R Z1899 u97 97),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R Z1179 u95 95),(R u98 Z2158 98),Z3317,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,(R u43 Z2174 43),Z3324⟩,⟨Z332,Z1398,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3683⟩,⟨Z615,Z1643,(R Z2751 u125 125),Z3880⟩,⟨Z937,Z1905,Z2971,Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,(R u112 Z2266 112),Z3471⟩,⟨(R (R Z404 u80 80) u104 104),Z1439,Z2594,Z3735⟩,⟨Z650,(R u43 Z1751 43),(R u86 Z2799 86),Z3910⟩,⟨Z1023,(R u40 Z1965 40),Z3085,Z4035⟩⟩,⟨⟨(R u1 Z207 1),Z1280,Z2313,Z3543⟩,⟨(R u65 Z450 65),Z1490,Z2652,Z3787⟩,⟨Z716,(R u40 (R u34 Z1810 34) 40),Z2872,Z3932⟩,⟨(R Z1075 u81 81),(R (R u40 Z2033 40) u48 48),Z3177,Z4059⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),(R u112 Z2359 112),Z3594⟩,⟨(R u43 (R u15 Z531 15) 43),(R u86 Z1528 86),Z2707,Z3837⟩,⟨(R u16 (R u15 Z783 15) 16),Z1872,(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1200,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3333⟩,⟨Z345,Z1402,Z2499,Z3689⟩,⟨(R u15 Z621 15),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2756,Z3884⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),Z2989,Z4019⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1239,(R Z2273 u107 107),Z3491⟩,⟨(R u1 Z420 1),(R (R Z1446 u84 84) u90 90),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z663,(R u43 Z1766 43),(R u127 Z2840 127),Z3915⟩,⟨Z1043,(R Z2005 u104 104),(R Z3092 u59 59),Z4042⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1286 u81 81) u90 90),(R Z2326 u125 125),Z3560⟩,⟨Z498,(R Z1498 u125 125),Z2665,Z3799⟩,⟨(R Z721 u80 80),(R u98 Z1828 98),(R Z2881 u55 55),Z3937⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u43 Z2067 43),Z3195,Z4063⟩⟩,⟨⟨Z300,Z1369,(R u112 Z2368 112),Z3604⟩,⟨(R (R Z564 u79 79) u107 107),(R u86 Z1535 86),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨(R (R u16 Z803 16) u48 48),Z1881,Z2947,Z3959⟩,⟨Z1156,(R u34 Z2134 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1211 86),(R u43 Z2227 43),Z3341⟩,⟨(R Z352 u79 79),Z1412,Z2525,Z3716⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1668 1) 34),Z2782,Z3896⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1938 98),Z2994,Z4026⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,Z1251,(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨(R u65 Z434 65),Z1464,Z2624,Z3756⟩,⟨(R Z668 u79 79),Z1791,(R u127 Z2847 127),Z3920⟩,⟨(R u86 Z1053 86),(R Z2009 u104 104),Z3111,Z4047⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),Z2337,Z3577⟩,⟨(R u43 Z516 43),Z1504,Z2681,Z3806⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1841 98),(R Z2907 u128 128),Z3943⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2089,(R Z3199 u61 61),Z4069⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),Z2375,Z3620⟩,⟨(R u16 Z584 16),Z1542,Z2729,Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨(R Z1176 u95 95),(R u98 Z2152 98),(R u63 Z3269 63),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R Z2249 u48 48),Z3463⟩,⟨Z382,Z1420,(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),(R u86 Z2789 86),Z3902⟩,⟨(R u18 Z972 18),(R Z1955 u104 104),(R (R Z3016 u90 90) u114 114),Z4031⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1260,Z2303,Z3524⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3773⟩,⟨(R u16 Z675 16),Z1799,Z2855,Z3925⟩,⟨Z1063,(R u40 Z2018 40),(R (R Z3118 u123 123) u128 128),Z4051⟩⟩,⟨⟨(R u65 Z238 65),Z1343,(R Z2355 u48 48),Z3586⟩,⟨(R u43 Z522 43),Z1516,(R (R Z2697 u84 84) u114 114),Z3826⟩,⟨(R u16 (R u15 Z778 15) 16),Z1855,Z2912,Z3947⟩,⟨Z1129,(R (R Z2111 u97 97) u107 107),Z3221,Z4075⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1393 u95 95) u123 123),(R u127 Z2422 127),Z3639⟩,⟨Z611,(R u16 Z1618 16),Z2739,Z3873⟩,⟨Z924,(R Z1900 u97 97),Z2965,Z4005⟩,⟨(R Z1180 u95 95),(R u98 Z2160 98),Z3318,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u43 Z2185 43),Z3325⟩,⟨Z333,Z1399,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3684⟩,⟨(R Z616 u80 80),(R (R Z1653 u80 80) u95 95),(R Z2752 u125 125),Z3881⟩,⟨Z938,(R u40 (R u34 Z1906 34) 40),Z2972,Z4015⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1233 u84 84),(R u112 Z2267 112),Z3472⟩,⟨(R (R Z405 u80 80) u104 104),(R (R Z1441 u84 84) u90 90),Z2597,Z3737⟩,⟨Z651,(R u43 Z1754 43),(R Z2800 u114 114),Z3912⟩,⟨Z1037,Z1971,Z3086,Z4036⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u81 81) u90 90),Z2320,Z3547⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2655,Z3789⟩,⟨(R Z718 u80 80),(R u40 (R u34 Z1811 34) 40),(R u40 Z2875 40),Z3934⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R u40 Z2037 40) u48 48),Z3188,Z4060⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1364 u31 31) u59 59),Z2364,Z3595⟩,⟨Z541,Z1529,Z2710,Z3840⟩,⟨(R u16 (R u15 Z785 15) 16),Z1874,(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3335⟩,⟨(R Z348 u79 79),Z1403,Z2511,Z3691⟩,⟨(R u15 Z622 15),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2761,Z3885⟩,⟨Z961,(R u34 Z1922 34),Z2990,Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,Z2276,Z3493⟩,⟨(R u1 Z421 1),Z1447,(R (R Z2616 u55 55) u59 59),Z3742⟩,⟨Z664,Z1769,(R u127 Z2841 127),Z3916⟩,⟨(R Z1048 u22 22),(R Z2006 u104 104),(R Z3093 u59 59),Z4044⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),(R Z2328 u125 125),Z3572⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),Z2673,Z3801⟩,⟨Z722,(R u98 Z1829 98),Z2892,Z3938⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u43 Z2076 43),Z3196,Z4064⟩⟩,⟨⟨Z306,Z1370,(R u112 Z2369 112),Z3613⟩,⟨Z565,Z1536,(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2948,Z3960⟩,⟨Z1158,(R u98 Z2145 98),(R u63 Z3265 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u86 Z1212 86),(R u43 Z2231 43),Z3349⟩,⟨Z353,Z1413,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1669 1) 34),(R u86 Z2783 86),Z3898⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1948 98),Z2997,Z4028⟩⟩,⟨⟨⟨Z174,Z4165,Z174,Z174⟩,Z1254,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u61 61),Z2633,Z3763⟩,⟨(R Z670 u79 79),(R (R Z1794 u97 97) u107 107),(R u127 Z2849 127),Z3922⟩,⟨(R u86 Z1057 86),(R u40 Z2014 40),Z3112,Z4048⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2339,Z3578⟩,⟨(R u15 Z518 15),Z1507,Z2690,Z3808⟩,⟨(R u16 (R u15 Z729 15) 16),(R Z1850 u104 104),(R (R Z2909 u104 104) u128 128),Z3944⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2096,(R Z3200 u61 61),Z4071⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1390 u95 95) u123 123),Z2380,Z3632⟩,⟨Z601,(R u86 Z1546 86),Z2732,Z3861⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1894,(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R Z1177 u95 95),(R u98 Z2154 98),(R u63 Z3271 63),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 Z1222 86),(R u112 Z2261 112),Z3464⟩,⟨(R (R Z401 u80 80) u104 104),Z1426,(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨Z637,(R u98 Z1739 98),Z2793,Z3903⟩,⟨(R u18 Z981 18),Z1958,(R (R Z3017 u90 90) u114 114),Z4032⟩⟩,⟨⟨Z194,Z1273,Z2307,Z3538⟩,⟨(R u65 Z446 65),Z1478,(R Z2645 u123 123),Z3774⟩,⟨Z681,(R u40 (R u34 Z1800 34) 40),Z2859,Z3926⟩,⟨Z1064,(R u40 Z2021 40),(R (R Z3119 u123 123) u128 128),Z4053⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R u112 Z2356 112),Z3589⟩,⟨(R u43 (R u15 Z525 15) 43),Z1519,(R (R Z2699 u84 84) u114 114),Z3829⟩,⟨(R u16 (R u15 Z779 15) 16),Z1860,Z2922,Z3949⟩,⟨Z1130,(R (R Z2112 u97 97) u107 107),Z3222,Z4076⟩⟩,⟨⟨(R u15 Z320 15),Z1394,(R u112 Z2462 112),Z3641⟩,⟨(R Z612 u80 80),(R u16 Z1620 16),(R Z2747 u125 125),Z3874⟩,⟨Z934,(R Z1901 u97 97),Z2966,Z4007⟩,⟨(R Z1181 u95 95),(R u98 Z2161 98),Z3319,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
