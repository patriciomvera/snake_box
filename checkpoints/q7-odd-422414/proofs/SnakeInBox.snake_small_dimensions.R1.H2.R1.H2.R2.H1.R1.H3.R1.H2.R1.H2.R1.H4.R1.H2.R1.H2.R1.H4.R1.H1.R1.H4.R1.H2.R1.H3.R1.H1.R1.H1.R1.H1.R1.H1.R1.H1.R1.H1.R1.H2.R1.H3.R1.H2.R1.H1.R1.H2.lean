import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2429330 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66528037642343) (lf 141838208024582) (lf 141838208024582)) (node (lf 160532187676712) (lf 1121531563521933528) (lf 160532187676712) (lf 160532187676712)) (node (lf 127007486189767) (lf 3391835) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852433491) (lf 133051108442136) (lf 7852433491) (lf 7852433491))) (node (node (lf 188435) (lf 1639370194860736556) (lf 188435) (lf 188435)) (node (lf 1515577) (lf 8658034753) (lf 1515577) (lf 1515577)) (node (lf 7181295691) (lf 3457387) (lf 7181295691) (lf 7181295691)) (node (lf 8120901657) (lf 1687630) (lf 8120901657) (lf 8120901657))) (node (node (lf 1286173) (lf 1666395641519816786) (lf 1286173) (lf 1286173)) (node (lf 1540283) (lf 3440927) (lf 1540283) (lf 1540283)) (node (lf 15906611405) (lf 3449251) (lf 15906611405) (lf 15906611405)) (node (lf 6510321741) (lf 126456320278586) (lf 6510321741) (lf 6510321741))) (node (node (lf 6509830169) (lf 16712130791) (lf 6509830169) (lf 6509830169)) (node (lf 1441187618913452064) (lf 3375425) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 123709085573321) (lf 105562780467216) (lf 123709085573321) (lf 123709085573321)) (node (lf 123709890961617) (lf 131956428636256) (lf 123709890961617) (lf 123709890961617)))) (node (node (node (lf 110511187435657) (lf 136355080093896) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315365933) (lf 16443613373) (lf 7315365933) (lf 7315365933)) (node (lf 5436416071) (lf 3539291) (lf 5436416071) (lf 5436416071)) (node (lf 14832836821) (lf 102265050841116) (lf 14832836821) (lf 14832836821))) (node (node (lf 119309428007061) (lf 16175177933) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023605) (lf 3162371) (lf 66524816023605) (lf 66524816023605)) (node (lf 13826097355) (lf 3375473) (lf 13826097355) (lf 13826097355)) (node (lf 136904298930377) (lf 1966192) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 2214813719) (lf 135256306770130) (lf 2214813719) (lf 2214813719)) (node (lf 1548349) (lf 3195173) (lf 1548349) (lf 1548349)) (node (lf 183623811194954) (lf 3359103) (lf 183623811194954) (lf 183623811194954)) (node (lf 15101305037) (lf 113262583201856) (lf 15101305037) (lf 15101305037))) (node (node (lf 53328528744465) (lf 16577781943) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953559201) (lf 3293509) (lf 12953559201) (lf 12953559201)) (node (lf 132505178595473) (lf 131951059927056) (lf 132505178595473) (lf 132505178595473)) (node (lf 1013431976714698912) (lf 131957099724906) (lf 1013431976714698912) (lf 1013431976714698912)))) (node (node (node (lf 1225023081257508872) (lf 1630362445917470794) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 63225878454323) (lf 16376365244) (lf 63225878454323) (lf 63225878454323)) (node (lf 15638012103) (lf 3490145) (lf 15638012103) (lf 15638012103)) (node (lf 188022394601494) (lf 126454307012636) (lf 188022394601494) (lf 188022394601494))) (node (node (lf 3959660571) (lf 1657395039200706664) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 3449251) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315497035) (lf 3391859) (lf 7315497035) (lf 7315497035)) (node (lf 6241804363) (lf 105565330604086) (lf 6241804363) (lf 6241804363))) (node (node (lf 19193348118) (lf 16510771410) (lf 19193348118) (lf 19193348118)) (node (lf 33539064504349) (lf 3211559) (lf 33539064504349) (lf 33539064504349)) (node (lf 999913480378728646) (lf 3473791) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15034212558) (lf 131954281152576) (lf 15034212558) (lf 15034212558))) (node (node (lf 123705863938201) (lf 66527500640313) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679561) (lf 3457359) (lf 1679561) (lf 1679561)) (node (lf 123709085524113) (lf 100065759117336) (lf 123709085524113) (lf 123709085524113)) (node (lf 194621209395299) (lf 136355683172466) (lf 194621209395299) (lf 194621209395299)))) (node (node (node (lf 14228357269) (lf 1925322) (lf 14228357269) (lf 14228357269)) (node (lf 1396146674501828630) (lf 2023647) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012041) (lf 3342691) (lf 15638012041) (lf 15638012041)) (node (lf 8120901717) (lf 136349911810076) (lf 8120901717) (lf 8120901717))) (node (node (lf 221195) (lf 16175177961) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 3383707) (lf 1531963) (lf 1531963)) (node (lf 14832738507) (lf 3342709) (lf 14832738507) (lf 14832738507)) (node (lf 190221686226970) (lf 133053121708086) (lf 190221686226970) (lf 190221686226970))) (node (node (lf 4362346525) (lf 16712114419) (lf 4362346525) (lf 4362346525)) (node (lf 12953559197) (lf 3440955) (lf 12953559197) (lf 12953559197)) (node (lf 62128917192777) (lf 85771570872336) (lf 62128917192777) (lf 62128917192777)) (node (lf 12987084341976047943712) (lf 131955220676686) (lf 12987084341976047943712) (lf 12987084341976047943712))) (node (node (lf 106113677861009) (lf 136905775554777) (lf 106113677861009) (lf 106113677861009)) (node (lf 5302198343) (lf 3424599) (lf 5302198343) (lf 5302198343)) (node (lf 942163) (lf 123155503644696) (lf 942163) (lf 942163)) (lf 16510681319)))) (node (node (node (node (lf 2617434119) (lf 136905372803303) (lf 2617434119) (lf 2617434119)) (node (lf 1324087979945549830) (lf 1121531563521802424) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13826064583) (lf 3440987) (lf 13826064583) (lf 13826064583)) (node (lf 6241853525) (lf 136349643374616) (lf 6241853525) (lf 6241853525))) (node (node (lf 188423) (lf 1639371844329504812) (lf 188423) (lf 188423)) (node (lf 35737953558553) (lf 8657969249) (lf 35737953558553) (lf 35737953558553)) (node (lf 5302214667) (lf 3244397) (lf 5302214667) (lf 5302214667)) (node (lf 66526963769369) (lf 1835104) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 85837127663781805736280084) (lf 1666395641519816754) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12617998490) (lf 3473695) (lf 12617998490) (lf 12617998490)) (node (lf 8707854109071898132620) (lf 3187075) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 6510321693) (lf 128655343566906) (lf 6510321693) (lf 6510321693))) (node (node (lf 4362346513) (lf 16712130743) (lf 4362346513) (lf 4362346513)) (node (lf 1441222253865304096) (lf 3522881) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 132505178595529) (lf 113259361976336) (lf 132505178595529) (lf 132505178595529)) (node (lf 123709622460577) (lf 136354475212896) (lf 123709622460577) (lf 123709622460577)))) (node (node (node (lf 10201727113) (lf 136355549880520) (lf 10201727113) (lf 10201727113)) (node (lf 1581201) (lf 15906611389) (lf 1581201) (lf 1581201)) (node (lf 7047094345) (lf 3318163) (lf 7047094345) (lf 7047094345)) (node (lf 16443449557) (lf 105563585773596) (lf 16443449557) (lf 16443449557))) (node (node (lf 7969822186296669536392) (lf 131957302051020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 3187075) (lf 66524816023593) (lf 66524816023593)) (node (lf 15705145547) (lf 3457393) (lf 15705145547) (lf 15705145547)) (node (lf 123709622395033) (lf 1982578) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 157232310468630) (lf 16510779635) (lf 157232310468630) (lf 157232310468630)) (node (lf 35738222026805) (lf 3227941) (lf 35738222026805) (lf 35738222026805)) (node (lf 183623811194950) (lf 3383707) (lf 183623811194950) (lf 183623811194950)) (node (lf 123709890863261) (lf 123158187999296) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 53330676293657) (lf 2039929) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526433) (lf 3342661) (lf 12953526433) (lf 12953526433)) (node (lf 132506252353741) (lf 136349106503696) (lf 132506252353741) (lf 132506252353741)) (node (lf 1013431976446263456) (lf 136355146301546) (lf 1013431976446263456) (lf 1013431976446263456)))) (node (node (node (lf 1319057) (lf 1630362445917470762) (lf 1319057) (lf 1319057)) (node (lf 63225878470707) (lf 15839494332) (lf 63225878470707) (lf 63225878470707)) (node (lf 13490512009) (lf 3514795) (lf 13490512009) (lf 13490512009)) (node (lf 188022394503190) (lf 128653330300956) (lf 188022394503190) (lf 188022394503190))) (node (node (lf 237595) (lf 1657395039200706640) (lf 237595) (lf 237595)) (node (lf 136902151184537) (lf 3482023) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241787981) (lf 3424627) (lf 6241787981) (lf 6241787981)) (node (lf 5570650139) (lf 113261912113206) (lf 5570650139) (lf 5570650139))) (node (node (lf 1318945) (lf 2007157) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 3424567) (lf 33539064438813) (lf 33539064438813)) (node (lf 1712209) (lf 3506559) (lf 1712209) (lf 1712209)) (node (lf 1843297) (lf 133053792796736) (lf 1843297) (lf 1843297))) (node (node (lf 106113677893777) (lf 13872528070710125199448) (lf 106113677893777) (lf 106113677893777)) (node (lf 1745101) (lf 3490127) (lf 1745101) (lf 1745101)) (node (lf 132506252353681) (lf 102264782405656) (lf 132506252353681) (lf 132506252353681)) (lf 1612345848116297798))) (node (node (node (lf 1237015) (lf 1941613) (lf 1237015) (lf 1237015)) (node (lf 1396146124410372118) (lf 2015454) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8560262142083443769480) (lf 3424615) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8120967257) (lf 1490998) (lf 8120967257) (lf 8120967257))) (node (node (lf 483355) (lf 16175177937) (lf 483355) (lf 483355)) (node (lf 33539064487979) (lf 3457297) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906480331) (lf 3252619) (lf 15906480331) (lf 15906480331)) (node (lf 190221015138330) (lf 105565599039546) (lf 190221015138330) (lf 190221015138330))) (node (node (lf 6509830173) (lf 16712114389) (lf 6509830173) (lf 6509830173)) (node (lf 105565801365660) (lf 3506491) (lf 105565801365660) (lf 105565801365660)) (node (lf 62128917192721) (lf 1179664) (lf 62128917192721) (lf 62128917192721)) (node (lf 123710025212121) (lf 136353267253326) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 123705863905425) (lf 136905641238745) (lf 123705863905425) (lf 123705863905425)) (node (lf 6912811079) (lf 3473751) (lf 6912811079) (lf 6912811079)) (node (lf 679955) (lf 126454038577176) (lf 679955) (lf 679955)) (lf 15571148998)))) (node (node (node (node (lf 4765048839) (lf 132506789404873) (lf 4765048839) (lf 4765048839)) (node (lf 3825541159) (lf 1121530463204868280) (lf 3825541159) (lf 3825541159)) (node (lf 15436677319) (lf 3473755) (lf 15436677319) (lf 15436677319)) (node (lf 7852499029) (lf 1277980) (lf 7852499029) (lf 7852499029))) (node (node (lf 450583) (lf 16175177963) (lf 450583) (lf 450583)) (node (lf 66524816023607) (lf 8657969217) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181262859) (lf 3342701) (lf 7181262859) (lf 7181262859)) (node (lf 136904298930389) (lf 1884262) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 8117414157133615939732) (lf 1666395641519685682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12617998490) (lf 3490079) (lf 12617998490) (lf 12617998490)) (node (lf 1695823) (lf 3219847) (lf 1695823) (lf 1695823)) (node (lf 15101305045) (lf 131953878499386) (lf 15101305045) (lf 15101305045))) (node (node (lf 6509830161) (lf 16577880295) (lf 6509830161) (lf 6509830161)) (node (lf 1441222253865271328) (lf 3547567) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 132506252353743) (lf 123154966773776) (lf 132506252353743) (lf 132506252353743)) (node (lf 1013431976714764496) (lf 131956831289446) (lf 1013431976714764496) (lf 1013431976714764496)))) (node (node (node (lf 10470162573) (lf 1925227) (lf 10470162573) (lf 10470162573)) (node (lf 1974465) (lf 16376496348) (lf 1974465) (lf 1974465)) (node (lf 14027399367) (lf 3375457) (lf 14027399367) (lf 14027399367)) (node (lf 9003002018649834406036) (lf 113260167282716) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7969822190145161560200) (lf 1974385) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023577) (lf 3326211) (lf 66524816023577) (lf 66524816023577)) (node (lf 5436448843) (lf 3482023) (lf 5436448843) (lf 5436448843)) (node (lf 136904298930329) (lf 2031736) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 19193397274) (lf 135256306770130) (lf 19193397274) (lf 19193397274)) (node (lf 35738222026797) (lf 3309861) (lf 35738222026797) (lf 35738222026797)) (node (lf 183623744045126) (lf 3408255) (lf 183623744045126) (lf 183623744045126)) (node (lf 15101304989) (lf 126456722931776) (lf 15101304989) (lf 15101304989))) (node (node (lf 88521223381137) (lf 66528306077753) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115490054304) (lf 3408207) (lf 106115490054304) (lf 106115490054304)) (node (lf 123709085556881) (lf 85772107743256) (lf 123709085556881) (lf 123709085556881)) (node (lf 1013430876934635680) (lf 133057014022256) (lf 1013430876934635680) (lf 1013430876934635680)))) (node (node (node (lf 1220629) (lf 1630361895557480490) (lf 1220629) (lf 1220629)) (node (lf 7852204085) (lf 134156258083004) (lf 7852204085) (lf 7852204085)) (node (lf 14564335817) (lf 3260771) (lf 14564335817) (lf 14564335817)) (node (lf 188021991850006) (lf 131951865233436) (lf 188021991850006) (lf 188021991850006))) (node (node (lf 3959660571) (lf 1657395039200673872) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897432) (lf 3514795) (lf 105565532897432) (lf 105565532897432)) (node (lf 7315529805) (lf 3539315) (lf 7315529805) (lf 7315529805)) (node (lf 190221686292554) (lf 123157516910646) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 2214830105) (lf 1675403390463148084) (lf 2214830105) (lf 2214830105)) (node (lf 12953559227) (lf 3522871) (lf 12953559227) (lf 12953559227)) (node (lf 62127843434513) (lf 3539327) (lf 62127843434513) (lf 62127843434513)) (node (lf 12987084341976316444704) (lf 136352327729216) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 123705863938193) (lf 13872528070710125068344) (lf 123705863938193) (lf 123705863938193)) (node (lf 14228750536) (lf 3539279) (lf 14228750536) (lf 14228750536)) (node (lf 1728595) (lf 105563317338136) (lf 1728595) (lf 1728595)) (lf 1612345848116297766))) (node (node (node (lf 3691192343) (lf 62129722712141) (lf 3691192343) (lf 3691192343)) (node (lf 16510288055) (lf 8658034801) (lf 16510288055) (lf 16510288055)) (node (lf 1663051) (lf 3457383) (lf 1663051) (lf 1663051)) (node (lf 6510288921) (lf 1523770) (lf 6510288921) (lf 6510288921))) (node (node (lf 1278107) (lf 132506990739664) (lf 1278107) (lf 1278107)) (node (lf 1414163272303001626) (lf 3522845) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15906513101) (lf 3375481) (lf 15906513101) (lf 15906513101)) (node (lf 1810525) (lf 113262180548666) (lf 1810525) (lf 1810525))) (node (node (lf 2214797329) (lf 136355885498580) (lf 2214797329) (lf 2214797329)) (node (lf 1581121) (lf 3522875) (lf 1581121) (lf 1581121)) (node (lf 123709085573325) (lf 100065222246416) (lf 123709085573325) (lf 123709085573325)) (node (lf 123710025212113) (lf 126458870415456) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 123708011454617) (lf 136905641238713) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 3490135) (lf 6912860231) (lf 6912860231)) (node (lf 1736915) (lf 128653061865496) (lf 1736915) (lf 1736915)) (lf 16510673094)))) (node (node (node (node (lf 1122313) (lf 136905372803273) (lf 1122313) (lf 1122313)) (node (lf 7046897705) (lf 16443613405) (lf 7046897705) (lf 7046897705)) (node (lf 15436726471) (lf 3490139) (lf 15436726471) (lf 15436726471)) (node (lf 16443416787) (lf 100066027552796) (lf 16443416787) (lf 16443416787))) (node (node (lf 31337759301653) (lf 15906726093) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136281) (lf 8657838145) (lf 66524279136281) (lf 66524279136281)) (node (lf 129206509478091) (lf 3285391) (lf 129206509478091) (lf 129206509478091)) (node (lf 123709622493337) (lf 1917034) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 8117414157133615890572) (lf 1666395090623021106) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1532058) (lf 3522847) (lf 1532058) (lf 1532058)) (node (lf 1504246261309063238) (lf 3416479) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 123709890928797) (lf 136351925076026) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 6510092321) (lf 16577880247) (lf 6510092321) (lf 6510092321)) (node (lf 12953559225) (lf 3178821) (lf 12953559225) (lf 12953559225)) (node (lf 123709085573265) (lf 126453501706256) (lf 123709085573265) (lf 123709085573265)) (node (lf 1013431976714764448) (lf 136354877866086) (lf 1013431976714764448) (lf 1013431976714764448)))) (node (node (node (lf 1695889) (lf 58830516477995) (lf 1695889) (lf 1695889)) (node (lf 1974417) (lf 16376496316) (lf 1974417) (lf 1974417)) (node (lf 14564270279) (lf 3440993) (lf 14564270279) (lf 14564270279)) (node (lf 188022394601542) (lf 123155772080156) (lf 188022394601542) (lf 188022394601542))) (node (node (lf 1269787) (lf 70926084186193) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 3350935) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755211) (lf 3506545) (lf 6241755211) (lf 6241755211)) (node (lf 1117012018828214424) (lf 102266795671606) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 19193397270) (lf 16376553682) (lf 19193397270) (lf 19193397270)) (node (lf 35738222026781) (lf 3326245) (lf 35738222026781) (lf 35738222026781)) (node (lf 14027448523) (lf 3441023) (lf 14027448523) (lf 14027448523)) (node (lf 15101321423) (lf 128655746220096) (lf 15101321423) (lf 15101321423))) (node (node (lf 106113677893785) (lf 70926621024345) (lf 106113677893785) (lf 106113677893785)) (node (lf 178126521466952) (lf 3440975) (lf 178126521466952) (lf 178126521466952)) (node (lf 132506252353737) (lf 1245208) (lf 132506252353737) (lf 132506252353737)) (node (lf 63229100089443) (lf 136355548954736) (lf 63229100089443) (lf 63229100089443)))) (node (node (node (lf 117108525703317) (lf 1933547) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 3129472) (lf 1499191) (lf 1499191)) (node (lf 15638143177) (lf 3309923) (lf 15638143177) (lf 15638143177)) (node (lf 1777753) (lf 133051376877596) (lf 1777753) (lf 1777753))) (node (node (lf 221203) (lf 132507057856721) (lf 221203) (lf 221203)) (node (lf 136351858475160) (lf 3547567) (lf 136351858475160) (lf 136351858475160)) (node (lf 14027432139) (lf 3277173) (lf 14027432139) (lf 14027432139)) (node (lf 190221686292506) (lf 128655075131446) (lf 190221686292506) (lf 190221686292506))) (node (node (lf 2214830097) (lf 1675405039931916340) (lf 2214830097) (lf 2214830097)) (node (lf 12685107357) (lf 3391803) (lf 12685107357) (lf 12685107357)) (node (lf 62128917192781) (lf 83572547584016) (lf 62128917192781) (lf 62128917192781)) (node (lf 12987084341976316379168) (lf 123159127523406) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 123708011454621) (lf 13872528070709319761976) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 3408215) (lf 1630279) (lf 1630279)) (node (lf 696403) (lf 113259898847256) (lf 696403) (lf 696403)) (lf 1612345298024710182))) (node (node (node (lf 204823) (lf 62129722712109) (lf 204823) (lf 204823)) (node (lf 16510279830) (lf 8658034785) (lf 16510279830) (lf 16510279830)) (node (lf 5302231115) (lf 3391851) (lf 5302231115) (lf 5302231115)) (node (lf 8120901705) (lf 1572928) (lf 8120901705) (lf 8120901705))) (node (node (lf 1523867) (lf 1990771) (lf 1523867) (lf 1523867)) (node (lf 1414162721943142426) (lf 3408159) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14027432077) (lf 3424633) (lf 14027432077) (lf 14027432077)) (node (lf 6510321749) (lf 123157785346106) (lf 6510321749) (lf 6510321749))) (node (node (lf 4362346521) (lf 16712130803) (lf 4362346521) (lf 4362346521)) (node (lf 35738222010401) (lf 3350935) (lf 35738222010401) (lf 35738222010401)) (node (lf 132505178595533) (lf 102264245534736) (lf 132505178595533) (lf 132505178595533)) (node (lf 123710025212065) (lf 128657893703776) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1008894837687255184) (lf 136905641107641) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5302181895) (lf 3539287) (lf 5302181895) (lf 5302181895)) (node (lf 1982675) (lf 131951596797976) (lf 1982675) (lf 1982675)) (lf 1908841)))))
set_option maxRecDepth 65536 in
private def p2429330 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a1f9c34b05c1 0xadc17143f58076 0xfde1a0833e85c7 0xc3a1fcc03b077d) (w 0x9ca187c33f0682 0xd2414b433f8402 0xd2c1a442b98572 0xa5c186c30d07f7)) (q (w 0xc721ffc1d907fb 0x7de0fb831d8566 0xa5c1fdc3fb0679 0xd2c1944401867e) (w 0xd2e14b82350692 0xc8a201c2b7058d 0x20411082cb0676 0xb2e1a982968443))) (q (q (w 0xc8e14b82b706a9 0x941fa42c7858e 0x101606783948677 0xd92203c03b0099) (w 0xf2a204c06700c6 0x8f2205c06f00e2 0x80c0fc440d844a 0x10460b281ea881f)) (q (w 0xc42061c0d70185 0xcb417844138626 0x105e0b781ea882b 0xb4a179c31305e5) (w 0xad416d42b18562 0xb5e1a382d685a7 0xa5a169c2d3060d 0xc8c16a42db869e)))) (q (q (q (w 0x7240e280f485ab 0xd3e0ae80f48647 0xb0417cc34105f1 0xb0220dc1930833) (w 0x4f4146441d8562 0xbbe17c82ee883f 0x3ba15ac2b50589 0xabc16742c585ce)) (q (w 0x99c14d42af8102 0x108612c8282859f 0xa6a211c2590495 0xd1c1804425839e) (w 0xa7415283d4884f 0xf2c14f83d48853 0xa9c15083e28857 0x106c027442b8856))) (q (q (w 0x38c1f983488837 0x33c1c840e3852e 0x5e41e943498782 0xd4e189835287e7) (w 0xcaa216c2c7009d 0xd0419942b38566 0xaa216cc2d90657 0xd1c19843338686)) (q (w 0xaac15480008663 0x28c05283828553 0xd0e0b180f48557 0x85a15bc2b705b9) (w 0x94c14642dd844a 0x94c0648290885f 0xc8619683208863 0xc7a219c0930179))))) (q (q (q (q (w 0x8ec115431f868e 0x816102823c886b 0xf5221bc16503c9 0xd0418d4439814e) (w 0xd060c480f48637 0x3d2104c2090479 0x6a407a443b8316 0x5860b0834e887b)) (q (w 0xb9a21fc16502a1 0xb9e07780010666 0x3d205bc0b701d9 0x4540f3416f82de) (w 0x62c146433383d2 0x7660ad81d88317 0x1082197c313065d 0x7c025442184be))) (q (q (w 0xd1e1a382be8883 0xd321fec3fd03a9 0x48c1734443884e 0x10740274445823e) (w 0x73c21f441d8132 0xc061a38300887f 0xd1e0bd817705cd 0xcb41a8c351052d)) (q (w 0x6ac0d380f4888f 0x10f60d2843c8893 0x6e20b5c16b02dd 0x12a0b7c1210066) (w 0x15c1b6444b8062 0xcbc188444d86ae 0xb5616a80988623 0x534178c44705e1)))) (q (q (q (w 0x111e163804a865f 0x10660c88419009d 0xbf21a6c34d052d 0x3f40c9829706a6) (w 0xbae17580ee8327 0xa021a9c25f0535 0xc4c17e4237846e 0x113e03d81ea85fb)) (q (w 0x3b2228c2b706a9 0x4140a8445380fa 0x115e012804a88ab 0xa0222cc20103e5) (w 0xba4077445b8406 0xa5c1fd827681df 0xfee0de842e85d3 0xa5a183c313060d))) (q (q (w 0x75a189c0bd08a2 0x6da0ebc297061a 0x51a186c2970886 0x73c21b442f81fa) (w 0x80e101823c886f 0x116a221c0330099 0xa7419f445184c2 0x116e06a80c0867f)) (q (w 0xfd20ecc2a303b1 0xab4000445d80ba 0xab616480808003 0xa5a040c2cd0101) (w 0xcb415d429786aa 0xaf617282bc8577 0xc52156c3450559 0xc2c07742c9864e)))))) (q (q (q (q (q (w 0x616f800081df 0x3ba166c13d0869 0x10ba077c19f0332 0x109c1a642df8242) (w 0xc2e114820885cb 0x115a18ac2b905c1 0x61c12843278066 0x4ac0a841878496)) (q (w 0xcb603a81e88497 0x3921a2c1cb02da 0xcc2204315862a 0x106e00f841a86ab) (w 0xc32217c2c70881 0x6da21ac1790066 0x5e4186445f8602 0x3fc07c844488c3))) (q (q (w 0x3fe134829a81f3 0x63c108832105f5 0x5e409080fd03de 0xc86163804c8423) (w 0xcf413b826d0469 0x9b619e82730652 0xa32231c32b0605 0x6240c5446584ba)) (q (w 0x6ea0c5c4650313 0x43411e44678076 0x25412a410d8222 0x51a04ac27304ee) (w 0x8d2097c133025e 0x4440fc41338402 0x45c206411183fa 0x5ac0f44255822a)))) (q (q (q (w 0x9de090846684e7 0x63a233c01f009d 0x8a4232446981fa 0x6600c802c88d7) (w 0x103a016c2290519 0x5ac206440f84c2 0x11b60bc8468881b 0xa3a237c2cb05fa)) (q (w 0x5f412444718436 0x54408784548493 0xc46188823288e7 0x119607a822708c9) (w 0x13a0eac30f03a9 0x1cc076430f804a 0xd0609c834080e7 0x3d21a1c15f0685))) (q (q (w 0x11d611282550312 0x642235c0f308d5 0x5e40dd447782f2 0x11ee0bc818e88f3) (w 0x106600f81790831 0x92a232c32308c9 0x956078810f04aa 0xafc2138179036d)) (q (w 0x7a40d4832288fb 0x9e414d447f83d6 0x9ec1464481851a 0xa6a241c229047a) (w 0xc440ec448584c6 0xd40db431182b6 0x72c0e380f4890f 0x85c09d81288913))))) (q (q (q (q (w 0x59c0f442178432 0x123615382ca8917 0x582122c0930489 0x4120b0c1eb038e) (w 0x81c11e4105821e 0x124612c8248891f 0x8d2211c25f0845 0x1941b0449382aa)) (q (w 0xc41ca44958796 0x102424a4497878a 0x1076012841c8813 0xf641f280fd0299) (w 0x7560ea8274892b 0xf32081c1110205 0x4fc023427581fa 0xd1a023c1cb03d2))) (q (q (w 0x8aa09fc123023e 0x50614782910282 0x68e0d180690621 0x5b60b6817101e9) (w 0x51a118c2010461 0x792177c18f05de 0xd1e12d831182d6 0xd4224cc1210371)) (q (w 0xdca0fbc1ef03ee 0x121a24dc3c70342 0x6841bc449d82f2 0x6741f1449f8336) (w 0x105a0cec49f0706 0x114a24fc0f10892 0x2bc1cd40b38166 0x58e0b1848e88a7)))) (q (q (q (w 0x9521aac05506a9 0xa742004115822a 0x68e14f81a284ab 0x4ca136c29d04d9) (w 0x7bc0fa4133853a 0xc6618c81f08803 0x82e0fc81110415 0x1272250c2d10105)) (q (w 0x40c0fe449d837a 0x7f609081ba8207 0x312105c2690415 0x99c1264269807a) (w 0x128e15684a0849b 0x109204cc0930131 0xb1c203442584c2 0xe140e183a2894b))) (q (q (w 0x12a614f83fe894f 0xdc2255c0330711 0xd92256c025003e 0x9121b2c05d00c2) (w 0xa841f7424582f2 0x72c22444af854a 0x12c602f837a8397 0x52a259c0a50629)) (q (w 0x71c0b644b581fa 0xd1422481eb03ce 0x9440c3817c838f 0x5760ae844882fb) (w 0x5ba0c3c2a10965 0x60412b42518602 0x96c0b681ec8303 0x69c0b64257835a))))))) (q (q (q (q (q (q (w 0x10420b6c1e703d2 0x6041234411839e 0x5cc19641818486 0xcb619181e68487) (w 0x88a123c1ef048d 0xc7c10a41318262 0x1ec0b64215869a 0x88e14c809e82db)) (q (w 0xaae155843906e9 0x31a128c2510885 0xa640be4439807a 0x109c09681b88967) (w 0x4b60e0834d03ae 0x2720ebc03b075d 0x24c18944b78532 0x12e602d838a8627))) (q (q (w 0x49601c81250375 0x12ee02d806506b1 0xd5a25ec0fd07c9 0x10b225fc06500c2) (w 0x36403944c1803e 0xba610082e880e7 0xe52261c06506b5 0x12b20adc35902b6)) (q (w 0x35c1ce44c5812e 0x124e1528492898f 0x71a118c29d0461 0x70c0ad406d80da) (w 0x46a0adc3fd07fe 0x102c1c741c381ee 0x13400f803106f2 0xb2c15a8053085a)))) (q (q (q (w 0xffe00f844a838f 0x113402a805d06b1 0x79c0d382728817 0x11360aa84b48897) (w 0x111a264c19b077d 0xf1c1cc801f0062 0x125c21744cb8706 0xffc1c8442f86fe)) (q (w 0xe6224bc3c106f6 0xffe1c183c707fe 0x8c2266c4c106ad 0x1332074c0e908e2) (w 0x766165841303b2 0xe8a209c4c106fd 0x132238c3ad0336 0x66c1e383990062))) (q (q (w 0x1fe045807e8983 0x954074c25301d1 0x764266c3dd07c6 0xd44159819d00a6) (w 0x1fc03980530826 0xeb417483a480e7 0x67403980a10752 0x1bc0ad84cc80e7)) (q (w 0x1cc03c83510566 0x56c1f0407f80a6 0x1cc03c806f00fe 0xad4260407980a6) (w 0x71c1df407f8596 0x1bc03c805300fe 0x1be22d80dd00e6 0xffc24b80e9067d))))) (q (q (q (q (w 0xd4415a83f70566 0x1dc02982cb05b6 0x1dc029842f00fa 0x1ce037845b00fa) (w 0xb2c01882b50099 0x14c26581a106da 0x1dc03e80730936 0xf1a018c45b00de)) (q (w 0x12ec0ad406f8992 0x28407680d90116 0xea41d283ad05d2 0x1ce23880310746) (w 0x3640f4849d0709 0xc1c13680ed02a6 0xba416582b90142 0x1e6100839d0756))) (q (q (w 0x99c17480a10139 0x54c1a5407980f2 0x1cc03c819703d6 0xea41d683a50402) (w 0x3fc046845b0062 0x38c04482308063 0x2a40c282eb055e 0xca417482550156)) (q (w 0xff40ab81590572 0xc41cf819b0952 0x19c25c4073874a 0x1f603383c880f3) (w 0xe7a03fc0670799 0x1ce039803100ce 0x3761e781fd0791 0x1ce1d680730751)))) (q (q (q (w 0x8c01080fb05cd 0x91a074c47708f6 0x129c1fe415782f2 0x30e0cd80c303a6) (w 0x3a20acc30b01e9 0x4ec10440e9824a 0x3c6125815101e2 0x30e06184a50739)) (q (w 0x3ce079815f02b1 0x3a2092c2750791 0x4b417e8307037e 0xe9416583fd02f2) (w 0x30c01783a70756 0xb3c0cd807305ba 0x3a60a781288187 0xc40e9808f0811))) (q (q (w 0xdda039c0730186 0x2c08d40c380be 0x46e16c84328017 0x4a6031805906b1) (w 0xfd4180803b036d 0x12fc1b28378825b 0x1f603e83d68277 0x53e1ef8067079d)) (q (w 0x5661c5805506e9 0x12620adc05f06d9 0x1640ad41858602 0x5c60b8844e82b7) (w 0x66e1e4806306c5 0x6861e482a107b5 0x71e21484af07a1 0x1e41e58059071d)))))) (q (q (q (q (q (w 0xa8c15383d080f3 0x4ee045813a83a7 0xf420ecc03b0179 0x56c0ac4209880a) (w 0x6160c2804c82b3 0xf3a123c0630099 0xf8a136c38b04a2 0x19c1da427580ce)) (q (w 0x54407b841a859f 0xb6602e836082a3 0xe22173c4230755 0x9461de83c304a2) (w 0xba602583f50955 0x142175c25b08a1 0x4dc07442c7858e 0x4de02e837481d3))) (q (q (w 0xe8a039c07307a9 0x11ea153c39f054e 0xa941d4430b85fa 0x1d4005433f873e) (w 0x7b4103810700e2 0x10f40b580f50222 0xcfc11483ad04b6 0xe7c15081cf0532)) (q (w 0xa9c0e682910526 0x41e08d82448017 0xa6421e82390501 0xcfc016828d075a) (w 0xb6153839f0542 0x8f41cd827d096d 0x131c01d816b020e 0x94c06482e704b6)))) (q (q (q (w 0xcfc01683ad0512 0x7341cf82a10016 0xa841d6400b854e 0x13418081ba805b) (w 0xe82083c1790242 0x10e406d4111839e 0x123c19140db8016 0x41a08dc29303ba)) (q (w 0xe141d380590066 0xb4173811b044a 0xe7c15380db0222 0xe7c15283a90016) (w 0xf2a016c29b0017 0x36e0e983e1054a 0x81408682dd01e1 0x59400584370646))) (q (q (w 0xeea083c1c70856 0xfc2086c3c70542 0x5e412783d30542 0xac1c1411b82ea) (w 0x28400a80270036 0xbe40708043032a 0xc2418182e3057a 0xe640678035090e)) (q (w 0x99c1d840158542 0x7bc1e9833b0492 0xbe40c7826f03e6 0xc141818403063a) (w 0xf341c584870612 0x6f400a83cf07aa 0x104402981c5039a 0x92c080811301ee))))) (q (q (q (q (w 0x2c21b83230392 0x46c0e3842b02ca 0x54134810c802b 0x8941458287039a) (w 0x71c2158437020e 0xfb415283d2802b 0xae0b282a6804f 0xe6c1ce80930839)) (q (w 0xa1c14082630872 0xc8c0298163040e 0x10dc1738411039a 0x10e00a80a1054e) (w 0xa1c070c1e5054d 0x4060058239050a 0xb74095813901c1 0x4040b1820308aa))) (q (q (w 0x54005802b0086 0x6a406d4015867e 0xa841e7402b838e 0xa841cf404387d6) (w 0x45401540e1875a 0xdd2080c0150016 0xe0a083c3830542 0x14c0cb81a70836)) (q (w 0x1c4006410d8542 0x3d40d782290286 0x106c1ba400d8646 0x65c00681a7021a) (w 0x14c21f80f7002a 0x2c080832303d2 0x1152006c42b02ca 0x2c080800d081e)))) (q (q (q (w 0xd0c11d8188801b 0x36a006c015001a 0x5441ba40f7869e 0x14c0d68197054a) (w 0x69400580f708fe 0x36c08081c7002a 0x14c0a8410d801a 0x3dc23f810d06fe)) (q (w 0x71c06d81a5035a 0x540cb800b001a 0x3cc095400d8202 0x71c0d280da81e7) (w 0x54093847501ea 0x4aa07bc00d0202 0x57c095410d8906 0x71c07b80f28227))) (q (q (w 0xdba079c00d0202 0x5402981970832 0x2c23f81ad05ce 0x6941a780f3002a) (w 0x4560798101002a 0x3dc006811301b5 0xd0407b810d022a 0x54079811501b6)) (q (w 0xe2a006c00d0202 0xe2a00ac3990542 0x382079c395054a 0x3600682a7084a) (w 0x3de1bf82a506e9 0x34005801303d1 0x59c06d4013854e 0x32080c00d02d2)))))))) (q (q (q (q (q (q (q (w 0x36e06d808f811e 0x964210824d0169 0x6dc0ba8179004e 0x6f422082bf084e) (w 0x14c01980f7038e 0x3cc015847f02e2 0x73404781c701ea 0x4c06d81c50392)) (q (w 0x36080800d0016 0xf34150843d07cd 0x6241394013854e 0xa9c0f181e10016) (w 0x694070408f8476 0x6f40da40b5854e 0xbdc10d84270316 0x484236821102f2))) (q (q (w 0x340d081970026 0x72423540138086 0x45c08781fa81b7 0x36c23a801301ea) (w 0x4e15383ab016a 0x120a05ac2a7087a 0x4c04780b50392 0xb9c0704013854e)) (q (w 0x1242009c013047e 0x4c0e381a504be 0x131c148408f854e 0x3dc1aa83f501e6) (w 0x69407a81c9035a 0xa9c009802b038e 0x107c0f440b580a6 0x9840fc827b016a)))) (q (q (q (w 0x69407a81c90016 0xa9c009802b038e 0x49415283e4816b 0x65c00682ef05be) (w 0x125206dc1210026 0x5e40c882fb082a 0x8441e640e18242 0x36c07082a5045e)) (q (w 0xbec2018415016a 0x65c006819105fe 0x4c047802702f2 0x71c0d680f7003e) (w 0xf62013c013054e 0x23e00683c9054a 0xa941f482270901 0x69407a81c90016))) (q (q (w 0x9c153802b038e 0xb205ac013011e 0x724113828d04f2 0xac0e381a501ea) (w 0x4c0478027079e 0x79a009c0b5054e 0xcb2013c1cd00ea 0xa2c062402b882e)) (q (w 0x1d60b58202805b 0x7c08380710029 0x14c215804f0886 0x48416e8042802b) (w 0x5416184150292 0xcfc215802b02a6 0xcfa047c00b0026 0xa841cc40b585ba))))) (q (q (q (q (w 0x2d4021826d02de 0x73400a82bf084e 0x14c04781e5037a 0x4c19f842b0056) (w 0x2c01540158016 0xa9c029833f0026 0x10e1a3828c8057 0x714191816b091d)) (q (w 0x10c11283a6811f 0x110a047c08f0087 0x8941c9803308fa 0x10c0de81cd011e) (w 0xec01683888087 0x7340c2802f0066 0xe6a016c311037a 0x98c17a8403061e))) (q (q (w 0x7940a982370292 0x10c090825b038a 0x5401582a705ce 0xb40058013067e) (w 0xac15382e70086 0x2c009833f002a 0x6d41fd8240805b 0x53417684270662)) (q (w 0x5e409081ef01fa 0xe941758074811f 0xcfc00a82a7005a 0x10c016808f0026) (w 0xa9c173800b0056 0x2e0098015067e 0x2e005800d0741 0x7ca006c1790329)))) (q (q (q (w 0x17c220401381f6 0xae17e8194802b 0xe32016c00b0595 0x1224225404380b2) (w 0x6ac0b84075893e 0xae2047c16d0646 0x1c403a40b58016 0x3161f980dc80eb)) (q (w 0xedc06dc17903f9 0x3861dc80dd8766 0x7a2079c4590799 0x1641ca40f5839a) (w 0x3ee183847881ef 0xeea080c00b0699 0xf12083c3c7014a 0x1c40f4410d8076))) (q (q (w 0x6ac232410f839a 0x3f40064113834e 0x45623b83d2801b 0x284129829f03a9) (w 0x2bc0ce813b096e 0xa3c14981bd096e 0x45c07384b6822f 0xd6c0d1836e81cf)) (q (w 0x23404580af0752 0xeb4073821b096e 0x2c425b40af8746 0x5540a540af815e) (w 0xa64131803081cf 0x9640a041178536 0xea414e83ac8237 0x45e08b8485024f)))))) (q (q (q (q (q (w 0xb5c0c080d103b1 0x65c23b412b8662 0x45e04681168273 0x2be08b8111015d) (w 0x27613180b10139 0xd82018c1270061 0x2c6094838b00ae 0x44a039c00b00e5)) (q (w 0x1ec12b4113835a 0x45e03b81e680f7 0xeb414e808d0751 0x48407d83aa8253) (w 0xe9c01d84b30596 0x5140938217073a 0xc422d808d015e 0x1132018c09d011a))) (q (q (w 0x2b41e3409d85e2 0xec1de40af86e6 0x101c255804c81f7 0x50613a83d48277) (w 0x10b2083c107075d 0xfc022401d803a 0x11625e83d8807f 0x73401383330875)) (q (w 0x50e02b8384804f 0x39c0ff80070385 0xaec20a84930022 0xe22003c1550566) (w 0xbc019803b018e 0xe7c02c80e48023 0xb8400581cd070a 0x73400c80a1016a)))) (q (q (q (w 0x660ed81df038a 0x944003840d0789 0xe22003c04d0586 0x1292017c0330076) (w 0x1c1af40b58016 0xc8c01981190012 0x73c1c483bd0776 0x7740e281cd037a)) (q (w 0x1e05a801903b6 0x73405880090645 0x1c0e684388013 0xe9a003c0190012) (w 0x73c10b83a1030a 0x116c0174009837a 0x2600381cd0012 0x240a1808b06b5))) (q (q (w 0x4b2003c1cd000e 0xeac1ce817900aa 0x12cc22d836f070a 0x7340de8031095a) (w 0xcc2234009800e 0x117c0254019872e 0x6f400c81790022 0x1c00481590016)) (q (w 0x10d41b64011839a 0x6f4008801f0702 0x240058007039a 0xe02003c29902fa) (w 0x27a004c3b9003a 0xc9c22383af0036 0xa641dd838900b2 0x2c16582b5005e))))) (q (q (q (q (w 0xe7c02c84a48023 0x46008800b070a 0x6600582e50189 0x9da00ec25304a9) (w 0x24c0bc815708c6 0xe741d38103074a 0xeac1d082170736 0x4401881cf0532)) (q (w 0x10c412240118966 0x7e19882d70866 0x73c07080310059 0x85c15f8427056a) (w 0xe6a016c03b039e 0x541cf804b8062 0x12cc1b7802d0076 0xf4c02f8008802b))) (q (q (w 0x25c16a80930702 0x131415580098016 0x2da016c4b3002a 0x4401680d900ee) (w 0x7b2016c015012e 0xa4413f8217059a 0x36403b80ed0526 0x2203bc007039e)) (q (w 0xe0204bc4c50142 0x91400c809f8146 0x40400483310076 0x540e78217098a) (w 0x94c00880770966 0x11dc04f4019805a 0xb2c00482fd022a 0x6404b8283032e)))) (q (q (q (w 0x12cc01680770016 0x4414c8015098a 0x5c01f4009873a 0x56148817d04ba) (w 0x1c14c80d900ee 0x66008800900e2 0x1c400382990029 0x101a00ac0110012)) (q (w 0xad41e083cd00c6 0xb600582cb013a 0xfe1d8806306b9 0xeac01d80db074d) (w 0x109c1d08217098e 0x5400c81cf0202 0x63200ac4b30022 0x8aa00bc01702fe))) (q (q (w 0xb203bc13d042e 0x1ec1d4835b0206 0xa640888077051a 0x6b40f68019039e) (w 0x240388007002a 0x96c00b40198022 0x6b40f6801902d6 0x240388007002a)) (q (w 0x1e00a84230022 0x2e421c84c70181 0xc41c54007800e 0x2605380ad070e) (w 0xdb2008c0c30791 0x2140fa40098012 0x7bc1e04015810e 0x18c1b440178786))))))) (q (q (q (q (q (q (w 0x1d409b401987a2 0x1d41ab402d86c2 0xb6016805f00c6 0x23a03bc05f0705) (w 0x5740f3407b800e 0x4d4110408783d2 0x25e0108050811f 0x79a04ec031073d)) (q (w 0x704162409f839a 0xa8c1d140a1837e 0x1c1a940a38752 0x7c0de812c814f) (w 0x34404880bc803f 0x940bc801e8123 0x7e19d82bf0076 0x11e205ac1290015))) (q (q (w 0xabc19c812b041e 0x34c048842704d6 0xafc16b80bf0866 0x26c04c80850066) (w 0x2e417482c10562 0x10420580930082 0xcc22d839c8067 0x23408d83ab0116)) (q (w 0x2c05a80b3004a 0xe140e681168067 0xe72020c0070016 0x100c1b7835b08ba) (w 0x10409c845b05fe 0xeac04580250066 0x2d4059808d0236 0x12c00540338016)))) (q (q (q (w 0x10401983a68083 0xce005808d0146 0x1c10c80e908fd 0x2d404680a301d6) (w 0xe72019c0330016 0x14c22d839b003e 0xcc21183ab01da 0x7e0058031016a)) (q (w 0xd421982d308f1 0x29c10c83ab023a 0xe141cd839d0146 0x324018808d024e) (w 0x2c00f80d501b2 0x9840ab83a48067 0x1c01983a70536 0x28c09380a70756))) (q (q (w 0x10ca019c00b011a 0xcc19a82b7006a 0x32405383ab0126 0x28c06c8385024e) (w 0xe6c005801f011a 0x3541ce800b0062 0x10b4005c00b003e 0x56403d80b0803f)) (q (w 0x10c1e4403380f2 0xd9c03183cc806b 0x10e00582ca8083 0x12e031805f06ad) (w 0x75a03cc00b0641 0xb2c15a8321061e 0xdc04b40858016 0x23607983d0806f))))) (q (q (q (q (w 0x2461e284590781 0xeaa04bc0f90291 0x2c119409984ce 0x28e13283aa8137) (w 0xff2053c00b0469 0x2c16a40b38016 0x2de005832e816b 0xa5a05cc00b0571)) (q (w 0x2c16d40bd8016 0x2560058094817f 0x7da061c00b08dd 0x2c07140c58016) (w 0x34e0be83aa81a3 0x129206ac00b0625 0x2c18640db8016 0x38e005846081c3))) (q (q (w 0x64a072c00b0629 0x2c10a40e78016 0x2e00582c681d3 0x79a075c23f0225) (w 0x8241e240f3800e 0x40e100840081f3 0xd72049c0930169 0xbf423b40b580f6)) (q (w 0xe402641118086 0x2cc08480a10552 0x44401080230952 0xd72010c043056a) (w 0x1ac03483b10116 0x13602a83868073 0xdc401c83b5039a 0x15c05a83b48073)))) (q (q (q (w 0x3b202ac03900b6 0xb3c1d880d908a6 0xe402a8387039a 0x22c1d8403980a6) (w 0xdc202ac07b059e 0xa42026c055009a 0x1c1a280d9004e 0x18402f83b50762)) (q (w 0x14c02a8371009a 0xa402340278072 0x3cc07680070892 0x19406c8371076a) (w 0xe4029803f00ba 0xe1a014c02706ba 0x9c1ae802900ae 0x72c0b080f2804f))) (q (q (w 0xf72014c071010e 0x42c009403980fe 0xae01580428027 0x34a01fc0970295) (w 0x91c1b340478132 0x12c16c8374809b 0x66422280b68097 0x6c42344055833e)) (q (w 0xbcc17e814700af 0xf641f280450086 0x10c179803e808b 0x73c245403f82a6) (w 0x176003810e80b7 0x2c2030c1cf010d 0xdfa016c409005a 0x19c02f83e100da)))))) (q (q (q (q (q (w 0x661e880f70032 0x38a032c0670775 0x3f405b4069837a 0x1fe01d83ba80d7) (w 0xefa043c08b0985 0x37c049406580ca 0x1dc1ea408b81aa 0x418c801280ef)) (q (w 0x841854001827e 0x941cd4013891a 0x3c204401f803e 0x13a049c1d10043) (w 0x10c15a82230036 0x1c049801b803e 0x12403481ec803f 0x14c23d802b032e))) (q (q (w 0xae0bc804305fa 0x6a027c0310109 0x6e00f83a3010e 0x6a00fc45701b9) (w 0x6e07f8007800e 0x1fc01d810701c9 0x1a416e801e80d3 0xad40808427028a)) (q (w 0x53a00fc01b0086 0x1940bc827705ba 0x7e0808427003e 0x1c07f806900f1) (w 0x11e0238068810f 0x7c034c0a301a5 0x24e0c383ae803f 0xb4019817301e9)))) (q (q (q (w 0x1c00f808700a6 0x4e0378012803f 0xd2037c01b0109 0x1c008807d00ea) (w 0xd4007802c806b 0x7e003801f00de 0x6c06d8093078d 0x3e007835e8037)) (q (w 0x82c01380250115 0x19c00f806507f2 0x1ec1b940658036 0x7c105406f86be) (w 0x1bc01d808a803f 0x9c012805f00c6 0x6e00d8065003e 0x1e200fc0290095))) (q (q (w 0x94028405f80fe 0x2f4201809d004e 0x1a400d805f00fe 0x6600380188037) (w 0x14603b806d06d5 0x12a032c1cd00b5 0x1c029802900b6 0xefc00983c68097)) (q (w 0x4c4074401381b6 0xce40c080bb0426 0x32c06682af064a 0x5406880bf0656) (w 0xf9c1f581ef045a 0xf1c16e80bf0636 0x6c080831f01ca 0x1742338382802b))))) (q (q (q (q (w 0xa4c10d809b02a6 0x3240678399039a 0x2e419480d1078e 0x541f78043056a) (w 0x1d41bd40158026 0x4ea02dc0070722 0xad4034c00700ea 0x2bc072406f8086)) (q (w 0x39a037c01300de 0x7cc04182710006 0xe0f780fd018a 0x59421b810501e1) (w 0x734168800306ee 0xc6c1be836d055a 0x1a4003805b017e 0x2ac00d8043056a))) (q (q (w 0x33c00980a5015a 0x90a001c0cd0196 0xc072405b800e 0x34403782dd002a) (w 0x29c044808e8007 0x80405480ab0462 0x2e419480e500d3 0xf0400a8003078a)) (q (w 0x128a037c20d0036 0x2a40558231043e 0x39405c8329014a 0x5c0818091000a) (w 0xf14068806f0786 0xc6c00180150782 0xdea00bc01b017e 0x1be056837f00d2)))) (q (q (q (w 0x1d60758071013d 0x3e203bc0070722 0x1bc03b807500d2 0x33c0728007041a) (w 0x5406880b90652 0x5c009801b0006 0xa54077801c80d3 0x2040e6821b043a)) (q (w 0xdfc1bd80090462 0x14250400986fa 0x7bc08182ad08b2 0xc6c07c83490726) (w 0x1605580a5017e 0x7603d803b0099 0x434014804501c5 0x65c00e8133000e))) (q (q (w 0x1c402e81e702a6 0x2ac0048005039a 0xad405c8329015a 0x32c06780c90086) (w 0x3440728007019a 0x54009801700d2 0x11c02f801b0006 0x8c02a400380f2)) (q (w 0x30c07e8037001a 0x1602182fd056a 0xe4002802100f9 0x2600181410036) (w 0xbc23b8197013d 0x10c17e80530092 0x60c01f400d800e 0x38c01b80c30056))))))))) (q (q (q (q (w 0xad41f383db01fa 0x1b425840138086 0x1640208391002b 0x1c00d80030012) (w 0x240068013000a 0x66a006c01b0006 0x24006801100f6 0x18c007400d8006)) (q (w 0x4600680030076 0x14c030804b02b5 0x3400880e3037a 0xe8a004c0090006) (w 0x3bc04a400d80ce 0x3840dc8177023e 0x10c18380b9067a 0x461648337062e))) (q (q (w 0x4bc03580ef00ad 0xbf417983170022 0x1aa008c0fd0086 0x440f840138242) (w 0x54c05340118026 0x360068002802f 0xcc00d80150081 0x56003800d0006)) (q (w 0x34019806300a1 0x65200ec0070006 0x8607e806b0366 0xec010800f01f5) (w 0xbf400a80630092 0x12d2007c0030086 0x39c09180230002 0xc6c02182f30026)))) (q (q (q (w 0xd2000c17b017e 0x6e408e800108e6 0x7ac0de819701c2 0x14c016817300b6) (w 0x1c02183070066 0x73400b81e88003 0x64003820100a6 0x405c83290066)) (q (w 0x3400a801d001e 0x2600d80030012 0x3600380730795 0x341d880250015) (w 0x36004801b00fe 0xf4404682010021 0x1405f80010636 0x341e683d500fe))) (q (q (w 0xc00481250792 0x7c01940018036 0x1c001800d0002 0x4019805300ca) (w 0x1212000c003001a 0xec0054003800e 0x9c002c39d004a 0xc0008031009e)) (q (w 0x9a001c0850003 0x600180050002 0x35c00040038182 0x60638000800b) (w 0xc00080050079 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2429330 : (runProg 5 (evenMask 217) (s2429330,get4 s2429330 0) p2429330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90) u114 114)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u87 := (R u81 (R Z3982 u23 23) 81)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u88 := (R (R (R u87 (R (R Z1177 u83 83) u85 85) 87) u95 95) u119 119)
  have u71 := (R (R (R u87 (R (R Z1181 u83 83) u85 85) 87) u95 95) u119 119)
  have u24 := (R u88 Z1182 88)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s2429330 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2652,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z3118 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1778,Z3735,Z1778,Z1778⟩,⟨(R u34 Z2125 34),Z3937,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z2778 u50 50) u62 62),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1394,(R u63 Z3271 63),Z1394,Z1394⟩,⟨(R u45 Z1866 45),Z3806,(R u45 Z1866 45),(R u45 Z1866 45)⟩,⟨(R u43 Z2233 43),(R u81 Z3994 81),(R u43 Z2233 43),(R u43 Z2233 43)⟩⟩,⟨⟨Z671,(R (R Z2933 u59 59) u61 61),Z671,Z671⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3463,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3861,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨(R u45 Z2331 45),Z4059,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u15 Z784 15),(R u127 Z3049 127),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R (R Z1627 u24 24) u31 31),Z3614,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨Z2042,Z3903,Z2042,Z2042⟩,⟨Z2472,Z4137,Z2472,Z2472⟩⟩⟩,⟨⟨⟨Z185,(R (R Z2697 u84 84) u114 114),Z185,Z185⟩,⟨(R u18 Z1094 18),(R u126 Z3221 126),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u34 Z1800 34),Z3741,(R u34 Z1800 34),(R u34 Z1800 34)⟩,⟨(R u98 Z2154 98),Z3945,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨Z607,(R u126 Z2793 126),Z607,Z607⟩,⟨Z1407,Z3317,Z1407,Z1407⟩,⟨(R (R (R Z1900 u69 69) u97 97) u109 109),Z3826,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z1900 u69 69) u97 97) u109 109)⟩,⟨Z2266,(R u81 Z4010 81),Z2266,Z2266⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z2959 u113 113) u125 125),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1500,Z3489,Z1500,Z1500⟩,⟨(R (R (R Z1982 u7 7) u47 47) u55 55),Z3880,(R (R (R Z1982 u7 7) u47 47) u55 55),(R (R (R Z1982 u7 7) u47 47) u55 55)⟩,⟨(R u126 Z2369 126),Z4067,(R u126 Z2369 126),(R u126 Z2369 126)⟩⟩,⟨⟨Z795,(R u127 Z3062 127),Z795,Z795⟩,⟨(R u88 Z1646 88),Z3639,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2047,Z3914,Z2047,Z2047⟩,⟨(R Z2485 u128 128),Z4158,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z378 u7 7) u24 24),(R (R Z2721 u55 55) u61 61),(R (R Z378 u7 7) u24 24),(R (R Z378 u7 7) u24 24)⟩,⟨Z1242,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1242,Z1242⟩,⟨(R u98 Z1828 98),Z3762,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R (R (R u43 Z2193 43) u47 47) u59 59),Z3955,(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R (R u43 Z2193 43) u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2881 u24 24) u55 55),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,Z3333,Z1427,Z1427⟩,⟨(R u34 Z1911 34),Z3835,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨(R u45 Z2281 45),Z4035,(R u45 Z2281 45),(R u45 Z2281 45)⟩⟩,⟨⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R Z2964 u89 89) u113 113) u125 125),(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨Z1506,Z3500,Z1506,Z1506⟩,⟨(R Z2005 u119 119),Z3884,(R Z2005 u119 119),(R Z2005 u119 119)⟩,⟨(R (R (R Z2430 u79 79) u107 107) u109 109),Z4075,(R (R (R Z2430 u79 79) u107 107) u109 109),(R (R (R Z2430 u79 79) u107 107) u109 109)⟩⟩,⟨⟨Z816,Z3091,Z816,Z816⟩,⟨(R u98 Z1735 98),Z3684,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2055,Z3923,Z2055,Z2055⟩,⟨(R (R (R Z2513 u17 17) u33 33) u50 50),Z4165,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u73 73) u90 90),(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),(R (R (R Z510 u66 66) u73 73) u90 90),(R (R (R Z510 u66 66) u73 73) u90 90)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z3258 127),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1841 98),Z3774,(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨(R u43 Z2226 43),Z3959,(R u43 Z2226 43),(R u43 Z2226 43)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R u88 Z2898 88),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1447,Z3341,Z1447,Z1447⟩,⟨(R u98 Z1936 98),Z3849,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨(R (R (R u45 Z2300 45) u47 47) u61 61),Z4047,(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R (R u45 Z2300 45) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z780 15),(R u126 Z2992 126),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u126 Z1542 126),Z3593,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2028,Z3896,Z2028,Z2028⟩,⟨(R Z2460 u47 47),Z4110,(R Z2460 u47 47),(R Z2460 u47 47)⟩⟩,⟨⟨Z820,Z3100,Z820,Z820⟩,⟨(R u43 Z1751 43),Z3719,(R u43 Z1751 43),(R u43 Z1751 43)⟩,⟨(R u45 (R u43 Z2076 43) 45),Z3931,(R u45 (R u43 Z2076 43) 45),(R u45 (R u43 Z2076 43) 45)⟩,(R (R (R Z2642 u83 83) u113 113) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2678,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z938 u17 17) u23 23),(R Z3120 u128 128),(R (R Z938 u17 17) u23 23),(R (R Z938 u17 17) u23 23)⟩,⟨(R (R (R Z1794 u67 67) u97 97) u107 107),Z3737,(R (R (R Z1794 u67 67) u97 97) u107 107),(R (R (R Z1794 u67 67) u97 97) u107 107)⟩,⟨(R u34 Z2128 34),Z3938,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z2779 u50 50) u62 62),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1400,(R u63 Z3272 63),Z1400,Z1400⟩,⟨(R u45 Z1867 45),Z3813,(R u45 Z1867 45),(R u45 Z1867 45)⟩,⟨Z2242,(R u81 Z4000 81),Z2242,Z2242⟩⟩,⟨⟨Z694,(R (R Z2934 u59 59) u61 61),Z694,Z694⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z3464,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨Z1955,Z3866,Z1955,Z1955⟩,⟨(R u45 Z2333 45),Z4060,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u15 Z785 15),(R u127 Z3051 127),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R (R Z1630 u24 24) u31 31),Z3619,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2043,Z3906,Z2043,Z2043⟩,⟨Z2479,Z4139,Z2479,Z2479⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R (R Z2699 u84 84) u114 114),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R u88 (R u87 Z1216 87) 88),(R u126 Z3223 126),(R u88 (R u87 Z1216 87) 88),(R u88 (R u87 Z1216 87) 88)⟩,⟨(R u34 Z1811 34),Z3756,(R u34 Z1811 34),(R u34 Z1811 34)⟩,⟨(R u98 Z2157 98),Z3946,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z615,(R (R Z2802 u86 86) u114 114),Z615,Z615⟩,⟨Z1412,Z3318,Z1412,Z1412⟩,⟨(R (R (R Z1903 u69 69) u97 97) u109 109),Z3829,(R (R (R Z1903 u69 69) u97 97) u109 109),(R (R (R Z1903 u69 69) u97 97) u109 109)⟩,⟨Z2267,(R u81 Z4012 81),Z2267,Z2267⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R Z2960 u89 89) u113 113) u125 125),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1501,Z3491,Z1501,Z1501⟩,⟨(R (R (R Z1983 u7 7) u47 47) u55 55),Z3881,(R (R (R Z1983 u7 7) u47 47) u55 55),(R (R (R Z1983 u7 7) u47 47) u55 55)⟩,⟨Z2370,Z4070,Z2370,Z2370⟩⟩,⟨⟨Z796,Z3071,Z796,Z796⟩,⟨(R u88 Z1649 88),Z3641,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2051,Z3916,Z2051,Z2051⟩,⟨(R Z2486 u128 128),Z4160,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩⟩,⟨⟨⟨(R u88 (R u71 Z387 71) 88),(R (R Z2722 u55 55) u61 61),(R u88 (R u71 Z387 71) 88),(R u88 (R u71 Z387 71) 88)⟩,⟨Z1248,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1248,Z1248⟩,⟨(R u98 Z1829 98),Z3763,(R u98 Z1829 98),(R u98 Z1829 98)⟩,⟨(R (R (R u43 Z2195 43) u47 47) u59 59),Z3956,(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R (R u43 Z2195 43) u47 47) u59 59)⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R (R Z2883 u24 24) u55 55),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1439,Z3335,Z1439,Z1439⟩,⟨(R u34 Z1916 34),Z3837,(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨(R u45 Z2294 45),Z4038,(R u45 Z2294 45),(R u45 Z2294 45)⟩⟩,⟨⟨Z777,Z2965,Z777,Z777⟩,⟨Z1508,Z3575,Z1508,Z1508⟩,⟨Z2011,Z3885,Z2011,Z2011⟩,⟨Z2435,Z4076,Z2435,Z2435⟩⟩,⟨⟨Z817,(R Z3092 u59 59),Z817,Z817⟩,⟨(R u98 Z1739 98),Z3686,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2057,Z3924,Z2057,Z2057⟩,(R (R Z2615 u55 55) u59 59)⟩⟩,⟨⟨⟨Z512,Z2753,Z512,Z512⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1850,Z3787,Z1850,Z1850⟩,⟨(R u43 Z2229 43),(R u81 Z3984 81),(R u43 Z2229 43),(R u43 Z2229 43)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R u88 Z2901 88),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1452,Z3395,Z1452,Z1452⟩,⟨(R u98 Z1937 98),Z3854,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R (R (R u45 Z2302 45) u47 47) u61 61),Z4050,(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R (R u45 Z2302 45) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z781 15),(R u126 Z3003 126),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3595,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2031,(R u81 Z3899 81),Z2031,Z2031⟩,⟨Z2462,Z4112,Z2462,Z2462⟩⟩,⟨⟨Z821,Z3111,Z821,Z821⟩,⟨(R u43 Z1754 43),Z3721,(R u43 Z1754 43),(R u43 Z1754 43)⟩,⟨(R u45 (R u43 Z2077 43) 45),Z3934,(R u45 (R u43 Z2077 43) 45),(R u45 (R u43 Z2077 43) 45)⟩,(R (R (R Z2643 u83 83) u113 113) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2679,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z972 18),(R Z3123 u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1796 u67 67) u97 97) u107 107),Z3738,(R (R (R Z1796 u67 67) u97 97) u107 107),(R (R (R Z1796 u67 67) u97 97) u107 107)⟩,⟨(R u34 Z2134 34),(R u81 Z3942 81),(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R u126 Z2781 126),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1401,(R u63 Z3273 63),Z1401,Z1401⟩,⟨(R u45 Z1872 45),Z3817,(R u45 Z1872 45),(R u45 Z1872 45)⟩,⟨Z2261,(R u81 Z4006 81),Z2261,Z2261⟩⟩,⟨⟨Z720,(R (R Z2935 u59 59) u61 61),Z720,Z720⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),Z3465,(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨Z1958,Z3868,Z1958,Z1958⟩,⟨(R u126 Z2367 126),Z4061,(R u126 Z2367 126),(R u126 Z2367 126)⟩⟩,⟨⟨(R u15 Z786 15),(R u127 Z3055 127),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R (R Z1631 u24 24) u31 31),Z3620,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨Z2045,Z3909,Z2045,Z2045⟩,⟨(R Z2482 u128 128),Z4154,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z2700,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u88 (R u87 Z1217 87) 88),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨(R u98 Z1826 98),Z3758,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2166,Z3949,Z2166,Z2166⟩⟩,⟨⟨Z617,Z2859,Z617,Z617⟩,⟨Z1413,Z3327,Z1413,Z1413⟩,⟨(R u34 Z1906 34),Z3830,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2268,(R u81 Z4014 81),Z2268,Z2268⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R (R Z2961 u89 89) u125 125),(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47)⟩,⟨Z1502,Z3495,Z1502,Z1502⟩,⟨(R (R (R Z1984 u7 7) u47 47) u55 55),Z3882,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R (R Z1984 u7 7) u47 47) u55 55)⟩,⟨(R u126 Z2371 126),Z4073,(R u126 Z2371 126),(R u126 Z2371 126)⟩⟩,⟨⟨Z814,Z3086,Z814,Z814⟩,⟨(R (R Z1655 u95 95) u128 128),Z3682,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2052,Z3918,Z2052,Z2052⟩,⟨(R Z2487 u128 128),Z4162,(R Z2487 u128 128),(R Z2487 u128 128)⟩⟩⟩,⟨⟨⟨Z459,(R (R Z2726 u55 55) u61 61),Z459,Z459⟩,⟨(R u18 Z1303 18),(R (R u126 Z3229 126) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1836 98),Z3771,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R (R (R u43 Z2196 43) u47 47) u59 59),Z3957,(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z2884 u24 24) u55 55),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3337,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u34 Z1917 34),Z3841,(R u34 Z1917 34),(R u34 Z1917 34)⟩,⟨(R (R (R u45 Z2297 45) u47 47) u61 61),Z4041,(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R (R u45 Z2297 45) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z778 15),(R (R Z2990 u50 50) u62 62),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u126 Z1530 126),Z3579,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2021,Z3886,Z2021,Z2021⟩,⟨(R Z2458 u47 47),Z4077,(R Z2458 u47 47),(R Z2458 u47 47)⟩⟩,⟨⟨Z818,(R Z3094 u59 59),Z818,Z818⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3688,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2064,Z3925,Z2064,Z2064⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z2756,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u95 95),(R u63 Z3269 63),(R (R (R Z1389 u83 83) u89 89) u95 95),(R (R (R Z1389 u83 83) u89 89) u95 95)⟩,⟨Z1852,Z3789,Z1852,Z1852⟩,⟨(R u43 Z2230 43),(R u81 Z3986 81),(R u43 Z2230 43),(R u43 Z2230 43)⟩⟩,⟨⟨(R (R (R (R Z666 u69 69) u73 73) u79 79) u109 109),(R (R Z2906 u119 119) u128 128),(R (R (R (R Z666 u69 69) u73 73) u79 79) u109 109),(R (R (R (R Z666 u69 69) u73 73) u79 79) u109 109)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3458,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1943 98),Z3858,(R u98 Z1943 98),(R u98 Z1943 98)⟩,⟨Z2329,Z4053,Z2329,Z2329⟩⟩,⟨⟨(R u15 Z782 15),(R (R Z3015 u90 90) u114 114),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1606,Z3596,Z1606,Z1606⟩,⟨Z2039,Z3901,Z2039,Z2039⟩,⟨Z2463,Z4135,Z2463,Z2463⟩⟩,⟨⟨Z822,Z3112,Z822,Z822⟩,⟨(R u43 Z1763 43),Z3722,(R u43 Z1763 43),(R u43 Z1763 43)⟩,⟨(R (R (R (R Z2112 u73 73) u97 97) u107 107) u109 109),Z3935,(R (R (R (R Z2112 u73 73) u97 97) u107 107) u109 109),(R (R (R (R Z2112 u73 73) u97 97) u107 107) u109 109)⟩,(R (R (R Z2646 u83 83) u113 113) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2690,Z141,Z141⟩,⟨(R u18 Z985 18),(R u126 Z3220 126),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R (R Z1798 u67 67) u97 97) u107 107),Z3739,(R (R (R Z1798 u67 67) u97 97) u107 107),(R (R (R Z1798 u67 67) u97 97) u107 107)⟩,⟨(R u98 Z2151 98),Z3944,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z568,(R u126 Z2787 126),Z568,Z568⟩,⟨Z1404,(R u63 Z3274 63),Z1404,Z1404⟩,⟨Z1881,Z3823,Z1881,Z1881⟩,⟨Z2262,(R u81 Z4008 81),Z2262,Z2262⟩⟩,⟨⟨Z723,(R (R Z2938 u59 59) u61 61),Z723,Z723⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3467,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3875,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,⟨Z2368,Z4063,Z2368,Z2368⟩⟩,⟨⟨(R u15 Z787 15),(R u127 Z3057 127),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u88 Z1643 88),Z3632,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2046,Z3912,Z2046,Z2046⟩,⟨(R Z2484 u128 128),Z4156,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩⟩,⟨⟨⟨(R u87 (R u71 Z336 71) 87),Z2719,(R u87 (R u71 Z336 71) 87),(R u87 (R u71 Z336 71) 87)⟩,⟨(R u88 (R u87 Z1218 87) 88),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨(R u98 Z1827 98),Z3760,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R (R (R u43 Z2191 43) u47 47) u59 59),Z3952,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R (R u43 Z2191 43) u47 47) u59 59)⟩⟩,⟨⟨Z618,Z2873,Z618,Z618⟩,⟨Z1426,Z3328,Z1426,Z1426⟩,⟨(R u34 Z1910 34),Z3831,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨(R Z2273 u107 107),Z4034,(R Z2273 u107 107),(R Z2273 u107 107)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R (R (R Z2963 u89 89) u113 113) u125 125),(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47)⟩,⟨Z1503,Z3496,Z1503,Z1503⟩,⟨(R u71 Z1988 71),Z3883,(R u71 Z1988 71),(R u71 Z1988 71)⟩,⟨(R u127 Z2416 127),Z4074,(R u127 Z2416 127),(R u127 Z2416 127)⟩⟩,⟨⟨Z815,Z3088,Z815,Z815⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3683,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2054,(R u81 Z3921 81),Z2054,Z2054⟩,⟨Z2499,Z4163,Z2499,Z2499⟩⟩⟩,⟨⟨⟨Z498,(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),Z498,Z498⟩,⟨Z1341,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1341,Z1341⟩,⟨(R u98 Z1839 98),Z3773,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2223,Z3958,Z2223,Z2223⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z2897,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3339,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z1932 98),Z3847,(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨(R (R (R u45 Z2299 45) u47 47) u61 61),Z4045,(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R (R u45 Z2299 45) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z779 15),(R (R Z2991 u50 50) u62 62),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u126 Z1536 126),Z3591,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2025,Z3895,Z2025,Z2025⟩,⟨(R Z2459 u47 47),Z4105,(R Z2459 u47 47),(R Z2459 u47 47)⟩⟩,⟨⟨Z819,(R Z3096 u59 59),Z819,Z819⟩,⟨Z1746,Z3718,Z1746,Z1746⟩,⟨(R u45 (R u43 Z2065 43) 45),Z3928,(R u45 (R u43 Z2065 43) 45),(R u45 (R u43 Z2065 43) 45)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u43 (R u15 Z519 15) 43),Z2757,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u95 95),(R u63 Z3270 63),(R (R (R Z1393 u83 83) u89 89) u95 95),(R (R (R Z1393 u83 83) u89 89) u95 95)⟩,⟨(R u45 Z1854 45),Z3803,(R u45 Z1854 45),(R u45 Z1854 45)⟩,⟨(R u43 Z2231 43),(R u81 Z3988 81),(R u43 Z2231 43),(R u43 Z2231 43)⟩⟩,⟨⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109),Z2912,(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109),(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3462,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u98 Z1944 98),Z3860,(R u98 Z1944 98),(R u98 Z1944 98)⟩,⟨(R u45 Z2330 45),Z4056,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u15 Z783 15),(R u127 Z3045 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1618,Z3613,Z1618,Z1618⟩,⟨Z2040,Z3902,Z2040,Z2040⟩,⟨Z2465,Z4136,Z2465,Z2465⟩⟩,⟨⟨(R Z825 u79 79),Z3113,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u43 Z1764 43),Z3724,(R u43 Z1764 43),(R u43 Z1764 43)⟩,⟨(R (R (R (R Z2116 u73 73) u97 97) u107 107) u109 109),Z3936,(R (R (R (R Z2116 u73 73) u97 97) u107 107) u109 109),(R (R (R (R Z2116 u73 73) u97 97) u107 107) u109 109)⟩,Z2647⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2429330 ok2429330)
