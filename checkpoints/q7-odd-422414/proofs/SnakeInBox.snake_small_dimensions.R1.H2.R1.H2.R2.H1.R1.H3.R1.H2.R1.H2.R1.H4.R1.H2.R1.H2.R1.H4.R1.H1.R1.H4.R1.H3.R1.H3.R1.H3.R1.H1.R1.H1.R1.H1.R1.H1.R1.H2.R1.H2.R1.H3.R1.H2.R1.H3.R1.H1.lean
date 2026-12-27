import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 1384489) (lf 1695823) (lf 203416228479026)) (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688294) (lf 6241820693) (lf 3162391)) (node (lf 99516339626131) (lf 16711606453) (lf 9150593986187843240136) (lf 3162439)) (node (lf 121506572181645) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3424633))) (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 936862535504150670) (lf 13872528070710125199448)) (node (node (lf 113809185431691) (lf 15704391786) (lf 113809185431691) (lf 113809185431691)) (lf 91882494582086001678942224) (lf 48934106488855) (lf 3309861)) (node (lf 5838659591) (lf 1414163272303001642) (lf 6510321741) (lf 3473751)) (node (lf 88521156264080) (lf 7047028807) (lf 66528037642281) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 62128917192721) (lf 137454792966332)) (node (lf 114909770817679) (lf 92484965266054652776169490) (lf 1777753) (lf 3211569)) (node (lf 1261056275853246472) (lf 103916399665309) (lf 1843297) (lf 3514795)) (node (lf 10773348927599370633250) (lf 1663051) (lf 1630362445917274154) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 14362001475) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 696403) (lf 3293443)) (node (lf 5570224147) (lf 1548469) (lf 123709622509781) (lf 3522875)) (node (lf 3959644179) (lf 811075) (lf 1013431976446263456) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 15906480301) (lf 102265050841116)))) (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 43435743043599) (lf 66528305913909)) (node (node (lf 3154255887) (lf 15033213024) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 16443416787) (lf 3391773)) (node (lf 954862087250813074) (lf 16711590041) (lf 9150593986187843141784) (lf 3195211)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 127558852821190) (lf 3219847))) (node (node (node (lf 9597689991) (lf 113261375242286) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 1712209) (lf 16712016089)) (node (lf 113811198697611) (lf 97318457409680) (lf 1540279456911376406) (lf 3260711)) (node (lf 118207768879251) (lf 103916399648939) (lf 15101305045) (lf 3359067)) (node (lf 319523) (lf 7047159881) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 12214730806) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 123709085573325) (lf 2048222)) (node (lf 6493974569610265067656) (lf 819754100241744018) (lf 53332287348809) (lf 3309875)) (node (lf 14563877013) (lf 12685107357) (lf 1585337444088905808) (lf 3342691)) (node (lf 1417385) (lf 5302214667) (lf 1126029664987136202) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 118211795902611) (lf 3449251)) (node (lf 10403094675) (lf 16443154581) (lf 136904298930391) (lf 3375425)) (node (lf 85772310036618) (lf 1679561) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 96218610196615) (lf 5436448781) (lf 62129722499121) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 827427) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 1504245711217672206) (lf 16443416757)) (node (node (lf 5301723147) (lf 136354475212896) (lf 5301723147) (lf 5301723147)) (lf 62125695688745) (lf 14564368533) (lf 3440927)) (node (lf 47830433718291) (lf 136351657132184) (lf 6241738779) (lf 3490127)) (node (lf 19193348118) (lf 127007486173319) (lf 127008761233574) (lf 3408255))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 62127843434569) (lf 16846250171)) (node (lf 927837190347636870) (lf 32439284441139) (lf 119311441748119) (lf 3309867)) (node (lf 118209782145171) (lf 1126003273486385306) (lf 15101304989) (lf 3490139)) (node (lf 1368227) (lf 15638012103) (lf 136355080093896) (lf 9664503824))) (node (node (node (lf 900812294652502150) (lf 117660227125306) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 123709085573265) (lf 8657969249)) (node (lf 7674638256168252850312) (lf 7852171315) (lf 48934106505241) (lf 3424567)) (node (lf 3959660571) (lf 21475328048) (lf 123710025212065) (lf 3211625)) (node (lf 1368103) (lf 129206509478091) (lf 1126029114627145898) (lf 126454038577176))) (node (node (node (lf 7453250302387237781643) (lf 123159127523406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189316623) (lf 1744981) (lf 3383707)) (node (lf 12013723795) (lf 170427993702422) (lf 136903762043033) (lf 3522881)) (node (lf 1286173) (lf 1630279) (lf 860261) (lf 3424627)) (node (lf 100617059360903) (lf 15906480331) (lf 13577380161132188794928) (lf 10469900316)))) (node (node (node (node (lf 1006706695) (lf 15704809578) (lf 1006706695) (lf 1006706695)) (lf 1384585) (lf 113813078204559) (lf 13872528070710125199448)) (node (node (lf 43433863536647) (lf 16643981413) (lf 43433863536647) (lf 43433863536647)) (lf 7583703085) (lf 9003002018649834406036) (lf 3178789)) (node (lf 47832447000599) (lf 33539064487979) (lf 190221686226970) (lf 3244369)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 62129454243881) (lf 3539327))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 62128917192781) (lf 16443482301)) (node (lf 79724190736521) (lf 32439284424723) (lf 999917878962176150) (lf 3457327)) (node (lf 963870385950048390) (lf 4094124077) (lf 15101321431) (lf 3318163)) (node (lf 434211) (lf 14027399305) (lf 59930565173323) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 941365585509941392) (lf 3187075)) (node (lf 1812111379) (lf 1482931) (lf 66526963769417) (lf 3391803)) (node (lf 221203) (lf 21475885104) (lf 123709890961569) (lf 3391851)) (node (lf 30239724199943) (lf 113263389532298) (lf 13429720636300764741676) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 13825343566) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 6241853525) (lf 3244303)) (node (lf 14161436819) (lf 12282388631) (lf 136904298930377) (lf 3227973)) (node (lf 86322065875085) (lf 56630687948871) (lf 57731273482311) (lf 3309941)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 6644457523) (lf 12214255651))))) (node (node (node (node (node (lf 548875) (lf 1335363) (lf 548875) (lf 548875)) (lf 3288670247) (lf 44535523139655) (lf 2007157)) (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 96768768688270) (lf 7852433429) (lf 3211543)) (node (lf 99516339658901) (lf 12282306713) (lf 8265118743802991411352) (lf 3211591)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3449251))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 999913480378728590) (lf 136905641238745)) (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 47834326425623) (lf 3326245)) (node (lf 5838921751) (lf 1414163272303001626) (lf 6510321693) (lf 3490135)) (node (lf 123156108116120) (lf 5973352521) (lf 108807456308923179341512744) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 8633859947400709554314) (lf 101553310987325458780586000) (lf 134156258083004)) (node (lf 114910844559503) (lf 102816619602099) (lf 53332287348821) (lf 3162419)) (node (lf 10268893333) (lf 12685107381) (lf 53332555800657) (lf 3539297)) (node (lf 1384611) (lf 5302231115) (lf 1630361895557480490) (lf 100065759117336))) (node (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 712787) (lf 3326211)) (node (lf 3422773267) (lf 1482901) (lf 136903762043093) (lf 3277117)) (node (lf 3959644171) (lf 827465) (lf 1013430876934635680) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 130307833036972) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 1504246261309063238) (lf 13724918087123332661300)) (node (node (lf 5301739535) (lf 126458870415456) (lf 5301739535) (lf 5301739535)) (lf 3288719405) (lf 14295916693) (lf 3490077)) (node (lf 954862087519248530) (lf 16711491737) (lf 9150593986187708924056) (lf 3342667)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 127558852821158) (lf 3416479))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 53331750412365) (lf 136905574121688)) (node (lf 113811198697607) (lf 97318457376912) (lf 1540278906820018198) (lf 3309863)) (node (lf 100615582834823) (lf 846779546229620890) (lf 123709890928797) (lf 3391835)) (node (lf 352291) (lf 7047028745) (lf 136904835915945) (lf 113259361976336))) (node (node (node (lf 110512261177481) (lf 136351656640566) (lf 110512261177481) (lf 110512261177481)) (lf 4094009387) (lf 114912858316945) (lf 8658034801)) (node (lf 7674566190327676371080) (lf 837768498751226002) (lf 66526963769431) (lf 3391797)) (node (lf 10805780617) (lf 12685058205) (lf 1585337444088873040) (lf 3424615)) (node (lf 1482921) (lf 58829174300683) (lf 1126029664987136170) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 917571) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 14363033811) (lf 3482023)) (node (lf 12013707411) (lf 1499191) (lf 123709622509721) (lf 3440961)) (node (lf 102265051635858) (lf 1745097) (lf 15436898466) (lf 3482023)) (node (lf 127005338443943) (lf 7315628109) (lf 62129454063665) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 1450153) (lf 114912858300615) (lf 136355885252788)) (node (node (lf 43433863536651) (lf 15435874405) (lf 43433863536651) (lf 43433863536651)) (lf 3288719377) (lf 16443482325) (lf 3473695)) (node (lf 1677910023) (lf 136351657033880) (lf 5570650139) (lf 3539279)) (node (lf 19193348110) (lf 127008023044231) (lf 1908841) (lf 3441023))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 62128917192783) (lf 16846332125)) (node (lf 1187857) (lf 3691421747) (lf 119311441649815) (lf 3359023)) (node (lf 118209782145159) (lf 1126002723126591642) (lf 14832803997) (lf 3539291)) (node (lf 1400995) (lf 13490512009) (lf 128108541313192) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 123709085556881) (lf 1056881)) (node (lf 7674638256168252833928) (lf 4094074901) (lf 66526426882073) (lf 3506487)) (node (lf 237595) (lf 175930450870320) (lf 123710025179345) (lf 3228009)) (node (lf 30239724216359) (lf 113813212455051) (lf 1941613) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 13825253454) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 5973385299) (lf 3260681)) (node (lf 14161207443) (lf 170427993604118) (lf 136904298930389) (lf 3547567)) (node (lf 10478164998020038606868) (lf 47834058006599) (lf 893029) (lf 3473779)) (node (lf 127005875364007) (lf 13758980237) (lf 13577380161131920359472) (lf 136349911810076)))) (node (node (node (node (lf 4764803079) (lf 917539) (lf 4764803079) (lf 4764803079)) (lf 1908905) (lf 122609439694991) (lf 1693423836756607080)) (node (node (lf 5301985295) (lf 128658296356966) (lf 5301985295) (lf 5301985295)) (lf 3288670225) (lf 1761367) (lf 3195173)) (node (lf 3691175955) (lf 33539064487963) (lf 190221015138330) (lf 3359063)) (node (lf 123705863938201) (lf 1646665) (lf 66527500755017) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082649227) (lf 53331750395921) (lf 137455329968348)) (node (lf 97316511015053) (lf 3959873587) (lf 972895731106496662) (lf 3506479)) (node (lf 1253401) (lf 4094124061) (lf 15101321423) (lf 3375457)) (node (lf 827433) (lf 15638143177) (lf 58830516477995) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 12483166266) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 1008921229187940496) (lf 3195139)) (node (lf 5570207763) (lf 12685058227) (lf 53332287234073) (lf 3440955)) (node (lf 3959644171) (lf 581699) (lf 1013431976714764496) (lf 3441003)) (node (lf 56628540203047) (lf 128656552321162) (lf 13429734148748914294828) (lf 10940022812))) (node (node (node (lf 112711552868493) (lf 136353267253326) (lf 112711552868493) (lf 112711552868493)) (lf 97318524477583) (lf 7852466261) (lf 3457297)) (node (lf 46732801122323) (lf 12282290327) (lf 123709622395033) (lf 3260741)) (node (lf 121506572230805) (lf 47834057990151) (lf 57731273482279) (lf 3342709)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 203417436569682) (lf 12215148598))))) (node (node (node (node (node (lf 548883) (lf 13825064995) (lf 548883) (lf 548883)) (lf 7046766631) (lf 44535523139599) (lf 8121131093)) (node (node (lf 1140973579) (lf 14362214486) (lf 1140973579) (lf 1140973579)) (lf 96768768655502) (lf 14564368595) (lf 3424537)) (node (lf 117108525703317) (lf 16711606441) (lf 9150593986187843240088) (lf 3342663)) (node (lf 8117288054694580748428) (lf 98531217821732469624815622) (lf 1612345298024710182) (lf 3539321))) (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 999913480378695822) (lf 16712114409)) (node (node (lf 113809185431687) (lf 16643981424) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 1540279456911474758) (lf 3162407)) (node (lf 84023517546404981246148614) (lf 1414163272302936090) (lf 6241820701) (lf 3539287)) (node (lf 123156108116112) (lf 7047094345) (lf 108807751456828358694338600) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 126456051843126) (lf 110511187370119) (lf 110511187370119)) (lf 8633913990596238000266) (lf 101553901283135817486237712) (lf 3129472)) (node (lf 114909770817677) (lf 102816485367955) (lf 66526426882133) (lf 3195187)) (node (lf 10805780631) (lf 103916399599773) (lf 12987084341976316444752) (lf 3162467)) (node (lf 1417379) (lf 7181279307) (lf 130307900334251) (lf 102264782405656))) (node (node (node (lf 10403045515) (lf 827459) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 5839151123) (lf 3350935)) (node (lf 5570256915) (lf 2007221) (lf 119311441764505) (lf 3326269)) (node (lf 102814874558611) (lf 827469) (lf 1859683) (lf 3285391)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 62129722695761) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 1384615) (lf 1504246261309063182) (lf 16712114389)) (node (node (lf 43433863553039) (lf 128657893703776) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688749) (lf 14832836821) (lf 3359007)) (node (lf 1237015) (lf 100067639099544) (lf 6241804363) (lf 3359055)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 1044962122311188646) (lf 3359103))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 90068884478223274941366282) (lf 62127843434573) (lf 2056427)) (node (lf 783705509597364358) (lf 97318323159184) (lf 122610110882003) (lf 3162411)) (node (lf 118207768879239) (lf 1126003273486450858) (lf 15101305037) (lf 3440987)) (node (lf 417827) (lf 14027399367) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 123709085573321) (lf 8658034785)) (node (lf 7674638247921714299016) (lf 1482805) (lf 53332287348761) (lf 3359031)) (node (lf 7969714099905612644488) (lf 12684992669) (lf 123710025212121) (lf 3457383)) (node (lf 1482925) (lf 7181262859) (lf 1126029664986939562) (lf 123155503644696))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 26941189349415) (lf 14228807826) (lf 3514795)) (node (lf 14161191059) (lf 30239992635415) (lf 136903762043081) (lf 3473729)) (node (lf 102265051635850) (lf 1745101) (lf 15705333922) (lf 3539313)) (node (lf 100616656707719) (lf 14027432139) (lf 13577380161132188991568) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 15436374118) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 122609573945547) (lf 2039929)) (node (node (lf 3154239495) (lf 15704342629) (lf 3154239495) (lf 3154239495)) (lf 7583703087) (lf 14832803989) (lf 3490079)) (node (lf 3691192343) (lf 136351522816152) (lf 190221686292554) (lf 3178833)) (node (lf 19193315342) (lf 963883583378350214) (lf 66528037642343) (lf 3473791))) (node (node (node (lf 11208417415) (lf 11677859886) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 53331750412305) (lf 16443613405)) (node (lf 44533509398541) (lf 32439150206995) (lf 118211661586583) (lf 3408175)) (node (lf 819738705199775878) (lf 1548349) (lf 14832738461) (lf 3178845)) (node (lf 1466531) (lf 14564335817) (lf 136355079848104) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 123709085524113) (lf 1056865)) (node (lf 1204243) (lf 7852236853) (lf 66526963769429) (lf 3522871)) (node (lf 3959660571) (lf 21475885116) (lf 123710025179297) (lf 3309929)) (node (lf 56628003282983) (lf 129206509461643) (lf 62129722712141) (lf 10201464856))) (node (node (node (lf 95117487743115) (lf 126457662455886) (lf 95117487743115) (lf 95117487743115)) (lf 1360113478899417102) (lf 6241820755) (lf 3162383)) (node (lf 12013756563) (lf 1396146124410372118) (lf 123709622493337) (lf 3178821)) (node (lf 10478164998020038606860) (lf 56630151028807) (lf 958565) (lf 3506547)) (node (lf 127005338427527) (lf 14832771277) (lf 7852548179) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 1335408) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 122609439662223) (lf 1693423836756607064)) (node (node (lf 81605370723237347941498886) (lf 15435956326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7583703081) (lf 48934106587207) (lf 3227941)) (node (lf 5838659603) (lf 33539064422427) (lf 1810525) (lf 3408215)) (node (lf 123705863938193) (lf 5436416071) (lf 66527500754985) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 113261912113206) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 62128917192777) (lf 137455329968316)) (node (lf 114908697059469) (lf 3691405331) (lf 999917878962077846) (lf 3522863)) (node (lf 1261056275853262868) (lf 4094074909) (lf 14967038159) (lf 3440993)) (node (lf 827437) (lf 15638012041) (lf 1630362445917470794) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 1728595) (lf 3227907)) (node (lf 1812127763) (lf 12148170901) (lf 66526963769369) (lf 3473723)) (node (lf 221195) (lf 614467) (lf 1013431976714764448) (lf 3457387)) (node (lf 56628003266567) (lf 1679437) (lf 15906726093) (lf 95667980976156))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 96218744414351) (lf 5973385237) (lf 3178773)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 136904298930329) (lf 3293509)) (node (lf 121506572230797) (lf 56630151012359) (lf 56631493189671) (lf 3252619)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 203417436569650) (lf 12482723875))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 44535523106831) (lf 8121131061)) (node (node (lf 1140973575) (lf 136353804124246) (lf 1140973575) (lf 1140973575)) (lf 96218677297294) (lf 14832804051) (lf 3490073)) (node (lf 810733705035423890) (lf 16711606425) (lf 9150562459341049888920) (lf 3162443)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 999912930287337614) (lf 16712114393)) (node (lf 113811198713999) (lf 97318457409704) (lf 1540279456911474710) (lf 3211559)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 12839366271999003951132) (lf 3211609)) (node (lf 123156108083344) (lf 5436416009) (lf 108807751488355205353373736) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 101553901350691461164236816) (lf 2056415)) (node (lf 114910844559501) (lf 102816619585683) (lf 48934106603545) (lf 3277107)) (node (lf 119307280490633) (lf 12685107373) (lf 1585337444088905816) (lf 3309923)) (node (lf 1482915) (lf 7181295691) (lf 129207851638955) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 679955) (lf 3416479)) (node (lf 5570453523) (lf 16443220149) (lf 123709622509769) (lf 3350935)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 7181492323) (lf 3375473)) (node (lf 100617059377319) (lf 7315529805) (lf 62129722695729) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 1504246261309030414) (lf 16712114357)) (node (node (lf 3154239499) (lf 15033303136) (lf 3154239499) (lf 3154239499)) (lf 3288719401) (lf 16443449557) (lf 3408159)) (node (lf 1677910035) (lf 136351657132200) (lf 6241804315) (lf 3457359)) (node (lf 1812127759) (lf 118211393151111) (lf 127558852591782) (lf 3383707))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 53331750412361) (lf 2056379)) (node (lf 927820697673220230) (lf 1466419) (lf 119311441748167) (lf 3244331)) (node (lf 118209782161559) (lf 1126003273486450842) (lf 123709890863261) (lf 3473755)) (node (lf 811043) (lf 14564270279) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 756688309946753158) (lf 113262180548666) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 114912858284177) (lf 1056889)) (node (lf 7674638256168252850316) (lf 4094074931) (lf 66526426882121) (lf 3408183)) (node (lf 1269787) (lf 851282596235411612) (lf 123710025212113) (lf 3178857)) (node (lf 98967590600866) (lf 99740291179273090748661770) (lf 9224435015574619766954) (lf 10201374744))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 14363025554) (lf 3547567)) (node (lf 10403111059) (lf 170427993702438) (lf 119311441666201) (lf 3506497)) (node (lf 102264984453258) (lf 14228750536) (lf 827491) (lf 3391859)) (node (lf 127005875314855) (lf 14832738507) (lf 13577380161132188991536) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 114912858267791) (lf 66528306077785)) (node (node (lf 5301723143) (lf 917605) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 16443416725) (lf 3522847)) (node (lf 5838675991) (lf 1531963) (lf 190221686292506) (lf 3211601)) (node (lf 157231907782670) (lf 1035941177416278150) (lf 62129454243913) (lf 3506559))) (node (node (node (lf 13355901063) (lf 136351119769646) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 62127843434513) (lf 16443613373)) (node (lf 10035389090457605750792) (lf 3959857203) (lf 999917878962176198) (lf 3440943)) (node (lf 963853893275631750) (lf 4094124085) (lf 1008927826794610844) (lf 3244381)) (node (lf 1859747) (lf 15638077641) (lf 1925227) (lf 9664593936))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 1008921229322191048) (lf 3162371)) (node (lf 1543675923) (lf 11363716799950764785684) (lf 53332287332377) (lf 3359035)) (node (lf 3959644179) (lf 175930450870320) (lf 123710025113761) (lf 3342697)) (node (lf 56628540153895) (lf 128656686547147) (lf 62129722712109) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 128656685744206) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899384334) (lf 7852433491) (lf 3211535)) (node (lf 14161240211) (lf 12282388647) (lf 136903762026649) (lf 3195205)) (node (lf 121506840682651) (lf 56630687899719) (lf 1892455) (lf 3277173)) (node (lf 127005875298439) (lf 15906513101) (lf 7852417075) (lf 11678277678)))) (node (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 999913480378728646) (lf 1693423836756508760)) (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 7583703057) (lf 48934106587159) (lf 3260709)) (node (lf 3691175943) (lf 32439015923739) (lf 6510321749) (lf 3424599)) (node (lf 123705863905425) (lf 5973286983) (lf 66528037642313) (lf 9663963152))) (node (node (node (lf 9740205152083120300038) (lf 117659958689846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361715851) (lf 53331750363153) (lf 137455329837244)) (node (lf 88520417992841) (lf 3959840787) (lf 999917328870719638) (lf 3178801)) (node (lf 1261056275853262856) (lf 11658617006051033448476) (lf 123160269340878) (lf 3490145)) (node (lf 827445) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 10939990040))) (node (node (node (lf 9597722763) (lf 13825065027) (lf 9597722763) (lf 9597722763)) (lf 11879686285) (lf 5839167571) (lf 3260675)) (node (lf 3422740499) (lf 16443154611) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 483355) (lf 680003) (lf 1013431976714698912) (lf 3178861)) (node (lf 56628540137479) (lf 5436448843) (lf 15906726061) (lf 100066027552796))) (node (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 7852499029) (lf 3277077)) (node (lf 86321931657363) (lf 12282405017) (lf 136903761928345) (lf 3342661)) (node (lf 121508719763613) (lf 56630687883271) (lf 1612345848116297798) (lf 3375481)) (node (lf 8486322024707295297670) (lf 8707854109071898132620) (lf 203417436438578) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229e14f82950f45 0x21ec454c4330815 0x15fa455c8a51122 0xdba456c35b06c2) (w 0xeb421148af876a 0x229c2f948b1884e 0x22d63c7868c9167 0x22e60c888b78dd2)) (q (w 0x224235bc7830d6d 0x1f4245dc88b0b2a 0x1e3c37448bd89ba 0x223c26e87d4917f) (w 0x57c0c848c1914a 0x108a462c85d1187 0x19bc37848c78896 0x222a464c3590de3))) (q (q (w 0x1bba45ec89f117a 0x232e34a83590cda 0x1e02466c14f065d 0x234637588cf8f06) (w 0x214a469c29f06b1 0x13bc1b748d582be 0x235e3c786b289df 0x1e0446cc7830e79)) (q (w 0x236e2ca86188f03 0x1cea46ec15f10ad 0x1e3432248df916a 0x1e3c39d48e18ce2) (w 0x23963c7878c91c7 0x152c473c6450e76 0x1b5e3c786d691d3 0x23ae44e84410f65)))) (q (q (q (w 0x1614476c66b0e99 0x23c610682fc91df 0x1914472c8e50efd 0x23d610885b491e7) (w 0x22ba47bc02f0849 0x23ee21288f987da 0x23f63c6878f0ecd 0xdba47fc6450be6)) (q (w 0x1a5a480c44b089e 0x1df43b049038cde 0x17661b385d90df2 0x9ca482c23d050d) (w 0x87c198490783b6 0x1acc0c98275029e 0xd62338c6710d1a 0x148c3f8468d852a))) (q (q (w 0x24263cb86448d67 0x242e322866f0f31 0x1dac34946978d2e 0x48c461490d8d72) (w 0x244619d87f0921f 0x244e2c281d105f9 0x109a48ac15f0325 0x165445948fb91f6)) (q (w 0x24661138274922f 0x109248dc6e906b1 0x1e1c361491d88a2 0xa442d085ee8d87) (w 0xae01580508523 0x247e1d683b50979 0x2332490c90d0325 0x4540ca48cd866a))))) (q (q (q (q (w 0x95c12d863c9247 0x249e36b86e8924b 0x1be247cc48511f1 0xd9c39b89298efa) (w 0x24b60f9858a9257 0x12aa497c8b70329 0x202c00a493188c6 0x1cfe3a0873e9267)) (q (w 0x24de2a489358dde 0x1e5449cc76b0e1d 0x24f6322840f1277 0x1b42388c7410e21) (w 0x237c2a4493f8cd2 0x1ca63c787289283 0x1e2c36c49438e76 0x24de49b83568db3))) (q (q (w 0x52407c80f0029 0x199437f47ff8ffe 0xdba4a2c6a306ce 0x15842968529089a) (w 0xe3420f49478aba 0x1e4e3c986449293 0xdbc29684490abd 0x14ec4a384fb09ea)) (q (w 0x242e48586d49297 0x14b44a6c52906dd 0x13be27284ee929f 0x1ae24a8c1f30501) (w 0x3c0b549538cd6 0x11241b7416b82da 0x1b363c786cc82db 0x1b4a4aac2af0645)))) (q (q (q (w 0x1a5417989578cda 0x256e3c1871e92b3 0x257e254895d8d22 0x1a424b0c78f0e35) (w 0x3bc09c4963927e 0x1fee3fd801492cb 0x1ae44b3c76b0f29 0x25a613b86b98c8a)) (q (w 0xbf235ec66f0d79 0xaec17a496b83e6 0x20fc265884a92db 0x19b434a496f9082) (w 0x1c6e45f871a8cdb 0x73a4b8c94b1079 0x1bd41b3480b9016 0x70433286a292e7))) (q (q (w 0x199c3b785fe8ccb 0x1a8e03282868ccf 0xcb407a82f7002a 0x19224bac2310662) (w 0x14e432449778c5e 0xcbc035832c92f3 0x6c40da82fc92f7 0x25fe11e828092fb)) (q (w 0x19224c0c2bb0645 0x1e3c38649838a76 0x1caa4c2c73b0e1b 0x262638e89878f16) (w 0x1a4a4c5c4630a2d 0x263e207898d9272 0x264632a864f1121 0x65235bc6b70da1)))))) (q (q (q (q (q (w 0x6524c9c829131e 0x7cc2c7499592be 0x26660f98286932f 0x19141ab88bf0f19) (w 0x215c19d87ec917f 0x26762ca85829337 0xcc24cfc8cb0329 0x1a8e323823b0d46)) (q (w 0x523fbc7f70029 0x5ec085497d92fa 0x5224ac0e9092a 0x159c4464807900e) (w 0x268e16e810a9343 0xa0a4d2c1530fd1 0x11a425c49a78476 0x7ea4d5c4e51353))) (q (q (w 0x1d043cb41fb8362 0x65234ac6950f2f 0x19ac3b449ad8d2e 0x1b42e6856c8cd7) (w 0x20ac26588368ed3 0x95c13285cc935f 0xdac1b6845a9363 0x26ce1c8842488b7)) (q (w 0xc4618981cb0621 0x1dc2189c29306b1 0x1b6e36d89b58f06 0x10924dbc3ed07b5) (w 0x1e2c36749b9871e 0x1dfc30f46cf8ede 0x26f6170832e9377 0x249c19149bf85b2)))) (q (q (q (w 0x1adc17749c186aa 0x270e3c386568d6f 0x27160e080070d32 0x1dba4e3c6050c39) (w 0x195c003476f8f16 0xeb41cc46578cb2 0x91232cc4270846 0xaec17849c984aa)) (q (w 0x273619a83549397 0x274619789cf8dd2 0x1b82493c9270649 0x6dc2b5466f8cde) (w 0xaec19988528ad7 0x1b42e846e1855e 0x15ec17749d380d6 0x19c03485d093ab))) (q (q (w 0x27663c0861e93af 0x18fa4edc21f050d 0x18024eec603066a 0x123c30949df8576) (w 0x1474301863e93c3 0x27963b5875c93c7 0x97414146dd8dba 0x82c14149e784ae)) (q (w 0x27ae11385c093d3 0x1b762e086dd0649 0x1d6a3acc78b0eb1 0x17ec2de87710f06) (w 0x1dc633783208eb7 0x19a633486d105dd 0x1872368c4930c81 0x1e1c38349ed8c06))))) (q (q (q (q (w 0x20d414987b68e0f 0x27c6135829513df 0xe5a4f7c8a713dd 0x27ce25f84b9075e) (w 0x109a3a5c7830e95 0x12341b749f5871a 0x23e647c84bc93ef 0xdba4fcc48f06dd)) (q (w 0x12fa4fdc4e109ce 0x13e41b749fd871e 0x280615782fc93ff 0xaa2501c1c90629) (w 0x11b2154c2ab0392 0x86c2d942ab890e 0x11340b645b38c56 0x7ee10681fa940b))) (q (q (w 0x1bd23dfc7bf0029 0x1bd61b380071386 0xac615882b91389 0x11b20e1c1c30029) (w 0x121423642b981ee 0x15841fa855c9387 0x25164a281c0940f 0x28262af83b50ab9)) (q (w 0x152a505c48f0c75 0x86c3154a0d8882 0x208c04487a4941f 0x284e46f85469423) (w 0x1a3a50ac1170321 0x239430e4a178f16 0x239c2a348e58c8a 0x28664c3879091cf)))) (q (q (q (w 0x1bd250dc6450a2a 0x163a50ec3c30792 0x12e250fc3b7075a 0x258c0ca4a2189d2) (w 0x67422c4a2385e2 0xdb41b5855b0aba 0x170c18f8600944b 0x1cae50b872a944f)) (q (w 0x110c1b389290e31 0x119422f86f49253 0x13ec27a836e88bf 0x27fe27989fe942f) (w 0xf1c514c1530a31 0x1d743b5872e9457 0xcb23aec5c30a2a 0x152a516c2df05ce))) (q (q (w 0x28be0c988df91be 0x12fa518c1510321 0xa1a519c53d071a 0x19421149e993d2) (w 0x250c2a34a3580da 0x1a540c94a378a2e 0x28e604d86958c8a 0xf3c33186e70e15)) (q (w 0x17742e4470b800e 0x165c21e85ec9477 0x255e4ab8722947b 0xcc251fc32f1049) (w 0x258c1784a41866a 0x151a521c19112c7 0x65238fc71f11b2 0x64246cc4a712ba))))))) (q (q (q (q (q (q (w 0x10cc2f648df91be 0x291e29188e6948b 0x152a4afc95f0321 0x1e5c3914a49885e) (w 0x292e25487978c8a 0x1f723c8c7910c89 0x293e2918a4d8692 0xd9a528c51d0c7e)) (q (w 0x259c3a646ff8dfe 0x20d42ca857f0c8a 0x1e3447185448e9b 0x1c8e3a0872291c7) (w 0x1e624b3c4290815 0x294e32283270cde 0x1e6436ac6f30da9 0x12e2379c64505e2))) (q (q (w 0x107a52ac4b7006e 0x109a52bc4230066 0x1b5417a4a59805e 0x29541cb84b694b7) (w 0x107c52b839894ab 0x297e27485b294bb 0x236a530c4e90ab5 0x48c0c848f391e6)) (q (w 0xfec1fb855a94c7 0x23f647e864494cb 0x162a533c5950afd 0x29ae2d58a69841a) (w 0xd9a536c1ef0b15 0xe41ca46f98df2 0x164c537c5890b16 0x29ce1c8859094e3)))) (q (q (q (w 0x23d62c488f50b21 0x152253ac15f064d 0x19143c6878f0e76 0x1e3e0ce87a28f1b) (w 0x146253bc1170f81 0x1e3c2b14a7982be 0x142a3c7c429086e 0x29ee25b84bf025e)) (q (w 0x176237ec6fd06cd 0x8142d3425184a2 0x19122d3c57f0b0a 0x293441248e391c6) (w 0x1cc2526c15f02a6 0x48c17847318e82 0x29fe479883494fb 0x20c23a6c74d1061))) (q (q (w 0x1bc1ec4a7f94fe 0x145a540c5cb0b92 0x22a250cc6451432 0xe3425b4a8386f2) (w 0x24ee49d8644950b 0x103a543c08b0325 0x1dac25e870f06e2 0x19144d68795021a)) (q (w 0x263c0c9470f8116 0x22c3d14a898116 0x10a422889169517 0xae107802a922f) (w 0xb2a4d1c0eb1345 0x6c40fc42cb836a 0x7fe0d881fe83f3 0xb222b6c1b70ad9))))) (q (q (q (q (w 0x6cc12242c9836a 0x90e0d98242848b 0x25220fec1b103f9 0x6cc4e449498a7a) (w 0x298629c8a609393 0x236a116c1ab0459 0x15c42d148db8c96 0x2a3632a854a8b47)) (q (w 0xf3a1c2c35b0709 0x6ac11743cf86ba 0x16962b885a4845f 0xb02305c5750c15) (w 0x6a40f042c1835a 0x176e2b985da83c3 0x792115c1ab0455 0x6a40f141e58352))) (q (q (w 0xe0e1ad838283c7 0x15a21c0c35b0701 0x4a44d54569835e 0x27f629e89fc9357) (w 0x251a148c64b0521 0x194450649478a76 0x28962958a24941b 0x1da2385c35d0e15)) (q (w 0xd7450e4769836e 0x117e1af845e943b 0x246a4bac1c512e9 0x1984003491b8c9e) (w 0x198e33180068cc3 0x1a32dc65b000d 0x197c003465d8cba 0x197e34c81c0800f)))) (q (q (q (w 0x70234cc69b0381 0x1a7c0e0469b8d3a 0x70635081c08d3b 0xd9a16bc6cb05ad) (w 0x1bec1b3469f8dee 0x1a863cc864486cf 0x1a22322c7950c89 0x1e2c16b46898f16)) (q (w 0x1a163c1868485af 0x1a1a33dc76b0cf5 0x1d0434546878e82 0x1b2e3c387448d17) (w 0x19d237bc7870e01 0x1e1c34046758f0e 0x1a963c386a48d03 0x1b12356c7870d59))) (q (q (w 0x1e2438446c58f12 0x196e3c4865a8df7 0x1a7a34cc7890d31 0x1df43a9469f8f12) (w 0x19763be865c8e03 0x1be234dc77d0d35 0x1d9433946f98efa 0x1aa63b286a88ce7)) (q (w 0x1a72003c765000d 0x1d941b3469d8eca 0x198639c866086cf 0x1b9237ec7390df9) (w 0x1b9c33146e58dce 0x6c60d880148cc7 0x520e3c1c70029 0x6cc00a41b7836e)))))) (q (q (q (q (q (w 0x6d60da80148367 0x520e2c1c50029 0x205400a46e79006 0x1ce640e80148e13) (w 0x523a0c7db0029 0x206400a47459042 0x563d080148ea7 0x73a006c00d039d)) (q (w 0x4c0e740118022 0x15bc1b085688027 0x15a60358768839f 0x1d9626784c50df9) (w 0x146c255818f0821 0x19144c3895b1272 0x6d23b4c7910f26 0x28523b5c011001a))) (q (q (w 0xcec1aa477d82be 0x166c2ce89448f07 0x1e2647086e88f0f 0x7023c5c72b0325) (w 0x54c53147658eca 0x1e664c681928f2b 0x109420f806907b5 0x18fc13285e28f43)) (q (w 0x200e45385f08fb7 0x198a40ac42908a2 0x20660ca8121023a 0x1e4240ec59f1289) (w 0x1e241ac4821930e 0x114c0ce855e951f 0x8243324a918a5e 0x2a5637483569527)))) (q (q (q (w 0xf041e389491051 0xd64468861e952f 0x4c00687f691a3 0x1e642064a998022) (w 0x1e6254dc08b0f33 0x64a54ec08b086e 0x53c28d4a9f8106 0x2a8e0a98a149543)) (q (w 0x22fa552c123133d 0x19b40c84aa793de 0x119c50e4aa99212 0x2ab61b8840a9557) (w 0x2abe23181531431 0x25e44154ab19056 0x2ace3c4835492f3 0xd6255ac72b0a2d))) (q (q (w 0x134c08b84a70e36 0x6740cd88a70f82 0x2ade2318a188e37 0x18fc3ee8497030d) (w 0x125e0a78a4d02a6 0x102450e84cf0949 0x2aa40c9811d0242 0x146c48487230cda)) (q (w 0x125c55cc791130e 0x118c23887f5105e 0x1f740a98ab8892f 0x20a424b871b1577) (w 0x1fd441786490a76 0x20dc4a6836f08e2 0x290a24bc463106a 0x4345544abd8576))))) (q (q (q (q (w 0x2b061a4863e957f 0x20c224bc49712f1 0x43425e497991ea 0x2b160a987dc9587) (w 0x146a563c0310361 0x129a564c40d00aa 0x2b2e08b89090e46 0x13d4566c7c10982)) (q (w 0x2b3e270882b08c6 0x2aca568c117094d 0x180c2fd4ad3866a 0x2b5e37e875495ab) (w 0x2b66269811711b1 0x28723abc6630ead 0x66c55d4adb823a 0x187255dc7f5105e))) (q (q (w 0x1bc43bf835513ba 0x1a524b0c72512c2 0x27943904add82a6 0xde42b384a50b7a) (w 0x1fda56fc463078e 0xde44bc4ae180d2 0x22c56c497986e2 0x2b8e34b8a8695b3)) (q (w 0x2094572c33b1565 0x2b643d14ae78c5e 0x1f0457387dd033a 0x264a55dc4631576) (w 0x54c3ee819d1516 0xdc408688291552 0x2aec41584b70972 0x20924c9c6471052)))) (q (q (q (w 0x1f743178aa70676 0x1c6e41a84630e36 0x2a1441888fd122d 0x114441a871b1056) (w 0x156c214855d1326 0x2b1428d471b8c8e 0xf1c4848731144a 0x20a4323862d1066)) (q (w 0x20dc24b871b08ba 0x245e1b78471129a 0x1d9c40a85d30c85 0x114455388e1066a) (w 0x245c41a86470ab6 0xdbc238871b0912 0x125e24b894d106e 0x125a38dc56512f1))) (q (q (w 0x24f224bc36f159e 0x23f42f6481586f2 0x20d42c988fd8ba6 0x10a4306862b0c76) (w 0x125c279894d0ac6 0x118c415491786de 0x177c1708a98927b 0x1834507863b0c7e)) (q (w 0x125c279894d1327 0x10b44594a8b86de 0x164c4b9819d106a 0x54c53786570fba) (w 0x146c418815d02b2 0x1cc41bd837906e6 0x238448487690ece 0x192429c882b08c6)))))))) (q (q (q (q (q (q (q (w 0x2a2c419856d078e 0x11c43fa8827105e 0x1da6414891706de 0x22ce33187050705) (w 0x1da248bc14f0321 0x1f6c31d47699306 0x117425c47db8c1a 0x289457287dc9517)) (q (w 0x13cc31788250c8e 0x2a9e24b876906de 0x18ac2c988a711fd 0x2a9c22888350c1a) (w 0x1da4323855b0852 0x125c1b784f3129a 0x1da6301863a892f 0x1c442fd871b081d))) (q (q (w 0x1da43c98909136a 0x114c1fb87a30116 0x118c4a785630852 0x281c32385391056) (w 0xd6238dc829092e 0x1a84378894d914e 0x281e24b8453106a 0x66c3d18ad90f81)) (q (w 0x149428b4aa7833a 0x54c3c88ab9130e 0xb9e17386128a4b 0x2a9e55385250fb9) (w 0x14e455cc82b08c6 0x20bc4a78a070ab6 0x1c6c41b88290fea 0x25360ce894c8e37)))) (q (q (q (w 0x281e0a782af065d 0x42255dc9b50e59 0x2b3e0c6818901d2 0x129250dc3c71435) (w 0x15b43c9895b12f2 0x19024bcc4970bba 0x25e2173c63b05ce 0x157c29c882b08c6)) (q (w 0x25e624b852d07ee 0x23d441885951375 0x2384388840b06e2 0x10a41e388351212) (w 0x18b42af88330ada 0xdb44bc82e70c8e 0x20a424b852d106e 0x176a4bcc71b0982))) (q (q (w 0x190256cc5bd049a 0x2392527c51d149e 0x3743314ae78ed2 0x170428d805b15d3) (w 0x2b243314aeb878e 0x73c30080df143a 0x1d1c57385d315d6 0x148428f86fd0dfe)) (q (w 0xde41b9837b0a3a 0x1cfc25284a70a8a 0x26d44c387590e22 0x1e4c3c8890912b6) (w 0x209c41788350866 0x20ac23188290fea 0x145420185449593 0x256c4c3873f094a))))) (q (q (q (q (w 0x100e3c987911212 0x2b2641b8ac91059 0x22a4575c0210709 0xc92576c433081a) (w 0x70441283350492 0x180c3038a510c7e 0x294628e87f5105e 0x73c528850d0bf5)) (q (w 0x1d1c57683c70a22 0x167c34f86fd0e06 0x17b42f885950b42 0x147c2908827105e) (w 0x26d4350866f0866 0x1d9c48487110f26 0x174c5734a5191c2 0x147424d883714a2))) (q (q (w 0x2b24414882d106a 0x238e21988e29593 0x2b264168ac911cd 0x1902201c4630805) (w 0x2bbe28e8ae7939a 0x2bbc2e98a511069 0x132c41b86a10de2 0x198c3824a51906e)) (q (w 0x2bb423380550042 0x145428c88a9081a 0x14d41b747058866 0x2bc63208aef8a66) (w 0x1cfc579c4330a91 0xa241ac4af59212 0x20a457a883495ef 0x293457887dc95f3)))) (q (q (q (w 0x294457c4af182a6 0x15e42f64af99052 0x1d9c2de8aed1152 0x242447087590e22) (w 0x2be456445798f22 0x19943b14ac9905a 0x282e2468a0a95f3 0x2bee0a78155147d)) (q (w 0x146a505ca0b05cd 0x119c37a4afd944e 0x17541148afd08c2 0x159c1ba85ed0b86) (w 0x8447a88310b2a 0x10cc454840d06e2 0x1fd4413882f106a 0x2baa57fc3c7106e))) (q (q (w 0x1a7c206840b0e06 0x146a580c4d90a86 0x2c162318b0382be 0x1d64388866b15fd) (w 0x242432289b5130e 0x15b441287930f22 0x2b24316862f1066 0x2c02564c829105a)) (q (w 0x17ec47284630a1a 0x1d1c0e081cf0c0e 0x16842cf82990dfa 0x10cc2f685f10b2a) (w 0x1e4c4da89090e22 0x147c29086450cd6 0x15042008ac895ff 0x2c1e22e84b69593)))))) (q (q (q (q (q (w 0x2bd4419862d14a1 0x198c2338afc94a3 0x159c2e180570456 0x103458085d706fa) (w 0x29441e385791152 0x1cc438887f50996 0x1e443ac8793136a 0x1abc34f87030dfe)) (q (w 0x209c41785210df2 0x10cc4848ac90736 0x294657a851f106e 0xdac17385d315fd) (w 0x18b457a851d1592 0x209c3fa88371066 0x80c0e04aff905e 0x16042f986071603))) (q (q (w 0x175c2ca856711b6 0x1d2c219857915da 0x19143358793119e 0x146c02a8ae88af3) (w 0x842bc8463094e 0x2bfc1e388a9081a 0x1bf437f870314a2 0x2bd4290851f0d3e)) (q (w 0x1c8c3988ac90736 0x20bc21989090e22 0x15e641b87f5104e 0x12f425b80f308d9) (w 0x2946318864891b7 0x20d2564c12f03f1 0xe2c2c445798af2 0x1034575840a95d3)))) (q (q (q (w 0xf941f0840a95d7 0x16400e866295db 0x2a6257fc40f0816 0x4340c84b098696) (w 0x17cc1f582509617 0x2c362ca82518bda 0x16f2587c3710979 0x1d82588c3eb07c2)) (q (w 0x24d42a347018e02 0xec42c5476186aa 0x240c0c84b138b22 0xe4e1c984bc962b) (w 0xccc19882db0591 0x2c664a08190962f 0xcc258dc2af05e1 0x4a43fb4b1d82ce))) (q (q (w 0xf1c581412d825a 0x1622590c463163f 0x155438d4b2386e2 0xde42524b2592f2) (w 0x200e22a8802964f 0xcc2594c2990381 0xeb446d4b2b8472 0xe2c46d4b2d86d6)) (q (w 0x2cb42b04b2f86d6 0x2cce0868a8a9663 0x2cc24bcca0912f1 0x1f74557882b09ce) (w 0x25e428e894f0a62 0x25e62bc882d0802 0xd6437e86071651 0x16842cf89c711ca))))) (q (q (q (q (w 0x1fd4413882f1376 0x1bc43c988cf11c2 0x1c6c41a84c10d42 0x20b4200849707ba) (w 0x23922cfc8370af2 0x20bc55c471b8c06 0x20dc2bc882d0fea 0x2cb42ad49c792f2)) (q (w 0x20b42cf89c709ce 0x118c292459f8af2 0x149641b87f5105e 0x118423381131439) (w 0x54c28b85190322 0x1fd4417819f0f82 0x10dc14f85f2938f 0x16544e387a31573))) (q (q (w 0x14944158b2f1062 0x191433687310cd6 0xe6c3ee88351212 0x14744a785310ab2) (w 0x15e441689790b3e 0x10a44014525906e 0x13ec53b84a68ab3 0x174c2ac459f8982)) (q (w 0x15661b582e70ac6 0x14742988ac50a2d 0x1cc4335859f0ab2 0x20d448486450e46) (w 0x118c2008b250c8e 0x20b429285391056 0x20ac2318aa70af2 0x1fd441785250a72)))) (q (q (q (w 0x14962bc882d106e 0x156647289dd06a9 0x8b22bcc2090b49 0x17fa2cfc69b0d5e) (w 0x2b5c2d24803857e 0x162401c81f892f3 0xb641654a778b16 0x138c1b742cb85fa)) (q (w 0x16a45744aa789da 0xe4e099839295af 0x2ba62c483af14dd 0x13de27f84f706dd) (w 0x22ba27fc4c111cd 0x1902246c48d07ea 0x2a62457c5df1362 0x164c315860f0616))) (q (q (w 0x133426487c104a2 0x20bc2a4854b08f2 0x10cc4744251904e 0x25e2592c4c11363) (w 0x17c41d489798412 0xbec0fc4b298bda 0x163401a820d1663 0xd1c3204b35897a)) (q (w 0xd0c31f4b378bbe 0xb2259dc60f1673 0xcb41988b3d81ea 0x197c356822a967f) (w 0x1e4c4da85fa8d5b 0x12dc1b888a89683 0xbf25a1c45d0a26 0x2d1e0988b45858e))))))) (q (q (q (q (q (q (w 0xdec2198aff0955 0x18040718a1d106a 0x118c3fa8577039e 0xf0c37e87470dfe) (w 0xcba5a4c827105e 0x2aa25a5c3410586 0xd343204b4d829e 0x9445a7c62d0bbe)) (q (w 0x16dc28e85230fba 0x2d225a8c8350866 0x145c28a84c90986 0x1cc44da8b510806) (w 0x1cec3b387110e46 0x118c47089090f26 0x100e41685b70a4a 0x17ec54c856514d5))) (q (q (w 0x2c225a4c6030c1e 0x2b9a584c63f141e 0xdbc3748b518bba 0x8342c7838b11c2) (w 0x2c243078a990b56 0x148c4c987dd169e 0x19225a9c62d0a3a 0x2d4c57a4b558c5a)) (q (w 0x20b4201882b106a 0xc1454c44038a4a 0x17f257ac5df0602 0xd540e082cf13aa) (w 0x17b441186fd0532 0x174c57a8a3d0be2 0x8043fa8827105e 0x20d42198ae7106a)))) (q (q (q (w 0x2c24301860f1532 0x147c29187dd169e 0x1494416851d0a42 0x23843b386e90c5a) (w 0x20c43c989b5127e 0x183c54c44038806 0x100c579883493ab 0x100e41688e10e76)) (q (w 0x28f61b5836d092d 0x2982573c15f1049 0x172a57ac3ed07de 0x2d242fd82570aca) (w 0x1774320863b0c06 0x2c263168497129e 0x17ec2ef85651501 0x16a431586031692))) (q (q (w 0x1e4c4da8b0906d2 0x18b429284030802 0x4644114b0988c6 0xc241808b498f82) (w 0x125c2d78a9896a7 0x173a5abc5dd0bbe 0x2a6428a89250782 0x189431d8a0f0a3a)) (q (w 0x118c3168b5316ae 0xc141858b4896af 0x5541e0851a9693 0x95c3ee88250b9e) (w 0x18b43208b4f166e 0x2bec3ee45cf8bbe 0x147429886390a2e 0xabc5a48a990b9e))))) (q (q (q (q (w 0x2d4c31586030bfe 0x12ac5ab84630c5a 0x1e4c3918731136a 0x20c42b583791212) (w 0x149420184631612 0x125c4a78b508b9f 0x10dc38746398c5a 0x14c43ee89c70f46)) (q (w 0x2cb453085610a3a 0x19b439886390736 0x14e447089090dd2 0x20d429285cf1056) (w 0x18bc52744038806 0x1540b086628b9f 0x118c1b9851b0dfe 0xd3454c46398042))) (q (q (w 0x183446d470f8696 0x1c3c32086430c8e 0x173c41286391056 0x147428f85230fba) (w 0xdc43fa8827105e 0x118c1cf87048c73 0x175431c8a1b11c6 0x22a42f6840d0ba6)) (q (w 0x15dc2d588350866 0xf1c29287f5104e 0x23843b38593105a 0x20cc48487310e22) (w 0x119c33147058806 0x1bfc4128afd0452 0x20bc290851f0b9e 0x174c2e187f5104e)))) (q (q (q (w 0x57c11548e38b7a 0x119c02d86610d62 0x9344718a1b0a32 0x170c2de837d06ea) (w 0x1c1441885670afe 0x1cc43a589b50eb2 0x209c48487930f22 0x100c41983c70fea)) (q (w 0x2bc2382c593105a 0x14545a189c78c8e 0xe844bc4a4f8a32 0x10cc45485f10bda) (w 0x209c41785d3106a 0x2ab24bcc5770c2a 0x8342c64aad8852 0x22a420683710c72))) (q (q (w 0x14844bc88350866 0xc641aa458d8a3e 0x18ac30185fd0c73 0x170c2e985cf104a) (w 0x163441885670b7a 0x1c4439889b50eb2 0x1e4c3c886e90ece 0xf1c2b688e11212)) (q (w 0x149441684031066 0x293c41a458d8e0a 0x2b5c1b783dd12f2 0x1cc423184611056) (w 0x242450d87670e22 0x20cc1e3856d11c2 0x18342c6882d0806 0x25e629287050c56)))))) (q (q (q (q (q (w 0xc7c412862f0665 0x18ac30185fd055e 0x14642e1814f043e 0x1e4439889b50eb2) (w 0x20c42b389090f26 0x1494382858d12f2 0xc7e2018833078e 0xde4415853911b5)) (q (w 0x2d4c461458d86e2 0x191c59d882b104a 0xfdc5328a9914c2 0x1e3c56247058bc2) (w 0x156c22988a68f1f 0x146c3c785f3138e 0x100c41983c708c6 0x229e18f894f092e))) (q (q (w 0x14e45308aad11b5 0x1cc438288a71056 0x24243b3866d0e22 0x20cc1e3852511c2) (w 0x253c24b8a3d0806 0x16ac2d48835063e 0x102a24bc5250b26 0x146c28e878f1646)) (q (w 0x20d439884631436 0xc7c24b89090e22 0x100c2b68833078e 0xdc44b38a608e0b) (w 0x14e456b8b35129e 0x242438887051056 0x100c41983c70ada 0x125e292831f092e)))) (q (q (q (w 0x9342d387010bb5 0x170c1d283e70bca 0x1d64205857f0b7a 0x1e4c3c887110e96) (w 0x20c42b3858d1212 0xf1c18f8a3d092e 0x185441784031066 0x1184555431f8a4a)) (q (w 0x148c5a787dc87cf 0x2c9418f44038a3a 0x2c9a24bc82d106a 0x151c416458d88c6) (w 0x1c0626088e10e76 0x20ac23184fd1599 0xc7c292849709d2 0x125e3cb858c863f))) (q (q (w 0x2b2a292c5651681 0x13f441587c108c6 0x29ac53b458d89d2 0x18fc38787dc8e0b) (w 0x18fa387c51d0a46 0x4540c8478f84ca 0x259e1c68588914f 0xdc441885670afd)) (q (w 0x271e20f894912f3 0x11745428979096d 0x293e041891492f3 0x1b02532c15f0a2d) (w 0x12f2360c2a10d32 0x16ca47bc38f11ee 0x2aae1b78a778c1a 0xe1c2b585c90bba))))) (q (q (q (q (w 0x2ab6316841f1292 0x1452299c5331325 0x25e64e383c112f2 0x1bfc54c82470cc9) (w 0x20d44118597060a 0x18bc41282b70576 0x183c3fa8827105e 0x81423083dd0c92)) (q (w 0x16142fd85fd06de 0x236c2b38371070e 0x259c301860d1062 0x15b44bc85930c56) (w 0xc7c4148b551066 0x26d43a589090e62 0xdac53b45978f26 0xdbc2098a3a9327))) (q (q (w 0x104e3168b2d11b6 0x1c042cb84290f19 0x2843fb4597905a 0x1c1c1e749c7814a) (w 0x20c40c470792e6 0x20a43fa88270846 0xdfc2bf4a3b863e 0x38c31586570b26)) (q (w 0x159c2fd86010c06 0x1804168860a94ef 0x18341b74a998bf6 0x16e45948834958b) (w 0x28ec2148a771532 0x25cc37f83670eee 0x20bc5aa8833078a 0x132430a87f5104e)))) (q (q (q (w 0x19b447087670986 0x239c3c989b50e96 0x145428b805d0782 0x28ee23189090e62) (w 0x29de0cc80770305 0x20aa299c62d0a65 0x1c0441685971476 0x1c0618387048b2f)) (q (w 0xdba382c29d0cc9 0x2b8421247db8fb6 0x23de1c6894911ee 0xe0a51dc0f1065d) (w 0x2b2e25384a5004a 0xe3447b80f30979 0x26bc47348f7950a 0xdbc2ee82e6959b))) (q (q (w 0xe1c46d4ae18c5a 0x19c2114af186d6 0x11a44e3845a95f7 0x2bf61c68a8511b6) (w 0x137425e812d0f81 0x233c30f412d8982 0x29ec22e85150e5a 0xc41ed81f906da)) (q (w 0x2a5c26083bb00d2 0x20dc47b8949084a 0x8442c988330b2e 0x15b44b3838d0b22) (w 0x29ee18f882916aa 0x20dc41689d90a89 0x29ec2cb84290b26 0x20a45aa856d12ce))))))))) (q (q (q (q (q (q (q (q (w 0x245644545863e 0x137409684bd0f82 0x164410885450982 0x20dc416838d12ce) (w 0x20a45aa856d0b2e 0x165c4168acd063e 0x1e063c085468a8b 0x1a7c01387030701)) (q (w 0x10f421c86050b02 0x20d43a68a7f0b2a 0x20c418f8827105e 0x25e24b3c7930e96) (w 0xc7c41488350b2a 0x1e4c3a589090e62 0x12e24bcc4c11062 0x25e447349d99616))) (q (q (w 0x10a42a44979906e 0x25e6470873b12f2 0x20d453dc5950c3d 0x29fe41888e10efe) (w 0x25e641989791599 0x25e254bc69f0e05 0x165c4168b550a8a 0x165e14c87048a8b)) (q (w 0x75e2ce81d70b01 0x6522cec14f0325 0xfbc4fb47058246 0x2b261ea842292f3) (w 0x231a3fbc9c70fee 0xf4420f48c787a2 0x197c0718656959b 0xda41b685009613)))) (q (q (q (w 0x2c8e0ae87069617 0x2c8a592c6c70581 0x208428a851707be 0x130c470873b0a92) (w 0x20bc2db88e70992 0x2c8e231831f104e 0x198c0c780210955 0xf340ac86ff1032)) (q (w 0x152428a85170872 0x1cec33687230e62 0x238448484c90986 0x209c417883311ce) (w 0x2c8c41a84630fea 0x1bf43bc48199056 0x20a429e88189647 0x57c51f4819863e))) (q (q (w 0x20b251fc14f149a 0x15fa2a2c5451032 0x8a42e14819874a 0x29ce0fb8a729653) (w 0x152c2148a4f0849 0x2384484873b0cda 0xc7c414862f104a 0x293c29e8648949f)) (q (w 0x20a4416853d071a 0xb1c51f4a4f863e 0x245449188251046 0x3cc5424a3f8326) (w 0x2cd61c6853d097a 0x28ca527ca4f1055 0x26e25a1c0f701de 0x1fde29e87f7138e))))) (q (q (q (q (w 0x293407f8199030d 0x20c51f81930f82 0x14ce27185329373 0xdbc2998a7b106d) (w 0x108c21283d1070e 0x147431687f71372 0x14f42a285230fba 0x1dfc418831f1052)) (q (w 0x152c21489090cda 0x238439d8a0d0f46 0x15fa51fc82d106a 0x238c2f28581004e) (w 0x29fc54c850d0b7a 0x242439888310ace 0x1d2c3c8876f0eb2 0x10f437e87790f26))) (q (q (w 0x147c413882f106a 0x29362a2882d0a42 0x14cc2fc8967106d 0x15c28d836f064e) (w 0x198c1e083d1070e 0x20c00e8423084a 0x53c41281931186 0x1fdc51f80d502ca)) (q (w 0x1e8c37f8a4d1066 0x152c5068429087a 0x1cec33687310db2 0x20d447089090f22) (w 0x14843fa8827105e 0x151429187dd0a3e 0x20a4415853d105a 0x4b23fbca4f063e)))) (q (q (q (w 0x14cc213883707aa 0xe3447b88db15fa 0x4b6260853d105a 0x20962a184d91619) (w 0xdbc20983d11559 0x209441b853315e2 0x15ac41a88e10ece 0x20bc2db812d1062)) (q (w 0x1f7429e851f104e 0x20a42a2882d0a46 0x2cc2096c4c1063e 0x162425e8211006a) (w 0x130429e838d0b22 0x117428789d88827 0x164c31586030bf6 0x15143a6857f106e))) (q (q (w 0x130418f88290a7a 0x1dbc484866d0ace 0x20c43c9874b0f22 0x16545838a988a67) (w 0x1de41c080270b02 0xe7c4b986fd0dee 0x20bc41a853306e2 0x151428f8521104e)) (q (w 0x20a4415853d105a 0x1dbc2b384c1063e 0x20c43c9874b0f22 0x4b4419856d0826) (w 0xc7c414882b0fee 0x16241dd88f4825b 0x271c2ce89b88827 0x1bdc56545338106)))))) (q (q (q (q (q (w 0xcd41ab459d92e6 0x209639187748fef 0x146c06e815d0cc5 0x1bfc29984210782) (w 0x10f43d1802506e2 0x283425384a50852 0x19b439187310a96 0x20d447089090e76)) (q (w 0x1fd4413882f0c5a 0x148428e831f1052 0x151429187dd0a3e 0x14ce0968463105a) (w 0x1c8c2a5843d0b39 0x20d447089090e76 0x15dc18f8827105e 0x20b42a2851f0a42))) (q (q (w 0x198a3d1c12d08c6 0x37c37f88e3079a 0x1294300802506ee 0x1cc43ac876f094e) (w 0x159c48487910e46 0x14cc41987a31062 0x14843fa8827105e 0x118c41685450a3e)) (q (w 0x27543874533825a 0x146a387c62d0806 0x174c2dc85cf15ce 0x1cc43b785ed1532) (w 0x238448487910ece 0x20b42a2851f106a 0x15b438085931066 0x20b42a2830b0e1e)))) (q (q (q (w 0x1cec3b382508b9f 0x16dc201883511c2 0x2a62128c545105a 0x20cc2b387910ede) (w 0x1de42e7883104a2 0x132426686fd0f82 0x13042a184cb135e 0x4b424d84630a66)) (q (w 0x209c41785210a3e 0x2a62096c545105a 0xdb42f142519646 0x187c2f583588807) (w 0x1cfc46786e90a96 0x14ce484879311c2 0x146a2a2c463094d 0x10941e0838d127a))) (q (q (w 0x118c25245cf8846 0x45c23188d88e03 0x14544c484aa8e1f 0x13042c6812c8f47) (w 0x1fd64a78ae08b1b 0x13ec3e084c10e1d 0x109404184e71056 0x28f4502853b075e)) (q (w 0x1fd418f8829025a 0x1c3e2c6812d147a 0xdc441885670e99 0x281429d84250b9e) (w 0xc7c414812d147a 0x1f740a981930106 0x14ec4a7855f129a 0xc7c4148a3d140a))))) (q (q (q (q (w 0x240c3788835025a 0x20dc48487310d42 0xebc3d0458d8b1a 0x1c3c419858d06d2) (w 0x4b451e8a050a76 0x2ac22c6c31f1052 0x1f744a7851d15e2 0x28142c6855b0a62)) (q (w 0xc7c414853b147a 0x183c31f412d825a 0x4b6329812c863f 0x15842af84f9129d) (w 0x4b609688348b1b 0x173e0a9878b1455 0xbca387c66f0649 0x11244ff474d8daa))) (q (q (w 0x1f06172863e8f17 0x145a0a4c1490319 0x3cc0d847dd82aa 0xe3c25e482d806a) (w 0x17d62fa857e905f 0x20c629183490fbd 0xcca41ac463146d 0x87c14148d9847a)) (q (w 0x12f424288fa91c7 0x1d8247bc9fd071e 0x13544a2476189ba 0x55c0ad8662927b) (w 0xa2c147865e929b 0x5640ae866092cf 0x14bc295836e935f 0xd524e3c55b1373)))) (q (q (q (w 0xa3c0e049d5866e 0xb6c19949d98516 0xcec54a4a3d8662 0x443fd4a3f91c2) (w 0xcc2526c00d0026 0x28c1424a4f8692 0x18c411e833094f7 0x2a56054842694ff)) (q (w 0x2ab64f481fd050d 0x1c2a16dc2db0c7d 0x27241434ab180b2 0x18bc32049c9850a) (w 0x265608b899495c3 0x250e2a389430a29 0x262628d89890949 0x2b9e2e583f107b1))) (q (q (w 0xdac2844afd8ba2 0x11442af45058a0a 0x2c1e39185448a13 0x61a591ca91142d) (w 0x19544844b3182ca 0x4060808b309693 0x234614a859511a1 0x2cc60c480e90319)) (q (w 0x2d4605280a10ff5 0xcb25a9c1eb0501 0x64a5abc33101ea 0x15b42c84b5982a6) (w 0x2d763a5858096b7 0x180c2fd86cf05e5 0x20b425e46cf8c56 0x1af413a4b5f896e))))))) (q (q (q (q (q (q (w 0x249e493835696c3 0x10925b1c0f10369 0x23e421249b7936e 0x2d9611d8b1691f3) (w 0x2d9e0d981b1050d 0x16242c8821103f1 0x84615d82ee83f3 0xe3c4fe84850979)) (q (w 0x2dae1c6859096d3 0xb2a0fcc38d03f1 0x7544e241fb83f6 0xaec2ff41d583ba) (w 0xd6c54b838083bb 0x2db635e8272952f 0x28ca5b7c3d50ad9 0x23e61c689f511f2))) (q (q (w 0x121624284af11f5 0x12be50782e10619 0x1642587c4c1161d 0x2812018c0310066) (w 0x19025b8c5610a56 0x159c2df4b738bc2 0x1e2c2c64b75844e 0x2de61c4894e96ef)) (q (w 0x28025adc39116b5 0xec41cc4a0183a2 0x2df6316898296f7 0x18f25bfc5670bf9) (w 0x17425c0c5df068e 0x1eaa5c1c5cb07e2 0x103a5c2c09b0112 0x26c4d64b8786f2)))) (q (q (q (w 0x2e2e09184a69713 0x1fc25c6c1510fc9 0x1fc25c7c85b02a2 0xde42084b9182a6) (w 0x29125c9c879113a 0x1dc43504a458ca2 0x8ac33086b08ee3 0x4400687fe972b)) (q (w 0x6cc0d88280972f 0x28da5ccc011001a 0x1945634a378996 0x2e5a563c2830502) (w 0xb241954b978026 0x2e7611d81b29737 0x2e625cfcb57158d 0x2e7c1984b998026))) (q (q (w 0x184a5d0c231173f 0x19045d1c63d0926 0x1e063c0861c974b 0x2e9e1998257065d) (w 0x83416c82f7061d 0x2eae1c8803a9753 0xcb25d6cb130729 0x8341404baf85c2)) (q (w 0x2e8c59b4bb18426 0x2e8e1a385df0c5a 0x28da5d9c3710b21 0xd1c59f4a3788c6) (w 0x1b463688612976b 0x2ede14382351391 0x18b411a85df0b95 0x8c44f383309773))))) (q (q (q (q (w 0xe5c1b5846c9777 0xb645d74bbd897a 0x10d42208878977f 0x262e4c3898a9783) (w 0xb2a5dec9c31779 0x148c3f04bc383e2 0xf1c2054bc590a6 0x2f261e3840c978f)) (q (w 0xbf25e5c3710821 0x18c457e4bcd83e2 0x1c7e38f8544979f 0x2025e8c5671089) (w 0x2f4e06480d107f2 0x2f561e483c308bd 0xa121fdc3fb0bc5 0x8f45e74bd7841a))) (q (q (w 0x2f6611e85d0979f 0x18f41fdc3fb0c7d 0x114c22a836e97b7 0xbc01a828497bb) (w 0xfd44a7853697bf 0xa02249c49315de 0x9125f0c25b04c2 0x2ec45f1c28500ce)) (q (w 0x2f96109820d0392 0x2f9e14a85950bdd 0x19025f4c0490299 0xa0a249c63d0926) (w 0x26d43004beb8106 0x2fbe1e3851897db 0xe5a5f8c2891191 0x2fce23688db0016)))) (q (q (q (w 0x18a410d83bb0b69 0x2fd62d5858a8777 0x108a5fbc51d0c81 0x2fe629d8451014e) (w 0x2fee577834d0c85 0x19125fec655151d 0x1f12477c56711de 0x16d25ffc85d09a6)) (q (w 0x134c3e64c01876e 0x13344484c038996 0x1f2a602cc030fae 0x1162603c87d09ba) (w 0x146a604c36b06da 0x301c4434c0b88c6 0xec452a4c05980a 0x13343e94c0d896e))) (q (q (w 0x19c1404c0f911a 0x304e244846c9823 0xdb429485e30c85 0x30466088284982b) (w 0x190403083fd00fd 0x180260bc187031a 0x30662318545104a 0x22c61b483db1161)) (q (w 0xcbc198823b16c5 0x30762ee86409837 0x307e42484331079 0x1582610c0630101) (w 0x26c41e4c2393f6 0x1bfc0478662984b 0x24de19d8936984f 0x27d259dc62f1675)))))) (q (q (q (q (q (w 0x300c60349f58a7a 0x2a1629e8a849807 0x40259bc62d166d 0x4c3b541018682) (w 0x2da629e8b688ed7 0x2cb25e6c1331799 0x14f457843b5876a 0x22be31688ae95e3)) (q (w 0x2e8a579c65115e5 0x192c5f34b2d839a 0x2f9e32a83549747 0x23e2383c35d0e0d) (w 0x6ac5ca48f98a7a 0x23ce32588f2972b 0x7523b0c64d0ec1 0x15c43c341d58352))) (q (q (w 0x258632789608f0f 0x2d92578c4ed15e1 0x194c3464b65801e 0x12162568484980f) (w 0x2342256c53d11ed 0x192c58648d18ca6 0x2c3612d85e291ef 0x197632e86790139)) (q (w 0x782614c5670b01 0x96c1224c2b804e 0x27ca122c2811822 0x8d42b64c2d88ba) (w 0x162c58985b4985f 0x30ce35381e09863 0x30d63d7843710e1 0x2d9a61bc5310c7d)))) (q (q (q (w 0x4c3a24c398026 0x164261dc00d0022 0x151443e4bad975a 0x30fe1e3851a987b) (w 0x170a620c56d1861 0x2c0b44c43878e 0x311e0778168988b 0xa14608802f015d)) (q (w 0x312e1de80509893 0x202626c62f0c7d 0x29c0664c4f87fa 0x314e23185fa98a3) (w 0xcb262ac25b0659 0x4c0db42f785ee 0x1daa62bc00d0022 0x4c0d84c598586))) (q (q (w 0x1b8e34e86e298b7 0x2d5c198806d02d1 0x317e2ca861a98bb 0x1522630c1130cc5) (w 0xd1462c4c638882 0x1732632c3330662 0x165c37f4c678782 0x31ae317863c98d3)) (q (w 0x31aa636c6130c7d 0xebc4fb4c6f8da2 0xcb24fbc4b9097e 0x134c2a24c71866a) (w 0x18bc1fd8c6a98e7 0x31bc201861287f7 0xb94201c3fb0c5e 0x31de0f8828698eb))))) (q (q (q (q (w 0x31ba63cc25d1821 0x100a63dc40304c2 0x18bc4de4c7d8586 0x24243888410937b) (w 0x4400987be98ff 0x19544654c81801a 0x321634b89149907 0x6ca643c23116ad)) (q (w 0x201a644c013001a 0x322e0098011001a 0x323643a81db1079 0x21c236ec2270db9) (w 0x4543e54c8f878e 0x89c4234c918246 0x19343c64c939072 0x4c006880e992b))) (q (q (w 0x18403f4c978022 0x23a264cc18d030e 0x57c4534c9b8c9a 0x242e4858210993b) (w 0x57c64fc1530fc1 0x1f1408b88509943 0x1f0c08b883e9947 0x2f2441e4ca59922)) (q (w 0x243448a4ca7908e 0x4400a490d84ea 0x4c00687089953 0x76c1084cab8022) (w 0x32be044890c995b 0x10425b6cb6d0d41 0x48c1794cb18136 0x32d614a83569967)))) (q (q (q (w 0x2418483010269 0x26c4384cb7801e 0x32ee04786609973 0x267a61ec7231879) (w 0x77265ec2930112 0xf1c44d41dd88c6 0x32fe207840d06f2 0x3306329864f1149)) (q (w 0x33c0658215054d 0xc241858c8a842b 0x141e24785069987 0xbf2501c1cd1405) (w 0x1b5c0c8810d12aa 0xc54374820d116a 0xc44166833713aa 0x3f40a043118276))) (q (q (w 0x195c37f867d074e 0xc942a580570cc6 0x1b5c342873f0326 0x148c290851f116a) (w 0x1d8437486eb0dde 0x44c087864f06aa 0xe9410089448283 0x180c1728621062a)) (q (w 0x1474290851f0c7e 0x233c39f85470a96 0x185432386eb0dde 0x27b431f46218c9e) (w 0x19f632786470a3a 0x259c33b829b0139 0x16432b865b0cbe 0x64c53c810f0226)))))))) (q (q (q (q (q (q (q (w 0x1cec48187290322 0x20aa36bc5470e86 0x197c1428657011e 0x83408781130106) (w 0xc540c881930402 0x18fc3c282e51206 0xa2436b851d0cfa 0xcd419c862106b2)) (q (w 0x4ec32786150c8e 0x202443f88610802 0xd540a088b88c43 0x21fc404887d0c42) (w 0x14fc09d8c0310c2 0x1854327815f0622 0x203421d88de8283 0x19cc34e8367007e))) (q (q (w 0xcec19c80fd0cfe 0xeac00d80db06be 0xd642b882090906 0x4f425384a906aa) (w 0x1ba430f861d027e 0x22d4467868512b6 0x50408b8a150d22 0x1854601815f0622)) (q (w 0x1f9a00dc13b0c9e 0xfe323833b186e 0x1f9a06dc1f317c1 0x195428e893715de) (w 0x4ee0f4828481fb 0x57c0a0c0890325 0xc461138cae83d3 0x1bfc21c88f70a91)))) (q (q (q (w 0x1bf21b3c4d509b2 0x202a1d5c4d509b2 0x2922241c2a3054a 0xa54415462189b2) (w 0x19f6162832e8ce7 0x24ca33fc02303c5 0x30ac2c0468582ca 0x78a34ec59514ce)) (q (w 0x176236bc65f0d4a 0x8fc14143eb87d6 0x27c4d345d993ae 0x1d864f285be8e53) (w 0x2eb23c2c0a90505 0x56c32b48df8062 0x24de0f58bf482b7 0x202a387c70f0d41))) (q (q (w 0x11442b0495580ee 0x57c4e049a78a76 0x14ec59189a693db 0x15742958bdc934f) (w 0x29265488a170ac2 0x238a4f6c2bb13d9 0x64c19288e38106 0x2f8604182849647)) (q (w 0x2c8e481866f1645 0x195a5fac1d104fd 0x112450b4c2b823e 0x32be1d186f4986f) (w 0x17c42a485d317ed 0x1bb4377866b0e7e 0x31a621c8c6897ef 0x1a82662c72b1455))))) (q (q (q (q (w 0x28142ad4b239646 0x1f7629187dc998f 0x182a664c6531109 0x1a9432f4ccb88ee) (w 0xa245fe887c8d4b 0xa246648a8e999b 0x87c5f58914999f 0x57c4848a530cda)) (q (w 0x2144664883f0576 0x19b44614ccf999e 0x158a668c9cb0da6 0x334e27e860d17ba) (w 0x63266ac16314a5 0x123c31f4cd78922 0x157c27a8bdc99b3 0x95c1a74cdb8aba))) (q (q (w 0x337615d89c0869f 0x317a66fcb2310a1 0x240c4614ce18c96 0x1a3c36c898099c7) (w 0x339e291878c99cb 0xbba674c11f0329 0x55c0ad4ceb83a6 0x30aa0adc65f02af)) (q (w 0x74c1584c2b8236 0x33b6110822503b2 0x27123b8c2270ee1 0x296c3504cef83a6) (w 0x158429789fe94b7 0x1b54656452f8abe 0x2142678c6550d42 0x21f432a883f1216)))) (q (q (q (w 0xc8413683529217 0x1e4435086d90de2 0x20fc428890b0576 0x21f432a8ccf1056) (w 0x17f4665860084db 0x1b2c3bd81cf0643 0x3352485c65f0cca 0x18040708661044a)) (q (w 0x294a665c7910ede 0x332c0e7822702ae 0x7640e0865f0d96 0x1bcc36a821119d6) (w 0x218467882bb0d42 0x20ac41f880910fe 0xce443e8655199e 0x9b6428826d066e))) (q (q (w 0x2212365c0951975 0x30ac32f4cbb852a 0x335634b81969997 0x332a675c6070381) (w 0x294c66a82250442 0x26c404887f10c2 0x8440af81d310de 0x66c4a586a10daa)) (q (w 0x3294379494b8576 0xcec19b87e71296 0x332441f82bb13da 0x9b4667882b10a2) (w 0x252e32a8ab284db 0x27b618083051015 0x137e34f872709bd 0x18f2393c5931259)))))) (q (q (q (q (q (w 0x1802665c2e505c2 0xa245474ccf8ace 0x33c628e88e699ab 0xb8417f863f180a) (w 0x21f432a826d05ca 0xcdc332836699e7 0xd5430f829d0532 0x1cec3b3877f06b2)) (q (w 0x22042ca88e10dd2 0x2144404887f10c2 0x221c2db887d0caa 0xc0c00d87ca86cf) (w 0xa0411a8cf31016 0x3334428836703e6 0x9b43168649110e 0xd9e09389328037))) (q (q (w 0x9b45f281f31881 0xcdc352869c9883 0xd542b3829d0532 0x1e4c374874b06b2) (w 0x202443f888111c2 0x221c32a826d05d6 0x6c4418c4110a2 0x6e415888510fa)) (q (w 0x1a8234ec8e11235 0x10cc5fb4ccd99c6 0xa2412e886f06b2 0x7cc4cc82810836) (w 0x8d42e585cd0ad6 0x192432a89ed0bbe 0x338e43e826d0c5a 0x15fc679c0270cc1)))) (q (q (q (w 0x170c2f383cd0b02 0xc8415f83190b7e 0xa742cb81c10ef6 0x1d2c1ac835513aa) (w 0x1e4c37487590ede 0x22042b388e10f22 0x1954404887f10c2 0x91c44188510c2a)) (q (w 0x17ca67ac26d13da 0x11042b6866b0e4e 0x120c1ac87ad0dda 0x1bb613686550512) (w 0x1eb414f844101f9 0x18945d68643014e 0x15b44968b130062 0xa14140824504ae))) (q (q (w 0x27b467a81f30dda 0x338c13688510602 0x21f441588850036 0x3f610d8a6c8037) (w 0x2214376c7890d19 0x21f4536c6550e4f 0x338e51c886e9627 0x176a00dcb130035)) (q (w 0xf8c2ed4af995f2 0x2c4e14a88be8bb7 0xc824f6c9ed04d9 0x18945fd4cf58ef6) (w 0x1e443ac85c299ef 0x252a67dc56719f3 0x2fdc3464cfd866a 0x338a5fbc2950866))))) (q (q (q (q (w 0x2452671c53b02be 0x6742974cff8136 0x26c3d6886f08a2 0x34060af819303d2) (w 0xd62591c2891645 0x19644374d038c9e 0x87c67d83c1078e 0xa24142828303e2)) (q (w 0x19b448a80831a06 0x221c32788811212 0x1ba4620826d10a2 0x193c5aa888311c2) (w 0x32ec34e4c41910e 0x20ac4438d038c9e 0xb2a620cc411a0b 0x20c08689c9001e))) (q (q (w 0x2382683c9151186 0x2c8c1ab4d099992 0x33ea685c8511647 0xe0419083c70632) (w 0x197c33286f70ef6 0x23bc2c085990742 0x7cc44088850ace 0x2454683801d03a2)) (q (w 0x2aa4481876f0e96 0x21fc35087910f26 0x9b444186151012 0xcdc1c0c85102be) (w 0x21440af8d0b0672 0x310468486e916aa 0x32ec1ab43a19992 0x1f9c34b8d009a0f)))) (q (q (q (w 0x20ac00d8d070676 0x342437488510742 0x20aa1d0ccc91882 0xa2466f8c4199c6) (w 0x193c47086e906ae 0x6c428815f110e 0x3d40c34cdf8742 0xbf4165819d01d6)) (q (w 0x2aa4571810d0f5a 0x2214670888103e6 0x23843bf886f04da 0x14ec0af88870c9e) (w 0x1f9c298803f0c06 0xcd400d88510676 0x27aa01fc3a119be 0xfc62040eb878e))) (q (q (w 0x6c1d088870c9e 0x1ba4591403f90a2 0x27ae428815f11c2 0x19044f685df0701) (w 0xcec19b87e70a62 0x21444f583350672 0xfc00d83a10c8e 0x338c00d403f9992)) (q (w 0xfc4158cc910a2 0x27fc2ae401b8742 0xe060cf8cda807f 0xe8645a82af13a1) (w 0x27461a083451499 0x27ae14980891549 0x2c724f6c4630bfd 0x2c763238aa58476))))))) (q (q (q (q (q (q (w 0x3400881b105f9 0xbc2591cc590026 0x19844ec4c41940e 0x99412d833099b7) (w 0x338e24f85fe99bf 0x34061ad835f0955 0x4b2683c66d1691 0x20c0e88271050a)) (q (w 0x2d843504d098512 0xd62685c29316c3 0x258c5314d0d8536 0x262c34749638246) (w 0x1b8e371833e9317 0x1b8a687c69714c5 0x2a44f44d11859e 0x345668787de9a27))) (q (q (w 0xa1a68bc08b1359 0x48c3794d198156 0x20d60a988349a37 0x2f043d584330f6d) (w 0x3476250840e9783 0x342a4bdc64712f5 0x163a685c21f0112 0x34243824d1f8b56)) (q (w 0x5fc0bb832e9a43 0x1ba4189417f8c8e 0xa8c141431391c2 0x26c0ca4d238462) (w 0xa12693c1171a4b 0xa12694c2a503ce 0x3222695c1e70426 0x2cec1644c898022)))) (q (q (q (w 0x27b2696c16502ee 0x1e924f6c7910ede 0xabc0968d0b0de6 0x34c61848b3c9a5f) (w 0x1e925b0c21f16c1 0x4b469781231a16 0x191c1a481990662 0x1f6422f85fe9a17)) (q (w 0x57404a876f0fd6 0x2aa44d6879102a6 0x34bc3b78ce29a5f 0xf74301812d0f22) (w 0x183412d86410a6e 0xcc43b58647124a 0x342a29bc2af0c8e 0x2cf429b4ce39a5a))) (q (q (w 0x338c185876b068e 0x190229bc3090992 0x191c59ec25b19e2 0xc24185876a99c7) (w 0xcc43238b3d19e3 0x346c4184b3d8c8e 0x34c41578b3d11ce 0x256c2a245378a6e)) (q (w 0x148c5094b3d8d22 0x27ac3d74a138f2a 0x258a685c8410332 0x14dc4208d0b134a) (w 0x322229bc12d055e 0x190412d8d0b8616 0xd240bf832d1676 0x127c28b417f8c8e))))) (q (q (q (q (w 0x2aa428e8d2f8e62 0x322412d86411212 0xcbc196814f0616 0x5a2698c3090c8e) (w 0x2122699c0130022 0x22fc55482950246 0x34d619a812d029e 0x34d669a8d0b0665)) (q (w 0xc243238d31068e 0x338c68788409a63 0xcb4184830b1912 0x338e323832f029e) (w 0xd0c1a386471a69 0x14de29b8d3119c6 0x1732671c0890f6d 0x191c11c85df18ba))) (q (q (w 0x14de18385369a63 0x195469ac653111d 0x25a229bc5371a6f 0x2d84198496983b6) (w 0x22414986471a5a 0x6643d683070692 0x25ca5b0c655025a 0x11cc1ef808f1856)) (q (w 0x240c28b851916b2 0x1a8447389870746 0x148c55487910f1a 0x2546134d2d82a6) (w 0x2d64233847307be 0xe8c48185170a32 0x1e3435088e7130e 0xe8e0a985230f22)))) (q (q (q (w 0x4b45b084738fce 0x1954404887f10c2 0x2d8629e853710fa 0x202443f88610745) (w 0x5fc3f3853d025a 0x19545b0853d10fa 0x5fe29e853710fa 0x4b468d83130f49)) (q (w 0xe0a29bc2af1322 0x278c2a34b618e06 0x1bbc467873f0c3a 0x66429b46eb8dd6) (w 0xabc68d453782fe 0x1f7c291883493c7 0x264429e89e312de 0x1ee229bc17f0a6e))) (q (q (w 0x1c6c31f48358626 0x1c6e32388e70a3a 0x4b441a89e38996 0x1fca41ac1990692) (w 0x21b444c881f0746 0x21a440b83a2984f 0x316269cc7ef112a 0x1672596cb2d0606)) (q (w 0x1c04300839d0ace 0x147c3f187eb08c6 0x1c8c4da85230a42 0x24243c988e711d2) (w 0x309c2658b2d1a72 0x20d4157812d0802 0x14de0bf89910a6e 0x16763d284411091)))))) (q (q (q (q (q (w 0x4b40cc89f1151d 0x2a3c68489ac906b 0x240c6908358965b 0x309c0964d218de2) (w 0xa2c16886e2984f 0x23945598d1b051e 0x284c3ec87eb151e 0x291c3ef4a138996)) (q (w 0xc5c61384cb1426 0x5fc4c88835025a 0xc0c17f8b229427 0x191c1a38c54948f) (w 0x346e1a38d3098ab 0x2aa2698c4cb11c9 0x34be47389091a5e 0x2aa4391850f094d))) (q (q (w 0x132c287c90911ce 0x34e662a8a47021a 0x1904301851d0f01 0x132c569864718d6) (w 0x284c41a8c271a72 0x14de0bf89910a6e 0x6643c0c3130f5d 0xcf44ec4835825a)) (q (w 0x2d64365835906aa 0x2aa4374866d023a 0x2694509c8e11212 0x203443188350fd2) (w 0x264409685371112 0x10e437a453782fe 0x11ce0cc8472906b 0x264429b83130f59)))) (q (q (q (w 0x11cc29e812d02fe 0x218443f880910fa 0x4b40bf89910a6e 0xd1c595417f8a7a) (w 0x5fc29f44738c8e 0x2cae3238cde8a6f 0xc4c3d54c2798de 0x2fde3238bf699bf)) (q (w 0x191c1978c270ed5 0x229269cc347184f 0x72469c49e393c6 0x2cfe3238b3e9a73) (w 0x20144398d2d0fc9 0x1a32696c83d10be 0xcca69dcaf3126a 0x28e269ec76b1912))) (q (q (w 0x10ac49e4d3f934a 0x151c145828f067a 0x24f61aa86210a92 0x1eda685cd0b0659) (w 0xd2466f831317ee 0x19540bf812d034a 0x4b469a8780834b 0x19c437441a5834a)) (q (w 0x1e060cc8d2c8ce3 0x342a6a0c239167d 0x342e184864719e2 0x26c0c985231989) (w 0x2fdc3f88b911142 0x33161848d0b1a82 0x191c6448d330665 0xd1c678830b1a17))))) (q (q (q (q (w 0x6641848781198a 0x269434a47818caa 0x21c404d8d350d2b 0xd623c0c1990f02) (w 0x21c2338c6470ce2 0x33164c881991a5a 0x19c4374873b1279 0x22940c98523116a)) (q (w 0x21ac5c8881b112e 0x9e249ec09b0fe2 0x1ade0d581a90d6e 0x26440968bf71279) (w 0x331469f899115a6 0x6940cc87811322 0xc1c3c0c17f025a 0x2fde5698670927b))) (q (q (w 0x201443983a30fc9 0x664096887110be 0x1cec57988a4998b 0x1fcc2918b59116a) (w 0x33c6096809b1122 0x198c10f802304f1 0x53c06e815d0662 0x136421581930dfe)) (q (w 0x26b435e890309aa 0x1f6435088e7192a 0x26c32387e30fd6 0x291a696c09b15ba) (w 0x31fa696cd2d068e 0x144437f8663004a 0x64c31080dd02ba 0x24244d689030e7e)))) (q (q (q (w 0x1f8c3f587d90d42 0x34b429185210a3e 0x33c434a809b025e 0x5fc662812d0136) (w 0x1e0429b893d1322 0x34ba0bfc1a50332 0x33343d341a582be 0x4b450880890246)) (q (w 0x20e44f587a68a6f 0x6c0968537190a 0x1a5669b817f0a6f 0x21543c0c3a30fc1) (w 0x345249ec7fd109a 0x24f40d2815f0a46 0x339249ec12d0caa 0x2694429890f0676))) (w 0x6c49e88410fd2 0x5fc34a8199127b 0xd2b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,14362820694),(21,109962371203209),(24,127008760782983),(31,9187491980684071370912),(109,1067480117562171565),(117,13355929156954645553199),(126,127008761110697),(128,8117409665079062012051),(150,1425454),(157,792729753027199111),(160,157233317101585),(164,66498926812497295967461516),(171,14351864159359312551942),(173,2028404386283927211470834052063238),(181,12483526811),(182,1013426478418354376),(191,8265145750554798203033),(210,576514084792098875),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(231,194620672491619),(234,2089335797133173826439968242941962),(235,13208413748962376736809),(238,1666395639640449079),(240,10846928735012546469894),(241,10847144907794660253702),(242,10847144912192706764806),(244,157234122579985),(252,69823804979453883109982342),(253,69520097640890996886749318),(254,1035927981128999046),(255,1035927981531652230),(264,170428262178854),(266,62870562861605474578579596),(277,10994520702001000833034),(278,10994736874783114616842),(279,10994736881380184383498),(289,1053937981860438154),(290,8744810635517526139046),(296,7504788689187307978678088982134850),(310,117660227911766),(328,13577348635934796931113),(340,11879694480),(341,14832787602),(344,16616688732438838669006218255830958086),(348,14228807835),(352,11289668611578937106450),(356,100067639189650),(357,837770147146154130),(363,15385107008019447037972),(365,1126034062026645683),(371,1126036262123962580),(379,9224218816401340973223),(392,481917598943272977),(393,8590319633),(399,1126036810805772469),(400,13726043988679308247090),(423,851282596235403420),(435,64684283546847403920375894),(448,1013431976714248337),(449,12027736546106405347334),(450,12027736550504451858438),(457,8523395679932774801543),(464,10589557101030798262323),(465,38689316013368326393970717),(469,122408203798460336674799682),(474,122060220801225),(477,1908953),(487,12175328513094859710474),(499,30226208005707572233650182),(501,269902968788200383292715319340),(509,1099006964556849324),(513,9150639006239386140844),(521,1117019716349272262),(557,123159598211216),(559,247614305056154502556540813318),(569,1058468520529338522),(577,7896017208799139078230),(578,977399330801049742),(582,14832836817),(585,1126029663242092732),(586,121508115734677),(587,576517383058546767),(598,968387729405624455),(599,9187577545776375971992),(623,2434136767347830231678982132613144),(631,119311441690777),(635,136903761952921),(639,119305602343004),(642,1117015867454570648),(643,9150688561780017922200),(644,8302034753246746378385),(647,576514084523663382),(658,124803160637522),(663,9187491980683265704093),(665,576527280341000280),(667,7896044233145615253632),(674,188022394642454),(684,11807042228035825639512),(692,1126029664449683595),(693,1884387),(694,1917155),(700,13282196222757367775281),(710,1121520017173250208),(715,15089945614031377539106),(718,819734303528853558),(719,2150183021712667094620374800023562),(721,13282160193960348811304),(722,13282196222757367775272),(723,7302553858654636807934968194465862),(729,1121530463070650568),(743,481935742965358606),(748,9224430507023834407051),(749,1639371844329496620),(762,13208395735113958842438),(773,1675405039931916340),(784,12987084355170791448649),(796,1441222253462577195),(802,3473536),(811,14351864145614343323654),(812,69521425946094037854437510),(813,14499438098204019736582),(814,1582191371073917348503010435743750),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,229255959691314),(820,231450889044006),(821,3481969),(822,3514655),(823,3547451),(824,67404551261530793565347854),(825,963865985352908849),(826,3186959),(829,3481873),(830,9224218816401206624403),(831,10847144907794660253719),(832,3186967),(834,64684431138816591129526358),(835,3514649),(836,3416349),(837,3514653),(838,175930451304495),(842,67708074110146495737241753),(843,2351232),(844,14499591230488700059682),(845,14647165183078376472610),(846,8590925872),(847,14499591248083033849922),(848,3539072),(849,8228094636420488282251),(850,10884029392041627942946),(852,3285287),(854,2028384577127457100133599765872650),(857,85769423954013),(859,247725470450475022),(860,2482304),(862,3547439),(864,2271877479334687806636249575604240),(865,3186995),(866,3219763),(869,14942159963120948363279),(870,3383607),(871,616564265231091863081573466134),(872,9224489064268377325748),(874,3547447),(875,2069053383298060412922936460328966),(876,3416379),(877,3039547),(878,32644945066126123295170586),(880,75566128632955950789484595),(881,247606446115881701997610811420),(882,3350845),(883,80273610948675),(885,97025521242857952856776792),(886,8590860335),(888,3547457),(889,70372435574806),(890,2028448957264014187361744988487686),(891,3187015),(892,14647165200672710262850),(893,3219787),(894,14942313105852063088706),(895,15052993570294320398402),(896,188022394642502),(898,157236001693710),(899,262473514573395310948597170186),(900,1035908187906162790),(901,262466865186225991416331452422),(902,3383631),(903,576493741612023834),(904,3514703),(909,8228094603981270818904),(911,4722803382616941322262),(913,3514711),(915,117656334811183),(916,842269899086766219),(917,2842911),(920,3514715),(924,80273610948720),(927,3514721),(928,702641815480746012),(930,1116972981198831736),(933,3449191),(934,238047958712342),(937,1053922586415644778),(939,13318846477486608433158),(940,3416427),(941,4280131072690821414986),(942,3948044635120364765226),(944,1914089222441812010),(946,20106601897586841678289148997976522786),(948,137454792966261),(949,98968060395688),(951,3416435),(952,4722848401019082522671),(958,157236001726489),(960,3772914462260783750868284398231586),(961,175930450862109),(962,932341891634380939),(963,2454431560583041301546289728946210),(964,2629760),(965,1121520016837714127),(966,70375254491216),(967,1126034063167815853),(968,3408000),(969,3440768),(970,157236001693725),(971,2809984),(972,360331405865205774),(976,8634076139976448901318),(977,3394592767815082098710),(991,684627416971264024),(992,137453718962357),(1005,9224493561819617132744),(1006,1558298802887548957),(1018,1117021915305377992),(1019,175934545068080),(1021,819735405792378934),(1023,837749804301860922),(1025,1666395639304904723),(1027,927821796849270862),(1029,963869287847886934),(1031,1008886590141939808),(1034,4722830401465389539342),(1036,13208332681419164295238),(1038,164715443065075300034506961113725666656290),(1040,2842752),(1042,3039575),(1046,116009685147786),(1047,8191327264457945694343),(1048,6973711533054597242934),(1050,153824247165813226898073070755602438897670),(1107,157233853972505),(1108,12322934001327489499206),(1109,100954456531801670307889222),(1110,196819561537603),(1111,129207381868717),(1112,8634076139426289926282),(1113,2068998919981883390543564107759622),(1114,3383583),(1115,2629919),(1116,21542158358),(1117,9150621011627119288416),(1118,9150621011629736509529),(1119,8590426160),(1120,1117015863091658841),(1121,19193618454),(1122,1288165845353037846),(1123,8670969627573977489550),(1124,29059186736),(1125,19261292592),(1126,1126002723125698587),(1127,3449209),(1128,544997684231733295),(1129,175930451304465),(1130,123157785346075),(1131,3383599),(1132,9224430485583491883162),(1133,999917878962192582),(1134,126456320278555),(1135,8523413693231168536719),(1136,3383424),(1137,96768767647759),(1138,70376865300568),(1139,70375254491224),(1140,70375254458448),(1141,1035907085978312785),(1142,3481959),(1143,576519583088295974),(1144,100617260703894),(1145,544999334170386520),(1146,1117019716349132998),(1147,500915750973232424705161973518060919259202),(1148,1040449725315334286),(1149,8191331766408306016398),(1150,1067423488015138896),(1151,576522881690370096),(1152,116562259992721),(1153,3547423),(1154,1058448728514674830),(1155,11142297321521979711530),(1156,3506304),(1157,61479228956678916948735770943967002658),(1158,265738769448386574),(1159,157236001726519),(1160,85769423659067),(1161,108205613165563492789141574),(1162,19193618446),(1163,19194404886),(1164,11142315338119512449038),(1165,27649843248),(1166,8302034746099316695182),(1167,999917328803635350),(1168,20334198798),(1169,157233853964302),(1170,137455329452203),(1171,4722636731286102032410),(1172,2028478670243140771177216585777168),(1173,12876277769596593307714),(1174,1044962122311065775),(1175,21542125582),(1176,188022327394326),(1177,963850593868234838),(1178,2892097),(1179,1121523315976298665),(1180,3481935),(1181,2744448),(1182,8265105217608933032092),(1183,3449143),(1184,1292603468309823568),(1185,4722803382616941281354),(1186,2028448957264014187371642338213922),(1187,123709555335328),(1188,1040449725382910154),(1189,794684),(1190,15089733922307694616582),(1191,15101305032),(1192,1040432131049119914),(1193,3481903),(1194,64684172933940255078326358),(1195,2810167),(1196,157783609884694),(1197,3449175),(1198,2810143),(1199,396364600662245398),(1200,1544872125906493528),(1201,47832447205402),(1202,963870386218524806),(1203,14315123789751940145186),(1204,4722830383871055749134),(1205,1040432131183337622),(1206,1396148323769171990),(1207,9150593984536427307062),(1208,8301854576272678174774),(1209,14315123807345938333762),(1210,75564800543959785588236422),(1211,1818811),(1212,121510599155912),(1213,1004406083547447435),(1214,824241204979908742),(1215,1058448728581857446),(1216,1414163272303042586),(1217,16779059407),(1218,2892111),(1219,3416411),(1220,3247018815225405685786),(1221,157786093314074),(1222,2744607),(1223,1292577078822617102),(1224,16644833409),(1225,136904634466517),(1226,396364600662237198),(1227,1044962120432017583),(1228,1040432130981970062),(1229,1035930179346415677),(1230,13208413754460270542886),(1231,70371965583374),(1232,1053965465020031072),(1233,116560246309013),(1234,123155772080155),(1235,8301967166263631487121),(1236,8191327264458348347539),(1237,999917329071677587),(1238,8590114830),(1239,1823994135250690054),(1240,576522881220673615),(1241,8523395675534191083655),(1242,3449203),(1243,70730351734181270345859210),(1244,123709890822301),(1245,1855553423341846616),(1246,102816485359770),(1247,137451504312474),(1248,576493741612089370),(1249,14564352146),(1250,2028404384168011861222355525255174),(1251,8302034751047790559389),(1252,8633913992245169733770),(1253,170428262178838),(1254,21476384896),(1255,27650400384),(1256,6973711533059362496566),(1257,1126029114626760843),(1258,175930450862133),(1259,1126029114626662539),(1260,14905419600110645796898),(1261,96218408665131),(1262,137453718380605),(1263,1666385743700254775),(1264,136355885293748),(1265,74961628910710989498622039),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1270,70376529518642),(1271,11678122033),(1272,9664077871),(1273,69521425950599287017750662),(1274,1040449725315760270),(1275,8191349782456284315798),(1276,134704738697416),(1277,123709622509772),(1278,968389382498336903),(1279,136904298930380),(1280,100615380688935),(1281,16644415640),(1282,123709286916303),(1283,1126003273485410331),(1284,1013431976714641568),(1285,1126036262123962585),(1286,1585329197751664657),(1287,136905573990569),(1289,316942876412578448345217081370),(1290,157236001456153),(1291,123709622419609),(1292,70374918864922),(1293,576519582350196815),(1294,247613398214211335395356065798),(1295,127007620407462),(1296,9187491980683735875734),(1297,30239925387278),(1298,8302034751048126152861),(1299,916185040805901156987932467227),(1300,190221686226973),(1301,1558304301116940317),(1302,1126034609567867050),(1303,4722803380417380696078),(1304,157234122432534),(1305,1040449725517127830),(1306,999913480378343563),(1307,4722911471757045719066),(1308,70374046162970),(1309,9224218816399394660499),(1310,1126002723327918234),(1311,70372703993885),(1312,1126002722589589565),(1313,30239925420054),(1314,13577312604388730871887),(1315,842273747176202390),(1316,8302034720258042044561),(1317,576509136654090262),(1318,819754099772031030),(1319,1126002722589614234),(1320,15772401851),(1321,576493191252230170),(1322,69521425955105635693084872),(1323,999913480378728583),(1324,8191286724913869807751),(1325,576490992228941846),(1326,69521425946094587946287304),(1327,9187577553475373555912),(1328,1121520017039089872),(1329,157236001693722),(1330,190221686292539),(1331,13208413754460270772294),(1332,127558852821161),(1333,136904701657257),(1334,117654254436399),(1335,8560329705974331457736),(1336,8523413693231168815209),(1337,1040455772629557383),(1338,172627285393450),(1339,56825896802486888877424785),(1340,190221686227003),(1341,792729752825897095),(1342,170430141227058),(1343,1058449279075868826),(1344,9224435015574619799756),(1345,100949475365906288218857546),(1346,1040450275608510671),(1347,157235464585233),(1348,360331405596770321),(1349,999917878961684563),(1350,193520556769360),(1351,1048624),(1352,1013431975707648145),(1353,123616539322239865447612450),(1354,8191286724913870004363),(1355,247614002861602096447494873094),(1356,13726043988679308509266),(1357,360331405865205777),(1358,508950193568432145),(1359,19194306586),(1360,190225914150986),(1361,157236001480729),(1362,9224218816400803995787),(1363,136903762043084),(1364,8590147606),(1365,1121522765549633736),(1366,8486322025257252274310),(1367,70374918905885),(1368,262466865186225991416331493382),(1369,1048636),(1370,157786093273114),(1371,70374918905882),(1372,13577380161131920351249),(1373,3039579),(1374,32439284219926),(1375,10134487066),(1376,1126034062026694813),(1377,999917878962077719),(1378,136905641001160),(1379,792729753094414482),(1380,8670969628123867496587),(1381,846849518089030855946956030024),(1382,8670969628123868012742),(1383,544757697290793403921059741836),(1384,1540279456911474713),(1385,1548416),(1386,203426093613138),(1387,1121523315976626377),(1388,901329760518984575619112189995),(1389,2028456387322359833842973107478534),(1390,8590172174),(1391,3984978661712146915407),(1392,129757137567931),(1393,70374045990929),(1394,8590417949),(1395,75566534713555746016280714),(1396,8560329705974532849870),(1397,827042477460455760500823244872),(1398,1504253408134668358),(1399,14832697501),(1400,136903627759817),(1401,1585329197751697487),(1402,1121520016703463627),(1403,21476286592),(1404,277331515718200797126260490274),(1405,8191291231262544846987),(1406,9224430507025847632010),(1407,8296332496021207130562548075782162),(1408,122105197364106410166902818),(1409,190221015138363),(1410,190221350682683),(1411,235851150450710),(1412,16616688715106468934918845048620662790),(1413,1117015867454570701),(1414,130307833036971),(1415,999917324843294791),(1416,1630361895557636173),(1417,70376327970863),(1418,29058351126),(1419,9224214310052061986962),(1420,4722803382616403951638),(1421,170436315242518),(1422,8228094636420488208523),(1423,1558304300445851707),(1424,1558304300781396027),(1425,6899906541266771706006),(1426,14757656497436332810258),(1427,12618036865563303231567),(1428,13355924648406880313355),(1429,1067475719784079514),(1430,8590254102),(1431,1040453574210543817),(1432,8117414157133615882380),(1433,999917878961135639),(1434,1040450275608486035),(1435,129207381745837),(1436,1126034062026694837),(1437,136903963140277),(1438,157785824878614),(1439,8228094636420958159018),(1440,70376529608786),(1441,1040449725315375251),(1442,842273746773524627),(1443,968376736504135827),(1444,3506273),(1445,9224214310602556022938),(1446,10402922518),(1447,129207381631133),(1448,7637771781922016583734),(1449,1040428282691272873),(1450,1925342),(1451,1126003273486385299),(1452,19193372686),(1453,1053969320290599047),(1454,1896072624640639014),(1455,8191327264457341853834),(1456,14462706763836066160646),(1457,98416425255046),(1458,9224214310052397531275),(1459,788210208669253766),(1460,968391031765778567),(1461,1040455773166624934),(1462,576487143736950822),(1463,124808462950539),(1464,68010268703105896915665053),(1465,1126020866880536749),(1466,13355929156956256165935),(1467,9187491980683870068896),(1468,1040455223813464263),(1469,1049465171377447046),(1470,15772426447),(1471,1666395640982986802),(1472,1126034063033327789),(1473,1126029114627170474),(1474,113259361722383),(1475,12322888959833724805134),(1476,70374046162966),(1477,1540279456911474743),(1478,927827290380263451),(1479,102265051283483),(1480,10469900315),(1481,100953792367898544210264078),(1482,163425616307353245215308726278),(1483,837768498281513018),(1484,810744701695393960),(1485,56826413423925238221193362),(1486,842269349062525062),(1487,9224218816400871252138),(1488,9224218816400871252141),(1489,13577348635934797389871),(1490,1126036262123700404),(1491,1126002723126616218),(1492,16644464807),(1493,69823103782471361639809159),(1494,8523413693231168536710),(1495,1126002723327983786),(1496,11745444009),(1497,127008760971335),(1498,9224214310052733231274),(1499,6862977020473640075402),(1500,129207784300717),(1501,9224214306203972616334),(1502,569519521387313862849040892038),(1503,137451504312490),(1504,113259362132049),(1505,6863013050369096958087),(1506,1008908581582118970),(1507,1504261104783188038),(1508,1504261104783187982),(1509,1504311682250915854),(1510,968374537145409671),(1511,8670987641421523443850),(1512,1035927977034801206),(1513,435806883542358030672054009992),(1514,247614305056168015007240699910),(1515,96768768680078),(1516,9224430507025579335855),(1517,1126034062966227116),(1518,123709286916241),(1519,96768768532615),(1520,96768768655375),(1521,70729023428980979902275750),(1522,128655344132265),(1523,21475631164),(1524,65289410570967669760229521),(1525,96768768688143),(1526,231453774987314),(1527,1558304301116940314),(1528,29059588224),(1529,569519521424225368697598492872),(1530,792729753094307879),(1531,8228090100376744091662),(1532,1013423729169260689),(1533,1099008064873668765),(1534,794672),(1535,9150422813659485626426),(1536,136355079921832),(1537,1008923974476701785),(1538,1117015867252736089),(1539,21475762223),(1540,117112015798416),(1541,190221350682650),(1542,70428415494743934782554318),(1543,8634085116382599127127),(1544,96768768655499),(1545,16443400338),(1546,9003065073992419737772),(1547,619036517499519420876337610896),(1548,441401147832811542),(1549,75564800543955386132258950),(1550,1126029114224517308),(1551,927841585306673206),(1552,918845935957803149),(1553,8302034750498034778272),(1554,927841582420713487),(1555,74961628910743429655625882),(1556,1612347497450889254),(1557,14351864157160289263626),(1558,69521425950597084236267603),(1559,124806315221163),(1560,1117019716348870822),(1561,14462490573459618586630),(1562,8265069165717538734161),(1563,1013429227197423769),(1564,54408119017795615619891334),(1565,1116991675178483832),(1566,15828315339213513621526),(1567,1558304300445851674),(1568,93700975238950153789595670),(1569,1630361895557521450),(1570,85772309971079),(1571,85772310077578),(1572,7600851288121161212048),(1573,1049431082355728518),(1574,134155184079035),(1575,1067447680156934282),(1576,62871780364736984255660168),(1577,203417436569687),(1578,1067475719784120493),(1579,124806650757288),(1580,842273747646120104),(1581,6641602578041531351174),(1582,9224286370945775779996),(1583,13872528070710125273191),(1584,123615100178949695544115210),(1585,12987084350772745043985),(1586,75564763632450092364177562),(1587,1126029664986677323),(1588,18777373921608059924081185396179214370),(1589,134156257820859),(1590,9224489050522871365812),(1591,9224489059317353767092),(1592,1126002723126591549),(1593,1540297598852866070),(1594,9150688571124121821356),(1595,824254950485901447),(1596,851276548451647627),(1597,75567014364920562805276849),(1598,74962034739113051467178156),(1599,576504187979350030),(1600,810742502202212376),(1601,19261038640),(1602,8590417934),(1603,9224218816400804126867),(1604,98967590625448),(1605,927840490828922958),(1606,8486430115490425069607),(1607,1008919573410086987),(1608,117657945169943),(1609,8633913996085943459883),(1610,66526963794000),(1611,1008905284121591904),(1612,544755279439118145865691332752),(1613,66526963761232),(1614,157234122645529),(1615,102265050841115),(1616,12483526683),(1617,963872585039691799),(1618,117659959230487),(1619,100953939941889616323723278),(1620,54408008319304680359378960),(1621,1035926881885814886),(1622,1396172513293557807),(1623,16617155289764583561958757454873444358),(1624,1504245711217672239),(1625,170430141227046),(1626,1441222257086529583),(1627,136901345599627),(1628,1008919572671488015),(1629,117653515935791),(1630,70371898474513),(1631,100953940049923780578500622),(1632,2031745),(1633,1121509568456892494),(1635,8302034753247350784207),(1636,14362353750),(1637,16779149493),(1638,8590417942),(1639,1666390692912054322),(1640,3959873558),(1641,75264672189037656981840017),(1642,1450112),(1643,66498926925102680015872140),(1644,1126020867686047932),(1645,2028404384168196360188290012364806),(1646,576493741612130330),(1647,927820696666095663),(1648,1693419988130340967),(1649,79172353777679),(1651,70375254392861),(1652,157233853874183),(1653,122105972420119519293669410),(1654,2028404386284037923464322595741730),(1655,136123914015001899112730721856100543578118),(1657,122406358970898688860373002),(1658,15054209561986395963442),(1659,9187541526325943967901),(1660,576519582752784426),(1661,576519583088328746),(1662,1548385),(1663,157235464855599),(1664,188022327369750),(1665,117655865049135),(1666,136353804566614),(1667,2351201),(1668,3288653839),(1669,67404514336544944867836060),(1670,175930450714641),(1671,70374583099418),(1672,247606446115877198397983440924),(1673,932341341543014539),(1675,70374045958161),(1676,932341341542989959),(1677,1058468520529338524),(1678,100948589850123809736286222),(1679,1121523314097201318),(1680,1950129013234524199),(1681,842269349196734606),(1682,157235464757270),(1683,1288077327485755417),(1684,824254950418817166),(1685,100617059377294),(1687,576514084792098842),(1688,576527280542326871),(1689,810742502202245275),(1690,15033442400),(1691,1835137),(1692,9150589466093259432090),(1693,4722875442960026689583),(1694,9224214308952684691610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6e4c086db03b9 0x1a524f5c697121d 0x341c48a4a11860e 0x33961138a52998b) (w 0x4b4678c3130f4d 0x34540cc87809a2b 0x4b43fe884d10aa 0x320c0f4478182fe)) (q (w 0x18fc3018d310f72 0x69428e8647066a 0xcdc4ec4c83917e 0x245413786cb0e1e) (w 0x2aa4484811d0cda 0x1ea43cf87b102be 0x692365cc830526 0x66454782950d66))) (q (q (w 0x6c09687810d96 0x1fa2365ca1102fe 0x7a43d781991426 0x214c0af89090cda) (w 0x1b2c444880d10c6 0x1b2e0bf801b025a 0x18623c0c3350e35 0x2642508c5750ae2)) (q (w 0x1a543658a13860e 0x1b2e32a8cf08d2b 0x320e32a853d19bd 0x320e6418d0719fd) (w 0x33fa18ec31d04e9 0x320c36546978d2e 0x1b2e34a817f025a 0x33b419183371215)))) (q (q (q (w 0x222442081db03a6 0x18541108863101a 0x26441ac4221860e 0x254c37482770442) (w 0xc4448686d90ede 0xa4c3478693116a 0x21c43d7815f19fe 0x4b45c286cb10a6)) (q (w 0x88634a853d02fe 0x22d439d8af310b5 0x1f8404d8bc516b2 0x9bc19246cb909e) (w 0x1b7e37786df06ae 0x11f406b83e9195d 0x5d446185490a8e 0x1a2c336873f02e6))) (q (q (w 0x1f9419d85230dbe 0x217c4028873171a 0x14f404a809b011e 0x4b43658cc50caa) (w 0x66434a853d02fe 0x34d448440d78442 0x21c467f81738cda 0x4b406b822190a6)) (q (w 0x35e34a853d02fe 0x22fc32a83350ce1 0x48c526417f8caa 0xc2c33883451016) (w 0x22468381950612 0xcba1f4c6550526 0x1a840a786d51636 0x195423ec6471552))))) (q (q (q (q (w 0xfa43d687a50246 0xc4a1f4ccfd025a 0xc1c1f443138caa 0x132c1a4871a87d3) (w 0x195418987ad0f72 0x4b21f4c12d07d2 0x1ea41d143138626 0xc4c3ce87b10f3e)) (q (w 0xc4e1f48655025a 0x191c1968c551911 0x1a8436a8cb287d3 0x56441a46718caa) (w 0x130c2648d2f0f1a 0x132421e88e88d17 0x4b432a86ec8d2b 0x1a8469086708d97))) (q (q (w 0x19c636588490caa 0x29b2365c2951091 0xd62338c12d0ce2 0x2cb43a646df92ce) (w 0x20d632a874d8d42 0x1e344c383df0a31 0x19c21efc5210f22 0x8dc1984a6d860e)) (q (w 0x2940fb8baa9637 0x2d2a596c0410256 0x59c3424b4b8c8e 0x195437689e28d0b) (w 0x1a3444249e38692 0x278c3934b8d8de2 0x1dc0c447278caa 0x2eae1818c2693c7)))) (q (q (q (w 0x3112393c7270259 0x1a343594c278012 0x1a8421486f10f1a 0xb1c0b480a1019e) (w 0x31bc63d8c5504ce 0xbfc6998d1b068e 0x195409686470606 0xc4c3388a6d0e4e)) (q (w 0x8e42e5431381ae 0x4462c89bc8d1b 0x31563b58d0a988b 0xc4c18182ff1a72) (w 0x14fc3388a6d0e4e 0xcc412c81828627 0x2c6a338c647068a 0x32a2393c647068a))) (q (q (w 0x34f2536c00d0026 0x2c6e3238343068e 0x31be004800b02dd 0x31ee009801102dd) (w 0x20e2641ccd5019d 0x2846414ca982be 0x2fa2641c65502de 0x2cc429a8aef09ee)) (q (w 0x2fa603b834d01fe 0x9a457785df0fb5 0x320c66a844f0896 0x1dc1a686550c8e) (w 0x14dc5f4816f00d6 0x259663789650caa 0xc244b2830b18f5 0x12466a80d292cb)))))) (q (q (q (q (q (w 0x1dc0c48aef089e 0x61263dc655069a 0x27ac5264c8380f2 0x31ec184830b172e) (w 0x195400d853712ca 0x25961a689e28a6f 0xc4c06b85370a7d 0x4140c24537860e)) (q (w 0x191c29a8b7293c7 0xa4c18849eb869a 0xc4c29b893c8623 0x1bac1ac4537860e) (w 0x22fc19a86550c8e 0x216a375c4cb0caa 0x2174375893d852a 0xa5445246eb825a))) (q (q (w 0x32be0968bfd18f7 0x2a3c13787810e1d 0x57c5a4866d122a 0x4b43758caf0996) (w 0xc4c29b801b0caa 0x2ff414a88788627 0xc4c29e812d0a6f 0x5fe04d817e8dd7)) (q (w 0x21ac66d4781825a 0xb22657c295112e 0xc241858c8917d2 0x10325f4c9f11722) (w 0xcba66dc78d0a22 0x434323833117d2 0x19b40c98ad3029e 0x26c32a8b49135a)))) (q (q (q (w 0x1bac3c0812d052a 0x5fa06bc30701ae 0xc4c29e887b18f6 0x14da06bc0d7025a) (w 0xb54371417f8a7a 0x195430d85750a6f 0x1d3c4358c2a8dd7 0x1adc0ed86eb0b46)) (q (w 0xcbc10f82af04f2 0x18840a7815d0662 0x1af43bf8b590326 0x1a84470866d0e7e) (w 0x195432388351692 0xa3c19a809b062e 0x5fc3c082950516 0x1b2c06b812d0626))) (q (q (w 0x4b4189817f0f02 0x1a0e34181248b47 0x252a35bc6b904f1 0xb0c5d545a38b46) (w 0x19b40c9814f065e 0x185404d86471692 0x168c4a5812d066a 0xc4c06b812d02fe)) (q (w 0x1bc461586de81af 0x23c32a86a11552 0x3314439880510be 0x57c41e812d066e) (w 0x5fe29e884f1296 0x336c2d1c43310b5 0x19b43888cff0326 0x1ae604d86551692))))) (q (q (q (q (w 0x5fa365c33b0f39 0x4b418980d70d72 0x33fc63d88ca82ff 0x5fc183885d10f6) (w 0xc4c29e8655025a 0x24f4096417f81ae 0xeac38d46b997fa 0x21cc5fe89d907be)) (q (w 0x14f432a885f100a 0xcdc096815f066a 0x5fc32a86b90d2e 0x252c096831301ae) (w 0x210419a847c81af 0x21f442081231a6a 0x35c448830701ae 0x5fc69a8ab282ff))) (q (q (w 0x193c376417f81ae 0x4b41d5c88f0627 0x298a0bfc0d702fe 0x5fc429815f02e6) (w 0x5ce06b887d1082 0x4b418383ab1121 0x32a0b9c17301ae 0x194c589417f80e6)) (q (w 0x111e38c84468757 0x21c404d8d3517ed 0x223a23ec8530a7a 0x5cc23e86b9852a) (w 0x2a3a23ec0d7025a 0x86c53446df9426 0xcdc1128cee8dd7 0x9dc08d811f0672)))) (q (q (q (w 0x1af40cb835304ea 0x2424350866d0de2 0x2104431880d1112 0x57c29e88710136) (w 0x11f409686df1a6a 0x35c35c80d702e6 0xf9c28b40d7825a 0x191c57e41738a32)) (q (w 0xd4e1bc8584844b 0x202a1f3c48d0309 0x4c3a0447d8682 0x2e5a36fc011001a) (w 0x23a238dc34d0696 0x1ce23a0c4c9085e 0x1d3e008800d0026 0xaec3c0c4630c01))) (q (q (w 0x225c4358944906b 0x984064493d9036 0x1a2e34588e6928b 0x1bfa509c1d11765) (w 0x2540c7866307be 0x89c53a4a69811e 0x2bf62918a2a94eb 0x2c4e0ae83cd0a35)) (q (w 0x1f8212ac2551911 0x310a57ec85915fa 0x5440c94bab8ace 0xf1c0a98a9c9767) (w 0x216c62f885c953b 0x25045ac4be990ae 0x89c4504bf78a46 0x26c13a4c5f90b6))))))) (q (q (q (q (q (q (w 0x331604d884e98f7 0x336e48a8b590fc1 0x89266fc58f0ad5 0x272a62bcc571912) (w 0x25ec0b44ced8246 0x45c2874cef865e 0xde444e450f899a 0x1f2426e887a99e3)) (q (w 0x342e67f885a9a0f 0x213a68ac4dd10b9 0x1f12690c8510a7a 0x5043d64d159a2a) (w 0x34b626687d08283 0x34c60c9872b17dd 0x34d62a2895d1185 0x34e617d84b50b21))) (q (q (w 0x644044815f0f4d 0xdb42854d3f832a 0x4c409981b69a83 0x351648a885a9a87) (w 0xe342098b2f11e9 0x351e1c684bc91eb 0x316a6a4c2410ba1 0x26ea62dc011001a)) (q (w 0x57c55f49bb91c2 0x6440af8cc49a97 0xebc2854d4d832a 0x26ea285c4b9097e) (w 0xe3447d4d4f8b2a 0x354e21987c89aa3 0x1fc26aac1d516d9 0x21ac40d88970746)))) (q (q (q (w 0x248649082748747 0x221262ecc5d0ba1 0x220a6abc7d5099a 0x13344284d59981e) (w 0x13343f34d5b8f8a 0xee40284d5d8f76 0x312a067c0c9019e 0x99c62743b9843a)) (q (w 0x1c9e0b387269897 0x2ae238dc3490e35 0x14f46a84ab98ca6 0x1ab60d586ac989f) (w 0xfaa4d3c199134d 0x66452443eb8ae6 0x2be62b98af89493 0x34ea158c1ad0561))) (q (q (w 0x14f447a4d3b8caa 0x1886326862091eb 0x21826a8c64f151d 0x32226afc35b0e02) (w 0xdc41df4d6184b6 0x14ac66b855c9ac7 0x335e21b8b868a57 0x25fa680cd0110c1)) (q (w 0xb1c0da4d6583ce 0x35a60f98c309acf 0x214642884cb10a5 0x30c2592c0071649) (w 0x9c54b4c318436 0xdc456145818b02 0x35ae0a883229587 0xa02545c4c11515))))) (q (q (q (q (w 0x12842bf4be397c6 0x2214265888e9adb 0x214442e4d6f914a 0x35c6303878690a3) (w 0x35ce1b881d11339 0xdc43008a010b09 0x280625c84bd08ba 0x306a6bac37114cd)) (q (w 0x322260dc13701de 0x159c5004d778462 0xa0c12c80ce9af3 0x9ce14a82729af7) (w 0xb2a6bec12f12f9 0x31126bfc2fd01f2 0x36063178331068e 0x31166c082371889))) (q (q (w 0x1a726c0c6ed0259 0x8dc63e469d852a 0x18bc198832f0482 0xcbc16381b28483) (w 0x4bc1b34c7d8662 0xe8c1a4824086cf 0xe8a120cd81025a 0x4b41208c7d0692)) (q (w 0xe8a120cd810c5e 0xe8a6c1c12d02ce 0x9046c1873902ca 0x215a120cd81025a) (w 0x28456443a3999a 0x12457789649593 0xdba6c1c0cb042a 0x113c2258aef13c6)))) (q (q (q (w 0x112e03980a11b06 0x23da34ec69d0259 0x145c2a185ed0b72 0x136426a85950a36) (w 0x132c25c801a8b73 0x1ba460349e38982 0x3bc1b387be9b07 0xce46578d549b0b)) (q (w 0x29d419282cf01be 0x21ac40d88a118be 0x57c350866f112e 0x6642254c5f90b6) (w 0x2a3464a88c10d66 0x1edc62f8ac90852 0x24540f48879012a 0x4b42a08d0b199a))) (q (q (w 0x238439d805310b6 0x227412089090cda 0x4340fd41e98d3a 0x7a40a7800f1552) (w 0xe742fa41e98482 0x278c2cd8c9b0c32 0x146c28f845d14d2 0x317c2db870b14f2)) (q (w 0x43404a808f07be 0x342c666891502be 0x216c44b886b1036 0x19b4470877f01aa) (w 0x1e4c3a589090e62 0x90409681e90e72 0x2bca0f4c69d113a 0x7ee43787e70a46)))))) (q (q (q (q (q (w 0x18bc11d8ad30661 0x112e33a89728483 0x283404e843d0a3e 0x1cec4d88c9b11ce) (w 0x741d145f591c2 0x219c42b89150bea 0x326c50884391a9e 0x242433688e10efe)) (q (w 0x4bc4618d148beb 0x7441654675821a 0xcdc191469d933a 0x195c48d80df0b2e) (w 0x741ef89730dfe 0x215c1d1891502be 0x1a7440988671126 0x6c33a84bd06e2))) (q (q (w 0x130426584d509b2 0x2384029800f0bea 0x1a8433789090cda 0x2721d1c7930e96) (w 0xe8a225c43d0896 0x9060f4824104d6 0x16e20fdc65903f5 0x11741b88a670ade)) (q (w 0x2afc0fd84b9097a 0x22b46a784c10996 0x1cec3b387310e96 0x165447089090f26) (w 0x10cc51a887483f7 0x1fb42918c950852 0x1b40a7816703f6 0x7a413583a300ca)))) (q (q (q (w 0x273463e41fb8482 0x90647086e90c5e 0x278c25e8d731afd 0x35f43df43a38262) (w 0x132c26e801b0746 0x1e4c3a58d4f0982 0x294c2fb88e48747 0x58c48a851b00ae)) (q (w 0x1cc433688570bea 0x29c21183c11212 0x26c421488eb10ea 0x1eca0b1c26b1936) (w 0x1fb414f833514ee 0x1f741ac83551956 0x79c374873105fe 0x117407688e11212))) (q (q (w 0x6c09789e31afe 0x215c0b184cb117a 0x150412083a30e12 0x25f20b1c1fb03d2) (w 0x353c26584dd1b0a 0x1a0409242418e12 0x2d645548973003a 0x19b443f87e707be)) (q (w 0x135426c84b91212 0x353c26084cb09ba 0x16543c9874b115a 0x28dc440412585d6) (w 0xe8c27f84b88747 0x59409287ed0a46 0x3dc07780d5029e 0x4960b181fb0482))))) (q (q (q (q (w 0x3dc09289e30a65 0x58c0fd824101de 0x18bc1a48c7c824b 0x7ee31685d082c7) (w 0x9062a08d6f11cd 0x18bc11d8cfd0661 0x13fe6a5885a8747 0x27544dd83390f0d)) (q (w 0x147c47086e917ce 0x206c2fac8e70b73 0x16ec2bf467590d6 0xce419b822d0f0e) (w 0x37c1b889c1064e 0x1ac433184bd0a36 0x278c37e86ff08ba 0x130426a84d91ade))) (q (q (w 0xf7c2ddc01d0cea 0x1504666815f122a 0x225c435881b04d6 0x2424398866d00a6) (w 0x1e4c3a586a10cde 0xe8c27f83a310b6 0x33f463e43a3913a 0x206c2dc44ff8c5e)) (q (w 0x239c64d83e510d6 0x287402c87068b73 0x24541ef851b003a 0x11742b38ccd02be) (w 0x35bc1b389e31402 0x132c26a84d91182 0x1dbc3a585b90982 0x1e443c9866d0e62)))) (q (q (q (w 0x225c40d85411212 0x13fc42d873901aa 0x49444e81e90746 0x4342608d788747) (w 0x239c450876f0e96 0x17443c887931552 0x59c359856b0482 0x53c092889d0c5e)) (q (w 0x9061d1806b00da 0x1d2c08685bb1229 0xf7c33687310cde 0x242435087931552) (w 0x21ac40d826b0a82 0x53c42d8053112e 0x49444e81e90482 0x12e46b741e98746))) (q (q (w 0x1acc47342418982 0x16460544ff82ca 0x206c1ef85f48b73 0x13fc42d814f10d6) (w 0x150407780f70482 0x22741d181e90e72 0x1bb44524125824a 0x31120f4c125106e)) (q (w 0x11043dc809f13d2 0x49445285230f1a 0x293a120c1e90476 0x49412087f30c5e) (w 0x30ea120c1e90476 0x29c6918d29137a 0x2bcc220887b0f72 0x238439d85230f1a)))))))) (q (q (q (q (q (q (q (w 0xe8c0b187f28747 0x9043a282c7114a 0x146a120c1e9024a 0xb3461d40e181c2) (w 0xa0c33c82330d36 0x207c200809d1a52 0x27c029826b1132 0x2b6c54143a38f72)) (q (w 0x147c48487110e82 0x13fe470873b15e6 0xe5c48f83b30199 0x130427f801b097a) (w 0x741d1887b1362 0x1cc4628915021a 0xa6414e87b9013e 0x1fcc5478289053e))) (q (q (w 0x7a444c881f15ca 0x90442e89090cda 0xe8e09288a5113e 0x302a225c4410895) (w 0x245404186590782 0x1cc4336888702be 0x494120885d1212 0x287400e84aa89ff)) (q (w 0x2a0c57984c30a1a 0x26c43a08379170e 0x207c27f887b0866 0xe8c3a280d51132) (w 0x1c44470873b110e 0x229444f89090e46 0x2a2c28b44ff824a 0x16ee484873111ce)))) (q (q (q (w 0x17e433285990afd 0x1c3c5298339066e 0x2a5c02c80570a36 0x1cc421e844b0dfe) (w 0x112e3c9874b1212 0x280428d85671561 0x23a426084b908ba 0x742dd851f0896)) (q (w 0x1cc43b7874b122a 0x1e4c66683df0cda 0x21b440f89090f22 0x4c424d80d51132) (w 0x9ac200844b82be 0x25c50e45f5914a 0x103c455839b0ceb 0x11e446d8371072e))) (q (q (w 0x26c457984690982 0x17d443d89f30866 0x2384484873b0e22 0x1d1406a84ff0262) (w 0x7a4120885d0746 0x227c44c881f0a82 0x1a2a120c125114a 0x207c4438aa90242)) (q (w 0x16ea1d1c89910da 0xe8c27fcaa9021a 0x22940b387f30a46 0x904029814f024a) (w 0x47428f86f48747 0xf7c46281a50242 0x53c44c886d103e 0x1a54484866d00a6))))) (q (q (q (q (w 0x13fa2ddc88710ba 0x9041d185bb029e 0x2a5a2fac125114a 0x16144d888e9073a) (w 0xb2c50081d10982 0x126c44c88a30ace 0x1e4c3a587910ede 0x19b448a801d021a)) (q (w 0x7ec42e8ccd1212 0x1b4007889f0ad6 0x22941d185bb00d6 0x9042fa85210a3e) (w 0x34bc44341fb824a 0x1fcc29184ff0747 0x7ec3a2814f02ca 0x198a27fc241024a))) (q (q (w 0x147c2ddc6ff0b72 0x23141d189150242 0xf7c34a866d0e62 0x21b440f88871212) (w 0x217406a814f1132 0x7a4135844a8747 0x22941d189f30802 0x1d1407b80ef113e)) (q (w 0x13fc42e824103f6 0x148437f4125824a 0x6b40d7860083d3 0x9060378afa83f7) (w 0x27ca1d1c463199d 0x1ba42ac444b977a 0xb7c16d44ff91c2 0xb7e5f8874285b7)))) (q (q (q (w 0x156603680650cb1 0xd522fac37111dd 0x7dc5ad46798dde 0x7c405589c88d03) (w 0xa1c1098d768d17 0x11b44fe4695850a 0x1e9a34dcb690016 0x2daa34ec3550d96)) (q (w 0xe3459a8b5f036e 0x1c2e69c8a848e0f 0xa023a0c21f0b99 0xe1c4a747878512) (w 0x1efe12f8080870f 0x21223eec37111b5 0x1fb641e87a51572 0x12da41bc23b1559))) (q (q (w 0xb8c08544b7875a 0x1cac532410b829a 0x76c35b48ab9186 0x10d44a08a868d6f) (w 0x11540cf8560917b 0x23ae327887a9183 0x238e192828911c5 0x253a4a0c9590321)) (q (w 0x2d643f244e789ce 0x1ade04d86b692b3 0x2b1a4bec1f514f5 0x278e0b381650366) (w 0x90e03980770485 0x347a4f4c4331141 0xf1c4f44a0183d6 0x201a4f4c411081e)))))) (q (q (q (q (q (w 0x42403c16702ca 0x45469247278e4e 0xa2419a8b9e9423 0x76c4244a3586aa) (w 0x1adc4244a37913a 0x22c3d346b7913a 0x28d651a8358949f 0xbcc144808317e9)) (q (w 0x240c36a8359032a 0x4c40d94a698de2 0x270253bc2fd179a 0x29ee0f982fd055e) (w 0x2a0e3238bbf1645 0xbc63b4a8b9762 0x1a8e63c86a2952f 0x4b255fc6950259))) (q (q (w 0x25742554ac98506 0x2b6e1bc84aa92bb 0x213c42c85cf0fc1 0xf1c65f88828b9f) (w 0x230c64f4ae5881a 0x34cc69e4afb8322 0x2cd6118880a9647 0x24c25adc08b19ad)) (q (w 0x22c0ca4b6986f2 0x2ef611e8c5c970f 0x2ed2134c23104d1 0x2b0c2074bb58c5e) (w 0x2f3603981849587 0x2fc626b84db0dfd 0x15b25fac0370729 0x316410980fd1aca)))) (q (q (q (w 0x280e0f982fd1406 0x68a4d4c1311351 0x20ba62ec0cd00ee 0x103a417c53d0266) (w 0x14842a44c5f8136 0x43c3314c778856 0x24007813698f3 0x11d407286f4826f)) (q (w 0x120406c86f481cb 0x317662e80d08903 0x64264ac53d1a8d 0x366087813d01b2) (w 0x5ec0a6848d0195 0x5f40654c9f82fa 0x32be5ea85189957 0xbcc0e080e719e5))) (q (q (w 0x168416884a70952 0x26ec47287230daa 0x192c37989090d42 0x5fe050817e81cf) (w 0x1e40c2814701a5 0x32fe14488be8b43 0x333e0cf8a170ac5 0x348a679c6510a1d)) (q (w 0x2a40da4cfd813e 0x26dc2134d0b9a32 0x2aee55d851a936f 0x164246cc63111b1) (w 0xe44db4d1f83e6 0xbd450984aa9a5f 0x2602509c93f12b6 0x1c445e44d3382a2))))) (q (q (q (q (w 0x20c04d8abe9a73 0x34f61b88c5e957f 0x18fa6a3c7230e01 0x352e323860f05c2) (w 0x77c4c38caf0a2d 0x329455189410d1e 0x25063238cca83bf 0x98e12e826301a5)) (q (w 0xf1c2318abb0bfd 0x2d3c4508879110a 0xfa40a782af0ed6 0x194c29d85390662) (w 0x19046b0863f0c06 0xfa669b85310c8e 0x4b442480db1139 0x16f407581dd0ace))) (q (q (w 0x1cbc39689e5136a 0x22841e384630a36 0x1d3c43c885b169e 0x19042e986530a76) (w 0x14c4323863f0c06 0x34dc29c83e90036 0xfa4329885b02be 0x22742d58a6e81d7)) (q (w 0xda41e3875b0ace 0x174c2f188a10ada 0x221423188790392 0x17ec41284aa87d3) (w 0x29ac2c7856506e2 0x2afc42d472f841a 0x1c9448187051186 0x1cbc44e83790956)))) (q (q (q (w 0xc14424820d0246 0xfa42ee836f0b5e 0x21e4442860d08c6 0x18fc30180eb1982) (w 0x194c29d85390c82 0x3ae3238d370a62 0x180c36d83051091 0x227236dc85b02be)) (q (w 0xdc41bc812d1402 0x22844af83c70dba 0x174c3ea85dd022e 0x18ec26084fd13fe) (w 0x216c0af86db141e 0x14ec3a78cc110f2 0x14e400d86470ca6 0xcd41a4834d1a6e))) (q (q (w 0x3ae69b853101d6 0xd2c31f860f1149 0x34dc323853101d6 0x146a075c6530c9e) (w 0x77c42446db8e56 0x206c18483010faa 0x1eda0efc885112e 0x22840698d310116)) (q (w 0x1d3c2ef826104ce 0x16a41de889d03be 0x253c507862b0736 0x15342a8854f0c6a) (w 0x14ec43c85390a3a 0x352c507874e83bf 0x1cae59e8aa28dbb 0x130427e87d5022e))))))) (q (q (q (q (q (q (w 0x191c31f82650dba 0x1d3a132c539110a 0xfa62ee85e107d2 0x1a4444e895b15b5) (w 0x21240918a630e5e 0x3322d7c5af060a 0x20c3db83b3075a 0x16a40c98a870b12)) (q (w 0x159c399889d1206 0x15b41e3875b0a36 0x177c13082671142 0xfa41b785af0e9e) (w 0x180c307860d08c6 0x21e42e981df04ca 0x77e29c88850a76 0x1e543ea83071091))) (q (q (w 0x22bc45042659546 0x145c1e083c70a3a 0x172445043b38a36 0x17ec1e083c70aca) (w 0xfa64c3876f0a36 0x118c1f4868f04c9 0x2d454443e98c06 0xde43db817506a2)) (q (w 0x227413186890dd2 0x16a41de868f116a 0x250431582650e9e 0x153c4a78335141e) (w 0x18f428e854d0aa2 0x22140ef83e90c76 0x2e443f88cc110f2 0x14ec29c864701d6)))) (q (q (q (w 0x265205ac6531a6e 0x3ae21183710106 0x35220bac3ef07b1 0x2d432441df8c62) (w 0x440068c3886a3 0x22c4c78b86877b 0xfbe18381a087d3 0x156c1c380b511b5)) (q (w 0xe1e05a8d37140a 0xc3425781cd1829 0x283c2b6870b061b 0x34dc4a3860d028a) (w 0x2d546608993192a 0x33421c3c387016a 0x13a469b44af822a 0x32221c3ccc1070e))) (q (q (w 0x190c1708a0f04ae 0x18342948257961a 0x34dc226844906de 0x18ac66045af9982) (w 0x194c23188848d13 0x12ac01187568dbb 0x23b439185850b4e 0x1d743b98775079a)) (q (w 0x228444e85670bf6 0x221440d886b112e 0x1a2430186dd0ca6 0x2dec0d9839b01aa) (w 0xf6c1b88a5714ba 0x87c30a82410f42 0x34dc2ad852d0a3a 0x2d41c38cc10b5e))))) (q (q (q (q (w 0x9045bc87a08483 0x16bc69b855b0a5a 0x90669b8b7d016a 0x1e822d3c6530e9d) (w 0x330431583b116aa 0x156c294852d06de 0x260a2d7cd37016a 0x2d42ad85af0c66)) (q (w 0xfbc66045af9a6e 0xc321f7cd37128e 0x34dc05a8b55141e 0xaec42d430d8c1a) (w 0x169c5da89630d13 0x18344248a0f0612 0x9041f781a11722 0x11241b789471982))) (q (q (w 0x221469b85af089a 0xc32120c653070e 0x149a1f7cd370336 0x15141f084d11256) (w 0x1a444c3895b0a36 0x57c45588c30d1e 0x1f6c317885b08c6 0xfbc18085a7169e)) (q (w 0x66c3ea8117141e 0x21ac44b824102e2 0x19541c38653110a 0x14a4660860d08e2) (w 0x1134224836f128e 0x169a120cd370b5e 0x18b4457863f05c2 0x330427c8d3687df)))) (q (q (q (w 0x34da268c24108e3 0x3ac20f45af82da 0x16bc32988850faa 0x330469b84f309fa) (w 0x9042608387016a 0x13cc69b40eb89a2 0x9041e8836f1982 0x6822d7c0eb09a2)) (q (w 0xd24635470b8696 0x230c2fd885b0c06 0x1c9438e89030ede 0x159c0d081170a8a) (w 0x22743ea88a108c6 0x27fc2c683f1110a 0x13041c380b50b5e 0x90427e865301d6))) (q (q (w 0x904279816d1982 0x16be69b8cc109a2 0x1cbe231815f1311 0x34dc12084f31981) (w 0x1d6e329885a8eaf 0x1c2c009834d0341 0x188c2d581b10c86 0x106401885890b22)) (q (w 0xfc4316856d09fa 0x3ac12089ff07a6 0x106666085af1a6e 0x1cba2d7c6530fe1) (w 0x1d6c20c88fb06e2 0x3ac1e082410982 0xe1c317801b0eae 0xe1e69b80b50abe)))))) (q (q (q (q (q (w 0x1d5c69b84d102d9 0x25e41c3898282db 0x13440758d3702da 0x194c3ea40eb8482) (w 0x67439585ae82db 0x3ac0cf816d022e 0x90626084e91992 0x3ae07584511a6d)) (q (w 0x1a3c4c386dd0a2d 0x3ac120858c870f 0x90669b8cc1016a 0x253c31583b10f41) (w 0x9042ad86330a5a 0xd443168cc11a6e 0x1452075c0b501d6 0x1c6c62642418a3a))) (q (q (w 0x2a8c46185af0eb6 0x13f40b684e91992 0x3304279836f0a5a 0x2ba43118d3708e2) (w 0x330427480eb126e 0x194c44e43519a6e 0x7c0718b948833 0x30642e18a27049a)) (q (w 0xde456f858500aa 0x21ac44e8b930ace 0x1c844f288ed1272 0x1c744c3851b0ede) (w 0x194c1e38463094e 0x129c392890306a2 0x15b413584c101d6 0x13a466484630b6e)))) (q (q (q (w 0x332408b8d371982 0x330427e816d09d2 0x45c0b643519a6e 0x33042748cc909fa) (w 0x240c69344719a6e 0x118c23884a70e4a 0x5b42748cc90982 0x4b469b8cc109fa)) (q (w 0x194c43c435186a2 0x2d54450447181d6 0x11c41a880b50ca6 0x14c40ce855c86a3) (w 0x129c5ea840c89a3 0xdec1b9895b1272 0x6541f486910d26 0x149c28b44f38116))) (q (q (w 0x287437c81590e6e 0x261c49c840d0786 0xc2c1d985a68c47 0x33241bd837317aa) (w 0x261c49c840d11b6 0x2a24347869306e2 0x16bc5c8808b16b2 0x66c18487b71812)) (q (w 0x206c66080eb0702 0x156c2148653112e 0x34dc05a83510aba 0x127426386228767) (w 0x2e1c279868f0d26 0x68408b808b02e2 0x225c435881b0caa 0xd442ae855b0852))))) (q (q (q (q (w 0xecc0b68d37016a 0x194c3db837306f6 0xf1c1f788a086e7 0x1a3c4c3851b0782) (w 0x18342318aa3141e 0x13445ee85af1722 0x156c3298cc106e6 0x5b469b80b506a2)) (q (w 0x257455143738766 0x13442d78463022e 0xdee69b80b506a2 0xdec3db811707d1) (w 0x156c214865306e6 0x5b469b80b506a2 0xd243ad416d8766 0x684544818b02be))) (q (q (w 0xfe423680ed01ee 0x10a448f84b908b2 0x5b444283b30aba 0x3ac60486530f6e) (w 0xd4405a8d370ab6 0x3b408683e881db 0xd442ad84290f6e 0x3b63298d37016a)) (q (w 0x2cec31f83470b4d 0x169a0c5ccc10c5e 0x18ec3ed82e10bbe 0x1ce21b9ccc10c7e) (w 0x95c4d4839300e2 0xdcc316830d07ae 0x264c507818b02d6 0x11542298bdd0c1a)))) (q (q (q (w 0x3ac26880c50182 0xd442ae855b1982 0x3b2038cd37016a 0x22140388c090fba) (w 0x194c07583b302da 0x34dc05a83510ab6 0x2e441c3826480e3 0x194c28e8cc11992)) (q (w 0x34dc03885310b5e 0x1be4223840e8183 0x14640b983c3012e 0x1a4c05989871272) (w 0x5140c881a10d1e 0x117423089f7021a 0x225c435881b0caa 0xdc41cd852d0a3a))) (q (q (w 0x16341a8852911b6 0x2d4060894f076a 0x14c43298b911982 0x2282062cd3700e2) (w 0x26d42fd85671502 0x2e4406285170e5a 0x1064298852d0a3a 0x18d43018b2f0ad6)) (q (w 0x236c1d8862b0c66 0x253c05a852901d6 0x330406086531a6e 0x18aa038c07106a2) (w 0x2fcc23540b5981a 0x1c603884708183 0x3ae14480c5951e 0x24c2076c0711359))))))))) (q (q (q (q (q (q (q (q (w 0x118c5a0416d92b6 0x95e0388ab28317 0x1e0c3f44265866a 0xd52186c07110a6) (w 0xfb4540435180e2 0x1da45a043738b92 0xa5447f437b88c6 0x29bc1d68588870f)) (q (w 0x17c40f987868763 0x20d42e985c5107a 0x1e4c4da856506f6 0xa1a1d9c6450cd6) (w 0x174c24943b5953e 0x87c38785bf066a 0x19b44278a1f076a 0x23ac3c887591212))) (q (q (w 0x32cc41e43b590ee 0xed41ebc1d103e6 0x159421488790766 0x1e4c49f884f02be) (w 0xa3440e43b391d6 0x17b430282d107c2 0x146c30082910be2 0x118c55b85d31682)) (q (w 0x19ac1d9812d06f6 0x19140af8731136a 0x21cc42789090f26 0x21ec43c880510be) (w 0xa362b2842911d6 0x174c148c2950be1 0x21e4322837b0cd6 0x153c2b2842911d6)))) (q (q (q (w 0x191c29d853910de 0xa245a98c548767 0x18fc59b83490686 0x19ac2e986030be2) (w 0x118c322837b1682 0xecc414856d047a 0x21e43238565051a 0x14ec475853910de)) (q (w 0x16d2146c54f0852 0xa341d883b70dd6 0xdea146c53b0a72 0x19ac2f685d30ace) (w 0x21bc32388770c8a 0x153c21488eb0a72 0x21e414688750b2a 0xdca1bdc53b10f6))) (q (q (w 0x23ac323837b11fa 0xa3443a85950852 0x15ac29d887b10f2 0x134c4dd428d851a) (w 0xdce29d853910de 0x186c30189cd0c79 0x233c43d85950c8e 0x14ec47086e90f26)) (q (w 0x191433585ed0ba6 0xdee29d887b0b2a 0x1d921d9c127148d 0x1bcc073861b05a2) (w 0x1f241d9883d0246 0x179c2ea83cd06e6 0x6cc43b85bf0b86 0x87c11d8231047a))))) (q (q (q (q (w 0x21ec402885f10e6 0xa743c88759119e 0xf5c5d685650532 0x14e44378793127e) (w 0x14ec14a882912fa 0x245442740e78512 0xa14041828101ce 0x21bc14a882907ae)) (q (w 0x24fc484866d0512 0x21d429d85390f26 0x23ac547853b06f6 0x2b2a073c53b10f2) (w 0x2abc3f2437388c6 0x23ac29c886f0a62 0x21ba1bdc51d0a76 0xece29d853908c6))) (q (q (w 0x28621dac4d315a1 0x2b2c0ae88f308fe 0x110c38a86f70cae 0x474090839d1252) (w 0xf7426084a7094a 0x1f240cf8ccf0ac6 0xecc4848723076a 0x150405980e706f6)) (q (w 0x21e4402885f10e6 0x23ac29c887b10de 0x9da059c28d0a76 0x17c2073c1d1170a) (w 0xa7c5474277853e 0x21e429d87ab051b 0x2ce29d80b311d6 0x1c43e481171551)))) (q (q (q (w 0x1c4379437b860e 0xed60918cd08767 0x14e4437837b107a 0x14ec427815f0166) (w 0xcb4118882887af 0x1bcc65982af191a 0xc1c661883d0246 0x21bc35086d50c8e)) (q (w 0x19721f4c53b0a72 0x5740ac837f053e 0x12ac0ca8c0706b2 0x330a1f7c117142a) (w 0xfbc3e483e9068e 0x240c378880510be 0x21d448487230d42 0xfa629d853910de))) (q (q (w 0x13f42a281170f91 0x1c41f444198982 0x14e4437887908c6 0xfa61eb80b30a76) (w 0x163c2b281d10d9d 0x15942c544438b12 0x1dbc65985fb03a2 0x12ac392871d0daa)) (q (w 0x180c091844306e2 0x13f4183862b107a 0x14ec29c886f08c6 0xdc43cb84aa8887) (w 0x180c292886f0b12 0x18ac3cb8418888f 0x110c3e48117088e 0x14e4437807108c6)))))) (q (q (q (q (q (w 0xfa61f480b30a76 0x240c1aa88cd1429 0x12aa20cc6470de2 0xd1c5b944438e46) (w 0x16ac4a787db1916 0x2cc29d86470b52 0x2422223c3e907ae 0x191c5c0445380e2)) (q (w 0x11c60388d8088d7 0x11ac6458bbf047a 0x2cc31288790c8e 0xf5c29d83e90436) (w 0x1f24184844688d7 0x2cc29c886f0832 0xabc29d846b07ae 0x21bc09186f30d42))) (q (q (w 0x111e038853b0a72 0xdfc00387771531 0x2c4c2a284ab08f6 0xaf44c3876f0e46) (w 0x1bcc3c889091682 0x21d4231856700e2 0x217c41e8123088e 0x185429c886f100a)) (q (w 0x14ec23588770166 0xa545dd8828800f 0x26b4547814f0106 0x1f2408b807106f6) (w 0x1c1808c8b060e 0x2cc1eb83e90436 0x14ec323887910de 0x191c5d340078a72)))) (q (q (q (w 0xdee4f88b6c8167 0x191c5cf8a390259 0x199c3c843e980e2 0x6ac0d785c2888f) (w 0x65c20484aa88d7 0x15ac5e741978a36 0x124e03888be8813 0x1276051804101a1)) (q (w 0x131e49986850cf9 0x1e4667817d137d 0xcac318824289e7 0xb8c16c89bf0306) (w 0x53401780ca8487 0x162633684528a4b 0x53c086858d8322 0x2bbc66c85008b4f))) (q (q (w 0x4ec09643af875e 0x5060c980830282 0x3241d781790299 0x20c01d81411492) (w 0x10c1a4814f0326 0x84c00d862f0d0a 0x31b20a0c30b041a 0x13040a6810502f6)) (q (w 0x93c37182d50c3a 0x233c374835506b2 0x221c0a08691116a 0x5c4404887f0616) (w 0x8040e58349062e 0x1c42d386850086 0x202a021c01b0c5e 0x5060818179128a))))) (q (q (q (q (w 0xebe31382e5061d 0x5f42a382df01a5 0xebc31f851d091a 0x21f434280410c5e) (w 0x10c1a484c100e2 0x53216fca490036 0x644041810d0282 0x532280c14f0326)) (q (w 0x34c0688179005e 0x19cc44245a78082 0x1040a080a30b5f 0x63417289548283) (w 0x152428e863f0282 0x1c414485a70852 0x1ba439d862f06b2 0xd2416f8501116a))) (q (q (w 0x6c34280410086 0x5060388a4910fa 0xd62280c17b15c1 0x14040a6810d1172) (w 0x14063428041029e 0xd2428083af18d5 0x504038801b0086 0x202c13485ae8a03)) (q (w 0x9a6144810302f2 0xbc064817d15c1 0xa2413482df029a 0x10c1a481410a02) (w 0x10e00d86850082 0x2afc0ca83a11445 0x72c323810d041a 0x604069414180e2)))) (q (q (q (w 0x4141098bdd0ac6 0x9b441f8141029a 0x11c4d3886f0332 0xa94681882a8283) (w 0x13f450b88870b42 0x6640a0854d0aa6 0x60646581928283 0x285c03c83490291)) (q (w 0x292413681990a9a 0x22d46c1882a8293 0xbc0638191050a 0x5340c6810d006a) (w 0x158c5ee8885020a 0x1492063c0410332 0x31c0be817b0a9e 0x53c1a486850082))) (q (q (w 0x952063ca490332 0xcc4197818305ba 0xd1423e417b8c8e 0x5ee0bd80d282fb) (w 0x5ec03b84f31015 0x6644dc854f0092 0x5ee0be8a490c8e 0x61c2b1810517b9)) (q (w 0x524063817d02f6 0x6020a4c26d0332 0x32c06980830512 0x31c2a98a1700f2) (w 0x11c0a08071029e 0x9b40cc8a490292 0x29c241813a818f 0x1a14021853f01ae))))))) (q (q (q (q (q (q (w 0x72c063819904da 0x2f605e83e68277 0x1b8a0a0c92f06a9 0x1ba41aa82cf049e) (w 0x654511899f116a 0x202443f814d021a 0x8040b88317107e 0x526041826d00e2)) (q (w 0x27c0bdc30b1a09 0x11c0a480ff0386 0x28c0bd41498332 0x10cc44241498292) (w 0x23243a1854b02f7 0x130403880c710fa 0x20ac4378cbb0303 0x221a134c0a3014a))) (q (q (w 0x1e427b82df8a66 0x130403880c710fa 0x20aa1d0c8850292 0x70c378809f196a) (w 0x62407f8743066a 0x10a424680bd151a 0x66444283a101a6 0x1c402380c710fa)) (q (w 0x52413484c10276 0x61607f8184817b 0x151c0bf851d0386 0x23240c0874310de) (w 0x2f414480bb0186 0x6640a484c104d2 0x1c402380c710fa 0xc2c16f40bd8276)))) (q (q (q (w 0x2214063887d00e2 0x1541678b088187 0x65417882f3003e 0x2c643a189030daa) (w 0x93c0c3851d0a92 0x5261ac8355066a 0x154071866303d1 0xbc41798549003e)) (q (w 0x1b3439f81950322 0x52437486ef116a 0x34426c84d50852 0xc2c109810d110e) (w 0x2184404887f029a 0x31c43e8199107e 0x4ec03880470402 0x30e06184c1017a))) (q (q (w 0x70c1b783ad0075 0x834064807300f2 0x11c0cc81430426 0x30c05e80ff020a) (w 0x1cc10980d080e7 0x1ce0238199017a 0x2d3405ec9bf04d9 0x348c405864700e2)) (q (w 0x30e086807304da 0x26fc1d78c9f0c7d 0x30c2638041029a 0x2c74691880b0206) (w 0x1cc0be81990c8e 0x2f416440c384da 0x9b4039817d065e 0x10c136862f0016))))) (q (q (q (q (w 0x9b205ec1990186 0x131c59a413b8c5e 0x2f409d8aa50662 0x5f40cc80c30086) (w 0x21ba05ec26d00e6 0x147448088851a76 0x202c03b81890196 0x30e0cc81050206)) (q (w 0x60c03b82431015 0x24ca09dc17d0332 0x2e6c4058041046e 0x4ec07f81030186) (w 0x35c021807302fa 0x9b40cc80bd1056 0x1b8a05ec0c710fa 0xd54179824f0406))) (q (q (w 0x202c166807106b2 0x24fc374818300ee 0x4e434888b501fe 0x43401781950d0a) (w 0xc5c41f880910fe 0x1cc0be819902e2 0xbe05e808304da 0x187c12782090dc5)) (q (w 0x1bc4467835906aa 0x1c42a387430e7a 0xb3418484c1110e 0x1dc05c880b029a) (w 0x21fc0c381830a3a 0x6640b883171012 0x1cc0be80c710fa 0xbe01780bd04da)))) (q (q (q (w 0x1a1402180a50a7d 0x2f413680c70332 0x15245c687428087 0x294415886f02f6) (w 0x19c5cd40b98146 0x147403880b91266 0x40c40580770312 0x2f4021802f01fe)) (q (w 0x31c43e807302fa 0x2aa2017c26d0332 0x13ec460404382a6 0x1bb2033c381129e) (w 0x2e641580738ca6 0x2f6554814f137d 0x152a061c23d1469 0x1c447040c78866))) (q (q (w 0x1e4c16786688277 0xd64127829d0dc6 0x5c447086e906aa 0x50e18b880910fe) (w 0x145c21e84610df9 0x261c29183df0a92 0x17e428d41498f22 0x1c0bdc3c71886)) (q (w 0x32940a4887d00ce 0xcbc196814f043e 0x261c17782f3055e 0x19143c8893f13ca) (w 0x220c0e087ad0f26 0x93c19e829d053e 0xd541ac80c3066a 0x202443f86e90e76)))))) (q (q (q (q (q (w 0x50c3f3862f10c2 0x9b441f80b900e2 0x346205cc07111c2 0x1c44e7414383ea) (w 0x1c437488d28293 0x1f9c6848b5882fb 0x229a017c0b9005e 0x18bc41f8ca51882)) (q (w 0x2a3c01787cb04da 0x1b540a4817d0f5a 0x1c448486a10cda 0x124a017c07111c2) (w 0x28b463540b9866a 0x17020a4c62f0686 0x5f632289e5078e 0x22120bfc27d173d))) (q (q (w 0xd045cc402f805e 0x118c61f4181868a 0x7411189c48307 0x2aa40c9832500ae) (w 0x1e4436c89090cda 0x130c26486fe8313 0x10c421686fe8387 0x236401a8b6283d3)) (q (w 0xcec3874243920a 0xde4525415582aa 0x93c16989c484d3 0x36409e82070032) (w 0x3660ca813f06b2 0x81e21d843f12e5 0x2fc014814b009d 0xefc2c78425041a)))) (q (q (q (w 0x13e42d483890ac2 0x24941fd40298a76 0xf1c54d404f8c8e 0x1edc45088791782) (w 0x52e31782f6817f 0x8c464482e507f5 0x52e0f3814b047a 0x52c1a183470e9d)) (q (w 0x59c39c414b83ce 0x9743a7416582ca 0x59e17082811762 0xa02136c7311815) (w 0x52c11d827d99aa 0x1c413e42c980e2 0xf8c57c427d8296 0x16fc2e185fd05aa))) (q (q (w 0x279414b856706aa 0x2a3c44e89b50de2 0x8043c986a10c8a 0x22842b68c590062) (w 0x9f410f823d0462 0x206c34a80a30f6e 0xb1c39c82c3055e 0x9f60a580710592)) (q (w 0xa5e17f83030e9d 0x52e0a5827d05f9 0x1ba406cc0d906a9 0x2aa402a86870cda) (w 0x21ac4d6890911c2 0x9f603888971036 0x221413f823b14ed 0x9f44d684d30106))))) (q (q (q (q (w 0x52c17c82fb021a 0x1f5445280710426 0xab2164c2970e9e 0x8ec6088287013e) (w 0x1c408689ac859b 0xb7e0a582d38106 0x9f2166c1cb0599 0xa1c53b888509a6)) (q (w 0x229416482df059a 0x52c17c82fb021a 0x1d3a13ec2970faa 0x9f613e8301060a) (w 0xcac0b28065188d 0xbec34a8167152e 0x8c40e6814b05f2 0x4cc39c414b84fa))) (q (q (w 0x1c43c841658262 0x28a453c87e082cf 0x216a13ec791130e 0xaec529429782be) (w 0x19841298cea8593 0x16fc2fe83550796 0x1dbc3748cf9021e 0x23842b389ad0eb2)) (q (w 0x1eac15787b302ce 0x2f7c05582fd1406 0x1ea43cf87b1002e 0x20c3dc879b00e2) (w 0xcd40a042538f6a 0x2d1c5a2810d1836 0x8f40418253002a 0x84c34a821f0476)))) (q (q (q (w 0x1c41818bb1060a 0x79c10081cb0c8e 0x80631683da8283 0xd741b085bd10d1) (w 0xc8c19b865e84a7 0xac4379818f1856 0xac603886a10cde 0x8fe1ea823f0ba1)) (q (w 0x1c4101863905dd 0x32610780c8859b 0x115a107c0ef1475 0x66c2af42df944a) (w 0x82c48242f78a62 0x2cfa105c23d0506 0xd9a17cc63f145a 0x2d4c20443238256))) (q (q (w 0x8f415280a7013e 0x13ec3fa43258416 0x5dc655433d89ea 0xd165ae879282ef) (w 0x21dc43a83a310dd 0xe064d0888a86cf 0x26e4548819d007d 0xe261f98c20807f)) (q (w 0x264a1d0cb77128d 0x223a1d7ca050f16 0x175c35643e39aae 0xfce69888a087cf) (w 0xfee692898d1961 0x10265e08c35111d 0x27d21d0c53b0741 0x33a216cb6b16de)))))))) (q (q (q (q (q (q (w 0x1e6203ac00900ea 0x4b2218c88d078e 0x10dc207443b8546 0x8344df8c8888af) (w 0xf5c228852e88fb 0x15621ebc401033a 0x26642ac44838012 0x79c5f1406b80d6)) (q (w 0xfb4212448d9732 0x45c43743ed884e 0xe8c44e44c78f92 0x7345da44d39142) (w 0xa6226802889e7 0x32d2226c63117b1 0x194463144f58ca6 0x1496318868c8a03))) (q (q (w 0x492063c651018d 0x72403a454b8c9a 0x156629e870680eb 0x308a2cfc1ab0b3d) (w 0x6642d345a18a72 0xcf627e833c8b4f 0x23fa035c06500d5 0x194c1aa45af8ca6)) (q (w 0x3961af80e486ab 0x14ca16fc36b05bd 0x7246bd45338caa 0xe1e32983868b6b) (w 0x9f2061c6310185 0x193c27f427d80e2 0x1706038835689ff 0x152a311c23d0505)))) (q (q (q (w 0x192c6a7454b8c2a 0x1ae004806a8c4b 0x2ef2319c6511361 0x67c66946358c62) (w 0xbe631782f88c73 0x16d216fc36d05bd 0x258425345b58546 0x19366848cb28c97)) (q (w 0x2d7a327c28917c1 0xc41c68009189e 0x315a018c1f916d6 0x24ec66b46518022) (w 0x323c0af8a9a8ca7 0x45c3e846558802 0x227440a88848ccf 0x222c1c083448cd3))) (q (q (w 0x195632a87ae868b 0x19ce09981310389 0x1daa346c9d70415 0x1a345e742db85b6) (w 0x1b3650786508d1b 0x5bc0b580610319 0x5be691812c82d7 0x18ea367c15f109d)) (q (w 0x8cc14346dd8f1e 0x195442946f39392 0x2ba32ac871111a 0x5ba057c00b001e) (w 0x22ec30d416f8136 0x1c1e4c8888f1122 0x21c2385c64719dd 0x26c43c44318862))))) (q (q (q (q (w 0x1c7604189228e2b 0xa1a0b5c16b030d 0x35842e847219a16 0x255c25545c98b92) (w 0xabc4b5472b85ea 0x1cb62b2856b0c02 0x2112397ccf110f1 0x115401f47378246)) (q (w 0xb7c5ee452f8a5e 0x134450489f885bf 0x114416f473d8a62 0xb7e54885a113f6) (w 0x1b2a2d0c21f18cd 0x1c466e8c850116 0x1e9454e88468d97 0x1b2a3abc8490fbe))) (q (q (w 0x293c66d46cb82be 0x1d5c35089030d96 0x2b1460046cb80e2 0x59a3abc1c9076e) (w 0x1c455b475b930e 0x1d964108bee8ebb 0x115c2c9803d1ac5 0x19ec49c8ab9016e)) (q (w 0xf614f84370cd6 0x1c2a05bc2e30299 0x2e84419420f841e 0x34c41f985cf180e) (w 0x2adc3f343f38f06 0x1f821f9c07107e6 0x53c0a9815f0662 0x96400385cd07e6)))) (q (q (q (w 0x5d40408c4b04c6 0x14ec323805f0176 0x14b4298851d0a72 0x17e04185510a9e) (w 0x153c02f8af701a5 0x4ec37480710aa2 0x42c17f813880bf 0x1efc004800f0022)) (q (w 0x32c068821304be 0x14a4298853900be 0x15342a8854f0a5a 0x2ee323820e80bf) (w 0x2dc4d18495065d 0x1b4205bc647029a 0x1c36580d3860e 0x316c12d8925046a))) (q (q (w 0x14c41428283041a 0x336a09cc64705c6 0x14c429d8b850b12 0xa0c1a7813882eb) (w 0x14c41718175025a 0x1f7c3c188388273 0x1c40e882fb1966 0x4b465e869c82eb)) (q (w 0x24fc3748175050a 0x43457d8691116a 0x14e400d8139029a 0x17c038854d0aa2) (w 0xd6209cc0eb0a62 0x1e24096807113e2 0x311c23e417580e2 0x1ba44e68647016e)))))) (q (q (q (q (w 0xa0c118823b0276 0x3ac09c8175050a 0x1c42a685510a52 0x3b205bc53100be) (w 0xb4c08541398106 0x17c29d80b7015e 0x14c429485510a9a 0x1a4c01e885a80bf)) (q (w 0x1243d38a870116 0x1f84427894f02a6 0x15342a785310a76 0x147455b403d80be) (w 0x1c40af85390036 0x714591403d807a 0x321c0ba40b7838e 0x2dc0248b23068e))) (q (q (w 0xf44a7804d008a 0x42e323853100be 0x1ba40ba80c3009d 0xd0c5ab82e511c2) (w 0x14c432380b70216 0x124026803d00e2 0x13e02f894f008a 0x2de1a182d90e15)) (q (w 0x114024897502e9 0x1343238b23068e 0x17c01e894f0a62 0x2dc591823709e6) (w 0x14c4323804f001e 0x17c4a7804d007a 0x32844c58afa807b 0x14c428e85390036)))) (q (q (q (w 0x12655a8190808b 0x1b7c50d84730fdd 0x1240a781530fca 0x10c3f3404d88c6) (w 0x14e429d8045009a 0x10e29880710a3a 0x64c3d6808302dd 0x5cc3998903150e)) (q (w 0x253c0a981130736 0x21bc00d8c550f96 0x14ec3f3887f1012 0x14c401e851d0a72) (w 0x2abc3dd404d8086 0x1474021804d022e 0x10e038803d0a62 0x4b450d820b0fdd))) (q (q (w 0x1f943dd8d2708c6 0x2aa404181530fce 0x14e429d8045135a 0x19b4298803d0a3a) (w 0x100a026c0711212 0x336c1828329047a 0x79c04182fd0502 0x13e10981c91a56)) (q (w 0x2d643f38d270f75 0x13c09684c70136 0x19b4026810d194a 0x1c429c853b1212) (w 0x10e0218531007a 0x328c37887830f75 0x1c455486a1022e 0x4d8036))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15101321294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,14362820694),(20,1121523315909451977),(21,109962371203209),(23,14362787926),(24,571996610649976672760817434798),(30,123710025212057),(31,9187491980682728808593),(33,123710025212084),(34,1013432526537441302),(36,50583038017558),(38,963872585308897306),(51,123709957546129),(53,67103279127421206809239691),(56,129),(57,925743),(58,53199119357152700186869899),(87,113259563843727),(89,1004405533187612826),(90,616567892525618061064776859854),(92,1548336),(93,8228094636420689526935),(94,1126002723327574038),(95,8634004047191662665754),(96,69521425955103986492752072),(97,1441281085925613696),(98,48),(99,1585329197751664719),(100,53198971814729705948561548),(103,435805674616520401644369838214),(105,75566903693463319534272665),(107,123160269013145),(108,435608955239042175874492999249643899633674),(109,1067480117562171565),(112,1558286154745438227),(114,2028471242300489109506482273075206),(115,11142761253862692487215),(117,177),(118,180238),(126,127008761110697),(128,8117409665079062012051),(146,74961887318280646809354337),(150,1425454),(155,117657945956491),(156,1171478),(157,413),(160,67404514350054094280982544),(161,1040445325121503367),(164,129754922918058),(165,102816619552880),(170,70372703944733),(171,14351864159359312551942),(173,2028404386283927211470834052063238),(177,6899906528621179781254),(178,968374535333167216),(179,416),(181,66497856892333821558685842),(182,231453036691478),(185,856684733725530249477381898246),(187,66800826086393288456257672),(189,109420552303951541581463578),(190,576520133112619050),(191,75564800543955937297490063),(192,6973711529761297465501),(193,1558304300781395994),(194,66496823744058005826723980),(196,174242352316368503129464844244816872292370),(197,70376529608791),(203,856757880894989669439354650646),(210,576514084792098875),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(224,14905419600110310195234),(225,123314123386405015691821122),(226,95117554827398),(231,194620672491619),(234,2089335797133173826439968242941962),(235,13208413748962376736809),(238,1666395639640449079),(239,1058470170803527819),(240,10846928735012546469894),(241,10847144907794660253702),(242,10847144912192706764806),(244,123314603015258981840576578),(252,69823804979453883109982342),(253,24830951459),(254,1035927981128999046),(255,1035927981531652230),(256,138002401157258),(259,117269494288329120636485649),(261,1058448728514699406),(264,170428262178854),(266,62870562861605474578579596),(272,1008919578711687215),(274,8670987650768647307402),(277,10994520702001000833034),(278,10994736874783114616842),(279,10994736881380184383498),(287,9224430507025914781835),(288,190230343336010),(289,71031291772857638706069642),(290,8744810635517526139046),(296,7504788689187307978678088982134850),(297,199027308986435),(298,98967926169768),(299,60),(306,189),(308,4722830402015615115286),(310,235851083235354),(313,1360149213027319846),(315,13577380161132188794897),(318,102265051119690),(326,8590860305),(328,13577380161132188794927),(331,12483166235),(340,11879694480),(341,14832787602),(344,16616688732438838410733783525577801734),(348,14228807835),(352,11289668611578937106450),(356,576493191587774490),(357,837770147146154130),(358,96725502816238651771805737),(361,1237135),(363,15385107008019447037972),(365,1126020865135575208),(367,8302034750494813167761),(371,1126036262123962580),(379,1013431975908974745),(380,8228238752159125389482),(390,1441275038544396384),(392,58827831894033),(393,8121098287),(398,91276150149420264703877134),(399,1126036810805772469),(400,13726043988679308247090),(401,824242854582894678),(402,1058448728514699409),(414,129207717535897),(418,70730646958606405369331750),(424,2621500),(425,13208332681419566997542),(426,21475762236),(435,111834272426525270594928690),(441,103375185313602399407554632),(445,648588718239989798),(448,1053968771675086944),(449,12027736546106405347334),(450,12027736550504451858438),(451,62129386946607),(452,111611974221965),(457,8523395679932774801543),(464,136904298848416),(465,1666390692912095282),(469,7583793199),(471,1121522766153654479),(472,8560329705974331482318),(473,3691397142),(474,5838954551),(476,128103306305670),(477,1908953),(478,810744151738220686),(487,12175328513094859710474),(491,9187491972435452076177),(495,70375254368282),(497,1008923974476628057),(499,18777556488058128429460754557214982154),(500,67404551261557190031958042),(501,32947139713123221101887532),(502,999912930488664206),(503,3813863037900892635981432742699575842760310809),(509,355825057190502422),(516,123159127916625),(521,1117019716349272262),(524,130874448063411478065766425),(534,8523364149784292212875),(536,70730425516595133764812814),(541,97318390079534),(545,1932092074401251350),(547,70376529477682),(549,69521425950597084236365958),(550,1058470170803527855),(553,428),(555,12322933991431280402446),(557,123159598211216),(559,247614305056154502556540813318),(565,199018785882147),(568,1425521),(569,1058468520529338522),(576,16617236399593237087901235419493253126),(577,8486502190685306970251),(578,977399330801049742),(582,70729023460508926341406892),(585,491568),(587,576517383058546767),(590,62870636662092568835793031),(598,968387729405624455),(599,3959873561),(603,8191327264458147504329),(616,1013431976445845649),(617,13651644583309226991666),(623,2434136767347830231678982132613144),(627,123709890961623),(631,119311441690777),(633,102816552427690),(634,175929444237359),(635,136903761952921),(639,137453718413400),(640,1585329197751697425),(642,1117015867454570648),(643,9150688561780017922200),(644,8302034753246746378385),(645,614085967522769794793001386134),(647,70375254450201),(658,1062978719843836077),(661,68010268667061703579771020),(663,9187491980680044454033),(665,66528037576792),(667,289708194589033360018655952924),(674,188022394642454),(677,8486502173637977514081),(684,8523368657784717525126),(692,1126029664449683595),(693,1884387),(694,1917155),(700,13282196222757367775281),(704,487301631484064890391735115939970007236679),(708,287),(710,213014),(715,15089945614031377539106),(718,819734303528853558),(719,262473513392659557448776220682),(720,1126029664985899051),(721,837722862441324602),(722,13282196222757367775272),(723,534852967607865303783185719431),(727,62129386946608),(729,1121530463070650568),(730,52896887902249042893193350),(732,1558293301570953227),(733,3858165046749624543627380540409872119138213894),(736,21475328048),(740,9224430507025579278504),(748,9224430507023834407051),(749,1639371844329496620),(762,896286701772398630),(773,1675405039931916340),(784,1585333595798102089),(785,1058448728581857422),(786,66528037625944),(793,62128917250127),(794,8670987631525918793884),(796,9187582054325885804689),(802,3473536),(805,75565980838290694884442134),(806,1396163716932050959),(807,96218407903247),(808,8670974130622171545768),(809,38689795655747387625971726),(810,70730425516644616083603536),(811,14351864145614343323654),(812,69521425946094037854437510),(813,14499438098204019736582),(814,1582191371073917348503010435743750),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1035911484024741911),(820,69521130410827055557632014),(822,3514655),(823,3547451),(824,67404514305009850864844948),(825,968374536809668746),(826,247613398214211335395356065807),(828,28723642428),(830,9224218816401206624403),(831,10847144907794660253719),(832,1053969320290738311),(833,118477903405421912725274630),(834,7896048723000072126550),(835,3514649),(836,102262098026547),(837,70729798237272470224715911),(838,75566534713555744942579881),(842,842272098110193806),(843,70374046261295),(844,14499591230488700059682),(845,118211392749703),(847,14499591248083033849922),(848,3539072),(849,8228090126223656927371),(850,10884029392041627942946),(852,3285287),(854,247605539200129040543652315146),(857,85769423954013),(859,69519949819206338078957610),(860,123151745163311),(862,3547439),(864,2271877479334687806636249575604240),(865,3186995),(866,3219763),(870,616567892710090005400895520940),(871,113262180548635),(874,3547447),(875,2069053383298060412922936460328966),(876,3416379),(877,157785422118938),(878,137455329837229),(879,810742502202245148),(880,75566128632955950789484595),(881,247606446115881701997610811420),(882,3350845),(883,80273610948675),(885,15503999145),(886,8590860335),(888,3547457),(889,8633913992245639692430),(890,2028448957264014187361744988487686),(891,3187015),(892,14647165200672710262850),(893,3219787),(894,14942313105852063088706),(895,15052993570294320398402),(896,188022394642502),(898,157236001693710),(899,13873068562596041228384),(900,1035908187906162790),(902,3383631),(903,576493741612023834),(904,3514703),(906,113257214238735),(909,103915124400186),(910,157239759790105),(911,4722803382616941322262),(912,7637758287067730985106),(913,3514711),(915,8228090128972100378763),(916,842269899086766219),(917,26297162157928486757777430),(918,13651613032277540520018),(919,1035941171509780551),(920,3514715),(923,1035927976699158551),(924,80273610948720),(926,74055008486140484449968273),(927,3514721),(928,1126029664986939435),(930,1116972981198831736),(933,3449191),(934,8590385174),(935,98967590600816),(937,1053922586415644778),(939,1103510015837831341),(940,3416427),(941,347),(942,6174728218),(944,1914089222441812010),(946,576519582350172186),(949,98968060395688),(951,3416435),(952,4722848401019082522671),(958,157236001726489),(960,203416228519986),(961,175930450862109),(962,932341891634380939),(965,1121520016837714127),(966,70375254491216),(968,3408000),(969,3440768),(970,157236001693725),(972,360331405865205774),(976,8634076139976448901318),(977,3394592767815082098710),(992,137453718962357),(1005,9224493561819617132744),(1014,13577731479838690967606),(1018,1117021915305377992),(1019,175934545068080),(1021,819735405792378934),(1023,837749804301860922),(1025,1666395639304904723),(1027,7600900817820719300686),(1029,963869287847886934),(1031,1008886590141939808),(1036,13208332681419164295238),(1046,116009685147786),(1047,972895730905047175),(1048,6973711533054597242934),(1050,1666385744035799095),(1051,69520134529876093897367686),(1064,9150593984536695742522),(1108,12322934001327489499206),(1109,50583038287894),(1110,196819561537603),(1112,8634076139426289926282),(1113,2068998919981883390543564107759622),(1114,3383583),(1115,2629919),(1117,9150621011627119288416),(1118,4722803382616336842769),(1119,8590426160),(1121,19193618454),(1122,1288165845353037846),(1123,8670969627573977489550),(1124,29059186736),(1128,544997684231733295),(1130,123157785346075),(1131,3383599),(1132,1058448728716075162),(1133,999917878962192582),(1134,126456320278555),(1135,8523413693231168536719),(1136,3383424),(1137,94907133470422605081296911),(1138,70376865300568),(1139,70375254491224),(1140,70375254458448),(1142,3481959),(1143,576519583088295974),(1144,100617260703894),(1146,1117019716349255887),(1147,500915750973232424705161973518060919259202),(1148,1040449725315334286),(1149,8191331766408306016398),(1152,116562259992721),(1153,3547423),(1154,1058448728514674830),(1155,11142297321521979711530),(1156,3506304),(1157,61479228956678916948735770943967002658),(1158,265738769448386574),(1159,157236001726519),(1160,85769423659067),(1161,108205613165563492789141574),(1162,19193618446),(1163,19194404886),(1164,11142315338119512449038),(1165,27649843248),(1166,8302034746099316695182),(1168,216198623455821838),(1169,157233853964302),(1170,137455329452203),(1171,4722636731286102032410),(1174,1044962122311065775),(1178,2892097),(1179,1121523315976298665),(1180,3481935),(1181,2744448),(1182,33853022344527157685223464),(1183,3449143),(1185,4722803382616941281354),(1188,1040449725382910154),(1189,794684),(1190,15089733922307694616582),(1191,15101305032),(1192,1040432131049119914),(1193,3481903),(1196,1288142753595244558),(1197,3449175),(1198,1292580927314640918),(1200,1544872125906493528),(1201,47832447205402),(1202,8117346603139205382289),(1203,14315123789751940145186),(1204,4722830383871055749134),(1205,1040432131183337622),(1206,1396148323769171990),(1207,9150593984536427307062),(1208,8301854576272678174774),(1209,14315123807345938333762),(1211,1818811),(1213,1004406083547447435),(1214,1040428282691068039),(1215,1058448728581857446),(1216,1414163272303042586),(1217,16779059407),(1218,2892111),(1219,3416411),(1225,136904634466517),(1227,1044962120432017583),(1228,1040432130981970062),(1229,1035930179346415677),(1230,13208413754460270542886),(1231,70371965583374),(1234,123155772080155),(1237,999917329071677587),(1238,8590114830),(1239,1823994135250690054),(1241,8523395675534191083655),(1242,3449203),(1243,8634076139426088599690),(1244,123709890822301),(1245,70376865202264),(1246,102816485359770),(1247,137451504312474),(1248,576493741612089370),(1249,14564352146),(1251,8302034751047790559389),(1252,8633913992245169733770),(1253,170428262178838),(1256,6973711533059362496566),(1257,1126029114626760843),(1258,175930450862133),(1260,14905419600110645796898),(1261,96218408665131),(1262,137453718380605),(1263,1666385743700254775),(1264,136355885293748),(1265,6899875013319594303622),(1266,3481963),(1267,103915594293390),(1268,12323478936882401296398),(1269,122609305231517),(1270,70376529518642),(1271,11678122033),(1272,9664077871),(1273,69521425950599287017750662),(1277,123709622509772),(1278,968389382498336903),(1279,136904298930380),(1280,1121523314097250473),(1282,123709286916303),(1283,1126003273485410331),(1284,1013431976714641568),(1285,1126036262123962585),(1286,1585329197751664657),(1287,136905573990569),(1288,1288072927828631577),(1289,1042415336882693115867868577814),(1290,157236001456153),(1291,123709622419609),(1292,70374918864922),(1294,247613398214211335395356065798),(1296,9187491980683735875734),(1301,1558304301116940317),(1302,1126034609567867050),(1303,4722803380417380696078),(1304,157234122432534),(1305,1040449725517127830),(1306,11807042209897038299264),(1307,1035927977369919527),(1308,70374046162970),(1310,1126002723327918234),(1311,70372703993885),(1312,1126002722589589565),(1313,30239925420054),(1314,13577312604388730871887),(1315,842273747176202390),(1316,1013431972486389905),(1317,576509136654090262),(1318,819754099772031030),(1320,15772401851),(1321,576493191252230170),(1322,69521425955105635693084872),(1323,999913480378728583),(1324,8191286724913869807751),(1325,576490992228941846),(1327,9187577553475373555912),(1328,1121520017039089872),(1329,157236001693722),(1330,190221686292539),(1331,13208413754460270772294),(1332,15975668591234340282390),(1333,136904701657257),(1334,810742502202146832),(1336,8523413693231168815209),(1337,1040455772629557383),(1338,1414189110826254383),(1339,64986515114354248252702858),(1340,190221686227003),(1341,571983612963129092403358031898),(1342,170430141227058),(1343,1058449279075868826),(1345,67404514350052445080846486),(1346,1040450275608510671),(1347,157235464585233),(1349,67404514350054094482522262),(1350,193520556769360),(1351,1048624),(1352,1013431975707648145),(1353,123616539322239865447612450),(1354,8191286724913870004363),(1356,13726043988679308509266),(1360,190225914150986),(1363,136903762043084),(1364,8590147606),(1365,1121522765549633736),(1366,8486322025257252274310),(1368,262466865186225991416331493382),(1369,1048636),(1371,70374918905882),(1374,32439284219926),(1375,842272097505501199),(1376,1126034062026694813),(1377,827011049595584393299989028878),(1379,792729753094414482),(1380,96768432914478),(1382,8670969628123868012742),(1383,544757697290793403921059741836),(1385,1548416),(1386,203426093613138),(1387,1121523315976626377),(1388,901329760518984575619112189995),(1390,8590172174),(1392,129757137567931),(1393,70374045990929),(1394,100953940049993599566864398),(1395,75566534713555746016280714),(1397,827042477460455760500823244872),(1398,1504253408134668358),(1399,14832697501),(1400,136903627759817),(1401,1585329197751697487),(1402,1121520016703463627),(1405,157242646298646),(1406,104580717310647218790326330),(1407,8296332496021207130562548075782162),(1408,122105197364106410166902818),(1409,190221015138363),(1410,190221350682683),(1411,235851150450710),(1413,1117015867454570701),(1415,999917324843294791),(1416,1630361895557636173),(1417,190222692925451),(1418,29058351126),(1419,9224214310052061986962),(1421,1004406633303179418),(1423,1558304300445851707),(1424,1558304300781396027),(1426,1338782651207984607975840436797446),(1427,12618036865563303231567),(1428,13355924648406880313355),(1429,1067475719784079514),(1430,8523328107792261324935),(1431,1040453574210543817),(1432,8117414157133615882380),(1433,999917878961135639),(1436,1126034062026694837),(1437,136903963140277),(1440,70376529608786),(1441,1040449725315375251),(1442,842273746773524627),(1443,968376736504135827),(1444,3506273),(1445,8228090130622240235674),(1446,10402922518),(1447,129207381631133),(1448,7637771781922016583734),(1449,1040428282691272873),(1450,1925342),(1451,1126003273486385299),(1452,19193372686),(1453,12322934004626561294353),(1455,8191327264457341853834),(1456,14462706763836066160646),(1458,9224214310052397531275),(1459,788210208669253766),(1460,1540287703248658454),(1461,1040455773166624934),(1464,68010268703105896915665053),(1466,13355929156956256165935),(1470,15772426447),(1471,1666395640982986802),(1473,1126029114627170474),(1474,113259361722383),(1475,157235464552465),(1476,70374046162966),(1477,1540279456911474743),(1479,102265051283483),(1482,163425616307353245215308726278),(1483,837768498281513018),(1486,842269349062525062),(1488,9224218816400871252141),(1489,13577348635934797389871),(1490,1126036262123700404),(1492,16644464807),(1493,1630361895893065770),(1494,8523413693231168536710),(1495,1126002723327983786),(1496,11745444009),(1497,157234122432526),(1499,6862977020473640075402),(1500,129207784300717),(1501,9224214306203972616334),(1503,137451504312490),(1505,6863013050369096958087),(1506,1008908581582118970),(1507,1504261104783188038),(1508,1504261104783187982),(1509,1504311682250915854),(1510,66496823744058005491163275),(1511,8670987641421523443850),(1512,1035927977034801206),(1513,435806883542358030672054009992),(1515,96768768680078),(1517,1126034062966227116),(1518,123709286916241),(1521,8633913992795529773222),(1522,128655344132265),(1523,21475631164),(1524,113648177664765879827464250),(1525,96768768688143),(1526,231453774987314),(1527,1558304301116940314),(1528,123314123386405014953541657),(1530,963883583378350231),(1531,576514083986317326),(1532,1013423729169260689),(1533,1099008064873668765),(1534,794672),(1535,9150422813659485626426),(1537,1008923974476701785),(1538,1117015867252736089),(1539,21475762223),(1540,117112015798416),(1541,190221350682650),(1543,8634085116382599127127),(1544,96768768655499),(1545,16443400338),(1546,9003065073992419737772),(1547,619036517499519420876337610896),(1548,441401147832811542),(1550,1126029114224517308),(1551,927841585306673206),(1554,927841582420713487),(1555,10470252679),(1556,1612347497450889254),(1557,14351864157160289263626),(1558,69521425950597084236267603),(1559,124806315221163),(1560,1117020816196518054),(1561,14462490573459618586630),(1563,1013429227197423769),(1565,1116991675178483832),(1566,15828315339213513621526),(1569,1630361895557521450),(1570,842273746907775115),(1572,7600851288121161212048),(1573,130302598029450),(1574,134155184079035),(1575,8523373161384681005198),(1576,62871780364736984255660168),(1577,203417436569687),(1578,8228090128972368904348),(1581,98967590600871),(1582,554660008236503444125805297800),(1583,1504246261309030447),(1584,123615100178949695544115210),(1586,75564763632450092364177562),(1588,18777373921608059924081185396179214370),(1591,12483518599),(1592,1126002723126591549),(1593,1540297598852866070),(1594,9150688571124121821356),(1595,1585337444088799309),(1596,123615100178949695544049670),(1597,1360130521396797482),(1598,75564800543959784178663558),(1599,576504187979350030),(1600,810742502202212376),(1601,66498483964537087903039633),(1602,8590417934),(1604,98967590625448),(1605,927840490828922958),(1607,1008919573410086987),(1608,117657945169943),(1609,8633913996085943459883),(1610,1040450275608486038),(1611,1008905284121591904),(1612,544755279439118145865691332752),(1613,66526963761232),(1614,157234122645529),(1616,12483526683),(1617,963872585039691799),(1618,117659959230487),(1619,100953939941889616323723278),(1620,102266795638811),(1622,1396172513293557807),(1624,1504245711217672239),(1627,136901345599627),(1628,1008919572671488015),(1631,11879317564),(1634,927843781712404495),(1635,8302034753247350784207),(1638,8590417942),(1639,8302025739450220486801),(1640,3959873558),(1642,1450112),(1645,157242646298638),(1646,576493741612130330),(1647,127558584156326),(1648,1693419988130340967),(1649,79172353777679),(1650,4722848400468722704410),(1651,70375254392861),(1652,157233853874183),(1654,170430141259831),(1657,62128917241881),(1658,15054209561986395963442),(1659,9187541526325943967901),(1660,576519582752784426),(1661,576519583088328746),(1662,842269349196734603),(1663,157235464855599),(1664,188030850195478),(1667,9150512885652569923662),(1668,3288653839),(1670,175930450714641),(1671,70374583099418),(1672,247606446115877198397983440924),(1673,932341341543014539),(1674,9150422813660022513722),(1675,70374045958161),(1676,932341341542989959),(1677,1058468520529338524),(1678,100948589850123809736286222),(1679,1040455772025577647),(1680,1004404977257005114),(1681,842269349196734606),(1683,1288077327485755417),(1684,824254950418817166),(1685,100617059377294),(1686,8486186877131357364311),(1687,70730351734161475378430087),(1689,1414163272303042589),(1690,48384350576662),(1692,1932103069383385102),(1693,508960090381475887),(1694,1504311682318065711),(1695,1288131757673406486),(1696,9150593986187239162008),(1697,1022435325195247754),(1698,157242645938190),(1699,235851150450758),(1701,136904164737205),(1702,1288142755608256534),(1704,991280),(1705,7600743167640612773912),(1708,8634085150470546735193),(1709,7896044216647773003834),(1710,7895909108658951888924),(1711,188030850367555),(1712,130304208887976),(1714,8670811988390934077609),(1715,842273747645841542),(1716,9150625516330956480680),(1717,1414163272303001629),(1718,108202698242201286385262615),(1719,1117015867252408409),(1720,2454461271749148072789298374869026),(1722,13208765039629923311714),(1727,950361788238839958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e240968b4d14fd 0x10c1a18071000e 0x13e29c803d194a 0x744096821506f5) (w 0x87c11e80810162 0xcb44bd8c2705fa 0x13c16189bd0176 0x14b4298853b0c8e)) (q (w 0x73403885510a9e 0x2f2027c0430686 0x17e65280710c8e 0x1f9c4378a2b1105) (w 0x53c4848731156e 0x14ec02f82c3137a 0xf4038851d0a72 0x10e02780430a62))) (q (q (w 0x145c19d87310cf1 0x45c65187bb08c6 0x114650801b00e2 0xf4298851d0a72) (w 0x14e4026403d8086 0xcec3f240439942 0x34ac17f8c5a808b 0x331408682fd025a)) (q (w 0xabc55488390106 0x118c223879516b2 0x24243368ca10fc2 0x238c1ab404d80e2) (w 0x19bc378833b190a 0xc0c3ef404f8d42 0x26d402786df03ba 0x336a02fc0710f26)))) (q (q (q (w 0x328402f812d0136 0x13403889090cda 0x6c021863f0c06 0x14ec323803d0a72) (w 0x191c01e863f05ca 0x1a5c0964043800e 0x2c843f7404d809e 0x1364848731009a)) (q (w 0x1cc4026818310b1 0x10c2ef80071212 0x1c401e86470c82 0x2b4c29c801b1942) (w 0x26c564404380e2 0x2f74667404d8106 0x26044ee81dc809f 0x333202fc76f0db2))) (q (q (w 0x73c5a040b780e2 0x149c23f8479092e 0x195c33087350e8e 0x146c53283c30792) (w 0x118c2298731163e 0x1ef43e3807102be 0x48408b811d0f92 0x5c429d8541016e)) (q (w 0x2ee29c801b0086 0x34a45cb871b063d 0x22c3d3819d12ca 0x26b4096814f0106) (w 0xf43238b891552 0x20e429d884f0086 0x14e465180710e9a 0x25842a240bd8176))))) (q (q (q (q (w 0x191c05e8bff10ba 0x2ec651801b007a 0x11c00940bb8a72 0x3bc133807f029a) (w 0x5ac0c3818d001e 0x184c4f0836d020a 0x305c03c804e80ff 0x66c323803d031a)) (q (w 0x18fa027c0430176 0x191c01e864100fe 0x1fe02180bb0336 0x194c336891510ad) (w 0x2f604580711212 0x163a03fc26500fd 0x2fd42c7410b8436 0x4140a6821b041a))) (q (q (w 0x3cc237410586d6 0x18fc308804e829b 0x191c0e6834b0206 0x13e02180bb007a) (w 0x178c081c30b0ca1 0x158c32083f70a76 0x10c05d819b09fa 0x13c03f8647007a)) (q (w 0x1341d88ae482df 0x15b448487110eae 0x2d3c075825b000e 0x190431f83f702de) (w 0x1c429c853b0c8e 0x1fc27e85630852 0x2ec0cd803d009e 0x1b342f1416f8086)))) (q (q (q (w 0x2f20bac63707ee 0x343a78a6d175a 0x40c2b6830b18b6 0x1c0ba863b0c72) (w 0x13f42b186470a76 0x66c01e804f00fe 0x10c0b7834d0176 0xcb2021c5390036)) (q (w 0x315416d8c890e36 0x26b2027c3170c8e 0x1c1068071157e 0xc2c29c8305194a) (w 0xf40218b3b009e 0x52c22b814080ff 0xcc0db8065162e 0x24242c7871106e2))) (q (q (w 0x7ac5a98071042e 0x82c2b58083015e 0x191c11e83250d1a 0x2f619a84f48177) (w 0x4b403281038662 0x2c4019810a8283 0x17442b581ef0282 0x1c4432384110782)) (q (w 0x1c447086e908a6 0x10c00380bb0106 0x86c66f416f8a76 0x5d600481ed044a) (w 0xdc40ba81410161 0x1c05d864702de 0x2384374853b0086 0x2f431f414180e2)))))) (q (q (q (q (q (w 0x191c1ca836b0c26 0x2384374803d0a76 0x42a05ec53900e2 0x3344f8410b83de) (w 0x8742d885ef076e 0x5be0388593042e 0x12c0658555077d 0x1c44f888be8097)) (q (w 0x12e22a804a82eb 0x85408385550931 0x10a41484107999e 0x5d402587f5020e) (w 0xcd41a4863702de 0x274c031846f0662 0x8942e885d3001e 0x42c2b585cb1706))) (q (q (w 0x2ec0968647017a 0x23843b3853b000e 0x50429c807f00e2 0x18e01e8043009e) (w 0x17b42c98d3d0b1d 0x674040410b80e2 0x1eb20b7c0cd01a2 0x84c157816f0f02)) (q (w 0x14e4016803711e2 0x27c2016c4290012 0x85c10e85ef02de 0x10dc016858f0b26) (w 0x17342e9810b0852 0x1c4003864707b2 0x114c38881670ede 0x8942b5856503da)))) (q (q (q (w 0x1fd2016c53b0012 0x18c016836906da 0x13c05d812d0282 0x14ec0218007007a) (w 0x1fc03888e10ece 0x2c6138b16805b 0x163c4f880e6806f 0x18e29d85ad0096)) (q (w 0x322073cb850325 0x155c2f8810b0512 0x1fd407381070852 0x174c2ee863700c6) (w 0x1944e985690ad6 0x2c5c0a7816900c2 0x114c388866d08de 0x1a8435e88e10ece))) (q (q (w 0xd2401b80bd00e2 0x4b4323802d05f2 0x1c01e804f0176 0x1fc29d80430a72) (w 0x154c2aa821480c3 0x2042e686370932 0x14ec323836d07b2 0x18e0218349007a)) (q (w 0x1fd462585ad0095 0x3dc073806305ce 0x191c01e814f01d2 0x2ec09684530cda) (w 0x10c1a4807f000e 0x14ec00782250ad6 0xccc15787808097 0x89405885650096))))) (q (q (q (q (w 0xdc05e8061001e 0xb401782f90692 0x4b40b3876f0c8e 0x1c01e804f0176) (w 0x14e403f853b0086 0x1c44f888c8805b 0x41456e87f0806f 0x158c2148bdd0cd2)) (q (w 0xcf401b8047033e 0x221404d8d270faa 0x114c350866d005a 0x13c05d812d00e2) (w 0x10c29c8007007a 0x29c430d402d8a76 0x11e03888a50d6e 0x11c025c29518f5))) (q (q (w 0x1af4470877f000e 0x14ec29c80710d42 0x1af40258006808f 0x1f52030c0710d42) (w 0x1844428d270606 0x180c309836b008e 0x191c320863f0b8a 0x2ec09689090cda)) (q (w 0x10c003803d009e 0x1fc038802d043e 0x2b72023c53b0a72 0x12c03887f10136) (w 0x4b435e80470692 0x13c05d80710d42 0x14ec0218007007a 0x1f02016c02d043e)))) (q (q (q (w 0x191c01e802d0686 0x31d431f402d8086 0xf402182650c8e 0x1f7a016c07f005a) (w 0x212a023cb590e0a 0x10dc13b404b8246 0x96c0a783e8809f 0x1c3208b2b04c2)) (q (w 0xf4021802d068e 0x18bc32480078c8e 0xf62698884805b 0x118c55b8a07088d) (w 0x97c06582a88087 0x18e2c0857e80c3 0x1fe4f382ff0779 0x2c642c856710ad))) (q (q (w 0x23a205dcbd1108d 0x89c48340bd8996 0x39e03886a08193 0x314a074c3a70901) (w 0xf0458241058c06 0x8641618314820f 0xee01d82fd0082 0x22944478d6f1935)) (q (w 0x50652083aa8217 0x21fa0b4ca510ad9 0x5be2ba856f18a6 0x302a0bac4cb0949) (w 0x174419883c1029e 0x23a461e41838c62 0x1eba0dbcc051212 0x71e3d6879b0a1e))))))) (q (q (q (q (q (q (w 0x71c09682930189 0x25dc29d80d700e2 0x7c40758284838f 0x71e0e380ab03db) (w 0x83e44888d1111d 0x206c127847f1ae1 0x2f9c547861d10d6 0x1a84378861f11a2)) (q (w 0x239c1f288e10efe 0x143c443421591d2 0x1f5210ac071042a 0x83c10a87d70a66) (w 0x14cc445420f980a 0x3014107889f113a 0x342016c12d005a 0x67e228819f01d6))) (q (q (w 0x3440308303054d 0x295a030c0a50082 0x1040cf80d70712 0xf6c52b40d1814a) (w 0x312c068807b0a4a 0x1840cc80eb019a 0x67c06b856b0012 0xb40e380a50082)) (q (w 0x1bc4603810a80c3 0x18421480710d42 0x2940168041033e 0x6da016c12d038e) (w 0x2cb4038842908a2 0x2940fb803b021a 0x1860e3802d0722 0x31cc15784190e49)))) (q (q (q (w 0x22943ea88851832 0x19b448b833080f7 0x1ec1d58453066a 0x14ec34085c7180a) (w 0x1844d984210c8e 0x29cc01d8565021a 0xb40fb8391165a 0x71c0528071025a)) (q (w 0xee66a8284805b 0x71c05281ed0059 0x60a030c307005b 0x44458a407b8472) (w 0x259c36182c101c6 0x2acc175803d059e 0x1e443b7816f0d42 0x2a3c14a881b110a))) (q (q (w 0x1f54442807b00e2 0x2a3c3988335052a 0x342b584531566 0xc1418b80710602) (w 0xb60168061025a 0x1f54442850f111d 0x29cc0b4853b0dda 0x4b40308071005a)) (q (w 0xb40f8803a805b 0xb603881c7014a 0x240168bb70019 0xa1410980ab03e2) (w 0x3618080ab03e2 0x275432f81571429 0x21ac44b881b10b6 0x301c147828b0faa))))) (q (q (q (q (w 0xc1c00d8017151e 0x3409684530cda 0xb403886a10de2 0xee0058bc2801b) (w 0x20bc09989c313f9 0x1a6a006c00b001a 0x2434540618266 0x24054883680f7)) (q (w 0x19e0038066814b 0xea066cc310b15 0x15b449640d18256 0x157c61b855c81c7) (w 0x44614f87b48217 0xdba095c0350959 0x12dc52a416987da 0x5a61c681688307))) (q (q (w 0x188a0cfcd2d1115 0x310c40b41b78106 0x21c20e3c1ab035e 0x55a0f6c88d0eca) (w 0x21e0ca8191010e 0xb7a0fbc0a90e89 0x1dc60a420f833a 0x2a445ee873d0a56)) (q (w 0x1de29880070abe 0x1bfa0adc9d502b5 0x239c474851f085e 0x242439f8c7717e2) (w 0x85e1478a8e842b 0x1cc40ac80e11551 0x6dc0c940e19212 0x1a8445f89030512)))) (q (q (q (w 0x119408e8196836f 0xa0c20d85d0832f 0xb644b542198c8e 0x109c03789b68437) (w 0x89610f827e843b 0x2d1211bcc7917e1 0x1124566423983e6 0x97e03889ba84b3)) (q (w 0x2f1a131c20f0f35 0xa7c13142659276 0x14e43c18a8f0f76 0x238437480710faa) (w 0x14e44bb87c500e2 0x22c5618b8684c7 0x147c290897284cf 0x32614a80c884ef))) (q (q (w 0x9fe3d2808b1079 0x2af2131c11504c5 0x118c395428b822a 0x17c28e88aa8523) (w 0x9b613686d280bf 0x2a52131c2631921 0x14f41c6874500da 0x33ec45142a79686)) (q (w 0xf0444f821f047a 0x14f41c780ab084e 0x4ac68c42a980e2 0x4ae63780ab0552) (w 0x2d1c143823b0e89 0x23bc52888a28553 0x1c407b84bf06e2 0x2a542fa88a28587)))))) (q (q (q (q (q (w 0xb0c3a2806d03be 0x14f42b582a903a2 0x77e03882a7113e 0x18c45ab8335036d) (w 0x77c1cc41b780e2 0x20c55689b71162 0x6dc484866d0326 0x3bc007800b029e)) (q (w 0x2d5a0dbc0710aee 0x77e038864715a6 0x221c154cd0f1095 0x6dc44f8b4312d6) (w 0x53c07780f503be 0x5b434840ef80e2 0x212c1b8812314c6 0x1b40358887084e))) (q (q (w 0x50c3a282a70152 0xb4154406b829e 0x53c24d84830e8a 0x228a07ac07100d6) (w 0xdc42b588ef089a 0x1b41438a9503a2 0x5b6038889f0152 0x1d1409580f5110d)) (q (w 0xcb207ac06b02da 0x1ba417a82af0fee 0x1c434888b5127e 0x4e465f828282db) (w 0xa0a0dbc071066a 0xcaa0efc07119aa 0x2ac3a280ef058e 0x77e0db81df0152)))) (q (q (q (w 0x28cc1b88291110d 0xa1c55689b703a2 0x3c07c80f10272 0x29fc32381df1096) (w 0x6dc198832b055e 0x1c840e88a5a81e3 0xabc0ef884b01e2 0x3c603881b70656)) (q (w 0x240558d2f1a31 0xcc453f864701e2 0x9b417a40f1836e 0x18c41e0832d055e) (w 0x212c0db89b7084e 0x9ec0e8814f03be 0xe400480ef158e 0x50c078812b110e))) (q (q (w 0x191c0b681908073 0x1ac01c8aac81f3 0x212c0e8827b01f2 0x2b1c144814f03be) (w 0xa1a01cc0f101de 0x3bc01c8d1903ee 0xa240c0403981e2 0x20c5ac87f3117e)) (q (w 0x1c419a86a11206 0xb1c162830e80d7 0x30ec03589e681e3 0x2ec4078832b05c2) (w 0x2ac0e2406b81de 0x30ec12e89e70f0a 0x1ac5d88a3d0662 0x2a0c02588868157))))) (q (q (q (q (w 0xe407a810d0a7a 0x1ac5638bb104ba 0xcb45d487208073 0x18bc03580ab0072) (w 0x1be440c82648073 0x8ac5ca86af06fa 0x1e4c3a583c719f2 0x244445f404b80e2)) (q (w 0x28e2035c07110b6 0xa8c1de40ab80e2 0x1c40c540ef854a 0x3d62b688de81e3) (w 0xa3207cc0711711 0x347c096412b80e2 0x62e0388ae282db 0x5640cb41b782be))) (q (q (w 0x216c5338856832f 0x77e0388358838b 0x187a0fbc0710a8d 0x1c430c422b80e2) (w 0x9b6038861a84bb 0x17b213dc0710be1 0x1c42a4428d80e2 0xa8e03885f28523)) (q (w 0x239a153c071133d 0x1c447242a980e2 0xb1603887928587 0x294a163c0710c89) (w 0x1c424b42d980e2 0xb7e03889d485b7 0x23ba171c07111d1 0x1c45a042e780e2)))) (q (q (q (w 0xc560388a3e861f 0x270218fc0710f19 0x1c463f432580e2 0xcae03887708653) (w 0x692196c07119f5 0x1c44b441a580e2 0xd1e03883de8667 0x34321a5c0710e1d)) (q (w 0x1c438f434f80e2 0xd660388d1686af 0x2fa21bdc0710a1d 0x1c45fb438980e2) (w 0xe460388cdc871f 0x4921cac0711909 0x1c44a1412580e2 0xec60388a7a874f))) (q (q (w 0x28d21dbc0711179 0x1c453443bf80e2 0xf7e0388a188793 0x23221f4c07118ed) (w 0x1c43c143f380e2 0xb2603882c88807 0x3620c4c0710311 0x1c413440d980e2)) (q (w 0xfbe03883ee84d3 0x33e220cc07115b9 0x1c40be445580e2 0x30e03880c282fb) (w 0xd1222bc0711495 0x1c4223434580e2 0x11960388a2e888f 0x13a0aac07102a9)))))))) (q (q (q (q (q (q (q (w 0x1c4672404f80e2 0x10e038804288df 0x7b210bc071042d 0x1c44f641ed80e2) (w 0x856038821488fb 0x3820adc07102b5 0x1c449340e180e2 0x120e0388ce68903)) (q (w 0x99205ec0710179 0x1c2ae407180e2 0x1256488885a84cb 0x156224bc33b04ad) (w 0x2e007800b154e 0x1d820bec17d1079 0x211a24cc2c70ace 0xb9c42b417d82fa))) (q (q (w 0x4ec3b344a590b2 0x18b43178be2896f 0x134e2ca8c28898f 0x77c16f859719e9) (w 0x118c5c5883885bf 0x114c3918b8a8a1f 0x6c260851788c6 0x11fc37a45258c5e)) (q (w 0xafc5328b131622 0x2ec1d18377061e 0x1cc442387f9108a 0xb1c4f282c5136a) (w 0x118c2538701004a 0x18b422987230a1e 0x1c8c6af85250c5e 0x26d40b784c108a6)))) (q (q (q (w 0x11fe317801b058a 0x159c16d83ef0fa5 0x18040d7862d0cce 0x129c08682fd055e) (w 0xbf4157803d08c6 0x129c086847f060e 0x1c8c4da86f11abe 0x114c16280e70cda)) (q (w 0x18bc00d84630982 0x18b42b683bb0b16 0xfbe21e8c6885b7 0x1474154447f8a3e) (w 0x39c378830c8a1f 0x149e2f08bfa8a4b 0xc1409680c91081 0x2234317885317ca))) (q (q (w 0xaec16f40c98c5a 0x32464b83011082 0xe041b785250a4e 0x214c447880d1112) (w 0xb144da86150c5e 0x18b407386bd0de2 0x216c5ba88a08193 0x174c122812d00e6)) (q (w 0xa2419a851d0c86 0x31412b82a913ca 0x13b426080c9058e 0x18bc313862d09c6) (w 0x11fa064c2db09d2 0x95c17182a9066e 0x227444582df818a 0x215c409889310ce))))) (q (q (q (q (w 0xb6c27484c10192 0x18cc42740c98c5e 0x20f216dc85b10a6 0x162a23fc8490c66) (w 0x18b42b680c90776 0xeee15d846e8193 0x139c42084c10a1d 0x130429182a888df)) (q (w 0x212c31784fe89cf 0x1f7a276c46f0982 0x13a442084e789ce 0x13a43fa44ed89da) (w 0x1f7a287c36d06d2 0x13b441c8525892e 0x149e1b48d4089db 0x20f2294c6331091))) (q (q (w 0xfdc1f8804f083e 0x18bc50588490ba6 0x253c3d284971072 0x13f427d8a1700ce) (w 0xdc409d8767000e 0x130422987230e02 0x13b42738841005e 0x180c187404f8fbe)) (q (w 0x15140278ca487e3 0xbc26084530e46 0x2c1c229404f89da 0x107e0178ca507ef) (w 0x2b3421083d3136d 0xdc4041827f0f16 0x27fc260845701da 0x13c00384f9007e)))) (q (q (q (w 0x13a465284e9005e 0xf4e260841e807f 0x212c29884c109fd 0x212220fc04f007e) (w 0x109442280bb1aea 0x20c13f8c4f0892 0x20e416283950e96 0x83c287841f0c5e)) (q (w 0x212c1e989fb09c2 0xfe003804f007e 0x211c13f84291a71 0x42c17b845312e2) (w 0xfc0cd833d00ce 0xfe0278531000e 0x211a16ec2dd065d 0x195c5708b130bba))) (q (q (w 0xe7428e82771062 0x210c27b8a8d0552 0x2104260883b0ff2 0x1cc409d873b007e) (w 0x16e40c943d388a6 0xe7413b865702ba 0x4740908c9b0552 0x114c398866d07ee)) (q (w 0x1c041e9884b083f 0x114c090811d0e46 0x210c017846307ee 0x2104260883b0ff2) (w 0x51c06543d3807e 0x1e4598818d16a2 0x31c506883d0f4a 0x10a428e88311092)))))) (q (q (q (q (q (w 0x114c39f8c9b0552 0xf4c27784f11096 0xfc420804f0982 0x1e459d8ace8197) (w 0x51e1a4836d0a4e 0x124408482e90c7d 0xd243178b31031a 0x5e416e4109809e)) (q (w 0x142a0bcc3490c5e 0x61c0a7858d021a 0xd2408089c302f2 0x13c01f85050212) (w 0xd24626848f13c2 0x2a9a080c51d009e 0x13c28e8101028e 0x21043e1837b005e))) (q (q (w 0x210426082a9007e 0xff45674101807e 0x138c29a8ae11676 0x3262084c349154e) (w 0x31344f082e9039a 0x404084852708de 0xdec017804f0692 0x32c01f88410f86)) (q (w 0x1dfc115884a8197 0x312080c13b0982 0x95c37f83391526 0xb0c084c6050c0e) (w 0xaa41f28101074a 0x212c09d873b151a 0x130441d87f91086 0x32c41c803f1082)))) (q (q (q (w 0x51e49c82c68203 0x5e6003803f09a1 0x21220c3c9d114fd 0x4ec37481df053e) (w 0x9920bcc1790f4a 0x1c34133418d96e2 0x164c3f6422b916a 0xba603e8ace85bb)) (q (w 0x34ca1fec2330f09 0x19fc17744218676 0x24543ff444985e2 0xe5441c446f8106) (w 0x12462658624891f 0x1f0c553837b005d 0x139e01f884109ee 0x5a401880a70b39))) (q (q (w 0x20f41b9802f0a7a 0x13b61b683690aee 0x13b4277c4331091 0x20ec42182770dee) (w 0xb8c162895b0ada 0x130401f88410552 0xe94084853689db 0x97c1618209049e)) (q (w 0x1ba442581df17ce 0x4ec17184e70a42 0x1fe442184c10552 0x210402781711076) (w 0x1bc46034109807e 0x140a12fc0c70e86 0x4241b6836907a6 0xb5430542c3807e))))) (q (q (q (q (w 0xafc0b085ff064a 0x195c047891482c3 0x1bf44b9877902c2 0x1c0428f8025073a) (w 0xb8c15483f708c6 0x19b416289b512b6 0x1854161883908a6 0x210c260802f1616)) (q (w 0xfc420883b0ff2 0x586084882307ba 0x149c02781990201 0x1674080c109007e) (w 0x130429382e301ae 0xe96084803f1082 0x147c4da850d04a1 0xaa41628455087e))) (q (q (w 0x20ec42180bb05c6 0x26146534251908e 0x20f421a808d151a 0x15b464982510062) (w 0x283442440319046 0xa4c2e086ef0e7e 0x18b42ee8641066a 0x57c232408d8a6a)) (q (w 0x14f441e8c25086a 0xf741b6808d0062 0xc630a88391046 0x23601f84ef1081) (w 0x324c27680bb08a9 0x4241e083d1108e 0x324c24c42519046 0x21142e985dd108e)))) (q (q (q (w 0x10f4128894907fe 0x10a4046883d1092 0x130401887a500f2 0x13c29a8161074a) (w 0xfc42081091046 0xfc42084c105c6 0x18bc3138ac08063 0x42402785350062)) (q (w 0x110408087a48063 0xc429382e301ae 0xfc42084c11092 0x87c0be40318212) (w 0x2b8417c85d30bba 0x13c29e85350692 0x140c4bb80798212 0x4241b68369007e))) (q (q (w 0x58629e8976811b 0x2c2c1718435107a 0x42401f88410982 0x94427883d284a3) (w 0x13c04681990f4a 0x32c03c82c2809f 0x4742dd404f809e 0x147c0af839d004a)) (q (w 0x261c38083f7072a 0xb140b382e312b6 0x210c260802f0552 0xfc420883b0ff2) (w 0x13c41c810907ba 0x17e422a8846804b 0xc9c28d853d118e 0x15c02c87a5107a))))))) (q (q (q (q (q (q (w 0x1b640af80850122 0xe540418167130e 0x854103865c80f3 0x43c03c86630cae) (w 0xe5405b851f0226 0x1fe442182a905c6 0xfc42084c11076 0x20e4018826b0212)) (q (w 0x9427887c3009e 0x404211827e804b 0xe5404182e30852 0xfc420804f1072) (w 0x11fa018c4c1004a 0x38432b408d8a7a 0xc43d283c1040e 0x147c00e808d0202))) (q (q (w 0xb8c1ca80b700f2 0x20e40128b0b0552 0x1fe442184c1009e 0x42401f88411076) (w 0x20f42948840804b 0xfe2648a1c8063 0x2102027c9b50589 0x8f407a407983ba)) (q (w 0xaa046c281050a 0x33c5e9808106d2 0xae4be82850b6a 0x114a040c073111d) (w 0x45c1fb40cb8886 0x3d6214828c819f 0x14ca080c93503bd 0x4cc01d41098996)))) (q (q (q (w 0x81e1f7831e83bb 0x43409c853d084d 0xa0414482a684a3 0x2b641681b3015a) (w 0x109a044c08901d9 0x57c36d41b385a6 0x1ba413781de8527 0x159c076813b08aa)) (q (w 0x543d983d50f6a 0x10b200ac0890782 0x94400a855905f6 0x43407984b1105e) (w 0x22614988c2802b 0x2d9c03782fb050d 0x4b407984b1105e 0x2b200ac251002a))) (q (q (w 0x43400a808300d2 0x944258882f01e6 0x4b40398164802b 0x3cc258882f16ce) (w 0x216a034c10d0272 0x49404040ad80e6 0x10b409684890b66 0xa1c2288901089e)) (q (w 0x12c4417853d084a 0x1a400a80a105f6 0x534128806900de 0x5425a814c802b) (w 0x1a60cc8bcc802b 0x4e60a6853d16a9 0x1632128c9db0b85 0x7e40ff42939942))))) (q (q (q (q (w 0x23d465b801083f3 0x7e405281eb19fa 0x1b40348293006a 0x1e8422d80a1084e) (w 0x4345af8035026a 0x4e42b680f3002a 0x236c243848b06da 0x53429e84b1096a)) (q (w 0x28610e8286806b 0x1a457d40a58152 0x1b421340699a7e 0x114c336806900ca) (w 0x2409a80a5025a 0x121c24580f3021a 0x14f425884b511b6 0x5409c814d006a))) (q (q (w 0xb1415d8bec80cb 0x1d4c38487ff0ace 0x1b629e8a5880d3 0xf6c03680690ff5) (w 0xdb4079845d00ca 0x14f425884b511b6 0x15b40a6803516d6 0x6ca01ac0150272)) (q (w 0x12d446d836d07b6 0x4e40a6853d0962 0x1bc3178b1680cb 0x20c213858d029e) (w 0x43401a806501da 0x12d429e801501e6 0xaac2ad4035829a 0xd40a684b10a7a)))) (q (q (q (w 0x514132406981e6 0x12c40348a05090e 0x2409a8035029a 0x26079801500ca) (w 0x14f425984e511f5 0x4f4074813e802b 0x18bc081403587ca 0x170c10f8227109a)) (q (w 0x19b43748193029e 0x1ad435d88d70eb2 0x502032c36106ba 0x16240c940698c5e) (w 0x2134034814f00db 0x19413a821f1232 0x21840918d0080cb 0x4b4113845480d3))) (q (q (w 0x1be426836106ba 0x2654280091929 0x1c4410f8beb0821 0xd741ad845308aa) (w 0x1c4465840a586c2 0x2a61ae835b08a6 0x3a61af836113bd 0x3ce1af835d1605)) (q (w 0x217a074c04f01d1 0x3a442641038152 0x4e647682c6826b 0xabc3178c710925) (w 0x11544da821f0c02 0xd7c1b0835d058a 0x18fa09ec86b052a 0x114c30187310482)))))) (q (q (q (q (q (w 0xd7c1b0835d061e 0x21ac14a80b90c62 0x4d4413813d10d2 0x5062748008827b) (w 0x5161af835b02e9 0x1152079c75b01e5 0x2944434825307ce 0xacc1768d010a7a)) (q (w 0x15fc2c286010b32 0x256c3a589b513ca 0xd6c18b82c5058e 0xc432836106ba) (w 0x21ac09e826b06be 0x94a001c867026a 0x74404185e5120a 0x15fc2c284110816))) (q (q (w 0xb1c3a5893913ca 0xd841ae835b058a 0x217c4358867027a 0x2362001c1350006) (w 0x5361af835d1542 0x18bc2798baf0021 0x87c0a186e71a26 0xd740a6886908aa)) (q (w 0x1cc400182eb06c2 0x18020a1c13d08a6 0x50c157804f809e 0x4d609a835f06c2) (w 0x50e229872300d1 0x90c3e38c9d1099 0x19b409e88f9002a 0x2d0c004800f08a6)))) (q (q (q (w 0x27ea0a6c0030286 0x1ea4506886304b2 0x4f4435814d014e 0xe3429e84530e7e) (w 0xc0a180090982 0xfb438e87c6829b 0x15b4209800b09e2 0x14f4004838d029a)) (q (w 0x19b400181350286 0x52462d400388a6 0x9442e9821f054a 0x21a41298455014a) (w 0x348c16389e506c2 0x213420584370f52 0x1044041813d01d2 0xc42f84530e22))) (q (q (w 0x29441ae835b10d6 0x218c42680690a72 0xc42f88a901d2 0x1c44435835d06b6) (w 0x13a001c4530e46 0xabc005c35f06c2 0x1a64bb884c809f 0x2182052c33b1ad5)) (q (w 0x1d2c48940e98196 0x4d600582c5055e 0x209a09ecbfd10c5 0x4f41448271050a) (w 0x1d2c041858503a2 0xd841ad82c501da 0x219c09a810d10ce 0xc41d836106b6))))) (q (q (q (q (w 0x3ce079884c826b 0x26fc3f1834d18b5 0x2d0c2918c7d03de 0x270c1d3800f168a) (w 0x24519869b0982 0x4d4431835f06ba 0x21aa09ec0031076 0x2d5406b87c719e6)) (q (w 0x4f4430826b10c6 0x3cc31880a910be 0xd741ad83fa8153 0xd6c0b080e8827b) (w 0x4f442f80f306be 0x32a054c0a9021a 0x1a2074c35f06b6 0x3a4430853d0112))) (q (q (w 0x1a61af835d021a 0x20c435829500c9 0x19609a886911f2 0x1f1c0a2830710d9) (w 0x3a422981170e46 0x218c034806510c2 0x40c05480031076 0x77c327819480cb)) (q (w 0x21aa034c6f11206 0x51c1ae835b1152 0x13c4b5408990c6 0x20ec09a8065104e) (w 0x10b46a1404f8006 0x654430808316d6 0x217c027810d01d2 0x7cc07389030112)))) (q (q (q (w 0xc41d8065104e 0x138447d404f826a 0x19629d838d0012 0x2d54434897700dd) (w 0x1bc29d810280df 0x95a037c827009e 0x1a6416080898672 0x8140f086a70d8a)) (q (w 0xb443a58585115a 0xd6c005830f058a 0x4400886506c2 0x9ac001835f000a) (w 0x13a054c86700de 0x3f46b440e9800e 0x40e5aa856d01fb 0x20ec03780a901d2))) (q (q (w 0x8140f040a98006 0xd841ad8585115a 0x1bc13580030002 0x7cc18086948003) (w 0x1b1c354800110ce 0x1d2c20882c10106 0xc3c162871105a2 0xd741ad84530016)) (q (w 0x20ec1af800506c2 0xc5c054806f0006 0x3ca000c85f01e6 0x4027853b12ee) (w 0x2440ae81928003 0x40878c608007 0x2e1a0867c800b 0x13e3e681150b19))))))))) (q (q (q (q (q (q (q (q (w 0x1be3e48a1510dd 0x2a643a8a870f65 0x3a60c988b703bd 0x7f2079c14b10b5) (w 0xef209ac9050416 0x8f41058bbb147a 0x4060808500827b 0x148c0a1c001040d)) (q (w 0x51614c829d0dc6 0x195a0a3c07310f1 0x24e00080990126 0x4055805b1855) (w 0xb3c4b3809304f2 0xbcc1778d5101be 0x206c4248a37114a 0x24fc0a38073112e))) (q (q (w 0x95c1638953058a 0x26608688f88127 0x1540ac80211165 0x3b42c680cb0992) (w 0x526000846307ee 0x2eec5ce800b0ed5 0x9720a5c32f0662 0x5362cd857f073e)) (q (w 0x146c02a8aed0de9 0x131450e83290a2a 0x5860008463099e 0x6a40d783531025) (w 0x67e0cf888082eb 0x10bc0018c2b04ed 0x114c17182a90cda 0x274c5b241b38002)))) (q (q (q (w 0x1c20f7c647179e 0x42a18277073e 0x2427888f483f3 0x19b41378bb283fb) (w 0x216c229806b0696 0xb8a035c4950fe2 0x26e20ffc457080e 0x2f24450420589f6)) (q (w 0x1434593420790f2 0x114c38887230816 0x87643c889d0e5e 0x42a120c39110b5) (w 0x42e0cd818d040a 0x13420c6c53b0a11 0x14e41074205800e 0x216c14b8abc841f))) (q (q (w 0xf1c56c8c428487 0xc042844484a3 0x9dc37c8c2b0e32 0x1982129c0010a3e) (w 0x433142598002 0x99600088f684bb 0x25ca13ac0010df9 0x437f42938002)) (q (w 0xb0e000869e8557 0x196a168c0010cad 0x457f42d38002 0xc9e00089ae85f7) (w 0x2e521a0c0011299 0x40ea434b8002 0xd4e0008c2a83ab 0xfaa0abc00102ad))))) (q (q (q (q (w 0x45f8435b8002 0x626000818886bb 0x362158c0010561 0x426f40d98002) (w 0x70e00081c286bf 0x19720f4c00103d1 0x410a43618002 0x56e000815a842b)) (q (w 0x21a1c6c0011649 0x402540878002 0x9de00082768097 0x107a11bc001046d) (w 0x416f43a58002 0x6000803485bf 0x6a01ac5391441 0x1c17b43a78d0a))) (q (q (w 0xf460038a0885ef 0x331a09ec6310279 0xc742e043d38a76 0x19b437886bd0326) (w 0x298a18ec45301ce 0x25b21eac12312ba 0x26721edc0c51a12 0xd2a1f3c625161e)) (q (w 0xf1c62185bd049a 0x4e609c8c28849b 0x3961ce83e501c9 0x12b20ffc1ff01d9) (w 0x2e3c03541338266 0xd2e1e58b2880d7 0x182407d82b505ad 0xb4c1618699066e)))) (q (q (q (w 0x197a07dc1e10d4e 0x45412142b586a6 0x43447c801a85af 0x216c15d824312c6) (w 0xb3415843cb852e 0xe5437486d50452 0x31409d80e70592 0x224450881b112e)) (q (w 0x216c14b8243023e 0x90614b82408113 0x2bc443c80910729 0xd4c5a7801b15de) (w 0xaec121808912c6 0x1d3c14b885b1036 0x206c32f83090616 0x1f521f2c495112e))) (q (q (w 0x21f2c3e505ae 0x7dc546801902ba 0x1cfc09f81911246 0x608a86870cda) (w 0x1c5c04280910889 0x148413b82c305a2 0xb4432f40198a3e 0x4740ae825c827f)) (q (w 0x64c29081c30242 0x19b418f82e301da 0xde419443eb88a6 0xfbe34488488653) (w 0x1f6a1fdc6e903bd 0x17621ffc56d15ae 0x22d40c844078c8e 0x104e02b83608823)))))) (q (q (q (q (q (w 0x9544cc808301d1 0x9da20fc2130512 0x8c41df442d86a6 0xaac1e6825c877f) (w 0xd1c28c801d08ce 0x54c20c858d07be 0x1f221e6c4530e62 0xd7412d892501a6)) (q (w 0xd1c04185970506 0x1b3c16f8915066e 0xa2419a8ba1109e 0x21cc32380c504ae) (w 0x21e429c8871100a 0x73429e84530cda 0x359c1ca884e81a7 0x304404180a314ee))) (q (q (w 0x4ac3d582850502 0x14f4062828910f2 0x21ec6838532839b 0x79c62d82ff0602) (w 0x14e443880d3039a 0x2f6a069c53d10f2 0xb941708bbf047a 0x348410683bf18b6)) (q (w 0x74441e86470422 0x79e0a780b2839b 0x1464106c05906c1 0x256429181530a02) (w 0x73212dc8050fca 0x1b5409d86e90936 0x73629e80d301ce 0x7040f182d516fd)))) (q (q (q (w 0x21dc0c983270d56 0x30c684829d0532 0xabc17780c504ae 0x1b54374880510e6) (w 0x47c16289b501ce 0x114c33680d3107a 0x14f413588790276 0xcbc05188068187)) (q (w 0x1eac1448335050a 0x30c09580c504ae 0x191c08f811b04b6 0x21e4135853910e2) (w 0x1cc4336813b0e76 0x14f4069883d08a6 0x7340738069039a 0xb2404189da8147))) (q (q (w 0x28c42786cf122a 0x19b4069883d039a 0x4b2051c53d08a6 0x28e29e80a3028e) (w 0x852061c51d09fd 0x43c3fc884304ba 0xc07c8a110226 0x972069c4530cda)) (q (w 0x3b42c6809702b2 0x1fe44218215000a 0x3e6229866d0006 0x45417981d100d1) (w 0x1b5406980f9025a 0xf8418f40d381ce 0x114c388842b081a 0x25c0ac82d081f3))))) (q (q (q (q (w 0xc00280ed0b1a 0xc82002c4530cda 0x140d681af0372 0x85413a82930ef2) (w 0x1cec1f482c5136a 0x136c26b84dd0276 0x2dc04b838c835f 0x114c336800301da)) (q (w 0x33fc54382a0839b 0xe340ef86bf02be 0x119c0e6811305a2 0x204452285fd061e) (w 0x15cc0de81bb037e 0x6bc2ba85710ade 0x26d409d87670dd2 0x19b400182eb058a))) (q (q (w 0x206c00241af88a6 0x10bc44b82150526 0xaa40638a8d0a3e 0x1cec06983e9035e) (w 0xffa002c0a30276 0x31e3238b4f13d6 0x2d64069c09702e5 0x34c0c9417382a6)) (q (w 0x1b940dc833e81a7 0x44c290835d046e 0xf0c37b8292835f 0x1c34207840d070a) (w 0xa640d782910e76 0x65408981df06a2 0x1bc44818003122a 0x10cc1c784db09ae)))) (q (q (q (w 0x16941ad8a44832b 0x22d41fd829d0532 0xb0c28887510326 0x10345e483e90522) (w 0x65438987430eda 0x65621984db09ae 0x6be16082cf06a1 0xe2c2d489970259)) (q (w 0x31c28e8aef1a76 0xc141808c810146 0x31e18380050faa 0x1e6c07780750055) (w 0x34ec1db8083025a 0x1eec2918153071e 0x1f5421980c70346 0xc0464085390146))) (q (q (w 0xae1838005060a 0xe6c1b789eb1901 0x1eec1af8993060a 0xc04241851f0982) (w 0x1f542198af30c66 0x1f3c09d873b07d2 0x126c01583070c2a 0x27a2015c0050146)) (q (w 0x8cc075804d080e 0x1c441658c5b0362 0x291a03ac37108a6 0x191c03a80c7877e) (w 0x1d617f813b0dd2 0x1c44075804d13d1 0x1724492837108a6 0x1d4007801307b2))))))) (q (q (q (q (q (q (w 0xe5c1b4836b0c26 0xbfc2b580d70c8e 0x7c40198694801f 0xbfc06b800f0076) (w 0xce32380c6801f 0x21742fd86050095 0x215442b80b110b2 0x114c336800302be)) (q (w 0x64c06e82c5136a 0x114c33680ed01f2 0x1fc6b08ba480eb 0x191c03a8083009a) (w 0x3ac123845d04d6 0x1d606b8d7f18b6 0x172411a840715cd 0x35fc62d80eb00ea))) (q (q (w 0xbfc00784bb0066 0x191c2b5813b0dd2 0x35c01580a30a7a 0x3e181812f0a72) (w 0x191c12b83351749 0xc0c4b5876b01b6 0x14e406b812f0436 0x1b72007c02b001e)) (q (w 0xb2a019c51d0c8e 0xcc523801318b6 0x130415482ff13c2 0xac0978303001e) (w 0xce31987d4801f 0x3142cb860719c1 0xcc26a82ab0faa 0x1dfc3de87cf0fa2)))) (q (q (q (w 0x1cfc31083e90276 0x1cb2019c7d708a6 0x2bac08680cd0a1a 0x2bcc13b86f700d2) (w 0x26d407387110866 0x114c39f8621058a 0xcc3ea81f30aee 0x1f5c3e780a30936)) (q (w 0xae002802b001e 0x4b41f982950fa9 0x1400780e70056 0xae21987d4801f) (w 0x16340c9825301a5 0x32040778bd68067 0x1f4c3eb8b4f1a96 0x1e6c14981f90c42))) (q (q (w 0x2a1c1a9812d0106 0x1f3c2c680ab0326 0x4ec39d83e90f7a 0x1474229866d0006) (w 0x1d629187bb08f2 0xe7c03fc2d104ed 0x1444205840d0042 0xb8c03a80c782b2)) (q (w 0x1c44001802b063e 0x1f3c3de84530cda 0xc063402b8f86 0x39c36a83da80eb) (w 0xc7c03a80a2818f 0x114c388866d05c6 0x34e68480c4819b 0x143454c81cf0b06))))) (q (q (q (q (w 0x18841cf83a90816 0x1d243bd827703f2 0x46c048825d05a2 0x3342c68193023e) (w 0x19b409d873b0146 0x26d43a584530e22 0xb8c18f8479058a 0x8f42e9817c819b)) (q (w 0x20c417c8641043e 0x1a0a06dc51d0c8e 0x277422340dd85a6 0x37406f8467064a) (w 0x64c04b80db1072 0x33400180750b1a 0x3c01580d70c8e 0x126c29e80a3000a))) (q (q (w 0x1c4433682e30a72 0x33618f851d08a6 0x6b40d482ef0ff1 0xd8c522893c81b7) (w 0xd940de81bb037e 0x36c06685710ae6 0xb8c3b386d508f2 0x3c09d80e7063e)) (q (w 0x25c06e40cd8146 0x36e00189151186 0x334219800f1091 0x135415440ef8146) (w 0x1fc4359817281f3 0xa4a097c81b112e 0xc1a981b309aa 0xaaa0b9c4530cda)))) (q (q (q (w 0x56412e801901f2 0x5cc076858d012e 0x10cc45288971036 0x19b4001842b085e) (w 0x3bc05180cd08a6 0x3e62d389e28033 0x2c18586710e9d 0x1ca407c873901fe)) (q (w 0x66424e84f10c8e 0xca07cc53901ae 0x19b4215842f0866 0x3e2019c4530e62) (w 0x4bc019829701d6 0x6420488971036 0x10a4002800f0056 0x28c066842f0866))) (q (q (w 0x3bc22987310cda 0x1b02002c5390a7a 0xbbc19b83390406 0x223a007c3511aa2) (w 0xb4432f80c5053a 0xcdc10f82d9057e 0x24404b804d0672 0x2224406839504ae)) (q (w 0x14e400280a302be 0x14e4002885301d6 0xae055812c8033 0x33629c80050d71) (w 0xc140c08ba1192d 0x2d2c32380cd025a 0x53c0028539134a 0x3192066c01900da)))))) (q (q (q (q (q (w 0x222a077cc970462 0x223410f86eb1756 0x7246b28a8b0ada 0x3be5a5864701de) (w 0x17f413c857b03c9 0x6bc303821f04da 0x1aac36489d90662 0x44c12b8327066a)) (q (w 0x4b406b828f0f9a 0x26d44f2810d01de 0x3b437886bd0efe 0x39c09d82c5058e) (w 0x26940ac80cd1122 0x28c323806d029e 0x6418b8889101a 0x31429c800505d6))) (q (q (w 0xf1c1c0845480db 0x8f4142888d03e6 0x26c026812d043e 0x14051806d0106) (w 0xbba036c0190a72 0x210410f888d02f6 0x53c00589a4819b 0x7ac4078c97019a)) (q (w 0xf1c22a838112fa 0x8c411d81d1111a 0xa1431187af043e 0x191c041808b009a) (w 0x39c36a84530e62 0x52a005c2c713ca 0x7ac0fa818102fe 0xf1c5e5404d8c8e)))) (q (q (q (w 0x25fc2b6888d0b22 0xe04126404d809a 0x1342b581ef111a 0x47c08d87e9029e) (w 0x2c07684190326 0x27943888317025a 0x114c3368003058e 0x35c3e6400b9082)) (q (w 0x19b4005826b1422 0x14f4036884108a6 0x6400280a30a72 0x54004400581d6) (w 0x84c12a400b91f2 0x157200ac285050e 0x614236401989d6 0xae41b683f507f2))) (q (q (w 0x1b6053812c809b 0x12e41b780f71905 0x1409480ff1356 0x33665c84308147) (w 0x1425e8485097d 0x3de016807a81df 0x142c68b3307bd 0x2dc1f4817281f3)) (q (w 0x97207fc13b0e76 0x25c1a041298042 0x52e3178b38825f 0x148410882751601) (w 0x181c31f862f10b2 0x1b5444a88170c06 0x147426a84d901ce 0x704290827482f7))))) (q (q (q (q (w 0xbc459985fe82fb 0x9b4104817d0566 0x1dfc44a881702f6 0x1b540b3876f0276) (w 0x135426c84c101ce 0xcd42658883000a 0x17ac450417b849e 0x50c450417d84da)) (q (w 0x5ec18f817d0c0e 0x205c26a81df04ae 0x4ec3bf86e9112a 0x5660ac858c8287) (w 0x7e00f802105cd 0x16e02d805d08a9 0x1d746ad82af03cd 0x150c00281a508fa))) (q (q (w 0x5ee3e680050f96 0x14740bec31f0f99 0xa320bfc60302f6 0x1d9c2b3827b0af2) (w 0x19042e9813b061e 0x2d3c1a68755181e 0x148c29087bb04ea 0x300c323846302fa)) (q (w 0x1f3426484c30f9e 0x180c002817b0f96 0x128417d417b82fe 0x5ec1f1417d823a) (w 0xaec3e2417b800a 0x1f2c323847d0086 0x11f2021c7c3000a 0x5fe00287cb0576)))) (q (q (q (w 0xd2402481531ab9 0x5fc6ad8043194a 0x301418287c30f9a 0x10e00287cb08c6) (w 0x163406580550251 0x70c65283eb02b2 0x118c02185210a86 0x1f2c3e687bd0f9e)) (q (w 0x32040028c05060a 0x3014301860f02f6 0x118c5324043800a 0xcc2024c0050f96) (w 0x2c6c4df863d1ac2 0x53c39880491ab6 0x1f34323875d08a6 0x13046028043141e))) (q (q (w 0x3202024c0050f96 0x283c3238d4b0dba 0x4a428e80488253 0x13040028c050086) (w 0x12632389be8087 0x4a60028301005d 0x6c23983a71a35 0x1c9c0b14153800a)) (q (w 0x1400d802f074e 0x357429183cc82f7 0x340a98d5902f6 0xbc26b84db0a7e) (w 0x4a4405887f1012 0x146028043099a 0x3014266802f060a 0x14fa094c043000a)))))))) (q (q (q (q (q (q (w 0x1df40214153800a 0x4a443e84530cda 0x31140b1417f800a 0x3450a814f134a) (w 0x19b40218c0502a6 0x214c002887d08a6 0x32220b1c12902fe 0x53c37080b30092)) (q (w 0xecc42982af009e 0x210408c864702fe 0x4a443e804302c6 0x15f417940b3800a) (w 0x29ac08c819f0196 0x1b5418285651082 0x10c23180e7061e 0x283c301812910fa))) (q (q (w 0x13040028c050166 0x30c1544043800e 0x14323888710fa 0x192a059c043019e) (w 0x191c23183570a3a 0x4661448be28187 0x351a059c0070165 0x1f34094cb49074a)) (q (w 0x1ef43e78043000e 0x2cc3eb80050f96 0x1f9c182817a8167 0x3428e85231676) (w 0x2cc021853f0552 0x1c43e801b005e 0x201407240b3800a 0x7fc15482e310e6)))) (q (q (q (w 0x163407680550042 0x3962298723094e 0x33c059416388ae 0x39425440b38086) (w 0x114c134872310e2 0x21d40ff888a819f 0x82c1de40cf819e 0x9da072c44d0836)) (q (w 0x1c041ce83730dee 0x114c15482e30e46 0x5fe58982d082f7 0x1640c9418184ee) (w 0x9dc168815d0a36 0x4844c38903087a 0x39c15482e3023a 0x118c3ea83f702ce))) (q (q (w 0x1f343de87cf0086 0x10e05980050f96 0x2440c9805d0651 0x2bb42178b2708be) (w 0x484481895b1272 0xb1416382a905c6 0x1761bc826901ce 0x6d2021c0070085)) (q (w 0x291c4b582390d46 0xb40f98069021a 0x10c002802f0036 0x35c0f98068805b) (w 0x107468f40b38086 0x43410d872d002a 0x35c0f984630166 0x6b450940b38086))))) (q (q (q (q (w 0x4f4381856d05a6 0x21441cf80210706 0x5640418055029e 0x1c14531890f0196) (w 0x35c059896f0246 0xb1407385770086 0x1dbc229866d0802 0xb4231800502ce)) (q (w 0x10c06b853f01ce 0x3ac04640b3800a 0x14017801b03e6 0x1b5432680c4811b) (w 0x114c336870501ce 0x39c016808c830b 0x2360c28840805b 0xa2468f8c2f12a1))) (q (q (w 0x543b580c5083a 0x7cc181821b12d6 0x2320c2c04301ae 0x1dbc0cfc16f02f6) (w 0x4340c2800502ce 0xb40a9840107ee 0x2cc2bb804301ae 0xb41838042805b)) (q (w 0x1245dd83bc8167 0x61618480428093 0x6141de82350791 0xc2c073813d1952) (w 0x20c2c6814f0086 0x6b40a4413d81da 0xef437981d105ea 0x39c36a8ca9030a)))) (q (q (q (w 0xbc07680830b1a 0x191c0244185800a 0x235409e81848093 0x3b40a780830092) (w 0x2cc2bb80d70b1a 0x1004021802d0616 0x2ac40c9413d82a6 0x1cc433683471816)) (q (w 0x61c023418588a6 0x6140a7818f1952 0x474229866d0b6e 0x11e09187f90242) (w 0x70c13b83c50a29 0x211c589825d05a2 0x1fe442084c9008e 0x127c091811d0242))) (q (q (w 0x54c200816f027a 0xb402180d70616 0x59c3b784530e62 0x11e00280b3005e) (w 0x31c500804910a5 0x53c041884106e2 0x1634076816308ae 0xbc016804301ae)) (q (w 0xb602380050166 0xbc01681230061 0xb602380050166 0x11c0168401033d) (w 0x2cc01781670ede 0x291a016c577000a 0x10c002801b0646 0x20e409180c2808f)))))) (q (q (w 0x14017885110ba 0x14023802e8167 0x214c6768840808f 0x10a061c0e70daa) (w 0x106c1de40c78606 0x10c17f80c70b92 0xed44b7413d8c8e 0x4843fc818482c7)) (q (w 0x57c69a8123023a 0x16dc00280b302c6 0x191c11f80470802 0x15ac0a98bb9027a) (w 0x2ce02180d7005a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129660983939381266955386905),(1,19193782283),(2,1827031),(3,1843423),(4,127008090284239),(5,1040449725315358862),(6,136903090692231),(7,435612939698086789559169020407341461553168),(8,98967590600843),(9,98967590600851),(10,98967791911054),(12,8302034753247283249305),(13,14362820694),(15,58830784421895),(18,14564114486),(20,1121523315909451977),(21,11677589530),(22,15503982815),(23,14362787926),(24,1008919578443186230),(25,30226724523551033238241306),(26,1121520016703504534),(27,29059317807),(28,9150517408498885935224),(29,837770147750133895),(30,13651644583316072300594),(31,16617317561422626852111848241207853062),(33,1826968),(34,927827290380279867),(35,122607090352214),(36,8228090126223321284750),(37,1193230081073897596169519801971692696416436234),(38,64080853906939484491194521),(39,1008889885857603610),(45,58830448975883),(46,31133529640788991364685858),(47,1032517553837835860023479320598),(48,118211393020039),(49,59485062437019639940397353020015870024),(50,1040455223410811022),(51,15100747921),(52,238056012824598),(53,102265051283503),(54,113809185431598),(55,10552501493742019657754),(56,58829241442374),(57,925743),(58,55501069840784209811172165480463220763),(59,8634089639777060233361),(60,111833903275417130838450235),(61,8634008573885799587975),(63,247617327739620385313364459526),(64,15033172015),(67,14352854951277334020113),(68,128655343616055),(70,123157516910679),(73,1117019165250994223),(76,1040449725315268631),(80,70730351734178520023482510),(81,4462664967887481000125215976611985),(82,172627285393437),(84,10552573551335520911386),(85,5301985306),(86,12482723887),(87,113259563843727),(88,1053968769124950074),(89,9150643529632638779489),(90,616567892525618061064776859854),(91,483350),(92,1548336),(93,1053968768856514614),(94,66526963753040),(95,8634004047191662665754),(96,69521425955103986492752072),(97,1008908583326974039),(98,48),(99,14966775977),(100,138005421170854),(101,47834259308566),(102,70730425516595133764984858),(103,8486511193478528688150),(104,837770147750158471),(105,319503),(107,123160269013145),(108,6491079259499502891354607434514442),(109,708127697291210537482775101458),(110,212942008510136900825406062598),(112,606227),(113,1053969871657164975),(114,581900131001117160564703223980),(115,432),(116,3221438478),(117,177),(118,180238),(119,968387732626915470),(120,7785431127),(121,100617058910266),(122,1657439569421631592),(123,8634040110628063273095),(124,118761684959258),(125,312047499297970129331802322202770304161591971738107910),(126,1117019716348993711),(127,299611716231576566511549472802),(128,508960090381221905),(129,1117019716080558255),(130,203426093613143),(131,190229135417403),(132,66528037576791),(133,1013431975841865881),(136,1053921485226065969),(140,8633913992245572583473),(146,9150621010532305518689),(148,4464562479132668780578),(149,925713),(150,1425454),(151,15089792469102850433039),(153,968387731620216967),(154,71032878246906568029356166),(155,117657945956491),(156,58830852251686),(157,413),(158,71032730835097309370769580),(159,247603725516224686323537100806),(160,1121523315909517519),(161,8633621220331608547383),(162,2292159902540046287371626508328994),(163,13825065007),(164,3763572688034594045974),(165,134155184070837),(166,113652235457531251960594505),(169,15034212558),(170,3959767069),(171,1751932692922064902),(172,180243),(173,792311850465047722738653028358),(176,471006293541822030622522963700111489777670),(178,968374535333167216),(179,416),(180,69823657405504043890573454),(181,66497856892333821558685842),(182,1040455772025577518),(183,24832032869),(185,2454419179369075250884158616256535),(186,1612415116274950179),(187,66800826086393288456257672),(188,123707273224246),(189,3763586204331705819214),(190,1012735900725291188677219991575),(191,117580801586351936637124614),(192,57491281283142529971490459914445406214),(193,69521425955105635693109454),(194,262472607989711041325940490246),(196,2170465433734650055646644197867538),(197,5301813265),(198,1013430876330262673),(202,19940712101628945471092171703180271630),(203,12766687287315572318227),(210,53332488675387),(217,30226724555076230629834775),(219,5302083601),(224,14905419600110310195234),(225,15052993577442018517068),(226,108207347195519275251580986),(227,199027308748835),(234,255045873156951779398740230154),(235,13208413748962376736809),(238,968376186748395655),(239,2621488),(240,10846928735012546469894),(244,15053052125886106181711),(246,8634085146068742012954),(251,193520556802136),(252,117269752556264099083395151),(253,24830951459),(254,1040455773166624921),(256,138002401157258),(258,123709554925713),(259,12323478996807999684622),(262,193141315184890684246576979974),(263,123709487816849),(264,170428262178854),(266,1837523630058758169),(267,385065),(268,71032730835097308901007530),(269,1040432131384664214),(270,69520835190853837343350864),(272,1008919578711687215),(274,792729752825872427),(277,124829782202474911710699537),(278,10994736874783114616842),(279,10994736881380184383498),(283,2028481147634191950828891317288966),(287,9224430507025914781835),(288,102262098067511),(289,102262098026518),(290,8744810635517526139046),(296,110025605532102609328529484),(299,60),(300,1823976541990764550),(302,1841990940500246534),(303,508960090113040431),(305,123705259122711),(306,61146942257474661218891842470466420808),(307,827030392630063734068028760081),(313,1360149213027319846),(315,1747451637511462984),(318,102265051119690),(319,927841588460568591),(325,32439284219929),(326,1657386792527921232),(329,1747451636638908488),(331,12483166235),(337,1657386792259289136),(339,3221405710),(340,6510313560),(341,1837523629186318408),(344,2028387053914156230609478617219078),(346,247604632505755320172889169930),(354,420),(355,424),(356,32439284351002),(357,837770147146154130),(358,96725502816238651771805737),(360,1751918947952836614),(361,1769933346462318598),(363,102262098026521),(364,32438948806682),(365,1008919578711621690),(366,13577853090225319968822),(369,6510280784),(371,58830784872486),(372,4462655061344409536269463927890072),(379,123709018054809),(390,1441275038544396384),(391,7785431122),(392,58827831894033),(393,8121098287),(394,3959816221),(398,32438814629902),(399,6510313552),(400,13726043988679308247090),(402,32989308665882),(403,222653386547206),(405,481918149437308975),(406,58830784905258),(409,463901001410535438),(414,129207717535897),(418,8634112177562647789606),(419,6510190618),(421,13355924648407215857675),(423,21475172369),(424,2621500),(425,1751930493898776586),(426,21475762236),(428,5301780497),(429,4021867640762111950892),(431,297135835857889432578000748568),(432,193132550029904561722414415878),(435,111834272426525270594928690),(445,6510272537),(448,1053968771675086944),(451,62129386946607),(452,13873068562593491091514),(456,32989308706842),(457,8523395679932774801543),(458,483342),(464,136904298848416),(465,1666390692912095282),(469,7583793199),(471,1121522766153654479),(472,69822218379288214724108314),(473,3691397142),(474,5838954551),(476,128103306305670),(477,481917599413035034),(478,810744151738220686),(479,1441289332262822061),(485,8523328109440790298679),(487,12175328513094859710474),(488,123709823721632),(489,1013430876934668495),(490,391858252256043034),(491,9187491972435452076177),(498,616550358747076879484656648232),(499,886432171444096446914219532326),(500,193520556695629),(502,999912930488664206),(503,102266796113971),(504,16442474578),(507,5906292758),(510,932341891634405515),(513,21475319837),(516,123159127916625),(520,27716173846),(521,193132550362018013742803050502),(524,237582),(527,8523220019753547849754),(528,172627285434397),(534,247617327739620396859310399498),(541,97318390079534),(548,93702598165046504173453352),(549,69521425950597084236365958),(550,1058470170803527855),(553,428),(554,58830449360938),(562,436897547735482382),(565,199018785882147),(567,10552375359966500962438),(568,1425521),(576,270248416456818714),(582,70729023460508926341406892),(583,102266795638798),(584,544997684231807063),(585,491568),(586,102265051283517),(587,483357),(594,8634112156669644849190),(599,3959873561),(603,369),(611,1130500275238699174),(617,13208413754460539248678),(634,175929444237359),(640,1585329197751697425),(643,9150688561780017922200),(651,5906292791),(658,100066027593782),(663,9187491980680044454033),(665,66528037576792),(677,8486502173637977514081),(693,1884387),(694,1917155),(710,213014),(719,262473513392659557448776220682),(720,1126029664985899051),(721,837722862441324602),(727,62129386946608),(729,1121530463070650568),(732,1558293301570953227),(749,1639371844329496620),(773,1675405039931916340),(784,1585333595798102089),(786,66528037625944),(793,62128917250127),(794,8670987631525918793884),(810,70730425516644616083603536),(812,69521425946094037854437510),(815,14315123789751604543522),(818,15089887040847405711394),(822,3514655),(823,3547451),(825,968374536809668746),(826,247613398214211335395356065807),(835,3514649),(844,14499591230488700059682),(850,10884029392041627942946),(854,247605539200129040543652315146),(862,3547439),(864,2271877479334687806636249575604240),(871,113262180548635),(874,3547447),(875,2069053383298060412922936460328966),(878,137455329837229),(888,3547457),(893,3219787),(896,188022394642502),(898,157236001693710),(899,13873068562596041228384),(904,3514703),(906,113257214238735),(909,103915124400186),(910,157239759790105),(913,3514711),(920,3514715),(923,1035927976699158551),(927,3514721),(928,1126029664986939435),(930,1116972981198831736),(933,3449191),(935,98967590600816),(940,3416427),(942,6174728218),(951,3416435),(972,360331405865205774),(977,3394592767815082098710),(1025,1666395639304904723),(1050,1666385744035799095),(1064,9150593984536695742522),(1108,12322934001327489499206),(1114,3383583),(1117,9150621011627119288416),(1121,19193618454),(1122,1288165845353037846),(1130,123157785346075),(1133,999917878962192582),(1134,126456320278555),(1135,8523413693231168536719),(1148,1040449725315334286),(1152,116562259992721),(1153,3547423),(1155,11142297321521979711530),(1157,61479228956678916948735770943967002658),(1158,265738769448386574),(1159,157236001726519),(1160,85769423659067),(1162,19193618446),(1163,19194404886),(1165,27649843248),(1166,8302034746099316695182),(1168,216198623455821838),(1174,1044962122311065775),(1179,1121523315976298665),(1180,3481935),(1183,3449143),(1189,794684),(1201,47832447205402),(1207,9150593984536427307062),(1211,1818811),(1216,1414163272303042586),(1217,16779059407),(1225,136904634466517),(1228,1040432130981970062),(1229,1035930179346415677),(1230,13208413754460270542886),(1242,3449203),(1243,8634076139426088599690),(1251,8302034751047790559389),(1252,8633913992245169733770),(1253,170428262178838),(1267,103915594293390),(1271,11678122033),(1272,9664077871),(1273,69521425950599287017750662),(1287,136905573990569),(1294,247613398214211335395356065798),(1302,1126034609567867050),(1304,157234122432534),(1310,1126002723327918234),(1313,30239925420054),(1314,13577312604388730871887),(1315,842273747176202390),(1316,1013431972486389905),(1318,819754099772031030),(1323,999913480378728583),(1327,9187577553475373555912),(1328,1121520017039089872),(1329,157236001693722),(1331,13208413754460270772294),(1338,1414189110826254383),(1340,190221686227003),(1342,170430141227058),(1347,157235464585233),(1350,193520556769360),(1356,13726043988679308509266),(1363,136903762043084),(1365,1121522765549633736),(1368,262466865186225991416331493382),(1383,544757697290793403921059741836),(1386,203426093613138),(1387,1121523315976626377),(1399,14832697501),(1400,136903627759817),(1401,1585329197751697487),(1402,1121520016703463627),(1405,157242646298646),(1406,104580717310647218790326330),(1410,190221350682683),(1416,1630361895557636173),(1417,190222692925451),(1423,1558304300445851707),(1424,1558304300781396027),(1427,12618036865563303231567),(1431,1040453574210543817),(1447,129207381631133),(1450,1925342),(1453,12322934004626561294353),(1456,14462706763836066160646),(1460,1540287703248658454),(1461,1040455773166624934),(1470,15772426447),(1474,113259361722383),(1477,1540279456911474743),(1483,837768498281513018),(1489,13577348635934797389871),(1493,1630361895893065770),(1497,157234122432526),(1500,129207784300717),(1506,1008908581582118970),(1507,1504261104783188038),(1527,1558304301116940314),(1532,1013423729169260689),(1539,21475762223),(1540,117112015798416),(1541,190221350682650),(1545,16443400338),(1550,1126029114224517308),(1551,927841585306673206),(1558,69521425950597084236267603),(1561,14462490573459618586630),(1572,7600851288121161212048),(1576,62871780364736984255660168),(1582,554660008236503444125805297800),(1583,1504246261309030447),(1593,1540297598852866070),(1605,927840490828922958),(1607,1008919573410086987),(1611,1008905284121591904),(1616,12483526683),(1617,963872585039691799),(1620,102266795638811),(1622,1396172513293557807),(1628,1008919572671488015),(1640,3959873558),(1645,157242646298638),(1648,1693419988130340967),(1649,79172353777679),(1652,157233853874183),(1659,9187541526325943967901),(1663,157235464855599),(1672,247606446115877198397983440924),(1673,932341341543014539),(1674,9150422813660022513722),(1678,100948589850123809736286222),(1679,1040455772025577647),(1698,157242645938190),(1702,1288142755608256534),(1704,991280),(1705,7600743167640612773912),(1718,108202698242201286385262615),(1727,950361788238839958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb441b082770a01 0x3b41cf837f02ba 0x12ac1fb858d02b2 0x114c091873b0e46) (w 0x21543fe88390276 0x35c135885b10ae 0x29320b1c4630086 0x1a3a0c3c0430616)) (q (w 0x61c487812300be 0x118c09e815f0612 0x54c11f8bb9008e 0x35c323802d0ad6) (w 0x11c20081630086 0x2ee409e8647047e 0x35c016856b02a6 0x11c06180b30086))) (q (q (w 0x2ee409e8647047e 0x35c016856b02a6 0x1040bb405f8086 0xab409a814b0c6a) (w 0x72c51e8a2d0686 0x39410c841b082a 0x4f402f823d089a 0x35c32381531772)) (q (w 0x106016856b0086 0x17e08e812105a1 0x70c08e812104b9 0x2ce0bd8149068e) (w 0x11ba072c2ff0085 0x35c00883bd0026 0x114c33680e50086 0x10c06b80c701a2)))) (q (q (q (w 0x2cc3988b128027 0x215c0af80c788a6 0x34640984631136 0x4408689171479) (w 0x11c523823b1a26 0xe2008c0430c8e 0x132c18387450476 0xfdc0218a47024e)) (q (w 0x11e07b8a47021a 0x10c06b810d00d1 0x53c041804880d3 0x114c336819101da) (w 0x1fe402e883c8093 0x17609188430246 0x39640987370291 0xb4419683c50525))) (q (q (w 0x2c4c10f801f02b2 0x207c091870508c6 0xbc4b780391146 0x5bc22987310cda) (w 0x211a07bc1670ede 0x2e2c08e87f90302 0x128c3988723005e 0xaa4380837706fe)) (q (w 0x18cc44e412787ee 0x4840bf413590ea 0x118c0d28277023a 0x214446288a3103e) (w 0x4f600d84c90996 0x4f20a5c4a1016d 0x1cc43368043060e 0x59c3b7816f08a6))))) (q (q (q (q (w 0xfc20a7c0050082 0x228c36e84630ace 0x4a20bbc51d0c8e 0x5bc248817f9036) (w 0x60600281670ede 0xaa40c0830702ed 0x6c0688013029e 0x54c0b784010086)) (q (w 0xb402081670ede 0xefc0084013800a 0x19b409d86e90c8e 0x11c06b401188a6) (w 0xe2023c0050086 0x10c2658039860e 0x60401c40d18462 0x11c11880d102f6))) (q (q (w 0x10040b780130022 0x1dbc02180d702a6 0x46020800502ce 0x22ea009c06905f9) (w 0x4c0e88345060e 0x222c44783a3055e 0x10c008887d111a 0xb40b3876f01ce)) (q (w 0xf2008c041000a 0x4e0b3876f07de 0xe6423890f10b1 0x9dc58987f900bd) (w 0x58c41a81a5016e 0x3942b3816f08c6 0x19b401c8005005e 0x59c3b784530e62)))) (q (q (q (w 0x440a98401005e 0xe6002802d0082 0xe4264843d05c5 0xbc020802d0026) (w 0x214a009c0050022 0x4c4208381106a 0x10401681670ede 0x4e0028011005e)) (q (w 0xe6067805d0269 0x10c091830b0091 0x164c6b68048807b 0xb143a5862b141e) (w 0xf405d81050982 0x1dbc02180d701ee 0x1324002802f02ce 0x39400984cb0986))) (q (q (w 0x1042008005005e 0x49c016801102a6 0x54c200816f01ca 0x59c3b784530e46) (w 0x440178041005a 0x44017808d000a 0x6dc3db4005800a 0x1c002401181e6)) (q (w 0xe7c1698b60800b 0x1e1fb80cb0042 0xe52009c1790fbd 0x20e465480b30b72) (w 0x7ec22987311082 0x8623181670ede 0x48c531814911a9 0x1dbc0b781fb0042)))))) (q (q (q (q (q (w 0x118c22981670cda 0x4342084021805e 0xcec1aa83b10dd2 0x1122016c7e9111e) (w 0x86c00a403d8d4a 0x101428c404183e6 0x20c0204043863e 0x19b42c68193021a)) (q (w 0x18840b9404788a6 0xfa442a885d1072 0x7e2024c4530e7e 0x212c45181b306a6) (w 0x114c33680031132 0x15bc128889480bb 0x124429405f8ebe 0xf1c07082d08093))) (q (q (w 0xc42188470526 0x17a034c4530cda 0x188403480ff06a6 0xfa4021805d0a3e) (w 0x163400181c70e7e 0x114c3368193012e 0x17e0028b5480bb 0x1f7a034c20f0035)) (q (w 0x2bc165408d8806 0x2660418098815f 0x32e00d88510251 0xce410182290561) (w 0x35441648211023e 0x20f405b83950722 0x213c367887b10ee 0x39c36a8873100a)))) (q (q (q (w 0x2dc04c8394819f 0x4b403a80468133 0x1cc18f866d0e22 0x216c219863308a6) (w 0x21543fe884f10a6 0x35e0af804681a3 0x40a072c0470259 0xae0af802b000a)) (q (w 0x21e406bc0d708e1 0x57c055402b8056 0x39605580e481e7 0x512015c02b01a1) (w 0x12412b83b30566 0x214c42d84d51aa2 0xb6c427885d1072 0xad2068c8550ffa))) (q (q (w 0xce419b8057053a 0xb640628395016e 0x212c45282bb064a 0x3de0af8899103e) (w 0x3fe07f84d90365 0x28c236848b02d5 0x140cc84b9165e 0x225c07f82428147)) (q (w 0x40e07b88491036 0x15c430b88031439 0x22a40fd835b148a 0x12e41b8845d00e2) (w 0x43400d8299097a 0x1c443b3876f012e 0x130426c84d5018a 0xe5405b831f017a))))) (q (q (q (q (w 0x18cc229813b02ce 0x1407b81030866 0x404042842c8207 0x28c3d5829f01d2) (w 0x13640868b2f15de 0xcd4022801b0982 0x4242998a430f92 0x20f415d828b0722)) (q (w 0x21e4439880510f6 0xac068815f0206 0xa741584101800a 0xe546a880910207) (w 0xe445218339023e 0x2224448888f0576 0x4044388841101a 0xae01580d102be))) (q (q (w 0x1da080c3350145 0x4ac3d3819d16aa 0x1419a885b1942 0x39c378835501ca) (w 0x416015884f10b6 0x1ba084c15f01c9 0x4b45c28067041e 0x1bc41aa8045008e)) (q (w 0x114c07383950cda 0x414084887902be 0x1a457d406f8056 0x19c3e2826318e6) (w 0x19b439187a700d3 0x20e442d84530256 0x3024026410590ba 0x19c59784b908b2)))) (q (q (q (w 0x6c17b833d0336 0x258c3ea8911021a 0xb5c1c880890486 0x4140af884907de) (w 0x136002802b00de 0x1ec46a883390205 0x40e13f82570f3e 0x19c13181790119)) (q (w 0x1bc404880970206 0x62c0738395016e 0x4140af80f7009a 0x62026c02b00de) (w 0x1f2400d85310336 0xe441458963008a 0x57c026883d0576 0x14015806f020a))) (q (q (w 0xae14f891a8033 0x2c3e28d1501b1 0x3b40a480830036 0x1ff442a84010aee) (w 0x1bc4229866d0d0e 0x29c020400b81ce 0x2c0868073025a 0x4ec01587a702ba)) (q (w 0x2cc00d400b90ba 0x434041808f11f2 0x16340c9804d825a 0x114c336800b008e) (w 0x1ff442a84010aee 0x1e9a005c85b10a6 0x23642d806f8256 0x29c2b685c71331))))))) (q (q (q (q (q (q (w 0x2342388bf901fa 0x2e00c800b10b6 0xe5405b80470099 0x225c0af84010aee) (w 0x13606b888f1036 0x632059c00b0032 0x338c29880d9833a 0xe54023812d00d6)) (q (w 0x2c05980d702be 0x20c1ca400b8032 0x64424885b0796 0x14cc42940478016) (w 0x130404c80b390ba 0x10042bb80210012 0x266023800b0032 0x1ee403382631485))) (q (q (w 0x212c0af82bb0256 0x147406c40d790ba 0x48c1ea87a31942 0xf041b8801b08c6) (w 0x29c5fc842500ca 0x4b409587a708a2 0x11c06b88390626 0x1400c800b0132)) (q (w 0x6c4878012808f 0x240c041833b00ca 0x11c073839504ae 0x2e04c800b0032) (w 0x4e3d380670f89 0x10200cc0ff016d 0xc72023c1f3015e 0x9643584065970a)))) (q (q (q (w 0x1922053c22d0133 0x3f409640af800a 0x24404b82b081af 0x3140768299053a) (w 0x3f6033879c81b3 0x1fca07fc4b51afd 0x40e42e884b0842 0x4162b885731489)) (q (w 0x4260d482731035 0x49e076812f0b19 0x1e9c0458d1d06b1 0x22e2298711109e) (w 0x214a097c0731149 0x302a0a7c84f15fa 0x7742a54153991e 0xe740fd807e82bb))) (q (q (w 0xe543808463011e 0xb144da84530e46 0x6203fc2e30552 0x125c02281ab0fd6) (w 0xc3408189810592 0x1ba41758ca1029e 0x19bc22987310276 0x924688401981ce)) (q (w 0xd445d581d70766 0x215c05880491aa2 0x1ff4427885d10b2 0x4ec37482eb10aa) (w 0x59c3ac82c50e96 0x6600c81710016 0x114c398815f00b9 0x2a1c007404985d6))))) (q (q (q (q (w 0x2034444889119fe 0xaec067804911aa 0x4ec37482eb0032 0xb1449f84530cda) (w 0x4b2007c1670eb2 0x21540654019844a 0x126429885d0ffa 0xe2426a86070289)) (q (w 0x1760598d5106a2 0x216c09d86e90efe 0x21543fe885d10a6 0xec09240b38016) (w 0x2314425812d021a 0x14229866d025e 0x40e03982968197 0x40e08180ab028d))) (q (q (w 0x5fc31988050251 0x26d400d816f0996 0x140ae4129858a 0x13542198264825f) (w 0xc44248af30c42 0x4bc422883d1086 0x32c081812d0252 0x2c09d87670e76)) (q (w 0x55c082865e8063 0x8920a3c6cf052e 0x51c0c982c90106 0x7440d480230406) (w 0xa2466883370672 0x3dc6a8835105de 0xbac15d8093025a 0x4ec3b386e90062)))) (q (q (q (w 0xb1449f84530cda 0x7441f340238016 0x140ee89f31afe 0x2c9c1bc81608063) (w 0x167a0a3c11d08c6 0x35443038249059a 0xc442087070592 0x25c08681470036)) (q (w 0xe5405b8003025a 0x222c4388cff111e 0x235440688891122 0x4ec3bf86e90046) (w 0x1cc439187110cda 0xb143a5893f08a6 0x4740c240238016 0x1409981248063))) (q (q (w 0x1ac4603822c8267 0x46c02b833904b2 0x4cc42582c90722 0x7404180310036) (w 0x2294462815f072a 0x19b409d86e9103e 0x295a099c40108a6 0x6c05e8429020e)) (q (w 0x114c398854b00c2 0x53403140bd800a 0xb6428f85f90bee 0x16402b8a790a36) (w 0x114c398813b0efe 0xf3a031c2c50e96 0x27407086770df6 0xc4031807306c2)))))) (q (q (q (q (q (w 0x2dc1a3802b003a 0x32a44248595072a 0x4ec42288430ff2 0x9c400c40318016) (w 0x57c0c982c90106 0x3544177828903a2 0x4cc05e80310576 0xb1449f84530cda)) (q (w 0x267200cc4010016 0x1d2c077837101a6 0x2ac2018c083058a 0x1d74582811d07c2) (w 0xc400d4063803a 0xe5405b810d00c6 0x2034448888b111e 0x8c200801911aa))) (q (q (w 0x16dc00584530e62 0xcdc36b40198166 0xbbc14c829d023e 0xaec6a880d906a2) (w 0x21d44498813108a 0xb1449f813b0dd2 0x4bc081812c8063 0x2c17580cb0252)) (q (w 0x27607b885c80c7 0x3e00c800f1091 0xaac07d8353024d 0x15fc588837d0526) (w 0x6a414c829d0696 0x31426a85950ace 0x18cc579803109a6 0x344011800f020a)))) (q (q (q (w 0x24c067809d0c42 0x4ec3b3873b00c6 0x59c3ac82c50e96 0x122007c00b0032) (w 0x4f41fb811d00fe 0x184096801b02de 0x19b4092801700f6 0xb144da84530e62)) (q (w 0x14007800b0032 0x217402e885a802f 0x1dfc37488550ffa 0xd3c15840238276) (w 0xb24111822906c2 0xe5408f811b0776 0x228c462884b02be 0x4ec3748899103e))) (q (q (w 0x2122018c4530cda 0x3841b040498112 0x26dc21380530782 0x14041840104d6) (w 0x299c00f837108e2 0x21143fc80bb091e 0xac162874b108e 0x5c01180310092)) (q (w 0x6409d800f0802 0x8a41b040538016 0x50c0af82c90326 0x14cc0d4811f0236) (w 0xaec18982ef05e2 0xc4024802b00a6 0x3c20080170046 0x24fc229866d0276))))) (q (q (q (q (w 0x3e0058019058a 0x38416884610525 0xd2c58f83751622 0x1cc443881ed191e) (w 0x2224406888d08a6 0x8e00280a0802f 0x175c19b82bf03a9 0x2e8c1d58a75011e)) (q (w 0xac011812c8057 0x9c04181d1002e 0x299c1ca84d306e2 0x2224448888b111e) (w 0xe0446a888d10a6 0x1d2c09d8767001e 0x1d64073866f058a 0x3e005801902ce))) (q (q (w 0x197a00bc9c90259 0x176c22a401982ae 0x1dec19083190b7e 0xcdc19c86650ec6) (w 0x4e2011c2c5136a 0x31401182090406 0x141a011c56704ae 0x674107863f07a2)) (q (w 0x1fcc0338531040a 0x4ac20183350f72 0x1ba442e862d04ae 0x16412c402b8276) (w 0x16340c98455003a 0xc8415f831b0632 0xce433281c10ef6 0x26d4229866d066e)))) (q (q (q (w 0x31414e8031858a 0x228c024c56704ae 0x227c42e88a50056 0x3c0058899103e) (w 0x96404281928057 0x21c089810f02b6 0x14e0e0865f0d82 0x83202ec2631395)) (q (w 0x44c087827d03d2 0x336c28e87c5051a 0x19c10285d315f6 0x1e9c332863d0c7e) (w 0x180c30386050982 0x18940958299053a 0xcd405680c50712 0x19b409d877f0ece))) (q (q (w 0x1ff442a800f08a6 0x215c015885b0b2a 0x782030c62d0016 0x1e9c34c86a700d2) (w 0x4ac14c829d0c0e 0x9c05680c50712 0x216405884d3038a 0x215c42d825700c2)) (q (w 0xac00788550ffa 0x1c8c336813b0efe 0x2c162874b08a6 0x125409580fc80c3) (w 0x1a62e980f480c7 0x15c00e82bf014d 0x2940d5826f0492 0x19b40aa8a311766)))))))) (q (q (q (q (q (q (q (w 0x1fe073866f08a6 0x19c085815f0151 0x8743ae4085800a 0x21e00282970216) (w 0x1a642bf80271865 0x301c14e84d30ace 0x1fbc3ec87eb0b2a 0x1da013c4951336)) (q (w 0xa6c0294077833a 0x1f5403b89f10f6e 0x1eca029c81b112e 0x1a4321407780ee) (w 0x338426086030ab6 0x4ac03b85950c4a 0x174013853100a6 0x4ec3bf87670dd2))) (q (q (w 0x1d2c49f84530cda 0xcdc19d8335058a 0x9e00280c50672 0x13ac31280870035) (w 0x157421480850982 0x18c298819b05ee 0x114c336833b004e 0x18402f8257000a)) (q (w 0x3e005802b001e 0xc9406f82b70311 0x1d457940278b1a 0xa7c2d7402b8866) (w 0xa6415840538882 0x1760628091053a 0x1d9a030c07b0259 0xb743d2883d0456)))) (q (q (q (w 0xa5c05f4063800a 0x44403887aa80d3 0x4ec3b382a3053e 0x1dc0a5808a80ef) (w 0x7cc00a407785c6 0xac4031407b8602 0x20c048809700f6 0x1e7c1e3815f0f32)) (q (w 0x4443d387ab0f62 0x14c4f7829d0532 0x164c03b801b0b5e 0x1eaa029c069001e) (w 0x4ac3888111178e 0x236c1b88453018a 0x5f41554063800a 0x1eac3cf83e91186))) (q (q (w 0x1c4426184c90116 0x4ac2b8873b0cda 0x1dc09d845305c6 0x18ac30680630036) (w 0x17c32a806900a6 0x13a029c00f0812 0x94171804f91aa 0x235454387ae80c7)) (q (w 0x114c171866d10e2 0x14e20480530982 0x59433984331915 0x1ec07f809f0972) (w 0x2d540f9856d1a3e 0xca034c0050602 0xa5c43c881b112e 0x1f2428e81008067))))) (q (q (q (q (w 0xe4403bc10d0fca 0x2dc24b84af01f2 0xcc219884f0d9e 0x31741308cf6810b) (w 0x24842408083008a 0x1b3c6458877044e 0x10a42198295109e 0xee402f812d0b52)) (q (w 0xc1c2d580690726 0x14c0428c1f0602 0x21e2043c005001e 0x21c045c29701ca) (w 0x21e0298085183e 0xb420f824519ed 0x214c2d48b5503e6 0xb600285ab192e))) (q (q (w 0x4b465c829501d1 0x2354180802d0127 0x7402e402d911e 0x27642080d9072a) (w 0x2224438888f005a 0x3c0438853101a 0x15b446f8014805b 0x21e0028b5503e6)) (q (w 0x69467f854302f5 0x286229866d015a 0xca043c301010d 0x21c0108c1f0866) (w 0x5bc2bb80a1025a 0x28600d82c5136a 0x21c446a80e50185 0x3c016801b0142)))) (q (q (q (w 0x19240f980c8805b 0x12bc6a940a5800a 0x9416d804f0066 0x3c314802c8067) (w 0xb4413b81f6805b 0x1cfc461810f046e 0x1bbc0478095116a 0x1b3c3e480e90dd2)) (q (w 0x301c439884f100a 0x13e219843d052a 0xc1c034812d0116 0x38a034c00f060a) (w 0x24c059c00516aa 0x14c03488d5111e 0x1834597836f07ba 0x14007802d0c56))) (q (q (w 0x2160428c1e80d3 0x2224438809d111d 0x214049c853101a 0x13a034c05300d2) (w 0x4b4110808b0872 0x3c03484f1014a 0x1a426084f10066 0xc1c3e64033801e)) (q (w 0x4b46a681170142 0x6c229866d0166 0x180c03c8852809f 0xb144da862b0142) (w 0x92034c04f0036 0x13c03484c10a2e 0x3c01680330036 0x19cc08c82a6805b)))))) (q (q (q (q (q (w 0x20c04f84b9021a 0x15b400a859101fe 0xce0028b5503e6 0x216c3e2819504bd) (w 0x81a027c09b10aa 0x1a4c49c838716aa 0x15dc30a804f19fe 0x1404d83070936)) (q (w 0x13c1c38878809f 0x240c6038d44809f 0x26c62f87130de2 0x353411b8a8c80d3) (w 0x23c04a88b50e7e 0x301c07486e90dde 0x201436787c9052a 0xdc41ee806910f2))) (q (q (w 0x18ac30688db06de 0x2cbc02785710b26 0x2432027c005060e 0x18b42ef83c10e82) (w 0x325c0668799052a 0x214c43888d5111e 0xcc096804f1972 0x1192027c3050602)) (q (w 0x1bc460382970e2a 0x1a62608a8d0e86 0x243431685dd0b41 0x2a9c0668799052a) (w 0x21c446a888f1972 0x294096806910a6 0x31c0c2404f809e 0x127c62f81fb0d9e)))) (q (q (q (w 0x5bc38882e30942 0x47409082c5136a 0x6c229866d1a9a 0x21c09640698102) (w 0x15dc027806900f3 0x2bbc5a78088809f 0xc2418584950e9e 0x212416b87d50722)) (q (w 0x3c597829710b6 0x28c3e24069800a 0x64438d810d022a 0x1c4428e8bc500ea) (w 0xb6c229831f0cda 0x1d642a87fd1072 0xa2425e85870509 0x2dc2d78083021a))) (q (q (w 0x2060028593072a 0x1d2042c4b70209 0x20602785ab0102 0x15b428e83351839) (w 0xa9418f8257098e 0x1d40e4893703d6 0x3546094075809e 0x126c08680dd0972)) (q (w 0x7ec02e8237000a 0x12e4048809708ba 0x19b44da810d0326 0x114c16282e30b1a) (w 0xf7403a815f010a 0x204315860d06de 0xb40278069165e 0x176002800f00a6))))) (q (q (q (q (w 0xe4418f80770b19 0x1b3c41e8497095e 0xb4027805d109e 0x21c202ec00f00a6) (w 0x214c4068889013a 0x1d402e847080eb 0x14c016804f00d2 0x13c4031405d801e)) (q (w 0xb4027805d0982 0x298a02ec00f00a6 0x1ff442d88390056 0x2c1433a839480c7) (w 0x1c8c33687f9032e 0x18c48784530e62 0x1c44336813b0e76 0xb8c26484c308a6))) (q (q (w 0x26d40b780210126 0x13c02e801b058a 0x14c2bb800f005a 0x13e14e81de805b) (w 0x33a2029c5a3109d 0x30b400d405d812e 0xc168403b8076 0x19b40fc837d01c2)) (q (w 0xb8c038831f078e 0x213c029885908a6 0xe42a87fd10ae 0x97458f88950429) (w 0x27cc06a845d01b6 0x7404881c70896 0x19b43988759021a 0x114c0b380b7072a)))) (q (q (q (w 0xc17580050936 0x2014024887680a7 0x14c43a887310f2 0x3c001861503ba) (w 0xeac2b380308093 0x21e44028877042e 0x4b4079887510e6 0x185402f80030092)) (q (w 0x1c02024c00f005a 0xaac0e1813506ee 0x16400e811d04ba 0x2dc1ca83470a3e) (w 0xc0af81a5160a 0x26d40b781fb00be 0x114c16287230e62 0xb4024801b08c6))) (q (q (w 0x54c01d8b1e8007 0x2ac398810d025a 0x21c442984530b1a 0x17c002888d11aa) (w 0x302001c02d0006 0x12e41af89930736 0x163400d810d022a 0x2bcc53184c108f2)) (q (w 0x20e416d802b07d2 0x21543fe884f10b6 0x19b409d873b0c2a 0xae00284530e22) (w 0xcdc19c82cd07c9 0x212412080c50592 0xb1449f813b0dd2 0xe6c50e403b801e))))))) (q (q (q (q (q (q (w 0x30420581fb01aa 0x12e41b8845d08da 0x18cc2608993097a 0x147c01d8433010a) (w 0x114c39887110086 0x3c0af82c5136a 0x2dc1ca801d021a 0x15c09f403b800a)) (q (w 0xb2408d83370672 0x201441e804f1302 0x7401d887310f2 0x1ba405b839502be) (w 0xee073866f0276 0x4740fd803f1079 0x48c60580390986 0x7400d816f08c6))) (q (q (w 0x2dc1ca815f0076 0xb1439889b50056 0xc016800f08a6 0xc2001c0030126) (w 0x2b52015c57f0b32 0x5a2016c5b308ba 0xe6002800909c6 0x6ac02b824b014d)) (q (w 0x741c882c90236 0xdc4077403b8326 0x2da4427403f894a 0x1405a404390ae) (w 0x14e00284bc8093 0x109202cc0050ac1 0x142114063800a 0x1c600284b880d3)))) (q (q (q (w 0x271a03ac00512ed 0x1432c4077800a 0x2160028a488103 0x302043c0050895) (w 0x141f64089800a 0x23e002852e8117 0x99a048c0050305 0x1448e4093800a)) (q (w 0x2560f9812c800b 0x4b204bc9e70259 0x3144096409b97f2 0x27e496812c813b) (w 0x4b2050c3bd0259 0xff409640a3891a 0x5600a812c814b 0x4b2008c0110259))) (q (q (w 0x11c09640338066 0x1ee03d812c808f 0x4b2053cc490259 0x77409640418082) (w 0x2bc45538aaa8167 0x15d42b785fc816b 0x8bc06f8098817b 0x15c00e81ab0496)) (q (w 0x241c10882ef05e6 0x242a00ec1db0666 0xce4108833703a6 0x7442b88130576) (w 0x2bea00ec29509ea 0x4c3d38115041e 0x4c21b80928027 0x4e274885b109e))))) (q (q (q (q (w 0x47c32f81570075 0x314668824f066e 0x2f407389031296 0xee15d82c5136a) (w 0x1ba047c19d011d 0x76400c406f87ae 0x80c0d4803c8033 0x3141088339066e)) (q (w 0x2f407386d504ae 0xf615d82c5136a 0x130427880010f89 0x312000c8550ffa) (w 0xacc2308257028a 0x16cc30185fd061e 0x26d42298af10002 0x2c442a87fd058a))) (q (q (w 0x182a000c85b00be 0x11ec00f83270ef2 0x1c1453182b31716 0xbc1d1846301e2) (w 0x39c48182eb0002 0xb144da84530e46 0x2c442b87fd0c2a 0x3c429805f10b2)) (q (w 0xee40b803a8003 0x159c018815f004d 0x26d415d80bd0c2a 0x4ec374804f058a) (w 0x46c08f84128063 0x230c48a82c90256 0x39c481803111ba 0x4ec374804f0076)))) (q (q (q (w 0x144c164409380be 0x24c0d581fb08d6 0x4ec374804f0076 0x59c3ac82c5136a) (w 0x8c450403b80be 0x1d6440d8093913a 0x26d415d80bd02ce 0x223204cc05f058a)) (q (w 0xec406888b0062 0x185402f80990802 0x60018001001e 0x1d6440d80231139) (w 0x26d415d80bd02ce 0x20c01f4023858a 0x64c017810d05da 0x240c1758a630b1a))) (q (q (w 0xf4a018c05f01ce 0xed401784e91326 0xee00082eb001e 0x1fbc088808504c5) (w 0x21dc24b80c501b2 0x2162b3803c807f 0x180c0178af114bd 0x328204cc5fd0746)) (q (w 0x3c04c803100de 0x215c16289b505d6 0x216c02f88590162 0x2e432140318002) (w 0x2fbc206851d0bd2 0x180c025805b00ae 0x18042fe847708ce 0x26d422987310e22)))))) (q (q (q (q (q (w 0x175c2e98bab058a 0x1d641e385bd0baa 0x11d40f4404b82ce 0x15c5f7851b081a) (w 0xacc356866500b6 0xf1c2de85d70096 0x1c44018884f1756 0x59c3ac84530e62)) (q (w 0x2c442b88550ffa 0x1ba442d804f10b2 0x3a018c05f0276 0x14c43f7404b8132) (w 0x17c01d8057892e 0x12a01dc0010062 0xbac01e803b0ace 0xaec00082c5136a))) (q (q (w 0x13a4024403b8062 0x205c01f88a08093 0x48c0ba80d8807f 0x1d2c175802f06ce) (w 0xb144da82bb017a 0x3c30a80490046 0x18042fe845d0c06 0xaec05e803f010a)) (q (w 0xc401d82c5136a 0x2b4000c05f0002 0x1ba400e88a08047 0xaec05e86d50276) (w 0xb140008023136a 0x228418980e70d7a 0x9ca00ec05f0002 0x32b444e804f0032)))) (q (q (q (w 0xcac08483370672 0x2f400e82270776 0x4ec37480230576 0x26d407386d50d7a) (w 0x2c000c001058a 0xe438e87c48017 0x42b6800303fa 0x2b5c02f80e71206)) (q (w 0x2c000805f0ada 0x48c20081488033 0x1ff400085770006 0x64175802f10a6) (w 0x240c0a080128033 0x4229871101ce 0x1a005c0190016 0x15dc200846302b2))) (q (q (w 0xa6409f40078ffa 0x29f406282bd0566 0x154003884f00ba 0x4091870514c6) (w 0x1ff407386d51206 0x1ba442d804f10aa 0x2c175802f0276 0x42bb803d000f)) (q (w 0x228414b83ba8003 0x4e0d581088017 0x17c00380730015 0x41c04040018002) (w 0x9743bd40078036 0x47428f8b131532 0xb144da81a508c6 0xb4038400b816e))))) (q (q (q (q (w 0x434005802f15e2 0x1854247801f016e 0x9442087f91072 0x114c39880bb108e) (w 0x3c16289b5108a 0x272005c00100be 0x2b3c0d389010876 0x12940e880148033)) (q (w 0xba200ac08b06e2 0x336c0d3834d15de 0xdb400a808300da 0x17c57880b5060e) (w 0x2c1808305172e 0xc1c3e24015801e 0x214c00a801b06f6 0x3c07389030016))) (q (q (w 0x2bbc03e8018802b 0x1f64015401986da 0x266c2b384950fd6 0x1441b880190fde) (w 0x2bc405a830701de 0xb143a5800d0c2a 0x28404b80b7021a 0xc1418083950106)) (q (w 0x3c00582570676 0x20c003801500be 0x2c0068015072a 0x1e00784530e62) (w 0x82005c0a50145 0x100400080250012 0x232004c0070aee 0x1ec041806d072a)))) (q (q (q (w 0x1e0038009001e 0x10400b8307026d 0x2604a856d16d6 0x20e419d807f0925) (w 0x5e43ef85b70002 0x15fa006c001000e 0xf041b885bd0bce 0x1e9404d806d000a)) (q (w 0xc543a58759053e 0x21142b382c502ce 0x212442381790fbe 0x17c00380011072) (w 0x804075800a800b 0x2bd41cc400b9306 0x18c034800b06d2 0x1840038301075e))) (q (q (w 0x2984651400b80be 0x3b43f0819b0a62 0xe541d083af0832 0x3c0058083000e) (w 0xa740134005800a 0x210c3fc88390926 0xcec42481510002 0x20e400381790fbe)) (q (w 0x2e000800d108e 0x35a006cb7d000d 0x34002800b0ada 0x1dc0d08058802b) (w 0x1b420b83070c52 0x15b4004816d013e 0x54014800b001a 0x328a002c005000e))))))))) (q (q (q (q (w 0x1cc4244007860e 0x12004c001000a 0x1cc002400b815a 0x56026800a801b) (w 0x4c00688970125 0x59c07387590d7a 0x1402f800f0c2a 0x2600480150016)) (q (w 0xc443db83d700d5 0x17c007885b1142 0x160068009000a 0x5e429240038006) (w 0x15a004c0011072 0x17c53084a505ce 0x2241b883ad03a2 0x21c0298d7f08d2))) (q (q (w 0x2405984e9006a 0x2e0018005001e 0x244530853115f5 0x434098899308da) (w 0x2407389030016 0xc00784e9000a 0x1ecc107899a8017 0x1443a818b04ae)) (q (w 0x2e001800b11ba 0x10a006c12b0f55 0x114c391801b000e 0x19c3dd4007800a) (w 0x2bec08b82570676 0x39c4818003011e 0x3c005801b0027 0x2d6c59087b4802b)))) (q (q (q (w 0x24e4002805f001a 0x542298731058e 0x6c0018009000e 0x2a2003c00f0016) (w 0x1c42b88dd0026 0x2c00d80e71206 0x2442003c00f000a 0x21e40088257011e)) (q (w 0x4003884910b6 0x600780050006 0x2b400289f100c9 0x1141d540078002) (w 0x23c0af806b0156 0x140568003000e 0xa000c001001e 0xcc03c40078012))) (q (q (w 0x25400280c90602 0x29a004c001015e 0x254002804701d6 0x1c0048001000e) (w 0x160398001801e 0x39c035808f006d 0xc000800f000a 0xea)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h114 h119 h120 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,Z970,Z1958,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3422⟩,⟨Z491,(R u92 Z1424 92),Z2270,Z3642⟩,⟨Z715,Z1768,(R (R Z2616 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R Z2007 u119 119),(R Z3097 u28 28)⟩,⟨⟨Z330,(R Z4158 u120 120),Z330,Z330⟩,Z1205,Z2179,Z3495⟩,⟨(R u15 Z530 15),(R (R Z1469 u31 31) u61 61),(R u45 Z2331 45),Z3721⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1802 34),Z2665,Z3899⟩⟩,⟨⟨⟨Z172,Z4041,Z172,Z172⟩,Z1069,Z2031,(R (R u126 Z3227 126) u128 128)⟩,⟨Z388,Z1256,Z2223,Z3546⟩,⟨(R (R Z591 u16 16) u28 28),Z1532,Z2435,Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R (R Z2724 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4081,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R u57 (R u45 Z2070 45) 57),Z3325⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1325 82) 92),Z2250,Z3596⟩,⟨(R u45 Z637 45),(R u34 (R u1 Z1669 1) 34),(R Z2486 u128 128),Z3813⟩,⟨Z938,(R u34 Z1910 34),(R u126 Z2799 126),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z1971,Z2981⟩,⟨⟨(R u15 Z308 15),Z4133,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1182,(R u98 Z2151 98),Z3452⟩,⟨(R Z509 u66 66),(R u92 Z1436 92),Z2274,Z3663⟩,⟨Z721,Z1778,(R (R Z2641 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4022,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,Z2011,(R u92 Z3117 92)⟩,⟨Z342,(R (R Z1232 u96 96) u120 120),(R (R Z2195 u47 47) u59 59),Z3503⟩,⟨Z542,Z1478,(R u126 Z2367 126),Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2681,Z3904⟩⟩,⟨⟨⟨Z185,(R Z4046 u120 120),Z185,Z185⟩,(R u18 Z1077 18),Z2039,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z400,(R Z1285 u121 121),Z2228,Z3560⟩,⟨(R u92 Z607 92),(R u126 Z1536 126),(R (R Z2459 u16 16) u47 47),Z3774⟩,⟨(R u82 Z906 82),(R u45 Z1867 45),(R Z2747 u119 119),Z3928⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,Z2094,Z3333⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),Z2255,Z3614⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),Z2511,Z3829⟩,⟨Z949,(R u34 Z1918 34),Z2875,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4001,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),(R u126 Z3010 126)⟩,⟨⟨(R u15 Z315 15),Z4139,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1189,(R u98 Z2158 98),Z3463⟩,⟨Z516,(R (R u92 Z1443 92) u96 96),(R u45 Z2285 45),Z3686⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1791,(R (R Z2646 u119 119) u123 123),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2017,(R u127 Z3165 127)⟩,⟨(R Z352 u79 79),Z1236,Z2200,Z3524⟩,⟨Z554,(R Z1497 u95 95),(R u126 Z2371 126),Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R (R Z2694 u114 114) u120 120),Z3910⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4054,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),Z2046,(R u63 Z3272 63)⟩,⟨Z404,(R u18 Z1297 18),Z2232,Z3575⟩,⟨(R u15 Z621 15),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2465,Z3794⟩,⟨Z917,Z1881,(R Z2752 u119 119),Z3934⟩⟩,⟨⟨⟨Z244,Z4105,Z244,Z244⟩,Z1135,Z2117,Z3341⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2259,Z3619⟩,⟨Z671,Z1746,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z960,(R u98 Z1937 98),(R Z2883 u55 55),(R Z3957 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4008,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 (R u82 Z1010 82) 92),Z1997,(R Z3092 u59 59)⟩,⟨⟨Z319,Z4149,Z319,Z319⟩,(R u32 Z1197 32),Z2166,Z3488⟩,⟨Z522,Z1452,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3691⟩,⟨Z814,(R Z1796 u97 97),Z2654,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,Z2025,(R u126 Z3222 126)⟩,⟨Z380,Z1247,(R Z2219 u123 123),Z3540⟩,⟨(R Z564 u79 79),(R u32 Z1502 32),(R u127 Z2414 127),Z3756⟩,⟨(R u18 Z887 18),(R u98 Z1838 98),Z2706,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),(R Z2060 u120 120),Z3318⟩,⟨(R u1 Z411 1),(R u92 (R u82 Z1316 82) 92),Z2240,Z3591⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),Z2474,Z3803⟩,⟨Z934,(R (R Z1900 u97 97) u109 109),(R Z2778 u62 62),Z3941⟩⟩,⟨⟨⟨Z288,(R Z4110 u120 120),Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3385⟩,⟨(R u65 Z452 65),(R u92 Z1370 92),Z2266,Z3635⟩,⟨Z702,Z1763,Z2597,Z3848⟩,⟨Z964,(R u98 Z1944 98),(R u57 Z2932 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3991,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z971 18),Z1959,Z2965⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3424⟩,⟨Z497,(R u92 Z1428 92),Z2271,Z3644⟩,⟨Z718,Z1769,(R (R Z2619 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R Z2008 u119 119),Z3111⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,Z1211,Z2185,Z3496⟩,⟨(R u15 Z531 15),(R (R Z1470 u31 31) u61 61),(R u45 Z2333 45),Z3722⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1810 34),Z2670,Z3900⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,Z1072,Z2033,(R (R u126 Z3229 126) u128 128)⟩,⟨Z389,Z1262,Z2224,Z3553⟩,⟨(R u92 Z594 92),(R u126 Z1533 126),Z2446,Z3764⟩,⟨(R u82 Z901 82),(R u45 Z1854 45),(R (R Z2726 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4085,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u57 (R u45 Z2076 45) 57),Z3327⟩,⟨(R u1 Z423 1),(R u92 (R u82 Z1328 82) 92),Z2252,Z3602⟩,⟨(R u45 Z638 45),(R u34 Z1721 34),(R Z2487 u128 128),Z3817⟩,⟨Z940,(R u34 Z1911 34),(R (R Z2802 u114 114) u120 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R (R Z1979 u47 47) u55 55),(R Z2991 u62 62)⟩,⟨⟨(R u15 Z309 15),Z4135,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1184 32),(R u98 Z2152 98),Z3456⟩,⟨(R Z510 u66 66),(R u92 Z1440 92),Z2275,Z3670⟩,⟨Z722,Z1780,(R (R Z2642 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,Z2013,(R (R Z3118 u123 123) u128 128)⟩,⟨Z345,(R (R Z1233 u96 96) u120 120),(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨Z546,(R Z1494 u95 95),Z2368,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2682,Z3906⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u18 Z1081 18),Z2041,(R u63 Z3269 63)⟩,⟨Z401,(R Z1286 u121 121),Z2229,Z3564⟩,⟨(R u92 Z608 92),(R u126 Z1545 126),(R (R Z2460 u16 16) u47 47),Z3787⟩,⟨(R u82 Z907 82),Z1868,(R Z2748 u119 119),Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4095 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3335⟩,⟨(R u65 Z440 65),Z1341,Z2256,Z3616⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1736 98),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3830⟩,⟨Z950,(R u34 Z1922 34),Z2878,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u82 Z1007 82) 92),Z1985,(R (R Z3015 u114 114) u121 121)⟩,⟨⟨Z316,Z4141,Z316,Z316⟩,(R u32 Z1190 32),(R u98 Z2160 98),Z3464⟩,⟨(R u15 Z517 15),(R (R u92 Z1445 92) u96 96),(R u45 Z2294 45),Z3688⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1792,Z2647,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,Z2019,(R u126 Z3209 126)⟩,⟨Z353,(R u57 Z1239 57),Z2205,Z3536⟩,⟨Z558,(R Z1499 u95 95),(R u126 Z2374 126),Z3741⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R (R Z2696 u114 114) u120 120),Z3912⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,(R u18 Z1094 18),Z2052,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z405,(R u18 Z1305 18),Z2233,Z3578⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2466,Z3795⟩,⟨Z922,Z1882,Z2753,Z3935⟩⟩,⟨⟨⟨Z275,Z4106,Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3355⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2261,Z3620⟩,⟨(R Z694 u16 16),Z1751,(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨Z961,(R u98 Z1938 98),(R Z2884 u55 55),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4009 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 (R u82 Z1011 82) 92),Z1999,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R u15 Z320 15),Z4153,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1199 32),Z2170,Z3489⟩,⟨(R u15 Z524 15),Z1453,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3716⟩,⟨Z816,Z1799,Z2655,Z3895⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,Z1063,Z2026,(R (R u126 Z3224 126) u128 128)⟩,⟨Z382,(R u57 Z1248 57),(R Z2220 u123 123),Z3542⟩,⟨Z565,(R u32 Z1503 32),(R u127 Z2416 127),Z3758⟩,⟨(R u18 Z893 18),(R u98 Z1839 98),Z2719,Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4061 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R Z2063 u120 120),Z3319⟩,⟨(R u1 Z415 1),(R u82 Z1319 82),Z2241,Z3593⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1663 1) 34),(R Z2482 u128 128),Z3805⟩,⟨Z935,(R (R Z1903 u97 97) u109 109),(R Z2779 u62 62),Z3942⟩⟩,⟨⟨⟨Z289,Z4112,Z289,Z289⟩,Z1161,(R u34 Z2131 34),Z3395⟩,⟨Z469,(R u92 Z1375 92),Z2267,Z3637⟩,⟨Z704,Z1764,Z2598,Z3849⟩,⟨Z966,(R u98 Z1948 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3993,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z974 18),Z1962,(R u57 Z2968 57)⟩,⟨⟨(R u15 Z302 15),(R Z4120 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3434⟩,⟨Z498,(R u92 Z1429 92),Z2272,Z3651⟩,⟨Z719,Z1770,(R (R Z2620 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R Z2009 u119 119),(R u92 Z3112 92)⟩,⟨⟨Z333,(R Z4163 u120 120),Z333,Z333⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨Z536,(R (R Z1471 u31 31) u61 61),(R u45 Z2336 45),Z3724⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1811 34),Z2671,Z3901⟩⟩,⟨⟨⟨Z176,Z4044,Z176,Z176⟩,Z1074,Z2034,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z394,Z1267,Z2226,Z3555⟩,⟨(R u92 Z597 92),Z1534,(R Z2456 u47 47),Z3765⟩,⟨(R u82 Z902 82),(R u45 Z1860 45),Z2733,Z3924⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4087,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u45 Z2077 45),Z3328⟩,⟨(R u1 Z424 1),(R u92 (R u82 Z1329 82) 92),Z2253,Z3604⟩,⟨Z650,(R u34 Z1724 34),Z2488,Z3823⟩,⟨Z941,(R u34 Z1916 34),Z2871,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u82 Z998 82) 92),(R (R Z1982 u47 47) u55 55),(R u126 Z3003 126)⟩,⟨⟨Z310,Z4136,Z310,Z310⟩,Z1186,(R u98 Z2154 98),Z3460⟩,⟨Z512,(R (R u92 Z1441 92) u96 96),(R u45 Z2281 45),Z3680⟩,⟨Z723,Z1789,(R Z2644 u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1046,Z2014,(R u127 (R u126 Z3152 126) 127)⟩,⟨(R Z347 u79 79),(R (R Z1234 u96 96) u120 120),Z2197,Z3517⟩,⟨Z547,(R Z1495 u95 95),(R u126 Z2369 126),Z3737⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2683,Z3907⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,(R u18 Z1083 18),Z2042,(R u63 Z3270 63)⟩,⟨Z402,Z1288,Z2230,Z3572⟩,⟨Z613,(R u126 Z1546 126),Z2462,Z3789⟩,⟨(R u82 Z910 82),(R u45 Z1872 45),(R Z2750 u119 119),Z3931⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1130,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3337⟩,⟨(R u65 Z441 65),Z1355,Z2257,Z3617⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1739 98),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3832⟩,⟨Z951,(R u98 Z1932 98),(R Z2880 u55 55),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4006,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z1986,Z3071⟩,⟨⟨(R u15 Z317 15),Z4143,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1191 32),(R u98 Z2161 98),Z3465⟩,⟨(R u15 Z518 15),(R (R u92 Z1446 92) u96 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3689⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z1794 u97 97),Z2652,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,Z2020,(R u126 Z3220 126)⟩,⟨Z369,Z1241,Z2211,Z3538⟩,⟨(R Z559 u79 79),Z1500,(R u126 Z2375 126),Z3742⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z2699 u114 114) u120 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z2055,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z406,(R u18 Z1306 18),Z2235,Z3579⟩,⟨(R u45 Z628 45),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z2468,Z3799⟩,⟨Z924,Z1894,Z2756,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z276,Z4108,Z276,Z276⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3382⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),Z2262,Z3632⟩,⟨(R Z695 u16 16),Z1752,(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z962,(R u98 Z1942 98),(R u57 Z2920 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4010 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2002,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z323,(R Z4154 u120 120),Z323,Z323⟩,(R u32 Z1200 32),Z2172,Z3491⟩,⟨(R u15 Z525 15),Z1455,Z2329,Z3718⟩,⟨Z818,(R u34 Z1800 34),Z2656,Z3896⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,Z1064,Z2028,(R (R u126 Z3225 126) u128 128)⟩,⟨Z383,(R u57 Z1251 57),(R Z2221 u123 123),Z3543⟩,⟨(R (R Z588 u16 16) u28 28),(R u32 Z1512 32),(R u127 Z2425 127),Z3760⟩,⟨(R u18 Z896 18),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),Z2064,Z3321⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2242,Z3594⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 (R u1 Z1666 1) 34),(R Z2484 u128 128),Z3806⟩,⟨Z936,Z1905,(R u126 Z2787 126),Z3943⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1167,(R u34 Z2132 34),Z3412⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),Z2268,Z3639⟩,⟨Z706,Z1765,Z2610,Z3854⟩,⟨Z967,(R u98 Z1950 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),Z1965,(R u57 Z2969 57)⟩,⟨⟨(R u15 Z305 15),Z4122,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3437⟩,⟨(R Z506 u66 66),(R u92 Z1430 92),Z2273,Z3661⟩,⟨Z720,Z1777,Z2630,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R Z2010 u119 119),(R u92 Z3113 92)⟩,⟨Z336,(R (R Z1230 u96 96) u120 120),(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),(R Z2355 u62 62),Z3726⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1812 34),Z2673,Z3902⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z1076,Z2037,(R u127 Z3255 127)⟩,⟨Z395,Z1273,Z2227,Z3559⟩,⟨Z606,(R u126 Z1535 126),(R (R Z2458 u16 16) u47 47),Z3773⟩,⟨(R u82 Z903 82),(R u45 Z1866 45),Z2745,Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R u57 (R u45 Z2083 45) 57),Z3331⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2254,Z3613⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R u57 Z2499 57),Z3826⟩,⟨Z948,(R u34 Z1917 34),Z2872,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R (R Z1983 u47 47) u55 55),(R u126 Z3004 126)⟩,⟨⟨(R u15 Z314 15),(R Z4137 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1187 32),(R u98 Z2157 98),Z3462⟩,⟨(R u15 Z513 15),(R (R u92 Z1442 92) u96 96),(R u45 Z2283 45),Z3684⟩,⟨(R u15 Z735 15),Z1790,(R (R Z2645 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,Z2016,(R u127 (R u126 Z3154 126) 127)⟩,⟨(R Z348 u79 79),Z1235,Z2198,Z3521⟩,⟨Z548,(R Z1496 u95 95),Z2370,Z3738⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2693,Z3909⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4053,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z2044,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z403,(R u18 Z1293 18),Z2231,Z3574⟩,⟨Z618,(R Z1547 u96 96),Z2463,Z3793⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1875,Z2751,Z3932⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3339⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2258,Z3618⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z952,(R u98 Z1936 98),(R Z2881 u55 55),Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R u82 Z1009 82),Z1991,Z3085⟩,⟨⟨(R u15 Z318 15),(R Z4145 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1196 32),(R u98 Z2163 98),Z3467⟩,⟨(R u15 Z519 15),Z1447,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3690⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1795 u97 97),Z2653,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,Z2021,(R u126 Z3221 126)⟩,⟨(R Z378 u16 16),(R u57 Z1242 57),(R Z2217 u123 123),Z3539⟩,⟨(R Z560 u79 79),(R u32 Z1501 32),(R Z2377 u109 109),Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2700,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),(R Z2058 u120 120),Z3317⟩,⟨(R u1 Z408 1),(R Z1311 u28 28),Z2236,Z3589⟩,⟨(R u15 Z630 15),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2470,Z3800⟩,⟨Z926,(R (R Z1899 u97 97) u109 109),Z2757,Z3938⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3384⟩,⟨(R u65 Z450 65),(R u92 Z1369 92),Z2265,Z3633⟩,⟨Z701,Z1754,Z2594,Z3847⟩,⟨Z963,(R u98 Z1943 98),(R u57 Z2922 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R Z2005 u119 119),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,(R u32 Z1202 32),Z2174,Z3493⟩,⟨(R u15 Z529 15),Z1464,(R u45 Z2330 45),Z3719⟩,⟨Z821,(R u34 Z1801 34),Z2664,Z3898⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4039,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1065,Z2029,(R (R u126 Z3226 126) u128 128)⟩,⟨Z384,(R u57 Z1254 57),(R Z2222 u123 123),Z3545⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1525 u62 62),(R (R Z2430 u79 79) u109 109),Z3762⟩,⟨(R u18 Z898 18),Z1850,(R (R Z2722 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1114 82),(R u45 Z2065 45),Z3323⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2247,Z3595⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 (R u1 Z1668 1) 34),(R Z2485 u128 128),Z3810⟩,⟨Z937,(R u34 Z1906 34),(R u126 Z2788 126),Z3944⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3417⟩,⟨Z486,(R u92 Z1423 92),Z2269,Z3641⟩,⟨Z713,Z1766,(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨Z969,Z1955,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
