import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2084175 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515577) (lf 59380809154602) (lf 141838208024582)) (node (lf 7674566190327676371080) (lf 14027399367) (lf 66528238960728) (lf 7674566190327676371080)) (node (lf 3959644171) (lf 133605092909203) (lf 83572547584016) (lf 3959644171)) (node (lf 128654538793098) (lf 68725987057749) (lf 136355146301546) (lf 128654538793098))) (node (node (lf 11208417415) (lf 32989308665898) (lf 68727060930605) (lf 11208417415)) (node (lf 12013756563) (lf 15705137290) (lf 139104664527037) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 16443416725) (lf 123155503644696) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 1135030266232406172) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2885902347) (lf 68723570860077) (lf 132507057660081) (lf 2885902347)) (node (lf 3691175955) (lf 15906480269) (lf 3195173) (lf 3691175955)) (node (lf 19596214316) (lf 14430036119) (lf 1490998) (lf 19596214316)) (node (lf 16174686353) (lf 194621209395299) (lf 16174686353) (lf 16174686353))) (node (node (lf 3154255887) (lf 1745101) (lf 134156727763122) (lf 3154255887)) (node (lf 48932092846103) (lf 132506252353741) (lf 3342663) (lf 48932092846103)) (node (lf 1908903) (lf 123709622509769) (lf 1835104) (lf 1908903)) (node (lf 7852204085) (lf 66528037642343) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 9799024774) (lf 8120639543) (lf 130307900137643) (lf 9799024774)) (node (lf 7674638256168252833928) (lf 14564335817) (lf 136905641238745) (lf 7674638256168252833928)) (node (lf 85772310036618) (lf 5973385299) (lf 117657408552976) (lf 85772310036618)) (node (lf 4094042157) (lf 68725718491165) (lf 138555109113976) (lf 4094042157))) (node (node (lf 84122371432583) (lf 103916399583387) (lf 132507057873101) (lf 84122371432583)) (node (lf 86321931657363) (lf 7315497035) (lf 139104597409980) (lf 86321931657363)) (node (lf 1812127759) (lf 48384350765126) (lf 138548666662936) (lf 1812127759)) (node (lf 1450033) (lf 6510313560) (lf 1450033) (lf 1450033))) (node (node (lf 13624254603) (lf 8389107741) (lf 132506722107568) (lf 13624254603)) (node (lf 5838921751) (lf 5369315398) (lf 3326245) (lf 5838921751)) (node (lf 11745419399) (lf 53332287348761) (lf 131953610063926) (lf 11745419399)) (node (lf 63225610002451) (lf 16242262243) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 3154239495) (lf 6912925767) (lf 66528306159669) (lf 3154239495)) (node (lf 119309428007061) (lf 123709085524113) (lf 3178841) (lf 119309428007061)) (node (lf 1515657) (lf 119311441666201) (lf 1982578) (lf 1515657)) (node (lf 31339772796951) (lf 132506789404873) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 4764852231) (lf 12416639129) (lf 129758144315562) (lf 4764852231)) (node (lf 3422740499) (lf 14564270217) (lf 136905573990584) (lf 3422740499)) (node (lf 1286173) (lf 14832804051) (lf 128652524994576) (lf 1286173)) (node (lf 26941189316623) (lf 139103322218701) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 110511187435657) (lf 103366643761306) (lf 138554371817676) (lf 110511187435657)) (node (lf 116558434312338) (lf 14832738507) (lf 3187075) (lf 116558434312338)) (node (lf 1745010702) (lf 14564384979) (lf 136349911810076) (lf 1745010702)) (node (lf 62125695688721) (lf 15101305041) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 11476885643) (lf 16912982172) (lf 63779392733234) (lf 11476885643)) (node (lf 118207768879239) (lf 1712209) (lf 3309875) (lf 118207768879239)) (node (lf 15503515783) (lf 53332287332377) (lf 123157785346106) (lf 15503515783)) (node (lf 133602945163411) (lf 128108608643271) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 96216999387271) (lf 118210990497927) (lf 139104664576213) (lf 96216999387271)) (node (lf 7969822186296669536392) (lf 1008921229187940496) (lf 3309923) (lf 7969822186296669536392)) (node (lf 1400875) (lf 136903762026649) (lf 128657893703776) (lf 1400875)) (node (lf 30239925518358) (lf 136905372803273) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 13355786375) (lf 136351858475160) (lf 68727060930667) (lf 13355786375)) (node (lf 12013707411) (lf 7181262859) (lf 68727262249052) (lf 12013707411)) (node (lf 103914654638229) (lf 16443449557) (lf 100065759117336) (lf 103914654638229)) (node (lf 25841342136334) (lf 139103053652125) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 1812045835) (lf 4094124077) (lf 62129655382064) (lf 1812045835)) (node (lf 1677910023) (lf 15906513101) (lf 3326211) (lf 1677910023)) (node (lf 123705863905425) (lf 14564384919) (lf 131953073193006) (lf 123705863905425)) (node (lf 11216124826914795126800) (lf 15101206689) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 112710479126669) (lf 458800) (lf 134706483585203) (lf 112710479126669)) (node (lf 819738705199775878) (lf 7584096337) (lf 3227973) (lf 819738705199775878)) (node (lf 127005875298439) (lf 103972048106303450790821912) (lf 138550948364346) (lf 127005875298439)) (node (lf 133053390676114) (lf 1044962122311188646) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 95667109314694) (lf 5436416071) (lf 138555110105300) (lf 95667109314694)) (node (lf 1946378259) (lf 63227757748243) (lf 3277173) (lf 1946378259)) (node (lf 129205167055019) (lf 136903761928345) (lf 128658296356966) (lf 129205167055019)) (node (lf 101167352135846) (lf 1117024664621465800) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 3825655861) (lf 58830449360938) (lf 1138823)) (node (lf 7674638247921714299016) (lf 14564270279) (lf 66528238960696) (lf 7674638247921714299016)) (node (lf 10404224881745549475850) (lf 117661972979858) (lf 95667175669776) (lf 10404224881745549475850)) (node (lf 128655344099466) (lf 68725987057741) (lf 133057014022256) (lf 128655344099466))) (node (node (lf 13355901063) (lf 32989308665882) (lf 13429788191944845393964) (lf 13355901063)) (node (lf 14161240211) (lf 1679437) (lf 139104664395965) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 9003002018649834406036) (lf 126454038577176) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 1843415) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 5033385995) (lf 4094074909) (lf 132506990739664) (lf 5033385995)) (node (lf 5838659603) (lf 8707854109071898132620) (lf 3227941) (lf 5838659603)) (node (lf 1368103) (lf 972895731106496662) (lf 123157516910646) (lf 1368103)) (node (lf 1466419) (lf 133606435250403) (lf 1466419) (lf 1466419))) (node (node (lf 139279) (lf 14228750536) (lf 133605831098546) (lf 139279)) (node (lf 396347555212083220) (lf 123709085556881) (lf 3162443) (lf 396347555212083220)) (node (lf 1515697) (lf 136904298930391) (lf 1884262) (lf 1515697)) (node (lf 4094074901) (lf 62129454243913) (lf 4094074901) (lf 4094074901)))) (node (node (node (lf 1105927) (lf 66524279136281) (lf 129207851638955) (lf 1105927)) (node (lf 1204243) (lf 15638077641) (lf 136905641107641) (lf 1204243)) (node (lf 102265051635858) (lf 6241853525) (lf 1179664) (lf 102265051635858)) (node (lf 7315267629) (lf 12839492372788570325020) (lf 7315267629) (lf 7315267629))) (node (node (lf 10268778631) (lf 102816351084699) (lf 139104127639757) (lf 10268778631)) (node (lf 117108525670547) (lf 6241787981) (lf 139104597278908) (lf 117108525670547)) (node (lf 213014) (lf 48384350765078) (lf 102265050841116) (lf 213014)) (node (lf 3288719405) (lf 6510313552) (lf 3288719405) (lf 3288719405))) (node (node (lf 10403045515) (lf 139100906021021) (lf 1085497268139327664) (lf 10403045515)) (node (lf 100615582834835) (lf 5369315342) (lf 3244331) (lf 100615582834835)) (node (lf 15503581351) (lf 66526426882121) (lf 136351656640566) (lf 15503581351)) (node (lf 11289920815357093109778) (lf 57181517660230) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 122887) (lf 6912794631) (lf 13724936101522781667380) (lf 122887)) (node (lf 6789122479188201341064) (lf 132505178546321) (lf 3211609) (lf 6789122479188201341064)) (node (lf 1908921) (lf 136903762043033) (lf 2031736) (lf 1908921)) (node (lf 30790016974886) (lf 16175145191) (lf 30790016974886) (lf 30790016974886)))) (node (node (node (lf 2617434119) (lf 16711622839) (lf 1062978719843958954) (lf 2617434119)) (node (lf 3422773267) (lf 8560262142083443769480) (lf 136904768684216) (lf 3422773267)) (node (lf 33537051025421) (lf 16443416787) (lf 131951059927056) (lf 33537051025421)) (node (lf 216198623455920142) (lf 123709890863261) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 13490069641) (lf 102816283967642) (lf 138554573168844) (lf 13490069641)) (node (lf 116558702747794) (lf 15906480331) (lf 3227907) (lf 116558702747794)) (node (lf 88521223381137) (lf 119311441748167) (lf 138548935098396) (lf 88521223381137)) (node (lf 3288702993) (lf 15101304993) (lf 3288702993) (lf 3288702993))) (node (node (lf 13624369291) (lf 4094107697) (lf 63779392602162) (lf 13624369291)) (node (lf 118209782161559) (lf 6510223437) (lf 3350935) (lf 118209782161559)) (node (lf 100617059360903) (lf 66526963769417) (lf 126456320278586) (lf 100617059360903)) (node (lf 133603213598867) (lf 128108608643239) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 79174434898054) (lf 127008023044231) (lf 139104933028053) (lf 79174434898054)) (node (lf 7969822190145161576584) (lf 1080978823225868432) (lf 3244397) (lf 7969822190145161576584)) (node (lf 58827831894059) (lf 136904298930377) (lf 131956428636256) (lf 58827831894059)) (node (lf 101717107957911) (lf 16712081641) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 62129722712141) (lf 10134610055)) (node (lf 10403111059) (lf 1486246156249423882) (lf 68727262249020) (lf 10403111059)) (node (lf 121506572181645) (lf 14564368533) (lf 102264782405656) (lf 121506572181645)) (node (lf 97318524510351) (lf 1135030266232471756) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 1812062219) (lf 4094124061) (lf 62129386946608) (lf 1812062219)) (node (lf 3691192343) (lf 14027432077) (lf 3350935) (lf 3691192343)) (node (lf 123156108116120) (lf 119311441649815) (lf 136351119769646) (lf 123156108116120)) (node (lf 11879702673) (lf 1013430876934635680) (lf 11879702673) (lf 11879702673))) (node (node (lf 112159850864778) (lf 178126521466952) (lf 133605898215603) (lf 112159850864778)) (node (lf 963853893275631750) (lf 6510223377) (lf 3260741) (lf 963853893275631750)) (node (lf 1450151) (lf 123709622509781) (lf 1753174) (lf 1450151)) (node (lf 3825639475) (lf 127558852591782) (lf 3825639475) (lf 3825639475))) (node (node (lf 360314359609671692) (lf 5973286983) (lf 2039929) (lf 360314359609671692)) (node (lf 1946378251) (lf 1522263958689046546) (lf 3252619) (lf 1946378251)) (node (lf 129204361715851) (lf 8265118743802991411352) (lf 131956831289446) (lf 129204361715851)) (node (lf 101167352135830) (lf 1925227) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 66524279136309) (lf 130307900334283) (lf 1204359)) (node (lf 7674638256168252850316) (lf 15638012103) (lf 66528238829624) (lf 7674638256168252850316)) (node (lf 102814874558611) (lf 133055269986450) (lf 100065222246416) (lf 102814874558611)) (node (lf 3288703019) (lf 68725987057693) (lf 136355548954736) (lf 3288703019))) (node (node (lf 13356032135) (lf 32989308600346) (lf 13429788193594314162220) (lf 13356032135)) (node (lf 14161436819) (lf 5436448843) (lf 139104127525053) (lf 14161436819)) (node (lf 8117414155484147122316) (lf 1761367) (lf 131951596797976) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 1835222) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403029131) (lf 8389107765) (lf 132506990739632) (lf 10403029131)) (node (lf 3691175943) (lf 5436432399) (lf 3260709) (lf 3691175943)) (node (lf 56628540203047) (lf 1777753) (lf 126456051843126) (lf 56628540203047)) (node (lf 32439284441139) (lf 15705358563) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 3154239499) (lf 1630279) (lf 2007157) (lf 3154239499)) (node (lf 396347555212083208) (lf 132505178579089) (lf 3342667) (lf 396347555212083208)) (node (lf 1450121) (lf 123709622509721) (lf 1917034) (lf 1450121)) (node (lf 7852236853) (lf 66528037642313) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 1006706695) (lf 8120639541) (lf 129758144512202) (lf 1006706695)) (node (lf 1812111379) (lf 14027399305) (lf 136905574121688) (lf 1812111379)) (node (lf 102265051635850) (lf 7852466261) (lf 123154966773776) (lf 102265051635850)) (node (lf 7315365933) (lf 139103322218709) (lf 7315365933) (lf 7315365933))) (node (node (lf 13490004103) (lf 103366643826858) (lf 139104396091597) (lf 13490004103)) (node (lf 117108525703317) (lf 7315628109) (lf 139104060407996) (lf 117108525703317)) (node (lf 213006) (lf 48384350666774) (lf 1277980) (lf 213006)) (node (lf 3288719377) (lf 6510280784) (lf 3288719377) (lf 3288719377))) (node (node (lf 11476787339) (lf 12685099164) (lf 1990771) (lf 11476787339)) (node (lf 118207768879251) (lf 5369282574) (lf 3211569) (lf 118207768879251)) (node (lf 12282290311) (lf 66526426882073) (lf 117660227125306) (lf 12282290311)) (node (lf 102816619585683) (lf 57181517430822) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 385039) (lf 12027736550504451858438) (lf 139104933028083) (lf 385039)) (node (lf 7969714099905612644488) (lf 132506252353681) (lf 3244381) (lf 7969714099905612644488)) (node (lf 1908873) (lf 136904298930389) (lf 2064508) (lf 1908873)) (node (lf 30790016974870) (lf 136904835915977) (lf 30790016974870) (lf 30790016974870)))) (node (node (node (lf 4764917767) (lf 136901614297241) (lf 129207784521898) (lf 4764917767)) (node (lf 10134659219) (lf 1663051) (lf 2072701) (lf 10134659219)) (node (lf 51131384569883) (lf 14295916693) (lf 133050571571216) (lf 51131384569883)) (node (lf 26391433527310) (lf 139103322218653) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 13490135177) (lf 1548349) (lf 62129655578704) (lf 13490135177)) (node (lf 1237015) (lf 13758980237) (lf 3285391) (lf 1237015)) (node (lf 123705863938201) (lf 119311441748119) (lf 1425454) (lf 123705863938201)) (node (lf 7583703085) (lf 15101272273) (lf 7583703085) (lf 7583703085))) (node (node (lf 13624500363) (lf 491576) (lf 134706483716307) (lf 13624500363)) (node (lf 118209782145171) (lf 7583965261) (lf 3178821) (lf 118209782145171)) (node (lf 127005875364007) (lf 53332287234073) (lf 131953878499386) (lf 127005875364007)) (node (lf 102266796662930) (lf 127558852821190) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 95667176464522) (lf 117661167575174) (lf 136355885498580) (lf 95667176464522)) (node (lf 7969822190145161560200) (lf 1728595) (lf 3342701) (lf 7969822190145161560200)) (node (lf 10994736874783114616842) (lf 123709622395033) (lf 136354475212896) (lf 10994736874783114616842)) (node (lf 101717107859607) (lf 16175145161) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 11208351879) (lf 33539064487963) (lf 68726792478797) (lf 11208351879)) (node (lf 12013723795) (lf 129206375243915) (lf 68727262117948) (lf 12013723795)) (node (lf 6936696433977169445004) (lf 16443482325) (lf 117657945423896) (lf 6936696433977169445004)) (node (lf 96218744414351) (lf 1008927826794610844) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 2885804043) (lf 8389107771) (lf 132507057856721) (lf 2885804043)) (node (lf 5838675991) (lf 15906611405) (lf 3244315) (lf 5838675991)) (node (lf 123156108116112) (lf 14430134471) (lf 102266795671606) (lf 123156108116112)) (node (lf 16174686383) (lf 1859683) (lf 16174686383) (lf 16174686383))) (node (node (lf 112160656171146) (lf 1679561) (lf 134156727894226) (lf 112160656171146)) (node (lf 963870385950048390) (lf 7583965201) (lf 3293509) (lf 963870385950048390)) (node (lf 1515687) (lf 136903762043093) (lf 126458199326806) (lf 1515687)) (node (lf 4094074931) (lf 127008761233574) (lf 4094074931) (lf 4094074931))) (node (node (lf 88520417992841) (lf 5973352521) (lf 66528305946681) (lf 88520417992841)) (node (lf 3959660571) (lf 1522279351851835410) (lf 3187075) (lf 3959660571)) (node (lf 129205167022219) (lf 9150593986187708924056) (lf 136354877866086) (lf 129205167022219)) (node (lf 101167352037526) (lf 59380809351242) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 1204363) (lf 3825655833) (lf 130307900334251) (lf 1204363)) (node (lf 7674638256168252850312) (lf 13490512009) (lf 66527433523256) (lf 7674638256168252850312)) (node (lf 102814874558603) (lf 1744981) (lf 102264245534736) (lf 102814874558603)) (node (lf 4094009387) (lf 68725718556701) (lf 138554572243056) (lf 4094009387))) (node (node (lf 7305658333200028598407) (lf 103916399648939) (lf 139104396091627) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 6241755211) (lf 139104597410012) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 48934106587207) (lf 136349643374616) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 1843297) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476770955) (lf 8389107757) (lf 132506990543024) (lf 11476770955)) (node (lf 5838659591) (lf 5033746447) (lf 3309861) (lf 5838659591)) (node (lf 12282355879) (lf 66526426882133) (lf 128655075131446) (lf 12282355879)) (node (lf 63225878470707) (lf 16242229475) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 122891) (lf 5839069255) (lf 68727597867123) (lf 122891)) (node (lf 119307280507029) (lf 132506252353737) (lf 3342675) (lf 119307280507029)) (node (lf 1908913) (lf 136903762043081) (lf 1966192) (lf 1908913)) (node (lf 1499191) (lf 136905372803303) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 8120639513) (lf 129758144512170) (lf 1543626759)) (node (lf 1812127763) (lf 15638143177) (lf 136905574121656) (lf 1812127763)) (node (lf 102264984453258) (lf 14564368595) (lf 126453501706256) (lf 102264984453258)) (node (lf 1433647) (lf 123709890928797) (lf 1433647) (lf 1433647))) (node (node (lf 10268844169) (lf 103366643826842) (lf 131957302051020) (lf 10268844169)) (node (lf 85772108734610) (lf 14027432139) (lf 3162371) (lf 85772108734610)) (node (lf 180238) (lf 47834259308566) (lf 131951865233436) (lf 180238)) (node (lf 7583703087) (lf 15101305049) (lf 7583703087) (lf 7583703087))) (node (node (lf 13624270987) (lf 16912982202) (lf 63779392733266) (lf 13624270987)) (node (lf 100615582834823) (lf 4966629390) (lf 3277107) (lf 100615582834823)) (node (lf 15503646887) (lf 66526963769429) (lf 1523770) (lf 15503646887)) (node (lf 133603213631667) (lf 56631426072614) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96216999387275) (lf 127008023060679) (lf 136905641320661) (lf 96216999387275)) (node (lf 7969822190145161576596) (lf 1080987069898653896) (lf 3318163) (lf 7969822190145161576596)) (node (lf 1044936280432230536) (lf 123709622493337) (lf 126458870415456) (lf 1044936280432230536)) (node (lf 30790016876566) (lf 16712016103) (lf 30790016876566) (lf 30790016876566)))) (node (node (node (lf 10134560903) (lf 16711622809) (lf 1941613) (lf 10134560903)) (node (lf 10403094675) (lf 7181279307) (lf 68727329235005) (lf 10403094675)) (node (lf 88521223397525) (lf 14832836821) (lf 136349106503696) (lf 88521223397525)) (node (lf 26391433494542) (lf 139103053717661) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 1138699) (lf 4094124085) (lf 62129655578672) (lf 1138699)) (node (lf 1677910035) (lf 14832771277) (lf 3293443) (lf 1677910035)) (node (lf 123705863938193) (lf 14564384967) (lf 123156980039726) (lf 123705863938193)) (node (lf 7583703057) (lf 15101272225) (lf 7583703057) (lf 7583703057))) (node (node (lf 86321394720907) (lf 491568) (lf 134706483716275) (lf 86321394720907)) (node (lf 118209782145159) (lf 6510223433) (lf 3195205) (lf 118209782145159)) (node (lf 127005338427527) (lf 66526963769369) (lf 136351925076026) (lf 127005338427527)) (node (lf 133053122240658) (lf 127558852821158) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 95667176464518) (lf 126457260597382) (lf 138554908754132) (lf 95667176464518)) (node (lf 1269787) (lf 63227757764691) (lf 3285391) (lf 1269787)) (node (lf 102816082649227) (lf 136904298930329) (lf 138553498501216) (lf 102816082649227)) (node (lf 100617327796375) (lf 16712016073) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355835527) (lf 33539064422427) (lf 68727060930637) (lf 13355835527)) (node (lf 14161207443) (lf 13691871370) (lf 68726725247036) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 14832803989) (lf 1245208) (lf 8117288054694580748428)) (node (lf 792729753094504590) (lf 1135030266232471708) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 5033287691) (lf 68723570860085) (lf 132507057856689) (lf 5033287691)) (node (lf 47832447000599) (lf 14832738445) (lf 3178789) (lf 47832447000599)) (node (lf 123156108083344) (lf 14430134423) (lf 117659958689846) (lf 123156108083344)) (node (lf 132503030849681) (lf 63229100089443) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1171471) (lf 1745097) (lf 134156727894194) (lf 1171471)) (node (lf 1253401) (lf 62128917192777) (lf 3342661) (lf 1253401)) (node (lf 1368201) (lf 119311441764505) (lf 131955757547606) (lf 1368201)) (node (lf 4094107701) (lf 1908841) (lf 4094107701) (lf 4094107701))) (node (node (lf 6493974569610265067656) (lf 7047159881) (lf 66527500640313) (lf 6493974569610265067656)) (node (lf 3959644179) (lf 133605092925651) (lf 3219847) (lf 3959644179)) (node (lf 102266259726474) (lf 1810525) (lf 131957099724906) (lf 102266259726474)) (node (lf 100617260679318) (lf 59380809351210) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e0db81af0a05 0x6522c5c28904c5 0xf842ba458d80c2 0xd5c291458f8ade) (w 0x14922c9c3e10b23 0x16562c2857306ae 0x15ba2cbc09b045d 0x9622c8c57d0b22)) (q (w 0xf0c1ea4599836e 0x16761b482628b37 0x12122cfc3e10901 0x13bc26345a1841e) (w 0x168e12d814109ba 0x7fc2d2c15d03f5 0x16a610081fa8b4f 0x13ca2d5c2af0b15))) (q (q (w 0x96c21184d909f6 0x13ce0bc81a68847 0x7f22d6c1710461 0x10322d7c0cf02a6) (w 0x73c11645b188aa 0x16d60d782588b67 0x222dbc1730329 0xa0413b45b983a6)) (q (w 0x16f611e82548b77 0x124a2dfc4270885 0xddc24945c186d6 0x171623684608b87) (w 0x221f8c3f10919 0x98a2e3c105020e 0x16722e4c391071a 0x1c085459d86be)))) (q (q (q (w 0x8242ba410b821a 0x12d4267410d8a86 0x96a25ac4c50396 0x12ec26444c589aa) (w 0x12c0d344bb8282 0x133e23684908993 0x8b22e5c1610925 0x222e6c22f00a2)) (q (w 0x14de29b85cf82ee 0x10422e8c1790341 0xf0c20745d382f2 0x175e236848c8bab) (w 0x17660a583eb07b5 0x69a2edc15507b5 0x8ec29945dd82aa 0x5dc0d34533847a))) (q (q (w 0x5dc26482308bbf 0x17860bb81a28993 0x11222ddc5bb0891 0x7340fd45e382c2) (w 0xa3c22445e58196 0xae421945e78512 0x111415c84308bd3 0x17b60b585eb8892)) (q (w 0x17be2a081450ac5 0x12fc2f8c4fd095d 0x12122f9c1410002 0xc6c05945f586ae) (w 0x12c425780008637 0x12c611a8254895f 0x17de10382090a4d 0x14ee2ab81730a75))))) (q (q (q (q (w 0x6622d6c2350b59 0x82c2fa45f9828a 0x14402984148bf7 0x134027841480a7) (w 0x17fe10482588bfb 0x12aa300c31d0739 0x129a301c465046a 0xc6423a4605884e)) (q (w 0x18260e382228c0f 0x5ba305c441085d 0xfa422142918522 0x183e0a281ea8c1b) (w 0x138a308c3df0795 0xa140b744e389fa 0x6b428944fd850e 0x63c0d785398a72))) (q (q (w 0x140e28185388c27 0x111a29cc4190871 0x98a30ac44302ce 0x98a1adc35b06c2) (w 0x11dc246436186e6 0x18661a684848c2f 0x186e246816b0921 0x96c00085f109a9)) (q (w 0x17c6251847889ab 0x7fa173c2e704c5 0x73c119461d839e 0x188618c84a68c3f) (w 0x9d2311c03304c5 0x9841d046258506 0x73c2d3439f873e 0x189e18e845c8743)))) (q (q (q (w 0xfde1fb83670919 0x2225ac4b50281 0x118a314c0d501ae 0x119c242462b839e) (w 0xa2c14083da8c5b 0x18c615e84308c5f 0x98a319c3e70891 0x112231ac37506de)) (q (w 0x121c31bc1a907be 0xd8231cc20f04b2 0xb84173436186da 0x18c6318844285cf) (w 0x4aa31dc0630259 0xd5c243463d81fa 0x1b4096463f87c2 0x131e26381408c83))) (q (q (w 0x10d2321c1cf08bd 0x10d216fc3e305be 0x5841ee464585b2 0x19261e1864787aa) (w 0x186a325c063025d 0x4aa326c46f06ba 0x5f430f464f8192 0x194e1f583d68ca3)) (q (w 0xb5c1d64655829e 0x195e02f812e85af 0xd0a32cc2690659 0x8440fe465b84ee) (w 0x96a32fc14d0cbb 0x3dc09544df89be 0x197e067865e8cc3 0x194e21981510ca5)))))) (q (q (q (q (q (w 0x7b2331c3e10795 0x1c0bf46658176 0x324097466783aa 0x19ae10581ec8cd3) (w 0x7b2336c20b0cc9 0xb6421c466f8192 0x184630884928ce3 0xca2339c3e10c89)) (q (w 0x58c0fe432984d2 0x19de0ae84928ceb 0xf5a33cc3ef07ae 0x136412d467b829e) (w 0xf5c012827489b3 0x75233fc3d50cfb 0xf9c2464681844e 0x1a1623684a68d07))) (q (q (w 0xeaa343c3450751 0x137412d468985b2 0x1a2e23c845c89bb 0xf2e1f082690795) (w 0x1a3616c83450759 0x108a347c20f04a9 0xb9422346918316 0x1a5618b861a8d27)) (q (w 0xa7a34bc41f0869 0x1a66207840d00aa 0x1a6e238838d094d 0x5fa34ec5c9094d) (w 0xf7c240469f844e 0x1a8e11e82208d43 0x1a960fd802103f1 0x17c2353c0990165)))) (q (q (q (w 0x12dc00045f1863a 0x12e625c8000896f 0x502000c4b30001 0x13040a044b3897e) (w 0x5062618140897f 0x96a260c4d704b5 0x13fc25f425b89b6 0x130627f84c0897f)) (q (w 0x502000c4fb0001 0x13ec26c414189f6 0x96e27b825a8987 0x137225bc4ef096d) (w 0x134c25c44d789de 0x134e15c860a8973 0xd1e1a5834709ad 0x29400482730605))) (q (q (w 0x13660f981d489af 0x117a26dc2bd088d 0x42226ec303014a 0x60411944ef80a2) (w 0x134625b84d089ef 0x189a27dc42d0c29 0xc4c23144ff8622 0x10c4221431388be)) (q (w 0x31c06184b88863 0x91c25d460b825e 0x189e1328646848f 0xc0a341c46f0d05) (w 0x2f432546a9813e 0x1ab623c84608d57 0x602357c5cd0301 0x6a412c46b1809a))))) (q (q (q (q (w 0x1ad60a7861c8d67 0x7e2105c20b0909 0xf9c31843d387a6 0x16a60e185a88c63) (w 0x112435bc1a904ad 0x105c21a43e787ce 0x1aee20b840c8d73 0x1a6235ec23504ad)) (q (w 0x7400446bf8866 0x1b0e25884aa8d83 0x126a362c4270d31 0x107c2d146c78832) (w 0x106421a441f8842 0x1b2621784a68843 0x127410084650921 0x1b3611e82568d97))) (q (q (w 0x49c09180970161 0x1b4623a84a68d9f 0x98a008c01104d9 0x12b4369c3970732) (w 0x13d625d84f48dab 0x191a310c3170c41 0xfa41ea46d7867a 0xa0422146d984de)) (q (w 0xa2c22246db850a 0x4416446dd888e 0xf0c34540118596 0x1b861e1840c8dbf) (w 0x1172371c2d90759 0x7f2372c47105fe 0xa9c16446e7829e 0x13b41c542ab8556)))) (q (q (q (w 0xfc14d438b8986 0x1a42261c2cd0592 0xf8421a843b055a 0xab415383fc89db) (w 0xf7414283d68d23 0x109c2d886048dd3 0x1b8415886988b63 0x75c11946058786)) (q (w 0xa2414785be8dd7 0x41e08382308ddb 0x1a5a23ec47d0939 0xfa421842d585aa) (w 0x73c0fc43e984ba 0x3d404a80b28d2f 0x180c12a409581e6 0x952377c4850c07))) (q (q (w 0x119424746f18402 0x1bd616883aa8de7 0x132c0ba43e787ce 0x7640ff46f78282) (w 0x1bee10082588df3 0xd761b3835d04c5 0xd9e1ea82830cfd 0xdc61bc837104c5)) (q (w 0x162e18b82b70b15 0x98a37ec2170925 0x2840eb46ff8856 0x185a0ebc22d0462) (w 0x1aea380c25f0516 0x7340ff46bb852a 0x1c1610984928e07 0xb9c2df470787de))))))) (q (q (q (q (q (q (w 0x1c2616c84208b7f 0xf52385c2d10891 0x73c117470d866e 0x112e0b1844a8e1f) (w 0x1122388c24504a9 0x10b4342471382c6 0x11b430d471584c6 0x137626e845c8e2f)) (q (w 0x98a38cc7130925 0x12fc266471b8852 0x10ac36841b98372 0x2d409744bf84c6) (w 0x1c7612f839c899b 0x117238fc0f70259 0x98a390c2ff08de 0x188621386ed0c42))) (q (q (w 0x8ca376c713091d 0x10b4368471383a6 0xfbc37e472384c2 0x1c9e130842e8e4b) (w 0x12fa394c5b9045d 0x10ac25344bf8b92 0x98c15e84428e57 0x110c24484a68e5b)) (q (w 0xad402d472f885a 0x1cce08684828e63 0x1cd6010809f0011 0x95a39bc1710329) (w 0x83c2a547398476 0x1cf60bc82328e77 0x68a39fc3c30829 0xf9420f474182e2)))) (q (q (q (w 0x1c4610687108e87 0x91412a81e10939 0x1d160d584b283c3 0x1d1e1c9838f04c5) (w 0x3aa3a4c1ab098d 0xc3c22e474b827a 0x1c40d2474d8632 0x1d460bc82308e9f)) (q (w 0x69a3a9c3c30e99 0x52c1eb47558306 0xc3e18786a88eaf 0x105420782b3053d) (w 0x1d660e9822e8d53 0x1d6e0918097024d 0x6823aec4330dc1 0x284116475f8296))) (q (q (w 0xdac29047618462 0x186a3b1c207021a 0x274004476588ee 0x1da60ea84628ecf) (w 0x1baa0c3c1870be5 0x5540fe476b82ee 0x1d8e3b185428edb 0xe723b7c28f07b5)) (q (w 0x1dc625584a9057a 0xf723b9c1b10a0d 0x6523bac01d003e 0x8c1ee4777835e) (w 0x1dee1a685a08ef3 0x114238dc5e70e35 0x1a04209477d877e 0x10ac25384a90562))))) (q (q (q (q (w 0x104c1ae84dc8827 0x11b422f845d014a 0x104e236861b0e9a 0xace20782b30829) (w 0xb32340c33109b9 0xb7421d477f84d2 0x1e0e036812e8f03 0x6bc12b47858176)) (q (w 0x1e2616e850c8f0f 0x19a23c5c05f0259 0x1a0422e478d80da 0x14d2340c61b0e9a) (w 0x2d43c1478f8f06 0x1e4e16c82ca8f23 0x1e562bd8269059d 0x1e5e1598433081d))) (q (q (w 0x68c0d0804b0d81 0x1e6611887610d83 0x12b4254831d08e9 0x117c18984788f37) (w 0x1e7e37482748f3b 0x6823d0c3c307ad 0x147a3d1c16302ba 0x11223d2c56b06ae)) (q (w 0x109c22247a785ce 0x1eae0a981fe8f53 0xe1629683850ad9 0x1fc04382bb00b9) (w 0x1ebe21381808f5b 0xc6e079831b01d5 0x1aa23d8c2bd085d 0xa3c14847b382f2)))) (q (q (q (w 0xe161c285608523 0x1ec625487b10955 0x1ed60d081790bd5 0x98a3dbc3a30605) (w 0x6923dcc2e305d2 0x1d9c3ddc01b0042 0xe723dec1fd03f2 0xc7436982b70b92)) (q (w 0x1f060b0848e8f7f 0x1f0423b83190b95 0x1f0e13082f08f83 0x1f160d2804d0305) (w 0x1f1e0b1815d0f46 0xfa612f82e707d1 0x1efe25487bf0959 0x98a3e4c33903f9))) (q (q (w 0xa0c2cd47cb85d6 0x59c0d2428f851e 0x1418147cd87ae 0xefc1e747cf84ea) (w 0x97c13082f2879f 0x13602681a08fa3 0x7f40fc809d03b1 0xac06880f28fa7)) (q (w 0x13602681a48fab 0x12b402282c100b5 0x1c6a3ebc121024e 0x124c2f5848f0632) (w 0x59c0b081a48633 0x1f661f985ea8e37 0xf123edc1b70871 0x5dc3b347dd8296)))))) (q (q (q (q (q (w 0xc3a3efc22f0462 0x124398430f866a 0x1cc606b87aa866b 0x1d603a800300ed) (w 0x19f203bc0070ed5 0x68233ec59b0786 0x28c231476b8f8a 0x103402a817e8147)) (q (w 0x1e7c1ee47ab881e 0x110c16084308f3f 0x1f860bc87988863 0x1723f1c09b0211) (w 0x34c0fd47e58582 0x1fa620384448fcf 0xf123f5c1cf0f39 0x73c34b879d029e))) (q (q (w 0xd6e1c9835a8fdb 0x160a3f7c15b0d2d 0x120a3f8c58708ce 0x3e425c47f387c2) (w 0x53c1e347f581f6 0x1fe601181fc8fef 0x73c34b802103f5 0x1e6c39384748ff7)) (q (w 0x9cc1ed47278f62 0x6c0fe479b878a 0x54c0d347b1803a 0x1ffe04d82328ffb) (w 0x7ea400c5fd09e5 0x5540fc480381aa 0x201e0a7879e900b 0x107c3a1834b0901)))) (q (q (q (w 0x2fe05f81ee8697 0xf6a20fc1c703d9 0x51c0fe474382ba 0x14b2405c2111013) (w 0x203609680fd81fa 0x158a407c46d091d 0x2ec28e4811877e 0x11402d451d8192)) (q (w 0x68a409c1270242 0x2056001801d0306 0x153628d80bd0a99 0x147428c80bd0a7d) (w 0x14fe1d585608a3b 0x95a40bc145032d 0x1b41674819835a 0x56c0d3481b84d2))) (q (q (w 0x207e1038254903b 0x884111804102e9 0x2086160843282eb 0x208e06680d10011) (w 0x16dc2a381450af1 0x5940404547832e 0x73c2304579810a 0x20960a481a48b6f)) (q (w 0xeaa123c245048d 0x1c42dc44ed89da 0x137a413c04d034a 0xb5a414c3830702) (w 0x33c0fe42d786a6 0x11343e9482b82b2 0x20be0828008905b 0x108a418c6e904c5))))) (q (q (q (q (w 0x5ec0d14423855a 0x178603785e09067 0x1e4a41ac7750f3d 0x69235dc6450d76) (w 0x11f41d4479382a6 0xb5c25d882908fb 0x95225dc71104aa 0x404257447d88fa)) (q (w 0x20e60d486cc906f 0x111a41dc3770921 0xfcc249483d85da 0x5042658174907f) (w 0x8f435186cd030a 0x5060e385bd0406 0x4aa0bac37f0775 0x1e020f4c22303d2))) (q (q (w 0xc4c18144cb836e 0x17c3a046a388c6 0x1e0602f81a48e83 0x12ba3e2c7c50ebd) (w 0xfac3d44841818a 0x3d405480dc9087 0x1bd4224484581e6 0x211e0db82568deb)) (q (w 0xddc23987b90775 0x1a4062812e9093 0x1d1407f8101095e 0x1a612a825703d2) (w 0x1a6034820304a9 0x1b320f4c06d0329 0x3fc41b484b835e 0x20de060884081ff)))) (q (q (q (w 0x752420c1730441 0x109c223484d814a 0xf0c2388830909f 0x11a623484c69063) (w 0x130626084eb06b1 0x1ef2275c2e50f95 0x1f2e0a387bd809a 0x1efa428c1470fa5)) (q (w 0x1acc0d04853849a 0x19ee0b5867a90ab 0x20c2306c2eb0c19 0x13d421248318856) (w 0x13d630686d4884b 0x8541f683790925 0x4bc00980fe86f3 0x18360368199025a))) (q (q (w 0x98a36ac16b0889 0xc64222485787ea 0x16360d6858c8633 0x72a42cc20904a9) (w 0xb6c1d641cb89a2 0x95c2d6819489a3 0x5c40a181928b5b 0x3dc05a823103fa)) (q (w 0x95c096812f046a 0x216e0a987bc8327 0x8ba083c177020d 0x12f4081485d84a2) (w 0xe141d440018002 0x50c0b881988207 0x217e0aa879e897b 0x644430c1a50a69)))))))) (q (q (q (q (q (q (q (w 0x6460d4805f0286 0x2092049c0930395 0x94411841cb8376 0xb64289486382f2) (w 0x5840fe486585b6 0x21a61f783da90cf 0x662435c20903d9 0x1cec28c486d80da)) (q (w 0xc9428e473b8bee 0x21c605e878290df 0x21ce0dd81470349 0x21d60a386750349) (w 0x7ea43bc46d09b9 0x1abc11648798422 0x1e363c685488d5f 0x21ee28b82090a09))) (q (q (w 0x21f612b8255035a 0x1c2a43fc3f50891 0x6bc338488187be 0x220e03682cc8ce3) (w 0x1a9a442c6890acd 0x21941d546a78642 0x14bc1248586910f 0x161e16d850a8a5f)) (q (w 0x45409648898756 0x1b412b8689022b 0x1e1c2b3488b835e 0x90e1218254911b) (w 0x16d4104888b0a61 0xb9430045318a82 0x109c42784ad0952 0x8c43b0810885cb)))) (q (q (q (w 0x90c25944a98302 0x3142548037095e 0x1abc0e181ed0182 0x9640d481ab05ca) (w 0x14d4296856b0412 0x14d429885670a82 0x15ac42c85408487 0x219a121c243046a)) (q (w 0xb9610a85c101a6 0x1b412c82010325 0x12a63c881fc8327 0x45612b806d0229) (w 0x21e2298c2350de1 0x1c2a300c0d3039e 0x8440fe853f02c2 0x64c0d481af0ace))) (q (q (w 0x9dc18a83428327 0x167417580f104c6 0x7f437381610892 0x1c8c01782110cbe) (w 0x4540d481af0ace 0x18040c9837f0a5a 0x7f208ac53501a6 0x64e10881c10bc6)) (q (w 0xc5609680ff0e89 0x178e096821f0329 0x1f4a300c15b0889 0x8040fe470b8fee) (w 0x1d860cb82590286 0x1fde2a7806d1019 0xb44165484f8a6a 0x222e064854090f3))))) (q (q (q (q (w 0x12f4118488f8ab6 0x14ba25ec0f703fa 0x43a297c2550b6a 0x1f4a448c003000a) (w 0x224e24984cf02c2 0x160244ac15f03f9 0x3dc2d6453b8a76 0x14d40368581825a)) (q (w 0x85c1f985c08b5b 0x51413c826c912f 0x10c0cc82cf0596 0x8c400084e102e2) (w 0xc9411a8249048e 0x159a123c0f70436 0x1122136c3a5112e 0x6bc136427987e6))) (q (q (w 0x1122136c5350b5a 0x9b42b545ad87d6 0x226610886e684db 0x158c01b87af09e9) (w 0x66408881450002 0x8c42b681710486 0x31409680f7048e 0x9543c182350182)) (q (w 0x150429a806d0436 0x6bc2b381ad0a16 0x14d42a082090bfe 0x90e1d2826d08f6) (w 0x5c40cc81430cb9 0x1b409680f70462 0x91e29a80d3046a 0x95410084bd0259)))) (q (q (q (w 0x92c08a44bd81a6 0x6ac28584bb0ada 0x12f423d85811032 0x90c29a806d048e) (w 0xc5208ac3a504da 0x1b43c185e3018a 0x1a42a78535046e 0xb942a0854f0a6a)) (q (w 0x1a608a83a50ad6 0x1d14096821f0c19 0x87e11b806d0bc6 0xb3c16682a50535) (w 0x3fc0808173002a 0x1d1409684e30c1a 0x9543c18257041a 0x14d42a7821f00da))) (q (q (w 0x17fa00ac11500d2 0xf0c4034069835e 0x5600a8560822b 0x87e0b5815d07ad) (w 0x1a4a121c217107d 0xf425b42478852 0x1174426845e807b 0x45632f811484db)) (q (w 0x844172c89501e5 0xbde17b84d4862b 0x1e3a23dc457091d 0x34c44c44bb816a) (w 0x15540b9857e897b 0x138e3b9855489ab 0x7ec35280cb0011 0x8bc2e6810889eb)))))) (q (q (q (q (q (w 0x178e38686788b03 0x183628d83570aad 0xea41d582d90b29 0xc7c0584693874e) (w 0x187208ec11d0246 0x1e94268431f8036 0xadc1cd470d8a16 0x664020812c8ee7)) (q (w 0xfac2f5406580ca 0x8c19d86248f5f 0x18963e087d28677 0x160c2bf87f10ef9) (w 0x18f631e852c8f83 0x147a3e9c16707ad 0x79c43743498692 0x178e1f785e28fe3))) (q (q (w 0x224a2cbc09d0b2d 0xa2438048078426 0x1f0e12f87c28e03 0x5cc26a81b10a21) (w 0x135613485628363 0xb743bf4819865a 0x17460a385d0907f 0x148a426c1cd0011)) (q (w 0x200a2aec55d069a 0x26c3ef4803839a 0x51c02640db81b6 0x20ce03788328fbf) (w 0x1a3a437c5a50c39 0x16943814893847a 0xd5c37145a5839a 0x226e426822e912b)))) (q (q (q (w 0x2276054813301d5 0x118244fc657033d 0x35438148a185fe 0x131c007803c9147) (w 0x8941068185025a 0x8ec095873904aa 0x88c05a85a8801f 0x98a01ec12b04aa)) (q (w 0x6f43ef44fb89f6 0x6f40a381a08b53 0xa0c14380f08e73 0xfd43118292850f) (w 0x229609f88128fbf 0xe6a051c0a10145 0xbe417b48a789fe 0x22a60b181a485ef))) (q (q (w 0x1a7612e842b0d39 0x118a450c4711141 0x22b60e888ab8602 0xa4a457c1af032d) (w 0x142a458c44902ca 0x1dca459c12f00c6 0x5cc2c648b58f86 0x220b9c5650a16)) (q (w 0x229a45bc07103a2 0x181630283c3057a 0x952444c37f1111 0xadc26d48a78d96) (w 0x11f4453856a89b7 0xe8c1bf8561047a 0x18c43418772914f 0xadc15e86148d07))))) (q (q (q (q (w 0x1404e865a8ee7 0x22e61f987048cb7 0x1362453c8a70ad9 0x224c28f44d9813a) (w 0x229c1b183650ad6 0xdfc1d485609177 0x22fe45388bd868a 0xb642b348bb9176)) (q (w 0x14a4299868e9183 0xd8c1b2835b0b12 0xd6e45f88bb114e 0xd962b087a50751) (w 0x1d02294c8850ac1 0x692112c2250352 0x34c4054589837e 0x229e1d180150e83))) (q (q (w 0x22ee05480cd01d9 0x3c09580910445 0x15ac29680fd0476 0x205402b8008801f) (w 0x4cc45d876b0112 0x142c00a8031037e 0xb6416d87a50ace 0x86c1d583a905a2)) (q (w 0x3c36983a30ac2 0x1b7202bc35b06fe 0xe8c2b046dd884e 0x1c7612e871c902b) (w 0x185245fc20d0965 0x1b72429c42710a6 0xb642858567037e 0xd941d5801505b6)))) (q (q (q (w 0xe641cb8263074e 0xd6c1bf8815001e 0x15e1ad871700ae 0xd921cbc73b04b1) (w 0xebc00783990b3a 0x3e02b835b06fe 0x22f21adc7730c41 0x3e02b800f06c6)) (q (w 0x95202bc6870ac1 0xe8c1cf43638e76 0xe7e03685f886cb 0xe3c1c983e904c5) (w 0x17e6083872887d3 0x1e8a1cbc1a9072d 0x1a5c06a800902ee 0x73c0aa873103fe))) (q (q (w 0x1a1e0ab874e8c43 0x89c004830108c1 0x17c40a5875f009a 0x1582394c5c70bf2) (w 0x8d41f3474f9112 0x1a1c2e387290bf2 0x153c2b0874f037e 0xd94007837f0746)) (q (w 0x18c42c5868287cf 0x13de2dc84f68c63 0x1a0e0ac80d70c39 0x16cc3878051105d) (w 0xb4c0f085a28e53 0xeac0d5834f06a6 0x15ac2a085ff0752 0x1ca411a847c8357))))))) (q (q (q (q (q (q (w 0x153c2b581ab0d06 0xfa42b086310a6a 0xd94007837f0ada 0x1dcc1cd41ab87ce) (w 0x6ac1e284ff0746 0x30406280008357 0x1b40328783025a 0x17e2032c111028a)) (q (w 0x1a2a0a2c107105e 0x184c0f443a98dae 0x53c19f861c87cf 0x52c43443e98b6e) (w 0x9cc0ab83dc88fb 0x13fe20c867082af 0x18c62a487850a49 0x6ac1bf83a30a51))) (q (q (w 0x19c619f83a08357 0x9540d482350f31 0x205610485ff0e9f 0x20be15e82b10ba5) (w 0x58403788b50891 0x6840d181490012 0x1a242ba4869837a 0x152434485429113)) (q (w 0xc4418e85b6916b 0x230e2bc83e6917b 0x22f423c86710b6d 0x231634485548ce3) (w 0x231e2bd839f0a91 0xd74464c31d0c35 0x6bc0f448cb8736 0x136c10987ee83d3)))) (q (q (q (w 0x21a60bc886889b7 0x21a400a86650a3d 0xc7423081c303a6 0x15043b9839b0622) (w 0x8241d18561110a 0x3c2a781ab06fe 0x14d2188c56b0a82 0x232c2a7882f00ca)) (q (w 0xd941d186050ac6 0xc442a0800f0356 0x1a2426d856680cb 0xe6c2b0837f0ce2) (w 0x153c03288bd0746 0x18c2834065801e 0xc46007854e8357 0x16e218ec6b30db9))) (q (q (w 0xfac37a4365809a 0x158410482590352 0x14a41d1837f0ad6 0xe6e2a083a306fe) (w 0xe7415b871d09f5 0x1941cd83c50dca 0xdfc1d185290746 0xa7c0df88328737)) (q (w 0x109c30a85d30f86 0x124027807e89b7 0x104409d816d053e 0x70411380150f52) (w 0xe743e188a109b6 0x109c3b986150f7e 0x96203fc0650e3a 0x5e440a44db8e9e))))) (q (q (q (q (w 0x1a444445d38ad6 0xdfc2e985350ace 0xc441bf807f116a 0x14fa034c3a30736) (w 0xfd40de844905a2 0xe54369852906fe 0x1fe1bf806900ca 0xe6e2a087850a3d)) (q (w 0x1fc294c535002a 0x1a60328069072a 0x232203fc0710395 0x112c40741cb862e) (w 0x221c2b0444b87e6 0x203c0b181690112 0x11741e2813b07de 0xafc225861b0662))) (q (q (w 0x1dc41ce84a5056e 0xe8c236837f0396 0x72c1b5861a8397 0x72e032806908da) (w 0x89c30d83310b89 0xe7425282b10822 0x1a541d1846d0ee2 0x1a423683110396)) (q (w 0x11b41fb41cb80ca 0x19403481cb0da6 0x1c3c27785b280d3 0x72e45686430be2) (w 0xade38780510b65 0x73c2e684a307d1 0x1ad406a8108857f 0x1a0c31082bf09ee)))) (q (q (q (w 0xafc1e281ca857f 0x72e034831100ca 0x16cc15b87310301 0x73c0e5824b0e52) (w 0x72e03480650622 0xdfc38e88531189 0xe8c2a881cb00ca 0x116c1a142bf801e)) (q (w 0x83c28d80d30fce 0xd6c36d86990402 0x1a40328427063a 0x1b4c462800f0aae) (w 0xe8c2a882bf0732 0x72c032800f06fe 0x5f431483a0801f 0xe7415e82b10822))) (q (q (w 0xac61d18069117a 0x1ca406b814d0c39 0x72c00782b10496 0x7ea007c06900ca) (w 0x16dc10984cf061e 0x3c188846d039e 0x22007c06500d2 0x1960ff873101aa)) (q (w 0x7dc004801b034d 0x6c3fe4069839a 0x72e397836081ab 0x14d20fdc8a90a69) (w 0x943fc42b18346 0x11b41f88714857b 0xc3e237861a857f 0x137a188c1610341)))))) (q (q (q (q (q (w 0x1e9a18ec35106aa 0x9d21a8c47302c6 0x17441e443558046 0xd6e3b681630cf6) (w 0x12e21b5c0b70971 0xb2c41483998086 0x58c428439d8756 0xc64216835c87d3)) (q (w 0xfcc10988b9088a 0x104009818687e3 0x4b40cb8195011e 0x96412b81df025e) (w 0x38c046812a8027 0x18d41dd408d816e 0x7f20cac139030f 0x5e40a381f900d2))) (q (q (w 0x77e0e687fe80d3 0x7ee02f806d03f5 0x112e02f806d10c1 0x90a239c3f30dd9) (w 0xd44249437186e2 0x72a1a8c3f3091a 0x72e1a883af076a 0x97413082e109f5)) (q (w 0x128e42b85be86a3 0x186a252c2651105 0x13be23984cf876a 0x14f227bc5ff0a2d) (w 0x13ee2a38553102e 0x1a6229fc63d0a9d 0x1f2a157c40d055e 0xa041ea45478426)))) (q (q (q (w 0x41435143d58cfe 0x16fe41a87cc8b6f 0x12441d7872b06c1 0x17160a1886c8923) (w 0x1d7a2e8c06d0261 0x1d1c0ca45d3837a 0x21404382c10062 0x7ee0fd812e810b)) (q (w 0x1b400945f182ba 0x188600f82748c0b 0x19e21bdc01506f5 0x5e43cb436786ce) (w 0x19c60c881ee8c7b 0x19ee0a587d30ebd 0x4a341c2350f0d 0x24425a4695835e))) (q (q (w 0x9540f581ef048a 0x136a048c259036a 0xf8421041b582f2 0xf64140862083d7) (w 0xfac0a585ad034a 0x210c11a86b6848b 0x601c800087b3 0x188201cc4eb0891)) (q (w 0x1f742ec81a50c5e 0x1ad64478130896b 0x65c0cc81b109c5 0x6240f185f28333) (w 0x96404680e3001a 0x22fa006c12f01ca 0x23612b82550366 0x2152071c3c30d51))))) (q (q (q (q (w 0x5dc40480e58402 0x51c07241b1828e 0xaa421240e59012 0x100c24a845103ca) (w 0x1f041df825507fe 0x1dd412c857b0366 0x5c40bc857f0792 0x22a4038851301ca)) (q (w 0x73400481c30b06 0x161440482010362 0x202410981470c3a 0x952072c14703fe) (w 0x6c601d800d801a 0x1920f1c12f0256 0x17c2af819f02ee 0x2d40f1812f069a))) (q (q (w 0x3940f981f50402 0x844292858502c6 0x198411940658426 0x6820cfc0e5016a) (w 0x8d40cf81f70d6e 0x198411841f581ca 0x7d607280b503ea 0x55439a83c50c55)) (q (w 0x10960bb81790d2e 0x157c1a6820f03c5 0x33c06b81e38a4a 0x161405a81f90ece) (w 0x7d4072806502ee 0x32c40181e289c7 0x2d427181530012 0x39403281770b0a)))) (q (q (q (w 0xd1430841e383ea 0x7d613483bf0cb2 0x1fec21281df0011 0x1e7a212c06501ca) (w 0x7d42bd81550ef2 0x78c03280e5016a 0x10942c183c9064a 0x394314855f0afe)) (q (w 0x77c06a800883eb 0x3560fa80e502f2 0xf1c400877d0afd 0x70c2c180d50af6) (w 0x19434b846503f2 0x1c1c19d847c83bf 0x123c0b3889e83eb 0x39405a81f503be))) (q (q (w 0x1940f180d502ee 0x3540bb819e80cb 0x19603280e503ee 0x2206ac88f0659) (w 0x1322072c04d10b6 0x73407281a90d7a 0x145a0cfc14703f2 0x96410784510de6)) (q (w 0x176c288850f077e 0x16bc01180690a02 0x6a40b3819f0012 0x70c0e6851501ca) (w 0x51c0fc869703fa 0x12dc0c6846880d3 0xffc22882550532 0xefc0978403016e))))))))) (q (q (q (q (q (q (q (q (w 0xd6c0e185150a1e 0x2c3dd81ff0c3a 0x144402f85170a02 0x1c0c25880da8017) (w 0x5e400580091146 0x58c454817102ee 0x80410887a30426 0xbf2005c14700d2)) (q (w 0x1a6196832f0612 0x13ca05bc60d0dc5 0x36e0bc81a302b6 0x1bc3af83c70f65) (w 0x39606d81790376 0x1f6078807d01dd 0x6361b78375097d 0x2d4439864b0015))) (q (q (w 0x12ec0f9884d0f62 0x7362f482ae833f 0x77e2b4877d0ac9 0x67c0bb81f7034d) (w 0x1e4429a80b50cae 0x78e1a083dc833f 0x15ca0fac29d0821 0x1e5a17ec8650f12)) (q (w 0x6bc3b0430982fa 0xd6e3d283ac8677 0x1a5a201c52f0a69 0xb741664425829e) (w 0x123e10a85c288d3 0x7f2271c1470ed5 0x7418f419f833e 0xc7e42b87a6803b)))) (q (q (q (w 0x23c06381130001 0x18ec031864b00f6 0x1ee0cf81f88003 0x1ea089c2d909d9) (w 0x145a0cfc14d0426 0x16d429a44ed80c6 0x1446236845c8a03 0x632052c0a50cb5)) (q (w 0x97c3ef418d86ee 0x35619280d48a2b 0x68a122c1bd0489 0xbac28a452f82f2) (w 0x145609c884885d7 0xfe2042c1330109 0x6a43c0457f84ba 0x170e3a1880e8b07))) (q (q (w 0x135616684d50ab5 0x159c2edc83f0ac5 0x153a2f4c55b0a16 0x1dfc2af40fd81fa) (w 0x1b426a455f8af6 0x1846406854e8be7 0x195e3d985fd01b5 0x1e8a32dc3eb0ead)) (q (w 0x98a330c445080e 0x13421685b91142 0x1ebc13782730ed6 0x6f42ec814b088a) (w 0xabc30a45d987d6 0xb4444146d38852 0x166c0ad82650b5a 0x196c29a83eb0f42))))) (q (q (q (q (w 0x196e03687608b37 0x1a64372859b0865 0x1b94219459b84c2 0xd0a219c2610d32) (w 0x1b6e00182770f22 0x1b6c0bf46dd8d52 0xd0a36dc18f0dba 0x240f986dd803e)) (q (w 0x51c2d481a50f7a 0x73c36d8535037a 0xc4c2cd80a505fe 0x10ce219874d04be) (w 0x1b6e28f80bb0a81 0x1bb635480530461 0x10cc3b486570a51 0x97c1d1859b014a))) (q (q (w 0x10ce17f83130e9a 0x147c2b585fb0a81 0x148433685748b37 0x166e2cd866d8a86) (w 0x7c01288a901e1 0x1bce06883430032 0x5dc264815b0f31 0x15ac43585408deb)) (q (w 0x1bcc13b8343016a 0x166c1d181c3002a 0x11941d187210386 0xc4c17f845d0642) (w 0x1682381c74d04be 0x16862b5851f0f4a 0x7c01280030ea9 0x54069834304ee)))) (q (q (q (w 0x1c0c0e785610b42 0x1c843a6825f0746 0xbfc22e84650626 0x12f625e85a18866) (w 0x1d54039816b00f9 0x1c04e814b07ae 0x540ab84bd0ed2 0xc841d183130e9a)) (q (w 0x168421982ff08ba 0x42c022812680fb 0x93c0904045821e 0x147c449854e8217) (w 0x1b9403e856b0ada 0x52c264407d8e42 0x1b1c2ec8566897b 0x15942b684bd046a))) (q (q (w 0x117423281570b72 0x1f42d0843305fe 0x166a0abc6e50626 0x1f40e78157002a) (w 0x1c8422e81c308ca 0x1f61d182ff0626 0x59c1b241578752 0xf5a17fc14b0eae)) (q (w 0xd9621683eb0c02 0xd5c10586e30a91 0x82c3c2854a8417 0x147c105856a86af) (w 0x191c19e845d08ca 0xd94131420b839e 0x55c03e820b0db2 0xbfc00a41578bc6)))))) (q (q (q (q (q (w 0x19ea0abc3a302ae 0xe8c004801502ee 0x19ac2ba420b83a6 0x82c29080bb0bc6) (w 0x70c1d181570a86 0x1c7c1184157839e 0x9cc0a883dc8417 0xa84161415782ae)) (q (w 0xbfe36b84628543 0x106c2d1415782ae 0x12043228205069e 0x15ac2a085670906) (w 0x7540a783dc840b 0x55c17f833d0602 0x53c0f181fc86cb 0xd5c28f41e3843e))) (q (q (w 0x60c33d85350cda 0x154405b855486af 0x8d42ea81710442 0xd5c41883eb095a) (w 0x70c1f5816d01e2 0x5ac1eb846d08ca 0xe8c1eb83dd066e 0x27404c8007001e)) (q (w 0xbfc0ab81e30ed2 0x180204ec36508ba 0x1b64131842d07d6 0x5fc0718356816f) (w 0x27405b814b002a 0x70c03e83a308da 0x1da4003845d08ca 0xbfc0ab836503c6)))) (q (q (q (w 0x2742f1868a813b 0x150a04ec07d06ca 0x1a6205bc56f073e 0x4ba071c0591042) (w 0xe6c29a41578db6 0xbfe1d1852883c7 0xe8c2b386bb0ac1 0x1a9c45580b286af)) (q (w 0x1c6c02f835686cb 0x10321abc3df05fe 0xeb215ac2c1056a 0xd142b0839b9182) (w 0x118a1cfc3a30926 0xeaa1d4c301014a 0x43c092841b870a 0x97415a83a90162))) (q (q (w 0x93c2b088c10d7e 0x5ec1cf848b042e 0x1f4007863d0f2e 0xe7e34083a3013a) (w 0x5c410085b5118d 0x49408143a98f2e 0x74c113822b0162 0xd1419884630cce)) (q (w 0xad405b83a90926 0x3c3cb86bf02e2 0xe8c00a809d00fa 0x40e1ab839f0a6a) (w 0xad409283850d25 0x8ac05880b70d7e 0x1a7c00a853502e2 0xc04184863d0d52))))) (q (q (q (q (w 0x1e7423c868b04da 0x27403e800f0206 0x67c23c41038746 0xc241abc6430012) (w 0x49409d88c28613 0x93c15a80530bfa 0x3c0e686bf02fe 0xe8c00a80b10a6a)) (q (w 0x1f408188ad0612 0x21d2184c79702e2 0x14fc30880b500be 0xe7e184863d0206) (w 0x4921d4c053021d 0xe7c085813f01c6 0x1f400783a30162 0x18f412788ad0752))) (q (q (w 0xc243a081030612 0x22b41ab40e38206 0x1a7c409841a8207 0xb44013833f08c6) (w 0xa4c0ae8075027e 0x9c424980b705d6 0x2c4131835d005a 0x5404e800f000a)) (q (w 0x40c0b885350746 0xfcc03e86a902fe 0x118a016c0e30da6 0x1c3203ac30103a6) (w 0x9c419880b705d6 0x2401682630d16 0x5fc0b8810300ea 0x1b4c04e807d0d52)))) (q (q (q (w 0x38c29a83a3002a 0x93c09287f6805b 0x3c0be8047016f 0x1c05880530a6a) (w 0x1f401683a3002a 0x3c32880b68207 0x1c05880530a6a 0x12403e83a3002a)) (q (w 0x2de0168103082a 0xcf403688791161 0x98c1fa85350662 0xa5407186d300fa) (w 0x16ea081c103082a 0xd74249834302c6 0x2dc06c81030d16 0xc003826307ea))) (q (q (w 0x1f41d18015005a 0xb607186d3013a 0x14448811d0835 0x694039805b027e) (w 0xb44275856102f6 0x9e412787a302ba 0xfd42f383710926 0xe8c136826308f2)) (q (w 0xb432b81bd00fa 0x158205bc0e30da6 0x2410880710e1a 0x22b41d183f10f7a) (w 0x2dc0a381a50b52 0xb6071802d037a 0x84c45c815b0f91 0x56c33a40b78fb2))))))) (q (q (q (q (q (q (w 0x17ac0b5886681c7 0x2dc345833f01c6 0x7f427184ba816f 0x159a081c02d0d2e) (w 0x138c29a810b8b6a 0x5fe10082130fd6 0x14d403688af0acd 0xb405b8143028e)) (q (w 0x59c08141d380fa 0x118c34581f30926 0x74c03e8339067e 0x38c0bf81fc8207) (w 0x1f405b81d30206 0x8d444640b7805a 0x43e025810e8207 0x5fe2b181eb0acd))) (q (q (w 0x74e1e6827b0981 0x1ca0f5c3ad0ac1 0x22aa0f9c005000e 0x17e2138c0b10132) (w 0xe72184c119022e 0x23c13d856304d6 0x18ec32584d1059a 0x15b42c3850b00c6)) (q (w 0xe8c04e856104d7 0x684038853686af 0xe760c781bb034a 0x69402680710011) (w 0xe8c00a839f8376 0x78a1abc07506ae 0x2dc1ab8075073e 0x14d2135c09d04d6)))) (q (q (q (w 0x192c3c1850d073a 0x9ac2a185210176 0x1d405b83a306ae 0x4343b185ca84d7) (w 0x150c0a1844d0122 0x5742f585730746 0xe8c2bb816102b6 0x81c26043578436)) (q (w 0x1c241f1809102fe 0x158c2a086e305b2 0x15942b683810706 0x56c2f585670d12) (w 0x50c10d844d02c2 0x274192826b06ae 0x158a048c0b7005a 0x90411f85a305be))) (q (q (w 0xe0c20c86c70a9e 0x15b434485650702 0x8f4363417f8ace 0x15dc2b885510ae6) (w 0x13ea0bfc3a302fe 0x6a40de853500da 0x119423c817f0fb2 0xb405b809104da)) (q (w 0x7ca016c09d00fa 0x6f40d183110072 0x24600381830073 0xc2c41b82970989) (w 0x22cc20080b785ae 0x13ac20b83ab075a 0x584224844505a2 0x5c40c18037009a))))) (q (q (q (q (w 0x2dc165417f837a 0xb4445983ab075a 0x17c224803700de 0x68c18881490012) (w 0x6f4048817f0342 0x15ac2fd851f002a 0x15841d185650a82 0x9b4236807d0746)) (q (w 0xd6c2b04091805a 0xb440bfc015016f 0xb4405b4183888e 0x5413183f50892) (w 0x1f42718183085a 0x21fa0c1c02d0746 0x24211fc26309d6 0x1af43eb42418306))) (q (q (w 0x4fc03682710c22 0x6f40e080d30a6a 0xb403e800f01c6 0x24412081a90746) (w 0x11b41fb87148123 0xb403e800f0122 0xafc07181828123 0x11741368331067e)) (q (w 0x1f4007809108ca 0x1a3c2924091805a 0x138a069c7870b0a 0x34e06985350d6e) (w 0x196c0c1c1af0acd 0x90607184e30a6a 0x6ec09f87d70a7d 0x2d43c1853509c6)))) (q (q (q (w 0x3c06982350482 0x9c41d18091005a 0x201a069c07d114e 0x34c288813f8662) (w 0x164c24140d3805a 0x15842b3856b090a 0x27423282418e76 0xe8c016826d08da)) (q (w 0x1cca135c0d30122 0xafe2b985750b1e 0x10ec0c582050845 0x81634482d90c8a) (w 0xb342be819103a5 0xab4102827b05ae 0xc2c16c86450876 0x15aa0c8c6890dc6))) (q (q (w 0x646371819108fe 0x74e2a482090b09 0x1fcc2b141918322 0x644102c5670ad6) (w 0xc9413580df057e 0x11b404e8465092a 0xe8c01680d304da 0xd3c08940918122)) (q (w 0x8242a286e306a6 0x1254102856b03a6 0xb4136846507f6 0xe8c15f809d0122) (w 0x34e1368465013a 0x159a089c6d30d89 0x164437141918ce6 0x83c31f42058af6)))))) (q (q (q (q (q (w 0x15840c8820484d7 0x81643a85348323 0x105c45381910ad5 0x6461d181130d32) (w 0xdf422c86dd10e9 0x24453873101ae 0x129c20687ab053a 0x22b40c8825d0856)) (q (w 0x1f400783a301a6 0xb40488113013a 0x144409f841281a7 0x246016809101a6) (w 0x11b428883310c35 0xbc09e40d3805a 0x543d180f101de 0x92c11380b306c6))) (q (q (w 0x117c32184ab046a 0xb403e800f0746 0xcfc069809100ea 0x12c40e86c08167) (w 0x4f206bc2330212 0xac01380ed00e2 0x35c0bb80090292 0x24403a807d06ca)) (q (w 0x2cc22c833d067e 0x9a06bc3a3002a 0x52401580f70f16 0x35c1258145045e) (w 0x5419e833f005a 0x2cc22c80910746 0x3be39d84b081af 0x34c04880750b02)))) (q (q (q (w 0x64636d812a827f 0x10b413182eb1149 0x8bc07b8190853b 0xb406b813f0496) (w 0x21bc05984590122 0x24419f80b308b2 0x13ac14082f08167 0x35e2228449085a)) (q (w 0x4fe45480150431 0x89c10c87a30029 0x5f43764191895a 0xc13b825d085e) (w 0x16e400f813e85bf 0x1f41d180d705be 0x18ac23180d3013a 0x117401684a10122))) (q (q (w 0x18ac0688218827f 0x4fc1a180d30122 0xbae04880750012 0xc264801501b1) (w 0x128409f834305d6 0x58c0ae816b0322 0x1d4016800f0746 0x18ac22e846301a6)) (q (w 0x25209fc0910166 0x92c0dd8165027a 0xbae00a84c9009a 0xcf623185b90121) (w 0x68c04a806f0279 0x1bd40ad815f0496 0x34419e817705d6 0xb403e83a3002a))))) (q (q (q (q (w 0x34609f80910166 0x1f8c14e857f085d 0x149214ec1810462 0x44c2da85490cca) (w 0x14d425884ad053a 0xe8c0d2816f0e76 0x118c0e1802d001e 0xd0409f809d01a6)) (q (w 0x84001807d04e2 0x34406c80170036 0x24403a80b30c56 0x3440698396802f) (w 0x2cc00b80910c56 0x7c3598824802f 0x1cec25682df0b72 0x98c1fa80d681a3))) (q (q (w 0x34406bc42d037a 0x3c1d180ef095a 0x2443158463005a 0x5c1a1809d01a6) (w 0x1462068c07d0166 0x152a06cc5230c1e 0x1cec06c86650bea 0x34406cc5350cda)) (q (w 0x119423181c30746 0x34c048862b08ba 0x1612068c0b3013a 0x219421c85490bfe) (w 0x6940d481bb057e 0xb7c2dc8025003e 0x3c256841701ae 0x5404e862b08ca)))) (q (q (q (w 0x5c1a183a301a2 0x34c059846308ba 0x9603e802d0122 0xd9414386f304ed) (w 0x34400a80250496 0x117409f80170686 0x27403e83a30166 0x1d2a00bc091005a)) (q (w 0x6840d1815f00de 0x5940dd874a804b 0x940a4833c8167 0xd9419c80b30342) (w 0x644113807d0496 0x118c315845d0942 0x24406980170662 0x541d1800f005a))) (q (q (w 0x34c1d1823506c6 0x5c19880910c56 0x2ce37a8108804b 0x1612068c3310679) (w 0x80424285750dc6 0x1c4216813d01d6 0xac0a480270b3a 0xce41a283a301a2)) (q (w 0x12b40698465066e 0x11741b2800f005a 0x2cc118817700fa 0x9403a80170662) (w 0x66c10540718122 0x3a4092407580be 0x1d43cc816f0456 0x167421682c107f2)))))))) (q (q (q (q (q (q (q (w 0x3440158149004e 0x2741b48071020e 0x118c19b833901a6 0x9425680170662) (w 0x9e048800f005a 0x97421781bd0bcd 0xe8c32b802706fa 0x5c069809100fa)) (q (w 0x3c0168025095a 0x9400a80d8804b 0x117431581c308ca 0xe8c00b833108c6) (w 0x5e0698091013a 0x96198835f0d59 0x9e2b284ff0acd 0x21cc31488b703fd))) (q (q (w 0x13f413b402d828e 0xd0c148837c80e3 0x1c61d1821900e2 0x1c4054871f014d) (w 0x6ec0d2805f00fe 0x93422b8471099a 0x17c2568685094e 0x6840d28179080e)) (q (w 0xc0401683c3001e 0x20cc00b807f0012 0x33444e40718376 0x90203ec61100eb) (w 0x68a048c73b0c06 0x93402f84ad080e 0xe8c048807500fa 0x57c03f8009001e)))) (q (q (q (w 0x5840ae880f0f52 0xb400b83c300e2 0x1c4a038c1bb1066 0x14bc0bc805f0e3e) (w 0x20cc03f800900e2 0x1f8430840718376 0x171c389407d84a2 0x1642ce409182f2)) (q (w 0xbc099875b1176 0x1f4048824f02ae 0x1fc004802d001e 0x1f603881bb1066) (w 0x1a342e587a50dc5 0x5741d180750ac2 0x15c1a1407582be 0xe8c1c2825d04ee))) (q (q (w 0xd0c14082ee80af 0x15c02e859d0106 0x1d43d6813b019a 0x1f402f81a502be) (w 0x2418083c30746 0x6ec419801700fe 0xc4202bc56700e2 0x1d62238449080e)) (q (w 0x16f4066846f0e75 0x15b42a783430646 0xc0400783ad068a 0x9dc1d185610156) (w 0x1fc0dd823f04be 0x26c39e85610836 0xc041d180a50686 0x97c13b80710012))))) (q (q (q (q (w 0x8fc03a82d100fe 0x5c1e18057048e 0xb60dd8833005a 0xb44016834503d5) (w 0x5c1d1805700ea 0xfdc37f402d8376 0x3c23686850c9a 0x6dc43d825480af)) (q (w 0x74c12a407184ae 0x1c6255823500e2 0x159c2b581b70bfd 0x21ec3f9407d8a82) (w 0x1f428b850f0a26 0x15c03884650786 0x1c60168017001e 0x211c11a871f0ea1))) (q (q (w 0x18c0db86cd0a9e 0x1c42b685670a16 0x59c23d4071805a 0x51c109854703f2) (w 0x147c135856a80fb 0x24600b83c30ac6 0xbf404885950759 0x229c2b0807d0746)) (q (w 0xe8c016801700e2 0x1ef420386d480e3 0x1f60de81470e72 0x15b410485bd0a9d) (w 0xd0c2d885410ad6 0x24600783ad068a 0x1eec00f856102f2 0x1340d2840b00e6)))) (q (q (q (w 0x7c204ec3a30342 0x70c22d8343016a 0x118419f8090814b 0x15842a080a50e7a) (w 0xe417886c10512 0x11e420384050852 0x5243d484450b76 0x1f0c04e814302c2)) (q (w 0x1c40de807d00ea 0xe8c01680170786 0x15c3308318805b 0xe60de801707e6) (w 0x1d401c82d10059 0xb600b8071037a 0x104201cc3a302fe 0x10a422185ab0e6e))) (q (q (w 0x58c249806d06ba 0x15e32683f30352 0xa0422a84cd0685 0x1b41ae82630c36) (w 0x15c22484450852 0xfcc0168535002e 0x38a01cc0390c9a 0x5ac25440578f22)) (q (w 0x14d402b844902c2 0xe601c82d1005a 0xe41d1802d0a51 0x1b40c180128073) (w 0xb601c802d0a6a 0x9e2b080270ad9 0x1b0c3d740398d86 0x138c29a82010072)))))) (q (q (q (q (q (w 0x7fc30e81fd08ae 0xf140a7800f01c6 0xe61d18017005a 0x115c01381030955) (w 0x5ac02681f90a6a 0x18a41ed83eb02ce 0xe8c0a780390682 0x5c01683c5001e)) (q (w 0xe60c781e3004f 0xfbc23e83370925 0x7b410e860c80af 0x2ec1d682550256) (w 0x147c2b082d9040e 0x22542a440718ace 0x1c42a585430a32 0xe429a87c700ae))) (q (q (w 0x5c01683c50746 0x13dc2824039804e 0x18c0d281a90376 0x1a441c5407180be) (w 0x9541858353047a 0x15ac1d582090dc6 0x15042b285671182 0x1844088854f0ac2)) (q (w 0x1f1c0a5805700e2 0xef41d18039002a 0x9c00b802d078a 0x43437785748073) (w 0xd0c1a280250736 0x240b7830107a2 0xe8c343802f104e 0x208c01c8027001e)))) (q (q (q (w 0xb41e2814b009a 0x4f418d400f802e 0x15cc265850c804b 0x8ba03ac2fd075a) (w 0x3c408b845b0232 0x1d41a287d50686 0x1e6c01583df004a 0x3c03981f304e6)) (q (w 0xe8c02681a51046 0xb41e2814b0072 0xc2409e400f802e 0xd0419b80f301e2) (w 0x5940dd83db0f36 0xe41d1800f02ce 0x5c01683c50296 0xe8c17e80b6801f))) (q (q (w 0x12c40a24025801e 0x8d438f822e8057 0x69402f807584aa 0x52c01c81bb104e) (w 0x1cec00b802d078a 0x3e0128027001e 0x1e6c02f85b900e9 0x58c0b588a9009a)) (q (w 0x52c01c800f0402 0x3e00b802d078a 0xfbc2eb871f10b9 0x52c02b88a900be) (w 0xcdc30d84570072 0x3c01683c508fa 0x15c100802b002e 0x3c1f7879b0072))))) (q (q (q (q (w 0x5c01683c50296 0x14d434a8630801f 0xe8c013800f002a 0x3e007853500da) (w 0x9c00785d905fd 0x3e0168017078a 0x1f1200bc05f01b5 0x1562012c3c50fba)) (q (w 0x9e299852b0492 0x142a015c0450241 0x162c396402d835a 0xd842494039862e) (w 0x1360de8278808b 0x127c0f0818b0965 0x61437b405784ae 0x10611182210082))) (q (q (w 0x1d615b81810b65 0x1f612587fb0e51 0x12b2048c1bd0f95 0x1e8c04482290fca) (w 0x3b407583af076a 0xbc082809b012e 0x1641504097800e 0x85441d409d85c6)) (q (w 0x9a41df8662814b 0x18c39285e8814f 0x186c0e585150a16 0x412b40ab8746) (w 0x2d418a888e8003 0xe8c1d783b3025e 0x25205bc0630167 0x21c0d482590402)))) (q (q (q (w 0x142c01880b300be 0xe341ca85c9016e 0xc61d783b30762 0x21a04ac5970b01) (w 0x18c28586230376 0x1e0c29a812f00be 0xe8c2ad851f017a 0xecc1d88391071a)) (q (w 0x2f428f40318062 0x2542d285808167 0x20341128256812b 0x3f4427852d0476) (w 0xf2c2b540b78a9e 0x1b415840bb8ac6 0x1ee40ca40cd80be 0x34e176819481a3))) (q (q (w 0x4ac064863b0a09 0x366216831e81af 0x1eac075c14b0b7d 0xd8438b40ef8786) (w 0x142c02f887281e3 0x40e325812f0a6a 0xe8c2ad854110e2 0x41e4398534820b)) (q (w 0xe8c2ad80bd0209 0x42602f8204820b 0x15aa082c1050a3d 0x4362fb851f0c32) (w 0x13e436482a304b5 0xc341ed846b07d6 0xcbc195826504f6 0x9b423083c505ea))))))) (q (q (q (q (q (q (w 0x7140a1810d08ca 0x17dc0f681ef0386 0x1fc422681e7092a 0xfbc13285c2821b) (w 0x9b41a283c5065a 0x79c086846d0c36 0x10ac078410d8fe2 0x15f2078c0310d0a)) (q (w 0x149a088c659090a 0x1fcc2924117903e 0x44408b834d0aba 0x12b407782350bee) (w 0xd4434e842b08ca 0xe8c078855b0fe2 0x1fcc29141118062 0x156c2b586190a4a))) (q (q (w 0x1a6c25141178746 0xd343774119884e 0x14941e58522824b 0x119413683bd024a) (w 0x44408c85f7022e 0x79c08680f10ad6 0xe8c2ad81050062 0x20c40a5878e81e3)) (q (w 0x3c41e180ef04da 0x1fc40f38031021a 0x3c61d1855b020a 0x4360f681c70ad1) (w 0x147a088c4d30775 0x1fc40868117840e 0x3c408283a30ab6 0x4bc338825881e3)))) (q (q (q (w 0x141a086c207020b 0x14d402f806310e6 0x43429e8783025e 0x3c41d1851b0a9a) (w 0x16c01780ec81e3 0x48409380070136 0x181c13080ad0056 0x164068402b88ea)) (q (w 0x4d401881270fae 0x96204dc0b701e2 0x101c3d185350c26 0x118c15c87b9085e) (w 0x3a40ea87b70776 0x5ac3d3809b0152 0x3c409a821102c6 0x12ac23884ad016e))) (q (q (w 0x4d401582010062 0xc425580b701e2 0x14ec35083da8137 0x9d40cb83e70286) (w 0xeec09183451122 0x184c12e82b90582 0x119409a83a3085e 0x61a074c06d031e)) (q (w 0x12b4074842d05ce 0x3c409a84ab08e2 0x48a074c0b70062 0xdd413a82c11122) (w 0x6f41dd83db085e 0x52c3b584d302ce 0x4d41d180e90a6a 0xc425680b701e2))))) (q (q (q (q (w 0xf0c08a876881d3 0x2a43db83a301d2 0x2dc07881350fae 0x3a601884ab08e2) (w 0x202c27180e70221 0x7f40a18198821b 0x3c431a80e7085a 0xb4426a40e780da)) (q (w 0x14d403680e70776 0x1edc1e28769021a 0x3a423887d70152 0x12ac01583a30136) (w 0x2dc0788135095a 0x11c20a40e78062 0xea4091833500b6 0x3343098196808f))) (q (q (w 0x50c0a3815b0a6a 0x16c09140e983f2 0x3cc06e80031122 0x18d4131803501d2) (w 0x10ac0238457080e 0x2a423880e7084e 0x12ac015809b0fae 0x2dc0788135095a)) (q (w 0x43a01ac3a30062 0xb0404081230eb6 0xd401780d10572 0x12b4255802b08e2) (w 0x2dc07881350062 0x56c31083da8057 0x20404483c502ce 0x98415c82c109ba)))) (q (q (q (w 0x34c217403584ba 0xc41d184a1006a 0x3c401780b7026a 0x20402782c2806b) (w 0x3443dc8059013a 0x4d401880350d36 0xd6078802f016e 0x1eac1de80bb0f29)) (q (w 0x20414a81bb00be 0xb8c07782c30112 0xc41a8842b00b2 0x2dc09a83a30ab6) (w 0x157a023c0f1005e 0xc40ca82d10176 0x1b407883a30ab6 0x19f41de85350232))) (q (q (w 0x5ac22f80dd0f76 0x136404f821102c6 0x2b4076832301ea 0x34431a825f08e2) (w 0xc40178035008e 0xe8c05b80f1026a 0x11e3098256806b 0x142a027c0630bb5)) (q (w 0x18d204dc567108e 0xc41dd8615085a 0x27605b80f1026a 0x12d429a81730a9d) (w 0xb4403184d507aa 0x464285843d0882 0x27417382e10d36 0x8d41d180350136)))))) (q (q (q (w 0x5cc29a40358056 0x223c385880b0226 0x22cc12a80b50402 0xac078854f046a) (w 0x3c406983a3006a 0x26e01a80310e46 0x5ac0ae835507b5 0x97c05680f501da)) (q (w 0x53c0a88844813b 0x27425f862f02ba 0xc40c683bb0746 0x27605b80f1026a) (w 0xa3401787d1097d 0xc8c04f830481a3 0x143a073c0ad01da 0x10d4027851707c2))) (q (q (w 0x128407387b90ace 0x2741e382af082e 0x6341dd82d101a2 0x2dc07881350062) (w 0x156c01a809b0056 0x169c2a0402b8746 0x47a027c0b50192 0x2660ec80a10132)) (q (w 0x13c40c86270659 0xb041dd83450132 0x11d436886c90572 0x2dc07881350062) (w 0xf241d1855b0136 0x27c0350056 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,391857151939051537),(5,842273747377455120),(6,396347555212083210),(7,1990871),(8,12027736550504988753992),(9,3221610510),(10,15033811097),(11,129205167054863),(14,1094477526070321287),(18,1053967119858139311),(19,138550948626493),(21,1139547060939006138),(22,9664077871),(24,16980386013),(26,1139547061475877050),(28,1085495068377948360),(30,100609340956698),(32,32038748094817486948933678),(34,1121523865665241272),(35,131951059501103),(38,136905372598447),(39,1139547060267811002),(41,129207784136843),(43,213313645150268),(50,1080966727188471920),(52,12470512452018630737938),(56,1116992774891421711),(58,8966171565502290649262),(59,8929066404873044705419),(61,102816686727334),(62,9335146978823170875549),(63,11745239175),(66,586851588373261827712784408718),(70,213313376452625),(72,132503500677295),(73,34456525915544701768908806),(74,846779546565230748),(75,42041399371901559992304639870007140497),(77,1139547061341659322),(81,133605830647955),(82,1121530462734835865),(83,4464630041924447559767),(85,9335174021314072215705),(89,10201260055),(91,1523868),(93,1117019159009181783),(95,391843957598109721),(102,11812552719),(105,8892344074404132757649),(106,100061464420422),(107,100065222516762),(108,9335137999114458529968),(109,129205167054990),(113,12282372246),(114,1090000314990715025),(117,127008761364655),(120,139103321931928),(126,12483526683),(127,213858971246598),(129,12281298966),(130,3758546966),(131,100615045890094),(132,100615380647951),(133,16106586159),(139,10201014327),(140,9335147008513407721676),(142,56825417187140972361957516),(160,4612203990662611656750),(186,1013428677374115933),(201,8892267492866079768721),(202,8302025739450220486801),(207,136901748514951),(213,102264245534735),(216,3246879173397098709007),(218,129205167054904),(220,4132304886632685076496),(229,139104932995297),(230,1135039063265132753),(233,1117024661197946937),(235,1089974476467519658),(239,1089999760469581874),(244,7583686698),(249,9866182799),(250,1062978718434410635),(253,12416499734),(271,15503999161),(289,136905372663961),(290,1085494518957654191),(316,136905372598448),(327,1094503917571219657),(341,6241755206),(343,129758144512209),(345,129207784546474),(346,129207784546445),(350,109413756493959),(362,68727060889677),(363,8120967241),(370,7969822202790015082646),(379,34759827421229969580310534),(391,136905506881749),(392,128104917229738),(393,133605831123122),(394,972878135564640406),(396,9298280541963551178928),(398,1837521980254421017),(399,1085491219483164848),(404,56630755123282),(413,824241202764570638),(419,1824024375511933004),(420,83569393999959),(421,309521584107542003045047631924),(424,139104395993293),(432,136904298930380),(435,1121523866068074710),(437,1841985993033465862),(440,136905372565657),(444,1121523314298642585),(445,8265118743802991411374),(460,1842013481092661254),(464,133603213631638),(487,517972787932479526),(489,8597223194669492920498),(490,1044962122311319761),(492,1139543212648358077),(499,131951059394602),(500,1089973376687415471),(513,1135039059170918456),(527,517946396499173398),(528,563012083009781840),(530,1094501715594903735),(536,9298244509318241714317),(549,11812519951),(564,62127104729102),(569,136905574195408),(574,136904701427887),(583,1121523865665069209),(584,9335174031760439386296),(594,13355319343),(599,213856219643910),(602,596757829619418945139095503023),(603,222652312666118),(604,224851335921670),(607,76473708765686172778922184),(609,1486246156517867590),(611,27112407084),(614,1237006),(615,136905574064337),(616,6510280721),(618,126458199146510),(619,8523350641186648252554),(621,102816082640952),(623,224306009833544),(625,1053944579668443311),(630,136349106503695),(631,136905574195425),(633,1058448728514674830),(634,828762948696744074),(640,11677868088),(641,131953073455153),(654,117659959230487),(664,1548473),(668,563012083009585200),(671,12483526678),(675,136901480022191),(700,936836693155233932),(705,96218407903247),(708,1085463728604979342),(710,3154460689),(716,7583760401),(719,544999334170386520),(721,378344154973241388),(723,12282380438),(726,132506654998704),(727,828762948495417479),(730,7583760431),(731,73450582433783175621877915),(732,1094477525801844870),(734,8389091384),(736,1121523864993988761),(738,11207565354),(739,102814874558598),(741,136903694680231),(742,103366643826827),(743,842269349062525062),(744,3154329622),(745,132506654728362),(746,1094504467595583658),(750,1040432130981970062),(751,842269348726947979),(752,842269899086766219),(754,842274297670213779),(756,1080990368768589838),(758,1135039612953501872),(759,126456051392551),(760,1515542),(761,126458199146543),(767,8120623152),(770,393263),(772,517946946456313882),(773,224855966466058),(777,131951059410991),(778,16175169744),(779,9298280542513307254996),(781,16712106200),(782,1094477526070509718),(783,1094477526070542490),(786,9298280542510219985079),(789,1094498968359362743),(790,563016481593032760),(793,1121528813870252208),(794,123709622419609),(795,132505110650929),(796,1085481867526471705),(797,213009),(798,9298240006267967332527),(800,385050),(801,1099011914909311159),(804,133606435250374),(805,180241),(807,5838921754),(809,9298226493270062104711),(810,132506655146167),(811,129207784399023),(812,56630755123222),(814,100616455266454),(815,12282175623),(817,544997684231815238),(820,5838921742),(823,47832514355250),(827,136904768684199),(828,136904701657304),(830,8966176093294126874824),(831,1044962122311319752),(833,12684501039),(835,1040428282691068039),(843,1094477526137757862),(844,129758144512204),(847,851278747542053002),(849,1094498968627724434),(850,101167352135815),(852,129207784259722),(853,5838675985),(855,1053945679448522926),(856,128654538793103),(857,1450040),(858,117659958198286),(860,130299712045136),(866,1139543212648317132),(869,9187451394952519974969),(870,8389091376),(871,66498742345056558871937164),(877,12215058455),(879,76171477315286115515269330),(880,1094504467595583690),(881,7584096344),(883,127005942538390),(884,127008761258150),(885,8929066404872709161106),(886,1058470169864003754),(888,1515580),(892,8929061901822569136274),(893,1515568),(894,136904768684185),(896,1135044011537080521),(898,136904768684215),(903,1094478076094898330),(904,8389599285),(908,1121528813937426640),(909,15637799054),(913,9335169527061703000269),(914,136904701575321),(915,9335169527061636006076),(916,8965964399369407144070),(925,136351656902713),(927,1094503917571096746),(930,213308745850927),(932,222104838873135),(937,1094503917571219669),(938,8633913992245169733770),(940,1094478076094660755),(942,76171292834334579537576138),(943,127005405601962),(944,824241198402494478),(946,1135044011537137876),(950,1040432681274695830),(951,1040450824424702118),(955,62125561430030),(957,66528238821401),(959,56630687957006),(961,385046),(962,3691372569),(963,7583793199),(966,1080963973643952175),(967,1425430),(968,1237039),(969,824255500577259655),(972,846779546095444138),(974,1135043461848514738),(975,1040455773099180166),(977,12416573610),(978,136349643186265),(979,1085495068646342832),(982,53198639723788536736989320),(984,101167351849095),(985,1058470169796796554),(986,76171219011303095710113958),(987,123709286932626),(988,123709286916241),(989,96768768532615),(990,828762948562706598),(995,128655344214191),(997,101167352119471),(999,963886882651439303),(1000,131955691233424),(1005,62129655382033),(1012,8892389116999019921579),(1014,76171477315285562806436023),(1015,1094477526137757873),(1018,224852074258438),(1021,1094477526137757831),(1026,1040432681274720431),(1029,100617059246230),(1031,1139547611231748280),(1032,126451555590243),(1033,66498447197151379519078544),(1036,126449743486998),(1037,56630687907887),(1040,138554573168781),(1041,118207768879242),(1045,1040432681274515591),(1046,837770698042949747),(1050,1040455773099180175),(1052,11879292987),(1053,1121530462734844057),(1054,1085497267669303441),(1056,481918149437308975),(1061,68727060521007),(1064,1089973376754573487),(1068,8120664119),(1070,1135009922381217946),(1071,8523413693229625106566),(1073,9298217461878128607386),(1075,128105454166166),(1078,3154460710),(1080,5838856217),(1081,100617059180686),(1082,100617059221646),(1083,9335174031210079502548),(1085,1116992772810154000),(1086,1116992772810178607),(1088,132502963167313),(1089,5369282607),(1093,12214525975),(1094,16106618927),(1095,14362787863),(1099,136905372655769),(1100,127005875183766),(1101,6936818045460759527558),(1107,14429905049),(1113,1179670),(1120,16106922065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084175,get4 s2084175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x87c04cc5f30a69 0xbcc01780f50f8e 0xdbc05683bb05a2 0xf24027825f04c2) (w 0x4d401883a30056 0x26c01a80b701e2 0xd638d85348057 0x124c26a805f00da)) (q (w 0xeec16882170e4a 0x4d4018802b06ee 0xae1d180b701e2 0xd2027c0310155) (w 0xd6097878300be 0x5ac0b0807b0a3a 0x124a04dc02b0746 0x26c382851d0be2))) (q (q (w 0x7ea027c04f0746 0xe8c109815d0a3a 0xfbc1e2409b86ee 0x11b443b880f0922) (w 0x147440c409d8746 0xfbc0b0807b0ab6 0x2ae40c855a8143 0xddc05580b30ab5)) (q (w 0xf22056c3a3068a 0x2b433f83610856 0xdb404e80a106e6 0xac1a283770136) (w 0x7c03940ad8746 0x69c072847d03ea 0x147a039c1790296 0x1cc29a855b10e2)))) (q (q (q (w 0xdcc33f83610792 0x1ce1a283770142 0x2860a3888d0a69 0x1cc055851d00f6) (w 0xe8c05684ad046a 0xddc1a2802b0062 0x72c1b6809b013a 0x11a4005404f809e)) (q (w 0x2402586eb00ca 0x59c1ed8265003e 0x17c0f9814b0ebe 0x39432b80db078e) (w 0x1a0c118400b82f2 0xf6a025c5350096 0x1e43d8801f02d6 0x10541e3814f0096))) (q (q (w 0x2c02f82cf052a 0xf6c1e3401f8056 0x1ec40a686a902d6 0x12c03c40738006) (w 0x2c00f826500e6 0x1e44373401f8056 0x1a0c255404b82d6 0xc413a825f08ea)) (q (w 0x12c1ed40738746 0x20c309404b829e 0x5b41fc84370516 0xa4a03cc3df02ce) (w 0xba40198081076e 0x2bc1db83228067 0x10e204dc1950af2 0x12fc04d82d1035e))))) (q (q (q (q (w 0x128403c80470066 0xc1411882350496 0x105c00380530092 0x103c15986a9082a) (w 0x14d4039804b078e 0x7c1d1804f0016 0xf6a019c0310056 0x11e21a83df094a)) (q (w 0x20c043813700b9 0x8c071850b0093 0x6616880030032 0x5b421b80490c25) (w 0x641ed83df02ce 0x105c02382d105ba 0xf1c0a6829f0822 0x12fa00cc0030d52))) (q (q (w 0xcc00c825d04c2 0xac0058535003e 0x1a0c0eb4019809e 0xac00585350032) (w 0x7a42b340198ace 0x5c4015800b0a6a 0x3ac2b1400b8032 0x15943c380a70a6a)) (q (w 0xf242ad85690ad6 0x6ec06640198ace 0x1c9c11a8018803f 0x2e027800b0746) (w 0x694064805f0261 0x8440ae855b0a82 0x193c2a04019837a 0x6427a80338ab6)))) (q (q (q (w 0x8bc35785cd01ee 0x661d1800b0056 0x192c2b18655111d 0x34c1e4850b03be) (w 0x119439180190386 0x13c00580310956 0x1dec28f40198746 0x12ac232855b0ad6)) (q (w 0xe8c02780190062 0x34c01685348033 0x83c2a0851f0122 0x95412b82010412) (w 0x1c8c00c82350ad6 0x6602780310016 0x1b1425683d9078d 0x2c3918019084e))) (q (q (w 0x1502005c04f0062 0x156c06680198cd2 0x11c41898643044e 0x8d412b81a9063e) (w 0xb601583a30016 0x12d429a842510f9 0x9542d6820105da 0xb41e282570352)) (q (w 0x2c02783a30232 0xb61a8802b046a 0x73c37880a103f1 0x67404b8232808f) (w 0x1fc3d680090b72 0x21ec29a81390bc2 0x74c39d81b70f0e 0x2c027825504ae)))))) (q (q (q (q (q (w 0x57c016824b046a 0x8d4023802b02b6 0x126016802b0016 0x74a025c88f0f05) (w 0x4ba02ec2550f0e 0x17429a8071111e 0x8d401680470092 0xe8c015804f0016)) (q (w 0x11e0e78094805b 0x1e32024c3a30096 0xe8c2ad806d0eee 0x109c0b881790a6a) (w 0xc4015802d095a 0x73c2db870e80bb 0x101c29a804900ba 0xac00583a302f2))) (q (q (w 0x126018802d095a 0x12411684570dd9 0xc401684ab0056 0x1b435a40498016) (w 0x6ec06b855a80bb 0xe8c02e85350f32 0xac016823101ee 0x10e416e850a80bb)) (q (w 0x1c60d481bd0ace 0x12b2039c2dd0fb5 0xb4255847101b2 0x142a03cc00b0062) (w 0x1c403c856700e6 0x1abc256841700e3 0xc4015802d0092 0xef41ff856480e7)))) (q (q (q (w 0x1cc03f80090146 0x105c11580510d5e 0x124018802d095a 0x1740b8802b0016) (w 0x5dc03f800880a3 0x4e439d85b480e7 0x10bc2b382c10af2 0x70403c40838a6a)) (q (w 0x1ee403986b10106 0xc42558471095a 0x1d6402e804f0092 0xac01680510016) (w 0x1462c6850a809f 0x13c02880710a69 0x12b420b805d02e2 0x1eea018c031005a))) (q (q (w 0x11c03e872902c6 0xc40e785a700ea 0xac005802d0092 0x156c05385628017) (w 0x20aa015c56b0aca 0xa3c131402d842a 0x18400940318ea6 0x11e2878013835a)) (q (w 0xe82024c16b03f9 0x73c31586a3013e 0x9e0138254809f 0x3d2028c3f30e31) (w 0x6bc302405d8236 0x8400d84f280c3 0x174c1f587e88037 0xc72038c1bd048a))))) (q (q (q (q (w 0x7942d1407386d6 0x120c0c4827d069e 0xc4203ac255090e 0x11bc3dc4079887e) (w 0x8f436585bc80fb 0x1ac25780568107 0xd342b54057825e 0x3c2b440958a3e)) (q (w 0x85c38d8492812f 0x1b4083850a8137 0x4b431d888f00be 0x99c034409d8256) (w 0x1fd41c384e709be 0x924094806b00ae 0x223a02bc0f901f6 0x15c09780b50742))) (q (q (w 0x127a02bc44d01fa 0x27402b8389083a 0x3c2ad856d0492 0x15e2b2852d0016) (w 0x272034c1cf10b9 0x3c019409d801e 0x2c431878e8067 0x223c01980f701fa)) (q (w 0x3f2007c00f00ae 0x3c00580f700d2 0x1dfc023400f813a 0x90c3e840338ab6) (w 0xed437e4047876a 0x115c1e9405782ce 0x118c0fb83dc80d3 0xb9406587b700d2)))) (q (q (q (w 0xed41d1882b04ea 0x262034c28b0772 0xe8c23b80690a8e 0x15c02382d10016) (w 0x1a62478215014a 0x1eec29a806d0065 0x3d407980a901ba 0x2c3b2800f02da)) (q (w 0x124c1dc805705a2 0x11c1d18069076a 0x14d2019c3b50e4a 0x85c01940479106) (w 0x85c01780f48067 0x2c3b2861b0642 0x15e01983b9076a 0x15c019807d1075))) (q (q (w 0xed41874033842e 0x1c05840578f72 0x1b3c15d881300b6 0x3c1d880330a62) (w 0x133c23780570772 0xed40b5861680af 0x9a02dc0570016 0x186c19088130016)) (q (w 0xec402d8261049e 0x2c10083b50772 0x1f443da878e804f 0x58c38286170a3a) (w 0xed41d1816b02ba 0x9c00580570066 0x9d43438046804f 0xe8c1e383db04ca))))))) (q (q (q (q (q (q (w 0x19e422584d4808f 0x5ac0ae8163008e 0xe8c02b8701004e 0x9e1da82d10016) (w 0x11e249816100f5 0xe8c2ad80bd0069 0x147c1da80270926 0x3fc04640278066)) (q (w 0x18ec2b588b3018e 0x15b4285855b047a 0x153c1d1800b004e 0x156c03180188067) (w 0x16e324856880af 0x15e1d180570a15 0x12da034c0b51131 0x18ec16584c70086))) (q (q (w 0x6cc06180c70e22 0x142c0318001025e 0xb44005856b0ada 0x601380330436) (w 0x18c09780b50629 0xee41da80010a12 0x147a000c3a300ae 0x42ad850b0d56)) (q (w 0x7342b240018746 0x15b416883df0842 0x417685670016 0x159435c82ae8067) (w 0xf542b183e10842 0x15ac2b685670066 0x9c168800b0746 0x156a019c00105da)))) (q (q (q (w 0x2ec2ad40578746 0xaac154849880fb 0x1ac25c84e50986 0xfe16482cd007e) (w 0xd2c21c82530935 0xfc193862d03b6 0x119c227845105f2 0x159c03e83c30ad2)) (q (w 0xef42ad856b0ada 0xbb401987b9060e 0xe8c16880270002 0x201201fc3fb0016) (w 0x334305407d8422 0xa6414b817109be 0xf941fe83ff0352 0x159421084190a72))) (q (q (w 0x1ee418383bd0ad6 0xb4401380010066 0xbb42b38057007e 0x6005856d0002) (w 0x9e0e382030081 0x15a2019c2110121 0x11742b4403f8baa 0x15e1e185688083)) (q (w 0x15a2046c44d0791 0x73c2b4409188da 0x27623785688133 0xf1a04fc1d10ad1) (w 0x18742b440a1889a 0x29636f85688147 0x1be2053c6e10ad1 0x1d742b440a9889a))))) (q (q (q (q (w 0x1de22680768157 0x15a2056c79d0ad1 0x1fbc2b440af8cfa 0x2ce3fd85688163) (w 0x15a205bc6970ad1 0x203c2b440bb8fda 0x3463518568819b 0x1892069c73f0ad1)) (q (w 0x113442840d7889a 0x36e30f856881b3 0x1baa06ec44d07d1 0x742b440e5889a) (w 0xc60188568803b 0x15a2073c44d03b1 0x3c2b4404f809e 0x3a61df83fe801f))) (q (q (w 0xeea075c81107fd 0x1640b1863500ba 0xbe0178081010e 0x1dba02cc2f50081) (w 0x234122405d8506 0x5ec046407180e2 0x3ca040c0090f3e 0x23441a40298052)) (q (w 0x3b60d081a502f2 0x4ba077c1bd0349 0x292078c2590b06 0x1c181800b0cf2) (w 0x34c131826f053e 0x16c02b82b30062 0x194c04b8274800f 0x97c02d82b3007e)))) (q (q (q (w 0x1e0058057000e 0x2ba018c3330f9d 0x10405283a30912 0x2c02d80570062) (w 0xc402b86788063 0x29426b80ac8063 0x15c34c825d0062 0x29c02a800b00b6)) (q (w 0x98434c403f800e 0x2ba01fc057007e 0x2ac12f809707d6 0xfc204800b04c2) (w 0x25c3e74041800e 0x2c02d8031014a 0x56c3d340318082 0x97437482850156))) (q (q (w 0x1024005805b00ae 0xc40208007007e 0xc604b83a4800f 0x14d405180b50ba1) (w 0x171c05987a3029a 0x1942aa403f81ee 0x1ef402f80188083 0x124c2e581670e36)) (q (w 0xc202ac0970ab6 0x219c247405b874e 0x21c405a888f0a3e 0x158a032c55b0f06) (w 0xcb432c826508fa 0xd141bb851f017a 0x1584032853500aa 0x15604b855b00b6)))))) (q (q (q (q (q (w 0x223c2da80f10a69 0x154100821302ba 0x45c05f4055812e 0x16e28f85410bde) (w 0x6a405886cd0a9d 0x84c066856d0632 0xfcc04b855b00b6 0x16e29a80550ace)) (q (w 0xfcc04b805706cd 0x16e00a805a80af 0x13bc028848b00c9 0x14d404b805b0002) (w 0x1b3a02dc0550ace 0x8d40078377076e 0x95c01c837b0862 0x56c02e809d0122))) (q (q (w 0x112402884730352 0xe602b83f3012e 0x54028c3490759 0xe416880010ac2) (w 0x159c04b855b00b6 0xdc4028403980aa 0xb4400082b90ac2 0xe40de804d088a)) (q (w 0x156c02a856707e6 0x19dc0d24039812e 0x1ecc0298076809b 0x11e109804680a3) (w 0x36a00bc0170cd1 0x564054403f807e 0x1560b8886c80a7 0x50c0fb83cf01a1)))) (q (q (q (w 0x8f42cc850680af 0x16e12a856d0ace 0x159c02d807f0a01 0x8040b1816b0892) (w 0x16e00580010f62 0x96429a81a90f25 0x80402ec5670b6a 0x4e4043406580b6)) (q (w 0x1b40cb81a90a06 0x14d40fe814302be 0x1fe00085af019e 0x17428f820f0ad5) (w 0x176032805b00fe 0x1c0e188410ac9 0x147c067805303fe 0xe8c2ad800510e2))) (q (q (w 0x2c2b6823d02b2 0x133402940658a9e 0x1d54285800700c6 0x56403285350b12) (w 0x17402d80050006 0x54c41c81a480a7 0x65c31b83cc80ff 0x147c067865d0286)) (q (w 0x1fc29a806d10e2 0x1fe2b6856304d2 0xe8c2ad805b00ba 0x153c00580530002) (w 0x3c09a80f280a7 0x1a940fe80e702be 0x1410a80cf06ee 0x1fc2b3405d80a6))))) (q (q (q (q (w 0x1fe000856d1096 0x1fa043c8710a35 0x174005808700b6 0x17629a83a30ab6) (w 0x16c43a853500ca 0x1c6c032853480ff 0x84011805b07b6 0x37401c402180fe)) (q (w 0x8402e80530f76 0xf7c1eb402180fe 0x70c2288483077a 0x15ac0ff820108ce) (w 0x147c01680cf1056 0x2c2b6855b10e2 0xf72011c1590746 0x1db415e801b011a))) (q (q (w 0x3b40d486fb02b2 0x841d180230a6a 0x1acc3dd401b82b2 0x56405b82010146) (w 0xfc0c0801b0042 0xc00d800f000e 0x50c02a401b8042 0x84051800f007e)) (q (w 0x4dc20140238f22 0x8040b181690112 0x18541f3814d03fa 0x40058699056a) (w 0x1aa40b88791031e 0xc00d80230142 0x208409b811c805b 0x197c224840307ce)))) (q (q (q (w 0x80434f822b01c6 0xc0fe81ff0092 0x84000800b000a 0x17140b88791031e) (w 0xc3548171005a 0x1600d80230142 0x7f410085ed0215 0x2c00280e3029a)) (q (w 0xac02040058f22 0x13c00285350436 0x67c00d83a3078a 0x54c07740238042) (w 0x1ec40de85ec805b 0x14d40058023005a 0x28400e4023800a 0x54c01187b309e6))) (q (q (w 0x8400d80050a6a 0x119402c40038006 0x1502002c59f0652 0x150200dc0df022e) (w 0x37c00d86db020a 0x6c3c181028037 0x8603d882c803b 0xb4c16582a70755)) (q (w 0x8d40cf889a8047 0xdc08082550a9e 0x37c3d2807301c2 0x15aa016c0f70172) (w 0x142c31c81c104f2 0xeb4268856705a2 0x4a4011802d0dc6 0x1592016c01d0036)))))))) (q (q (q (q (q (q (w 0x1904084405381d6 0x7405a802d025a 0x554010401b8036 0x6c453851e803b) (w 0x11241ef80748043 0xb4410485ff0352 0x50c10481ee805b 0x13a41ac81bb034a)) (q (w 0x208c01440558616 0x1dc2e782010266 0x153c07281ed0a5a 0x3fc04581c901f2) (w 0x4a42858055095e 0x17c031806700d6 0x6c010851f002a 0xd141d183250062))) (q (q (w 0xe6426f402981ee 0x8c16580c50182 0xeb41858029025e 0x1c6c2e040238756) (w 0xb3402f82170053 0x8c16b827b0ad6 0xe8c00d851f002a 0xa400a4023875a)) (q (w 0x42014c2170746 0xab40b8856501d2 0x137c26d81b5054e 0xa42b582d70412) (w 0xc400d851f002a 0xeac18583a3064a 0x15b2008c4e1075a 0x8d424b84650956)))) (q (q (q (w 0x153c0e3860908a6 0xc419282fb0022 0xeac185837f0746 0x17c09580c1075a) (w 0x19c25c84e7025a 0x4ac09680c50182 0x4601085410046 0x14a011c0210a81)) (q (w 0x28403c805102e2 0xb42b54029882e 0xb4428581bf0c66 0x111c22482d30052) (w 0xb4416d850b037e 0x8e40dc40299182 0xb642c85ff046e 0x153c01688970ad5))) (q (q (w 0xb6c01188c10052 0x540c7801105b2 0xc400d80210a3e 0x461d185610746) (w 0x2542ad4015874a 0x442ad401b8022 0x20c09b81748043 0x14fc031854f0a16)) (q (w 0x15b400080bd025e 0x5400d800b068a 0x6c1a280470042 0x6ec02640238a3e) (w 0x192c29a850b006a 0x4bc02f85410f0a 0x8c28e801b068a 0x3200dc51f0022))))) (q (q (q (q (w 0x4ac01d856b041e 0x8400d80bd025e 0x7429a40238a3e 0x3443888190402) (w 0x2f4095812f0076 0x6c2006c01b0042 0x1504095812f022e 0x6c01080bd001a)) (q (w 0x3401c8022801b 0x3c40a181ee801b 0x36006851e8037 0x8042ef85e50011) (w 0x3409780f100be 0x1db40658080803b 0x17c10085dd1056 0x34008812f01e2))) (q (q (w 0x94c013402382aa 0x32013c6cd083e 0x84406c40298066 0x22041e6402d801a) (w 0x1622018c2690efe 0x26a019c3cf0286 0xd6006866900be 0x1db201dc01100e1)) (q (w 0x3401180b50422 0x11e03487828047 0x8e0118535001a 0x8c05086570059) (w 0x14e0c98508809b 0x4e00680110026 0x12e415284e50535 0x206c063877f0086)))) (q (q (q (w 0x1b405a808f0026 0x42b186410f06 0x14d4011801507f6 0x18f40164013809a) (w 0xcec2b3402d8016 0x14d40368783016a 0x8c0508013005a 0x12dc3a44013802a)) (q (w 0x17c019850a805b 0x9a4097864b0aca 0xcc05a880a8067 0x4c2b1800d0042) (w 0x4402940218046 0x50c0244043801a 0x6b422480430062 0x1e0c05a87610352))) (q (q (w 0x158c010853500da 0x8600a80010046 0x34015821501ad 0x2c00880230ace) (w 0xae0108013002a 0x159406580570039 0x23400680111016 0x3440580b504d2)) (q (w 0x8c2b1855b0006 0xac00a80130022 0x4c03085348027 0x20f2009c0210ace) (w 0x9c28381bf010a 0x192c2a0856d00be 0x4006812f0a7e 0x63c00980150016)))))) (q (q (q (q (q (w 0x44009855b1116 0x660368018803b 0x4c01d804b0a69 0x14400e40218022) (w 0xfec01080a10026 0x8e008804a803b 0x742b1888b0065 0x4c2ad80230a6a)) (q (w 0x153a00ec0210022 0x15b42a080170282 0x8c29a800b07f6 0x5400980110ab6) (w 0x108413f82f68043 0xb1414b80d5065e 0x7c0b88401058e 0x1ac2b2850b0832))) (q (q (w 0x324334864b00ce 0x159c01185350a82 0x4c2ad801d0042 0x54005856d0022) (w 0x44001885e8027 0x7e0378872803b 0x2d409786cd0355 0x3427188990352)) (q (w 0x15b400a8013000e 0x92010c0150016 0x1c00e80210376 0x15aa00ec013002a) (w 0x156c064801b0412 0x7400dc5410022 0x740238534803b 0x7429a8019001a)))) (q (q (q (w 0x24a00cc0110ab6 0x19c03581dd043a 0x1274334864f0cde 0x123410084650ada) (w 0xde41f68541008a 0xdfc1c7839304c6 0x400c83770776 0x4d400580110ab6)) (q (w 0x540068013001e 0x141a384f08033 0x198c16a83bd0782 0x1564020826907c2) (w 0x2c00985570aa6 0x1600a80110ab6 0x7600a800b0ad9 0x16f40d482010f95))) (q (q (w 0xa4002801d0d9a 0x1d12002c3fb0032 0x1b425787610e22 0x83401640218aae) (w 0x842de86cd0ad6 0x2401b801d0043 0x30c06385a7013e 0x1429a8783016a)) (q (w 0xc00980110ab6 0x7c0044005802a 0xc42f4401f813e 0x7f409481430ac6) (w 0x2d401e81a90402 0x22cc11e86cd0b7a 0x8e00880190ab6 0x540018013003d))))) (q (q (q (q (w 0x2c00980ac803f 0x7c0114025802a 0x31c010401f8a9e 0x14d43c180b50186) (w 0x442ad801d003e 0x540018009006e 0x141e28025013e 0x1e3a001c0130032)) (q (w 0x442ad80c90036 0xe2001c0030a82 0x1f2001c0030026 0x16009800d0132) (w 0xbc0d485ff09d9 0x17c01c814b034a 0x156c2a080c9025e 0xc0008011000a))) (q (q (w 0x54006800f026a 0x84405d40058026 0x1c005800d0072 0x14d40258013002a) (w 0x160018011000a 0xf140be821109e9 0x440278099007e 0x21ea003c013001a)) (q (w 0x2b40e181ed0c96 0x17c00b83c5005e 0x3409a8001025e 0x1c2ad85410192) (w 0x14001800f0022 0x600980150016 0x3400083770069 0x3c00385410ab6)))) (q (w 0x440018013002a 0x1c0254001800a 0x4c00a800f000a 0x429a80110006) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u32 := (R (R (R Z4069 u45 45) u96 96) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084175 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1394,(R (R (R Z2724 u55 55) u61 61) u181 181),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z401,(R u98 Z1826 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z401⟩,⟨(R u15 Z632 15),Z2106,Z3895,(R u15 Z632 15)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2341,Z4160,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2768,(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1904 u97 97) u103 103) u109 109),Z3221,(R u65 Z449 65)⟩,⟨Z720,(R u98 Z2163 98),Z3931,Z720⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2379 u109 109),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),Z1509,Z2901,(R u1 Z211 1)⟩,⟨(R u15 Z524 15),(R u98 Z1950 98),Z3489,(R u15 Z524 15)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u111 Z2214 111),(R (R Z4040 u45 45) u109 109),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u84 Z1227 84),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R u15 Z308 15)⟩,⟨Z575,Z2051,Z3651,Z575⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2254,(R (R Z4124 u45 45) u109 109),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u18 Z1303 18),Z2652,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1401 32),Z2736,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z405,(R u98 Z1836 98),Z3111,Z405⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2119 34),Z3907,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1087 18),Z2349,Z4167,(R u18 Z1087 18)⟩⟩,⟨⟨Z172,Z1481,Z2782,Z172⟩,⟨Z486,(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),Z486⟩,⟨(R u15 Z735 15),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3939,(R u15 Z735 15)⟩,⟨Z1182,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1516 32),(R (R Z2910 u119 119) u128 128),(R u65 Z227 65)⟩,⟨(R u15 Z531 15),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3496,(R u15 Z531 15)⟩,⟨(R u84 Z949 84),Z2230,Z4046,(R u84 Z949 84)⟩,⟨Z1251,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1251,Z1251⟩⟩,⟨⟨(R u15 Z317 15),(R u39 Z1763 39),Z2969,(R u15 Z317 15)⟩,⟨Z607,Z2055,Z3725,Z607⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2258,(R (R Z4130 u45 45) u109 109),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1344,Z2679,Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 Z1428 84),(R (R Z2750 u119 119) u125 125),(R u1 Z101 1)⟩,⟨(R u1 Z420 1),(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),(R u1 Z420 1)⟩,⟨Z671,(R u98 Z2148 98),Z3913,Z671⟩,⟨Z1135,Z2369,Z1135,Z1135⟩⟩,⟨⟨Z185,(R (R Z1497 u95 95) u125 125),(R (R Z2804 u86 86) u114 114),Z185⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1936 98),Z3318,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u111 Z2197 111),Z3959,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1192,(R u111 Z2463 111),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z237 65)⟩,⟨Z547,Z2011,Z3560,Z547⟩,⟨(R u84 Z953 84),Z2236,Z4056,(R u84 Z953 84)⟩,⟨Z1277,Z2623,Z1277,Z1277⟩⟩,⟨⟨Z332,Z1781,Z2997,Z332⟩,⟨Z615,(R Z2059 u103 103),Z3773,Z615⟩,⟨Z1023,Z2265,Z4136,Z1023⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2690,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1443 u90 90) u96 96),Z2755,(R u65 Z118 65)⟩,⟨(R u65 Z440 65),(R u39 Z1868 39),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z440 65)⟩,⟨Z709,(R u98 Z2157 98),Z3923,Z709⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2375,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z199 1),(R u32 Z1502 32),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u1 Z199 1)⟩,⟨(R u15 Z517 15),(R u98 Z1943 98),Z3327,(R u15 Z517 15)⟩,⟨Z821,(R u111 Z2203 111),Z4030,Z821⟩,⟨(R Z1205 u20 20),(R u111 Z2470 111),(R Z1205 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨Z288,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2948,Z288⟩,⟨(R Z559 u79 79),(R u39 Z2019 39),Z3635,(R Z559 u79 79)⟩,⟨Z963,Z2247,Z4064,Z963⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2643 u119 119),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 Z1800 34),(R (R Z3017 u90 90) u114 114),(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z619 15),Z2080,Z3847,(R u15 Z619 15)⟩,⟨Z1064,Z2269,Z4153,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2694 u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1395 32),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z24 65)⟩,⟨Z402,(R u98 Z1827 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z402⟩,⟨(R Z643 u45 45),(R (R Z2112 u97 97) u109 109),Z3900,(R Z643 u45 45)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2343,Z4162,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2778 u50 50),(R u65 Z129 65)⟩,⟨(R u65 Z450 65),Z1905,Z3222,(R u65 Z450 65)⟩,⟨Z721,Z2166,Z3934,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u111 Z2414 111) 127),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1512 32),(R (R Z2906 u119 119) u128 128),(R u1 Z212 1)⟩,⟨(R u15 Z525 15),Z1955,Z3491,(R u15 Z525 15)⟩,⟨Z917,(R Z2220 u123 123),Z4041,Z917⟩,⟨Z1235,Z2525,Z1235,Z1235⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2964 u123 123) u125 125),(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R Z588 u16 16) u140 140),Z2052,Z3661,(R (R Z588 u16 16) u140 140)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2255,(R (R Z4127 u45 45) u109 109),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u18 Z1305 18),Z2653,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨Z88,Z1404,Z2745,Z88⟩,⟨Z406,(R u98 Z1837 98),Z3113,Z406⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z2128 34),(R (R Z3908 u45 45) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z1089 18),(R Z2354 u45 45),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u84 Z175 84),Z1490,Z2787,(R u84 Z175 84)⟩,⟨Z492,(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),Z492⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3945,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u32 Z1184 32),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1536,(R Z2911 u128 128),(R u65 Z231 65)⟩,⟨Z541,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3521,Z541⟩,⟨(R u84 Z950 84),Z2231,Z4048,(R u84 Z950 84)⟩,⟨(R Z1260 u17 17),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u39 Z1765 39),(R Z2990 u50 50),(R u39 (R u15 Z318 15) 39)⟩,⟨Z612,Z2056,Z3726,Z612⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2259,(R (R Z4131 u45 45) u109 109),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R u84 Z2680 84),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1429 84),(R Z2751 u125 125),(R u1 Z102 1)⟩,⟨(R u1 Z423 1),Z1850,(R (R Z3122 u123 123) u128 128),(R u1 Z423 1)⟩,⟨Z679,(R u98 Z2151 98),Z3914,Z679⟩,⟨(R (R Z1150 u31 31) u151 151),Z2370,(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1499 u95 95) u125 125),(R (R Z2805 u86 86) u114 114),(R u84 Z186 84)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1937 98),Z3321,(R (R Z510 u66 66) u90 90)⟩,⟨Z814,Z2198,Z3960,Z814⟩,⟨(R u32 Z1196 32),(R u111 Z2465 111),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1617 32),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z238 65)⟩,⟨Z548,(R u39 Z2013 39),Z3613,Z548⟩,⟨Z960,Z2240,Z4059,Z960⟩,⟨Z1280,Z2624,Z1280,Z1280⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1792,Z3003,(R (R Z348 u79 79) u103 103)⟩,⟨Z616,(R Z2060 u103 103),Z3813,Z616⟩,⟨Z1038,Z2266,Z4137,Z1038⟩,⟨Z1370,(R u84 Z2691 84),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,Z2756,(R u65 Z125 65)⟩,⟨(R u65 Z443 65),(R (R Z1877 u33 33) u45 45),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u65 Z443 65)⟩,⟨Z715,(R u98 Z2158 98),Z3924,Z715⟩,⟨Z1158,(R Z2376 u109 109),Z1158,Z1158⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1503 32),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u1 Z205 1)⟩,⟨(R u15 Z518 15),(R u98 Z1944 98),Z3328,(R u15 Z518 15)⟩,⟨(R (R Z826 u79 79) u96 96),Z2205,Z4032,(R (R Z826 u79 79) u96 96)⟩,⟨(R u84 Z1214 84),(R Z2487 u128 128),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2958,(R (R Z296 u66 66) u86 86)⟩,⟨(R Z560 u79 79),(R u39 Z2020 39),Z3637,(R Z560 u79 79)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2250,(R (R Z4114 u45 45) u109 109),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u34 Z1801 34),Z3071,(R (R Z377 u16 16) u136 136)⟩,⟨(R u15 Z620 15),(R (R Z2086 u33 33) u45 45),Z3854,(R u15 Z620 15)⟩,⟨Z1065,Z2271,Z4154,Z1065⟩,⟨(R (R Z1390 u95 95) u123 123),Z2700,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1398,Z2732,(R u65 Z25 65)⟩,⟨Z403,(R u98 Z1828 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z403⟩,⟨Z650,(R (R Z2116 u97 97) u109 109),Z3901,Z650⟩,⟨(R u18 Z1077 18),Z2345,Z4163,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2779 u50 50),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R u34 Z1906 34),Z3223,(R u65 Z452 65)⟩,⟨Z722,Z2170,Z3936,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1513 32),(R (R Z2907 u119 119) u128 128),(R u65 Z225 65)⟩,⟨(R u15 Z529 15),(R u39 Z1962 39),Z3493,(R u15 Z529 15)⟩,⟨Z935,Z2223,Z4044,Z935⟩,⟨Z1236,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1236,Z1236⟩⟩,⟨⟨(R u15 Z314 15),Z1746,Z2965,(R u15 Z314 15)⟩,⟨(R (R Z590 u16 16) u140 140),Z2053,Z3670,(R (R Z590 u16 16) u140 140)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2256,(R (R Z4128 u45 45) u109 109),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1306 18),Z2664,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1407 32),(R (R Z2747 u119 119) u125 125),(R u1 Z89 1)⟩,⟨(R u1 Z411 1),(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),(R u1 Z411 1)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z2131 34),Z3909,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z1094 18),Z2367,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1495 u95 95) u125 125),Z2793,(R u84 Z177 84)⟩,⟨Z498,(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z498⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z3951 u45 45) u109 109),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u32 Z1190 32),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2912,(R u65 Z232 65)⟩,⟨Z542,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3546,Z542⟩,⟨(R u84 Z951 84),Z2233,Z4054,(R u84 Z951 84)⟩,⟨Z1273,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1273,Z1273⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1770 u33 33),Z2992,(R u39 (R u15 Z320 15) 39)⟩,⟨Z613,Z2057,Z3745,Z613⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2261,(R (R Z4132 u45 45) u109 109),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2681,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1430,(R (R Z2752 u119 119) u125 125),(R u1 Z103 1)⟩,⟨(R u65 Z434 65),Z1852,Z3177,(R u65 Z434 65)⟩,⟨Z681,(R u98 Z2152 98),Z3915,Z681⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2371,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u84 Z187 84),Z1500,(R (R (R Z2880 u55 55) u64 64) u184 184),(R u84 Z187 84)⟩,⟨Z512,(R u98 Z1938 98),Z3324,Z512⟩,⟨Z816,Z2200,(R (R Z4024 u45 45) u109 109),Z816⟩,⟨(R u32 Z1197 32),(R u111 Z2466 111),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2946,(R u65 Z239 65)⟩,⟨Z554,(R u39 Z2014 39),Z3632,Z554⟩,⟨Z961,Z2241,Z4061,Z961⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2641 u119 119) u123 123),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1794 u97 97) u103 103),(R (R Z3015 u90 90) u114 114),(R (R Z350 u79 79) u103 103)⟩,⟨Z617,Z2064,Z3817,Z617⟩,⟨(R Z1046 u17 17),Z2267,Z4139,(R Z1046 u17 17)⟩,⟨Z1375,(R u84 Z2692 84),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1453,Z2761,(R u65 Z126 65)⟩,⟨(R u65 Z446 65),Z1888,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u65 Z446 65)⟩,⟨Z718,(R u98 Z2160 98),Z3929,Z718⟩,⟨Z1167,(R Z2377 u109 109),Z1167,Z1167⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1504 32),Z2897,(R u1 Z206 1)⟩,⟨(R u15 Z519 15),(R u98 Z1948 98),Z3445,(R u15 Z519 15)⟩,⟨(R (R Z827 u79 79) u96 96),(R u111 Z2207 111),Z4034,(R (R Z827 u79 79) u96 96)⟩,⟨(R u84 Z1215 84),Z2488,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z564 u79 79),(R u39 Z2021 39),Z3639,(R Z564 u79 79)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2252,Z4118,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1293 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z384,(R u34 Z1810 34),Z3087,Z384⟩,⟨(R u15 Z621 15),(R (R Z2089 u33 33) u45 45),Z3866,(R u15 Z621 15)⟩,⟨Z1069,Z2275,Z4156,Z1069⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1400 32),Z2733,(R u65 Z28 65)⟩,⟨Z404,(R u98 Z1829 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z404⟩,⟨Z652,Z2117,Z3902,Z652⟩,⟨(R u18 Z1081 18),Z2348,Z4164,(R u18 Z1081 18)⟩⟩,⟨⟨Z139,Z1478,Z2781,Z139⟩,⟨Z455,(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),Z455⟩,⟨Z723,Z2172,Z3938,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),Z2435,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1515 32),(R (R Z2909 u119 119) u128 128),(R u65 Z226 65)⟩,⟨(R u15 Z530 15),(R u39 Z1971 39),Z3495,(R u15 Z530 15)⟩,⟨(R u84 Z948 84),Z2226,Z4045,(R u84 Z948 84)⟩,⟨Z1248,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1248,Z1248⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u39 Z1751 39),Z2966,(R u39 (R u15 Z315 15) 39)⟩,⟨Z595,Z2054,Z3706,Z595⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2257,(R (R Z4129 u45 45) u109 109),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1341,Z2678,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1413 32),(R (R Z2748 u119 119) u125 125),(R u1 Z99 1)⟩,⟨(R u1 Z417 1),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R u1 Z417 1)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2145 98),Z3912,(R (R Z670 u79 79) u109 109)⟩,⟨Z1129,Z2368,Z1129,Z1129⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1496 u95 95) u125 125),(R (R Z2802 u86 86) u114 114),(R u84 Z184 84)⟩,⟨(R (R Z506 u66 66) u90 90),(R u98 Z1932 98),Z3317,(R (R Z506 u66 66) u90 90)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3957,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u32 Z1191 32),(R u111 Z2462 111),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z233 65)⟩,⟨Z546,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3559,Z546⟩,⟨(R u84 Z952 84),Z2235,(R (R Z4055 u45 45) u109 109),(R u84 Z952 84)⟩,⟨Z1274,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1274,Z1274⟩⟩,⟨⟨Z329,Z1780,Z2994,Z329⟩,⟨Z614,(R Z2058 u103 103),Z3756,Z614⟩,⟨(R u84 Z1021 84),Z2262,Z4135,(R u84 Z1021 84)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u84 Z2682 84),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u84 Z1440 84),Z2753,(R u65 Z116 65)⟩,⟨(R u65 Z437 65),(R u39 Z1855 39),Z3196,(R u65 Z437 65)⟩,⟨Z698,(R u98 Z2154 98),Z3916,Z698⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2374,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z194,(R u32 Z1501 32),(R (R (R Z2881 u55 55) u64 64) u184 184),Z194⟩,⟨(R u15 Z513 15),(R u98 Z1942 98),Z3325,(R u15 Z513 15)⟩,⟨Z818,(R u111 Z2201 111),Z4025,Z818⟩,⟨(R u32 Z1202 32),(R u111 Z2468 111),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z275,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2947,Z275⟩,⟨Z558,(R u39 Z2016 39),Z3633,Z558⟩,⟨Z962,Z2242,Z4063,Z962⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2642 u119 119) u123 123),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1795 u97 97) u103 103),(R (R Z3016 u90 90) u114 114),(R (R Z351 u79 79) u103 103)⟩,⟨Z618,Z2067,Z3823,Z618⟩,⟨Z1063,Z2268,Z4140,Z1063⟩,⟨Z1381,(R u84 Z2693 84),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1455,Z2767,(R u65 Z127 65)⟩,⟨(R u65 Z447 65),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z447 65)⟩,⟨Z719,(R u98 Z2161 98),(R (R Z3930 u45 45) u109 109),Z719⟩,⟨(R Z1176 u95 95),(R Z2378 u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),Z1507,Z2898,(R u1 Z207 1)⟩,⟨Z522,(R u98 Z1949 98),Z3488,Z522⟩,⟨(R (R Z828 u79 79) u96 96),(R u111 Z2209 111),Z4039,(R (R Z828 u79 79) u96 96)⟩,⟨Z1218,Z2499,Z1218,Z1218⟩⟩,⟨⟨Z300,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z300⟩,⟨Z565,Z2028,Z3641,Z565⟩,⟨(R u84 (R u82 Z999 82) 84),Z2253,Z4120,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1299 18),Z2647,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z400,(R u34 Z1813 34),Z3091,Z400⟩,⟨(R u15 Z630 15),Z2093,Z3868,(R u15 Z630 15)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2329,Z4158,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2722 u55 55) u61 61) u181 181),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
