import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 548875) (lf 792729753094504590) (lf 16443482325) (lf 1121530463204868280)) (node (lf 95667176464522) (lf 1107986675685179542) (lf 123709890928797) (lf 3244369)) (node (lf 3246879176145877778452) (lf 581699) (lf 13282160193960349040712) (lf 10469531676)) (node (lf 6509830161) (lf 15906611405) (lf 64329148555347) (lf 16241279043))) (node (node (lf 11208302727) (lf 131953275027600) (lf 6510288969) (lf 139104597278908)) (node (lf 1812111379) (lf 16711622809) (lf 53332220182560) (lf 3178861)) (node (lf 3959660571) (lf 6912794631) (lf 59930565173291) (lf 16107044899)) (node (lf 434221) (lf 6510223433) (lf 1099011914909499570) (lf 128658296356966))) (node (node (lf 1812062219) (lf 102266796662930) (lf 136904298930377) (lf 3227925)) (node (lf 14161436819) (lf 103366643761306) (lf 63229100089443) (lf 100065222246416)) (node (lf 1286173) (lf 15638077641) (lf 62129722712109) (lf 102266795671606)) (node (lf 1450151) (lf 123709085524113) (lf 139104933028053) (lf 1450151))) (node (node (lf 9887797121270329483274) (lf 31339772796951) (lf 6510321749) (lf 3211569)) (node (lf 188435) (lf 68723570810909) (lf 57181517660198) (lf 102264782405656)) (node (lf 2214813711) (lf 5436448843) (lf 62129722695761) (lf 128655343566906)) (node (lf 129205167055019) (lf 14228807826) (lf 66528305946681) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 5973368903) (lf 68727329235005)) (node (lf 26939175854093) (lf 66524279136309) (lf 139103053717661) (lf 3318163)) (node (lf 119309428007063) (lf 630857) (lf 132506789404873) (lf 128653330300956)) (node (lf 53330676293657) (lf 5436432455) (lf 63779392733234) (lf 126458870415456))) (node (node (lf 11208417415) (lf 63225878454323) (lf 5973286937) (lf 2023647)) (node (lf 5570224147) (lf 33539064422427) (lf 123710025179345) (lf 3285391)) (node (lf 221203) (lf 15436669062) (lf 59380809154602) (lf 12215238710)) (node (lf 1324087979878400006) (lf 6510223377) (lf 66528306159701) (lf 138553901154406))) (node (node (lf 5033385995) (lf 3825639475) (lf 1117015867454554312) (lf 3227941)) (node (lf 86321931657363) (lf 35738222026797) (lf 133606435250403) (lf 123154966773776)) (node (lf 103914386186389) (lf 8560262142083443769480) (lf 68727060930605) (lf 12214640694)) (node (lf 1515697) (lf 1080978823225868432) (lf 138554908754132) (lf 1515697))) (node (node (lf 112160656171146) (lf 30790016876566) (lf 8389369941) (lf 3309875)) (node (lf 450583) (lf 139100906021021) (lf 135805190037671) (lf 10201374744)) (node (lf 2147696654) (lf 7315529805) (lf 62129655578704) (lf 138550948364346)) (node (lf 128654538793098) (lf 6241820755) (lf 66528238829624) (lf 128654538793098)))) (node (node (node (lf 4764803079) (lf 62125695672337) (lf 5906251846) (lf 68727262117948)) (node (lf 88520417992841) (lf 35737953542169) (lf 1835231) (lf 3309923)) (node (lf 7969714099905612644488) (lf 1745101) (lf 15638257865) (lf 138548935098396)) (node (lf 123705863938193) (lf 5369315398) (lf 134706483716307) (lf 136354475212896))) (node (node (lf 84122371432583) (lf 63225878437907) (lf 66526426865689) (lf 3195139)) (node (lf 10403094675) (lf 32989308600346) (lf 123709890896033) (lf 3342709)) (node (lf 3959644179) (lf 7047028807) (lf 130307900137643) (lf 15033811040)) (node (lf 15503581351) (lf 62128917192777) (lf 68727597867093) (lf 138554169589866))) (node (node (lf 13624254603) (lf 4094107701) (lf 6241804315) (lf 3162407)) (node (lf 1237015) (lf 68723570860085) (lf 827491) (lf 131951059927056)) (node (lf 121508719730829) (lf 876619) (lf 139104396091627) (lf 133053121708086)) (node (lf 1908873) (lf 696403) (lf 16712130743) (lf 1908873))) (node (node (lf 1140973575) (lf 100617327796375) (lf 68725987057749) (lf 3326269)) (node (lf 83573018345606) (lf 35738222010417) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 2214830105) (lf 3984911095072614334476) (lf 132507057856721) (lf 15435874368)) (node (lf 3020251149) (lf 5973385237) (lf 136905775456473) (lf 3020251149)))) (node (node (node (lf 2617434119) (lf 11879702673) (lf 1777753) (lf 139104664395965)) (node (lf 7674638256168252850316) (lf 11511308765289750364184) (lf 53332287299617) (lf 3228009)) (node (lf 7969822190145161560200) (lf 6912811079) (lf 16712016073) (lf 524323)) (node (lf 319523) (lf 1712209) (lf 133605898215603) (lf 16107044965))) (node (node (lf 13490069641) (lf 102816619585683) (lf 103972048137830297449857048) (lf 3293443)) (node (lf 12013723795) (lf 103916399583387) (lf 1013431976714698912) (lf 83572547584016)) (node (lf 85772310036618) (lf 14027399367) (lf 129207784521898) (lf 16107552880)) (node (lf 100617059360903) (lf 132506252353741) (lf 112434676557187076642734132) (lf 136355683172466))) (node (node (lf 11476885643) (lf 7852236853) (lf 6174687258) (lf 3162411)) (node (lf 204823) (lf 68723839311925) (lf 1892455) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 131957302051020) (lf 12482797626)) (node (lf 58827831861259) (lf 679955) (lf 1117028513516142774) (lf 58827831861259))) (node (node (lf 122887) (lf 828762948696850582) (lf 68725987057693) (lf 3227973)) (node (lf 1253401) (lf 35738154893360) (lf 66528037642343) (lf 11678220316)) (node (lf 2214797329) (lf 13758980237) (lf 132506990543024) (lf 16643981376)) (node (lf 7315267629) (lf 14832804051) (lf 1121531563521933528) (lf 7315267629))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768688294) (lf 14832803989) (lf 2072701)) (node (lf 95667176464518) (lf 1107986125593821334) (lf 139103322218701) (lf 3178841)) (node (lf 3246879176145877778440) (lf 614467) (lf 13282196222757368004680) (lf 123155772080156)) (node (lf 6510092321) (lf 14832738445) (lf 64329148555315) (lf 16643981379))) (node (node (lf 10134610055) (lf 1466419) (lf 8120967257) (lf 139104060407996)) (node (lf 3422724115) (lf 1531963) (lf 123710025212121) (lf 3244397)) (node (lf 237595) (lf 6912794631) (lf 59930564976683) (lf 16241279011)) (node (lf 1315106070263595042) (lf 7583965257) (lf 1108019114164240562) (lf 131956831289446))) (node (node (lf 2885804043) (lf 133053390700723) (lf 123709622395033) (lf 3277077)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 3394471143134332141588) (lf 14027399305) (lf 68726792478797) (lf 12214337590)) (node (lf 1515687) (lf 132505178546321) (lf 1135043461982863572) (lf 1515687))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 6510321741) (lf 3309873)) (node (lf 3691175955) (lf 68723570745373) (lf 57181517430822) (lf 10201071640)) (node (lf 2214780943) (lf 6241755211) (lf 62129722695729) (lf 131953878499386)) (node (lf 129204361715851) (lf 16242073746) (lf 66527500640313) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 1450033) (lf 5973368855) (lf 68726792364093)) (node (lf 44533509398543) (lf 35737953558553) (lf 139103053652125) (lf 3162467)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 16175145191) (lf 131951865233436)) (node (lf 53330676293649) (lf 5436432399) (lf 63779392602162) (lf 128657893703776))) (node (node (lf 13355901063) (lf 32439284424723) (lf 8120901657) (lf 2015454)) (node (lf 3422773267) (lf 32439015923739) (lf 123710025179297) (lf 3178869)) (node (lf 3959644171) (lf 1646665) (lf 58830449360938) (lf 12483674170)) (node (lf 1324114368157466630) (lf 7583965201) (lf 66528306159669) (lf 131957099724906))) (node (node (lf 9597722763) (lf 4094074931) (lf 1008925627771322520) (lf 3260709)) (node (lf 117108525703317) (lf 35738222026781) (lf 15705358563) (lf 9664503824)) (node (lf 121506572230797) (lf 1663051) (lf 110016382146554406048989228) (lf 126456051843126)) (node (lf 1908913) (lf 1080987069898653840) (lf 138555110105300) (lf 1908913))) (node (node (lf 1171471) (lf 30239925518358) (lf 6241820701) (lf 3326259)) (node (lf 3691175943) (lf 12685099164) (lf 127008828350631) (lf 126454038577176)) (node (lf 2147663886) (lf 5436448781) (lf 62129655578672) (lf 548928)) (node (lf 128655344099466) (lf 7852433491) (lf 66527433523256) (lf 128655344099466)))) (node (node (node (lf 1543626759) (lf 62126769446929) (lf 5906251798) (lf 68726725247036)) (node (lf 114908697043081) (lf 66524816023605) (lf 1843297) (lf 3342691)) (node (lf 7969822190145161576596) (lf 14228750536) (lf 136905372803273) (lf 1425443)) (node (lf 123705863905425) (lf 5369315342) (lf 134706483716275) (lf 138553498501216))) (node (node (lf 10268778631) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3227907)) (node (lf 12013707411) (lf 32438948806682) (lf 123709622460577) (lf 3252619)) (node (lf 3959644171) (lf 5973352521) (lf 129758144512202) (lf 1425509)) (node (lf 12282290311) (lf 53331750363153) (lf 68727597867061) (lf 133057014022256))) (node (node (lf 10403045515) (lf 3825639445) (lf 6241738779) (lf 3211559)) (node (lf 1677910035) (lf 68723570860077) (lf 860261) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 614411) (lf 132507057873101) (lf 136351656640566)) (node (lf 1044936280432230536) (lf 7718215763) (lf 16577880295) (lf 1044936280432230536))) (node (node (lf 1140973575) (lf 135801968418983) (lf 53332555767837) (lf 3350935)) (node (lf 100065759912082) (lf 35738222010401) (lf 1108013067185733798) (lf 136349643374616)) (node (lf 2214830097) (lf 14027432139) (lf 132507057660081) (lf 15704342592)) (node (lf 7315234859) (lf 7852499029) (lf 136905641238745) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 16174686383) (lf 6510288981) (lf 139104127525053)) (node (lf 7674638256168252850312) (lf 12416639129) (lf 53332488683600) (lf 3260777)) (node (lf 1269787) (lf 6912811079) (lf 1117024664621465800) (lf 15033172003)) (node (lf 352291) (lf 6510223437) (lf 1108019665061036242) (lf 16241279077))) (node (node (lf 13490135177) (lf 133603213631667) (lf 136904298930389) (lf 3326211)) (node (lf 14161207443) (lf 102816351084699) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 102265051635858) (lf 14564270279) (lf 1941613) (lf 16241770610)) (node (lf 127005875364007) (lf 123709085556881) (lf 139104933028083) (lf 138554706460786))) (node (node (lf 13624369291) (lf 7852171285) (lf 6174621722) (lf 3244331)) (node (lf 1677910023) (lf 35738221912093) (lf 57731273482311) (lf 10200834072)) (node (lf 8117414155484147122316) (lf 13691871370) (lf 138554371817676) (lf 123157785346106)) (node (lf 10994520700901422022666) (lf 7718199315) (lf 2039929) (lf 10994520700901422022666))) (node (node (lf 96216999387275) (lf 1107986675685277862) (lf 68725718491165) (lf 3260741)) (node (lf 48930482233367) (lf 35738154893344) (lf 62129454243913) (lf 100066027552796)) (node (lf 4362346521) (lf 14832771277) (lf 132506722107568) (lf 16912449600)) (node (lf 7315365933) (lf 16443416787) (lf 1121531563521933496) (lf 7315365933))))) (node (node (node (node (lf 1138823) (lf 96768768688270) (lf 16443416725) (lf 68727329366109)) (node (lf 95667109314694) (lf 1515577) (lf 123709890863261) (lf 3178845)) (node (lf 84122774184073) (lf 680003) (lf 13282196226605860028488) (lf 10469810204)) (node (lf 35736342732825) (lf 15906480269) (lf 64329148424243) (lf 16912449603))) (node (node (lf 11208351879) (lf 32439284441139) (lf 6510288921) (lf 1139544861982818492)) (node (lf 1812127763) (lf 33539064487979) (lf 123710025212113) (lf 3309933)) (node (lf 3959660571) (lf 15436677319) (lf 59380809351242) (lf 16643981347)) (node (lf 1368103) (lf 5436416017) (lf 2007157) (lf 133056342933606))) (node (node (lf 5033287691) (lf 133053122240658) (lf 136904298930329) (lf 3178789)) (node (lf 10182981059645284720658) (lf 1548349) (lf 106994141352965631956762658) (lf 9664200720)) (node (lf 3394471143134332141580) (lf 15638143177) (lf 68726792478765) (lf 12214362166)) (node (lf 1368201) (lf 132506252353681) (lf 138555110105330) (lf 1368201))) (node (node (lf 112710479126669) (lf 30790016974886) (lf 8389402717) (lf 3162419)) (node (lf 3691175943) (lf 95507501207548606221221916) (lf 56631426072614) (lf 10201096216)) (node (lf 1812127759) (lf 7315497035) (lf 62129722499121) (lf 133053390143546)) (node (lf 129205167022219) (lf 1744981) (lf 66528238960728) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 35737416605713) (lf 5973270551) (lf 68727262249052)) (node (lf 79724190736521) (lf 66524816023607) (lf 1008927826794610844) (lf 3228003)) (node (lf 119309428007061) (lf 1679561) (lf 136904835915977) (lf 133051376877596)) (node (lf 88521223381137) (lf 5436399631) (lf 63228495937586) (lf 131956428636256))) (node (node (lf 13356032135) (lf 63225878470707) (lf 66526963769429) (lf 3162371)) (node (lf 5570453523) (lf 32989308665898) (lf 123710025113761) (lf 3277173)) (node (lf 221195) (lf 5436416071) (lf 130307900334283) (lf 1425472)) (node (lf 12282355879) (lf 62128917192781) (lf 68727329415253) (lf 133056611369066))) (node (node (lf 10403029131) (lf 3557187605) (lf 1117012018828214424) (lf 3309861)) (node (lf 116558434312338) (lf 68723839311931) (lf 16242229475) (lf 126453501706256)) (node (lf 121508719763613) (lf 630859) (lf 110016824868412175078228012) (lf 128655075131446)) (node (lf 1515657) (lf 1080987069898621072) (lf 16712130803) (lf 1515657))) (node (node (lf 1140973579) (lf 101717107957911) (lf 8389369933) (lf 3211577)) (node (lf 100615582834835) (lf 16912982202) (lf 1108013067185963206) (lf 128653061865496)) (node (lf 1745010702) (lf 7315628109) (lf 62129655382064) (lf 15033172032)) (node (lf 3288703019) (lf 6241853525) (lf 136905775554793) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 1369129474381414416) (lf 5906153494) (lf 139104664527069)) (node (lf 6493974569610265067656) (lf 66524816023577) (lf 53332555800657) (lf 3178857)) (node (lf 7969822186296669536392) (lf 1630279) (lf 16712081641) (lf 12214255651)) (node (lf 88521156264080) (lf 5369282574) (lf 135805995344083) (lf 15435874405))) (node (node (lf 10268844169) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3260675)) (node (lf 14161191059) (lf 103916399648939) (lf 1013431976714764496) (lf 3187075)) (node (lf 102814874558611) (lf 7047094345) (lf 129758144512170) (lf 15436464230)) (node (lf 15503646887) (lf 62128917192721) (lf 112434528969722038816768052) (lf 136355548954736))) (node (node (lf 11476787339) (lf 7852204085) (lf 5570650139) (lf 3309863)) (node (lf 1677910023) (lf 68723570860061) (lf 893029) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 7181262859) (lf 139104127639757) (lf 138550679928886)) (node (lf 1400875) (lf 7718215763) (lf 16577880247) (lf 1400875))) (node (node (lf 139279) (lf 135801968418967) (lf 68725987057741) (lf 3178821)) (node (lf 100065759912070) (lf 35738221944865) (lf 1108012517094375590) (lf 138548666662936)) (node (lf 4362346525) (lf 14832738507) (lf 132506990739664) (lf 16107044928)) (node (lf 4094042157) (lf 7852433429) (lf 136905641238713) (lf 4094042157)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 8120901717) (lf 139104597410012)) (node (lf 7674638256168252833928) (lf 16711622839) (lf 53332488683552) (lf 3309929)) (node (lf 1946378259) (lf 843847) (lf 1925227) (lf 15435874339)) (node (lf 417827) (lf 7583965261) (lf 1108019665061036210) (lf 16643981413))) (node (node (lf 1138699) (lf 133602945163411) (lf 123709622493337) (lf 3350935)) (node (lf 12013756563) (lf 103366643826858) (lf 1013430876934635680) (lf 9663963152)) (node (lf 102265051635850) (lf 15638012103) (lf 68727060930667) (lf 16644423800)) (node (lf 127005338427527) (lf 132505178579089) (lf 136905641320661) (lf 138555109113976))) (node (node (lf 13624500363) (lf 1499191) (lf 5503533082) (lf 3309867)) (node (lf 3691192343) (lf 68723839311917) (lf 57731273252903) (lf 11678187544)) (node (lf 8117414157133615890572) (lf 15705137290) (lf 138554573168844) (lf 12483076154)) (node (lf 10994736873683535806474) (lf 7718199315) (lf 66528306077785) (lf 10994736873683535806474))) (node (node (lf 96216999387271) (lf 1107986675685277846) (lf 105181121531399715324264476) (lf 3293509)) (node (lf 48932092846103) (lf 35738154827808) (lf 66527500755017) (lf 102265050841116)) (node (lf 6509830169) (lf 15906513101) (lf 1085497268139327664) (lf 15704342595)) (node (lf 7315234829) (lf 14832836821) (lf 1121531563521802424) (lf 7315234829))))) (node (node (node (node (lf 1204359) (lf 96768768655502) (lf 9003002018649834406036) (lf 68727329366077)) (node (lf 1187857) (lf 35737953558581) (lf 139103322218653) (lf 3244381)) (node (lf 119307280507029) (lf 811075) (lf 136905372803303) (lf 126454307012636)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 63779392733266) (lf 15033213024))) (node (node (lf 13355835527) (lf 63225610018867) (lf 8120901705) (lf 1139544861982818492)) (node (lf 3422740499) (lf 33539064487963) (lf 123710025212065) (lf 3342701)) (node (lf 3959644179) (lf 13423403142) (lf 59380809351210) (lf 16912449571)) (node (lf 56628540137479) (lf 7584096337) (lf 68727597867123) (lf 136354877866086))) (node (node (lf 2885902347) (lf 133053390676114) (lf 136903761928345) (lf 3195173)) (node (lf 10182981059645553156114) (lf 35738222026805) (lf 106994141370980030466244642) (lf 9664225296)) (node (lf 121506840682651) (lf 15638012041) (lf 68727060930637) (lf 123157516910646)) (node (lf 1908903) (lf 1008921229187940496) (lf 136355885498580) (lf 1908903))) (node (node (lf 112159850864778) (lf 30790016974870) (lf 6510321693) (lf 3277107)) (node (lf 188423) (lf 95509714816837451367415836) (lf 128108608643239) (lf 123155503644696)) (node (lf 2147696662) (lf 6241787981) (lf 62129454063665) (lf 136351925076026)) (node (lf 102266259726474) (lf 5973385299) (lf 66528238960696) (lf 102266259726474)))) (node (node (node (lf 1006706695) (lf 62126769446957) (lf 5570617367) (lf 68727262249020)) (node (lf 97316511015053) (lf 66524279136281) (lf 1135028616360984732) (lf 3260771)) (node (lf 6789122479188201341064) (lf 1745097) (lf 16712016103) (lf 136349911810076)) (node (lf 123705863938201) (lf 5033746447) (lf 135806129692899) (lf 133055940280416))) (node (node (lf 7305658333200028598407) (lf 63225610002451) (lf 53332287332377) (lf 3187075)) (node (lf 10134659219) (lf 32989308665882) (lf 123709890961569) (lf 3309941)) (node (lf 483355) (lf 5973286983) (lf 130307900334251) (lf 1425475)) (node (lf 11745419399) (lf 53331750395921) (lf 68727329415221) (lf 136355146301546))) (node (node (lf 11476770955) (lf 7852171315) (lf 6241804363) (lf 3326245)) (node (lf 116558702747794) (lf 33539064504349) (lf 16242262243) (lf 128652524994576)) (node (lf 121506572181645) (lf 7181279307) (lf 110016824881924623227781164) (lf 131953610063926)) (node (lf 1908921) (lf 1728595) (lf 16712130791) (lf 1908921))) (node (node (lf 1140973579) (lf 135802102669491) (lf 8389369885) (lf 3277117)) (node (lf 100615582834823) (lf 16912982172) (lf 1108013067185963174) (lf 131951596797976)) (node (lf 1318945) (lf 7315496973) (lf 62129386946608) (lf 827456)) (node (lf 4094009387) (lf 7852466261) (lf 136905775554777) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 1369155862660481040) (lf 5503500310) (lf 139104664527037)) (node (lf 7674566190327676371080) (lf 11511056563710617616408) (lf 53332555800609) (lf 3211625)) (node (lf 7969822190145161576584) (lf 598087) (lf 16175145161) (lf 12482723875)) (node (lf 123156108083344) (lf 4966629390) (lf 135805995344051) (lf 15704342629))) (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3285391)) (node (lf 10403111059) (lf 103916399648923) (lf 1013431976714764448) (lf 3219847)) (node (lf 102814874558603) (lf 7047159881) (lf 129758144315562) (lf 15704899690)) (node (lf 15503515783) (lf 101553901350691461164236816) (lf 112434676543674628493180980) (lf 138554572243056))) (node (node (lf 13624270987) (lf 4094074901) (lf 6174687306) (lf 3326247)) (node (lf 3691192343) (lf 35738221977629) (lf 958565) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 7181262859) (lf 139104396091597) (lf 12482773050)) (node (lf 58827831877675) (lf 942163) (lf 16577781943) (lf 58827831877675))) (node (node (lf 122891) (lf 135801968320663) (lf 53332555702301) (lf 3195205)) (node (lf 100065692762246) (lf 35737953509409) (lf 1908841) (lf 10469269532)) (node (lf 6509830173) (lf 15906480331) (lf 132506990739632) (lf 16241279040)) (node (lf 3288702989) (lf 14564368595) (lf 136905641107641) (lf 3288702989)))) (node (node (node (lf 9597689991) (lf 16174686353) (lf 5973385241) (lf 139104597409980)) (node (lf 1204243) (lf 136901614297241) (lf 53332488618016) (lf 3342697)) (node (lf 1946378251) (lf 581639) (lf 59930565173323) (lf 15704342563)) (node (lf 811043) (lf 5436448785) (lf 1108019665060905138) (lf 16912449637))) (node (node (lf 1006739467) (lf 133603213598867) (lf 136903762026649) (lf 3244301)) (node (lf 14161240211) (lf 103366643826842) (lf 1859683) (lf 11678122000)) (node (lf 102264984453258) (lf 14564335817) (lf 62129722712141) (lf 16912859260)) (node (lf 127005875298439) (lf 132506252353737) (lf 139104664576213) (lf 127005875298439))) (node (node (lf 9887652997286160605194) (lf 31339772796967) (lf 1810525) (lf 3326251)) (node (lf 3691175955) (lf 68723839311901) (lf 57181517660230) (lf 100065759117336)) (node (lf 2214813719) (lf 1679437) (lf 1974385) (lf 126456320278586)) (node (lf 102816082649227) (lf 133604958691475) (lf 66528306077753) (lf 102816082649227))) (node (node (lf 79174434898054) (lf 9076626847213796245654) (lf 139103322218709) (lf 3342661)) (node (lf 48932092911641) (lf 35737886392352) (lf 66528037642313) (lf 10469507100)) (node (lf 4362346513) (lf 14027432077) (lf 1990771) (lf 16107044931)) (node (lf 96218744414351) (lf 16443449557) (lf 1121531562716496056) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efe35f82130e59 0x137a3e0c3a70721 0x13823e1c301060e 0xc4a3e2c199033e) (w 0x1efc2b747c7867e 0x1e2427c87908f93 0x1f3609781668f97 0xafa3e7c7670306)) (q (w 0x4bc3ad47d18236 0x1f5626484ec8fa7 0x17923ebc1830941 0x4bc3af47d989f2) (w 0x19f4344864c8fb7 0x1f7e18587dd8346 0xa0c3f0c1c304f9 0x1f96142827c8fc7))) (q (q (w 0x1a8a3f3c3730f8d 0x153432487e98d66 0x1fa433c47eb8346 0x8222a6c30b0a9a) (w 0x6e414047e983c2 0x8ec15e47ed81de 0x1fc6233870a8fdf 0x1c2a3f9c0e90f99)) (q (w 0x34413e47f58596 0x1fe609781688fef 0x13e43e447fb8306 0x60c0bf86c88ffb) (w 0x200621184a08fff 0x1284401c5e30add 0x8fc005480585fe 0x191435a8664900f)))) (q (q (q (w 0xbe2332c1a3046a 0xb143e84809859a 0x202e06b816a8fa3 0x63c3b6480d82fa) (w 0x20462a88574901f 0x190631f86b30c81 0x14ca409c1bb09dd 0xba43ab48158aa2)) (q (w 0xba415f48178ef6 0x206e14d810e9033 0x2a40ec3bf0975 0xc4a40fc135026e) (w 0x4ea410c48308fe 0x187209dc13d0012 0xc4c09ec5c706fa 0x20960dd82829047))) (q (q (w 0x209e3a384230ea5 0x1d1c3b6828d0f21 0x19b435b86469053 0x18dc333482b8346) (w 0xc2a31bc64b046e 0x18f4327482d8cea 0x94c3ee463d8346 0x175431542538616)) (q (w 0x1f7602982088c9f 0xaf2417c1c70bfd 0x80a418c2bf00b2 0x78429b483383c2) (w 0x20de2dd859c906b 0x17e241cc4c90a69 0x13ca41dc5cd0b76 0x13ca41ec1b10a16))))) (q (q (q (q (w 0x6ec104483f8376 0xb3416587109083 0x211616f82fc9087 0x211e3af82cb0e0d) (w 0x212638682cb0ec9 0x1cfa425c3d70eed 0x138a426c6f905be 0x20ac14c484f89f2)) (q (w 0x1f7416042998f3a 0x13043c547dd83be 0x214609187029057 0x15ea429c1df0409) (w 0x8e413e4855838e 0xd142bd485781da 0x14dc2674859867e 0x108c39e485b80b6))) (q (q (w 0x217e1be855c90bb 0x218602780550129 0x15ec2bb837d0ab5 0x219635a862c90c7) (w 0x219e0d180030c8a 0x1ebc434c28d0ee5 0x18bc316800290d7 0x18be2d3858a8c5b)) (q (w 0x1bca436c1eb0411 0x1cb2437c28b051a 0x1842438c729051a 0x12fc29948738b4e) (w 0x16402d853890eb 0x15402b853890ef 0x21ee14682fe90f3 0x81243ec5510a69)))) (q (q (q (w 0xb14310487f83c2 0x154430e48818b4a 0x2216116858c9107 0x221e2e785cd0999) (w 0x22262ea85d70999 0x812445c3ff0b8d 0x8b4157488d8382 0x22462b98558911f)) (q (w 0x137a449c53b0ae9 0x1efc39c489589ee 0x226629e8612912f 0x15b244dc28f0ef1) (w 0xb5437f489d8a7a 0x15d40e58578913f 0x228e1ff83129143 0x17e2452c4410625))) (q (q (w 0x10ac2f448a78b92 0x1dc426087729153 0x22b627b85fe9157 0x22be2fc81cf0bf9) (w 0xc2c00188650ce9 0x89411588668ceb 0x219630c85ca8457 0x12da458c3bf0625)) (q (w 0xb0a459c4bb06f6 0xcfc25b48b58476 0xffc30e48b78972 0x22ee01c83129173) (w 0x1ca245ec33b064d 0xa0a45fc0dd0c9e 0x166a460c23b0baa 0x188439f48c38802)))))) (q (q (q (q (q (w 0x18de31b81a2918b 0xfd41b781fd0fbd 0x51430886130526 0x59a0fec2fb0286) (w 0x8ec2d1436f81b2 0x23262d385e8918f 0x19d2465c46508ad 0x7f2466c34d06a6)) (q (w 0x233e0ba82df0246 0x23461a0833909e5 0x156a469c2df05f5 0xaac2c648d58702) (w 0x16942f242ab8a56 0x14f429248d789ee 0x236e1c5845a91b3 0xf4433a48dd82da))) (q (q (w 0x6a427248df87b2 0x18e4344865511c3 0xc7407388e38006 0x237c20b80e106a6) (w 0x137c1ca801509f6 0xd341a9831d09ca 0x110c21e831291cb 0x23a627b857a91cf)) (q (w 0xa5417f85eb0416 0x229621d88a491d7 0x116a458c3b91161 0x15d2476c3510246) (w 0x4840b348d591aa 0x1ae40b986d891df 0x23ce232845a91e3 0x1672446c88d0411)))) (q (q (q (w 0xec42b448f58476 0x185c2ae48f789f6 0x9040e082c10af6 0x13bc2cd85a3036a) (w 0xc3c19e833907c2 0x132429a8629064e 0x23ee0e384f491f3 0x132431488fd89da)) (q (w 0x14e41ac805b11f2 0x90247cc0090992 0x132447c85a303ca 0x105247cc0090c52) (w 0x35c18e88ff8856 0x1ca436e88f90e6a 0xeac2bd87389203 0x5fc39649038732))) (q (q (w 0xd435f807502d6 0x48c0ba8166920b 0x444065872d0df2 0x242603a816a920f) (w 0x241c0b781930d7e 0x3dc074843d120a 0x240439480090922 0x241631488ae9203)) (q (w 0x105421f80dd0db9 0x2414483c419063a 0x242e39a87290b7a 0x23e448589010e79) (w 0x24060c1872c91f3 0x1242485c3a70ad1 0xd9c22d490d8926 0x243e46f88cd0722))))) (q (q (q (q (w 0x105c03c842707b2 0x22d2488c16d082a 0x142c277491383ca 0x16fc2ae81b5122b) (w 0x18a418884c90b36 0x24661d084a0922f 0x16f448288a50921 0x13f426f491b8622)) (q (w 0x1a2434884c7119a 0x117c24e491d8c72 0x195426388e0923f 0xc31c86890d22) (w 0x4bc0b380e701c2 0x15fc39987130e5e 0xc74395803d0a3a 0x24860bb86f891c3))) (q (q (w 0x58c001891d072d 0x247618e80e701c2 0x1cf4470812f1222 0x244c395831d1236) (w 0x15fc39987130e5e 0x97401e83e50a3a 0x238647c89170e6a 0x1cc436e817d06dd)) (q (w 0x16f448288a5087e 0xbba488c11b0622 0x8ec2cf82bd0b7e 0x195248dc629103e) (w 0xc0d486390d12 0x39c07088e29247 0x1cbc48d872b0f9a 0x12fc12e803d0e26)))) (q (q (q (w 0x1cd418e80590a72 0xf1435f48e3922e 0x1ce420c8075097a 0x247427c841502da) (w 0x246c09d848109be 0x238c0b7890d0e62 0x12fc18e89110e7a 0x238408d80590a72)) (q (w 0x15fc39987130e5e 0x1cd401e83e50a3a 0x1be2470c8f9122e 0x183c23782c502b6) (w 0x100439f88e38c1a 0x166c2d285bf080a 0x2384028805b0a5a 0x5aa296c6290a76))) (q (q (w 0xc7420a48e180d6 0x1cd2488c0dd11f3 0x166c2648905120e 0xb0a483c6290b7a) (w 0x18a440385a30a5e 0x1e4213890e922f 0x5b420a841700ee 0x1cac18e80e9025e)) (q (w 0x1ccc389872f122e 0x1cf4005809f07ca 0x11e424e490f8e6a 0x183423688de922f) (w 0x105c03b8079084e 0xc74074816d082a 0x167c2d285bf0e7e 0x1cd4487811b017a))))))) (q (q (q (q (q (q (w 0x14ec39987130e5e 0x1cf4296800b0c52 0x201c0f34907920e 0x243e31485a30a72) (w 0x1b7248dc1c10af5 0x30c06880ed11fe 0x1f8a47fc00b047a 0x1cf418e88ff016e)) (q (w 0x8f42cf85bd080a 0x132439a89070e52 0x14b40058629121e 0x14b6296831106b6) (w 0x1be247fc7cd0e55 0x119c39f890785d2 0x1194462890f88ca 0x5f447f849d118b))) (q (q (w 0xff439886dd01b2 0x241420c88a5087e 0x44a47fc3110b7a 0xa0248ec6dd01a2) (w 0x6ce0d989258536 0x1b72493c4650939 0x24a606880d90366 0x1b740d9c0ef0365)) (q (w 0x231622f88c49257 0xc2a496c9010939 0x1194306467f8cfe 0x24be2d285bf0e7e) (w 0x1052498c0e90829 0x10ac49549299252 0x120403449299252 0x64c0188097097a)))) (q (q (q (w 0xe6403580750d7e 0x1b744668391072e 0x1064213842b07b2 0x1ca40748415082e) (w 0xc7448687311252 0x1c4c39788ff0e7a 0x18a41f283110e66 0x1cd4296800d000a)) (q (w 0x15740db891491ff 0x13242cd85bf121b 0x18a429688ff0622 0x23fe27c84de8a5b) (w 0x18aa48ac52d0c55 0x24ae29689298b9a 0x39c499c07902d9 0x24de0f28806926b))) (q (q (w 0x175449cc9310e51 0x24ee18e885d0c56 0x79a49ec1930975 0xe4249fc2410012) (w 0xc7449849418732 0x1cd418e89389287 0x251648a85d51273 0x1d44a3c0e902d5)) (q (w 0x252e0c986bf1293 0x23324a6c4b702de 0xe4420b807907b2 0x3a409188dd02da) (w 0xc7439987130e5e 0x253422f84810df2 0x1064213842b0dba 0x24542ea8729128a))))) (q (q (q (q (w 0x24ac39e893b0e62 0x14b639a852d07ca 0x127246ec8710bd5 0x248622f84891242) (w 0x24ae06e828f04cd 0x1cc449dc94d0db9 0x251620c885d0856 0x15724a7c2d5055d)) (q (w 0x10ac49d49518c06 0x174c48a493b8832 0xac140452d8a5a 0xa742ff4915805a) (w 0x25562d2860c92a7 0x24b24abc73f0b36 0x2566457892d8832 0x1cf442e84f911b9))) (q (q (w 0x164c39a873912b2 0x237639f846512ae 0x184c4abc2cd0e59 0x237411d872b08ca) (w 0x155439f85530a76 0x167a46ec52d0626 0x14ec23288dd12aa 0x14b418985550e7e)) (q (w 0x59c228841691bb 0x106425e816f0c1a 0xaca4acc0e91262 0x8ec395895b825e) (w 0x16940ea89590e52 0x2576111859b0a72 0x257e36e80d90829 0x22bc4b0c419088a)))) (q (q (q (w 0x258c47f873c92c7 0x1ce44ae84bf0b26 0x694272495d8e6a 0x1ca42e5829d04f6) (w 0x168c2d284bf12b2 0x1cc418e895d0b3e 0xe041bb853b11ba 0x1cd42aa873f06fa)) (q (w 0x237629683130aa6 0x1cc44aec93b1261 0x1cf427c831d1216 0x18a42ea85cd0e52) (w 0xe0429d873511ba 0x14b418985530e72 0x6d449b893e91bb 0x143c27684ef005a))) (q (q (w 0x166c2d185390b96 0x155446e84c90ba6 0x14b6296831306ee 0x104246ec3fb115d) (w 0x3a40b34937863a 0xe041be84b4927f 0xc4c45288dc92c7 0x25960c986dc91bb)) (q (w 0x15ac2f587bf052a 0x55437c49678e5a 0x22ba4b4c16f02ee 0x106442e896b8b4a) (w 0x2d44b4849d0c1a 0x14ec1f08465017e 0xe141c083110a5a 0x1aba4b4c5550e7e)))))) (q (q (q (q (q (w 0xc2c2db867d0d12 0x17942f583ad04aa 0x254427c88f70ad2 0x22bc39e895190ba) (w 0xc4c1f283f707f6 0x15fc399872f12d2 0x1ce439a852d0a76 0x25b625f88fe92d3)) (q (w 0x1064457859d0e7a 0x2d447184110b4a 0xf8439f80bf0182 0xc442aa8381070a) (w 0x1ce429683cf0a76 0x1afa471c735063a 0x240c25e896f8326 0x15a42b5820b0732))) (q (q (w 0x25c60e482809207 0x104421589030db9 0xfe439e851b09f2 0x238c18988dd07ee) (w 0x1ce429683cf0a76 0x1cd44b48731063a 0xe5c0b2845c8a37 0x105c07380e1119a)) (q (w 0x1cf4208842711bb 0x1c4c397831d115e 0xfdc1f283cf0e66 0x146c2a9831307f6) (w 0x9f228dc7350a5a 0x70c2ff48e38176 0x13ba481c50f09de 0x141934969836a)))) (q (q (q (w 0x19e4185497386b6 0x25d607482668cf3 0x25de277802d064d 0x25ee27b897989da) (w 0x9024bec12f0561 0x167429c8621056a 0xfec1fc835b121a 0xac14083e10622)) (q (w 0x71c0e78005000e 0x23f42968979064e 0x17e228dc51b0992 0x251449b490d8a0e) (w 0x251639e87350702 0x14ec399872f12a1 0x254639a873d0e72 0x12d44bfc3990ad1))) (q (q (w 0xfdc1fc89510e62 0x13e44a2831307ca 0xf3c29d857f0e72 0x174c39a852d0c52) (w 0x173439e85d50e52 0x3a420949458a36 0x1cd442e893692a3 0x1cc418e895c9303)) (q (w 0x154c18983f91302 0x1cd4394873d128a 0x18a42e985d50b9a 0x146e29683cf0a36) (w 0x1cb2296c5bb0c39 0xa7c140494591a6 0x26060c586be92bb 0x1afa4c1c3a70935))))) (q (q (q (q (w 0x3340aa49858322 0x15844aa88ae930f 0x255649884df0832 0xcdc4c4c4bf09bd) (w 0x1e41a588cd0a66 0x25624c5c3950722 0x255426f845f0ac2 0x19f43448691098e)) (q (w 0x262c1cc83a30616 0x169420b83d907a2 0x3a44988419115e 0x116a4aac31d0a3a) (w 0xd2c3958959825e 0xe424c5c533118e 0x12fc26f856111ca 0x1c4c397860d1316))) (q (q (w 0x262e394831d0e66 0xe641d589850979 0xd2c43a88e4930b 0x11bc37c89850722) (w 0x22bc2d2898b08be 0xc74248895512c2 0x15fc39987130e5e 0x146c39c831306be)) (q (w 0x1cc243ac62b0e6a 0x120c472c4191306 0x16ec29688af08be 0xc4c28d88750e7e) (w 0x19f418548758e72 0x258614a86dc92ab 0x16944c5c4bf0b35 0x263627c87d909be)))) (q (q (q (w 0x1cd24c7c5cb0b35 0xbea4c8c73911fe 0x15320c2c295030a 0x131c26f454d83f2) (w 0xc2c33e86890d22 0xc744c68427083a 0x15fc39987130e5e 0x1cf427c835f0a3a)) (q (w 0xc4c43a87350e72 0x26361de857890eb 0x22824c9c50509bd 0x14542ba49958772) (w 0x2666248862a932f 0x146c4cc83b9132d 0x1caa4cbc8750626 0x241e0978123120e))) (q (q (w 0x105414287f710e1 0xb14396818b05f6 0x1cfc30e86230b26 0x217418e849b08ca) (w 0xef429987310d7e 0xe641b988b106f6 0x146c4cb873d1142 0x62e43a83130e6a)) (q (w 0x17f243ac0750729 0x5f424e4997887e 0x10fc36e88af0832 0x62c23285bd115e) (w 0x266e18e84de9333 0x1cc445285f909ee 0x166c25f83111332 0x266639a818b0b7a)))))))) (q (q (q (q (q (q (q (w 0x1cfc29683fd115d 0x62c2de851b1332 0x26763ec87389333 0x1cd24cfc4651305) (w 0x151c2b4499d933a 0x11940c1849c9343 0x269602e835a9347 0x18424d3c5350a66)) (q (w 0x1a24352854b03f6 0xe841cd830b0cfa 0x1ccc397899f0936 0x23fa33ec4650a3a) (w 0x11fc30e499f863a 0x1afa4d5c5bf1353 0x26b61e2839910ea 0x1cf44d7c9911142))) (q (q (w 0x26ce25f89909363 0x26d639a831d0b36 0x11944dbc61d0e7d 0x26ee24d89b988be) (w 0x26f639a88950aed 0x26f24dfc0e90e51 0x26d445083c7043e 0x1cd4188831d1362)) (q (w 0xf1e2cd84bf0e7a 0x18724d8c9a30e59 0x21744d8873f1242 0x26641e349218e62) (w 0x26421e3c51b0316 0x12fc4d749b1863a 0x1cd439e89a7063a 0xf9433e892e935f)))) (q (q (q (w 0x21742df873f0b4a 0xc441e389af0e62 0x62e4cc851b0316 0x269a1e3c465093d) (w 0x1cd418e83111366 0x62c28d85cd0e7a 0x21d618e88748cfb 0x22841e283990d7e)) (q (w 0x19f628d87350cfa 0x18a425c83fd0975 0x173433e8920925f 0x79a33ec51b0316) (w 0x26cc2994921856a 0x1cd418e893b06ea 0x250e4a187349333 0x250a4d7c8210c39))) (q (q (w 0x22824ccc7291332 0x18a428d89991162 0x62c2e6873d0baa 0x260a33ec67d0626) (w 0x26ea4ccc7391372 0x26644d9c8a10732 0x146c33e873110ba 0xe4233ec18b0b9a)) (q (w 0x21c42f34999863a 0x1cd439c84f90b4a 0x19f42e6873d0baa 0xe644cc49b58316) (w 0x1cd44da88a11377 0x19f42c785330696 0x1f020c5c18b0a36 0x16943ec467d863a))))) (q (q (q (q (w 0x269618889a4936b 0x188c4c7850f12f1 0x24844d2831306ea 0x13242d1853300ba) (w 0x146c0c588390ba6 0x248627b85e48317 0x269639e897910ba 0x15d24dec5d30c55)) (q (w 0x48c22c49c18a0e 0x5a24e2c6f91387 0x272609189c780ea 0x272e13e802904f5) (w 0x1afa4e6c2b10e55 0x16644d349cf80ea 0x137a2ccc18b0a36 0xc7446e8411066e))) (q (q (w 0xfec2cc859d097e 0x1c4c397831307ca 0x1cd40c583cf0e66 0x237605980ce8b33) (w 0x231a41fc5d7107d 0x100443248c78baa 0x24362e7890c90cb 0x14020eec19b03b9)) (q (w 0x135c2db450189a6 0x140e26985028b6f 0x16e2282c4d30a09 0x135c2da45b989ae) (w 0x8de0ce82368b6b 0x8ca11ac19d0469 0x6640d44233833a 0x153e26a854e8353)))) (q (q (q (w 0x76a2a5c4d50a95 0x6640d541db8336 0x13160cf84c48357 0x131a261c19f0985) (w 0x173441744c7833e 0x240e2e7890293a3 0xa62332c19d0cc9 0xc0c46642998e4a)) (q (w 0x237e18288de919b 0xa31cc6390005 0x18c4001463b8c76 0x18ce31980028c63) (w 0x68a001c6350005 0x191c0d146358c8a 0x191e32481a28c8b 0x68a324c64b0345))) (q (q (w 0x19dc18541a38c9a 0xc2e33d830a8c97 0x1942326c6b50d15 0x1ad432c46518d6a) (w 0x18c635b86308cb3 0x192a322c6b70c89 0x1acc346464b8d6e 0x19ee35986988cef)) (q (w 0x191a319c6b30c65 0x1acc33c46478d66 0x1a2e354868e8cf3 0xa346c6a90d35) (w 0x1aa432440038d52 0xc2e354830a8c93 0x255231cc6890c71 0x19cc32b46898d12)))))) (q (q (q (q (q (w 0x197e339865e8caf 0x19c2335c6730cd5 0x19cc31d46718ce6 0x131618384c48c77) (w 0x131a261c3070985 0x134426244c7860e 0x130e26884c2898b 0x2242263c4d1098d)) (q (w 0x16442d467386fa 0x16642ca89a68d1f 0x26422ccc18b0a36 0x13dc2fc873d132a) (w 0x12fc20884df0832 0x16641e7851b0b3a 0x1a2234cc7350316 0x104434dc427083a))) (q (q (w 0x9fe13f87288d53 0x117420b8165072d 0x1644299834b0d67 0x3041e7851b0d32) (w 0x62c2cc831107c2 0x250a34cc735063a 0x1cf429983751276 0x17542e685950e52)) (q (w 0x146c2cc86990c52 0xc9c47d45958316 0xd6c18883e1000e 0x174c299805d12f2) (w 0x62c2ca84c91072 0xd444cc45958a36 0x253a34cc3990b33 0x1a6439a46b5824a)))) (q (q (q (w 0xbc42f346b7896a 0x22462b5860f10b7 0x1b7447dc12f06dd 0xbea49dc16f031e) (w 0xa5446949438596 0xd4422b494f8df2 0x26461c0857892ab 0x26561f080c10b39)) (q (w 0x26724ccc3330fbd 0xa5417f49d38772 0x275e2ab88a093ab 0x7a24ecc4fd0fbd) (w 0x2ec3f149db80b2 0x277e0f482c293bb 0x11624f0c009017e 0x14a24f1c6110fa2))) (q (q (w 0x18e433442a98552 0x165434c873693cb 0x5bc438894493cf 0x1cfc37c89e7125e) (w 0x175439a847f0902 0x18ac18985cd0e7a 0x1cdc1ff86b6925f 0x88c49546b78b2a)) (q (w 0xfdc21e85a10dba 0x24bc35b89e7096a 0x175439487350996 0x18ac18985cd0e7a) (w 0x10446f46b78b2a 0x115c0d383a3125f 0x138c2b4839708b6 0x14f427c8351063a))))) (q (q (q (q (w 0xdec450873f0e72 0x1ccc22f83811042 0x175439487350e26 0x1adc1af85cd0e7a) (w 0x25162ca87370c56 0x11324f3c123127d 0x12e425a816f1296 0x1ca439a89450d32)) (q (w 0x1adc18885cd0baa 0x1a662ca87370c56 0x168a35bc3f91185 0x1b72461c59d07f6) (w 0x64c0c8872d129e 0x1cfc39e86bf02de 0x16f41cc8075097a 0x16641cb83ff0b7e))) (q (q (w 0x1adc35983cf0b36 0x1be24a2c31d06a2 0x117c242894b91da 0x27864f083e0929f) (w 0x69439e895d0db9 0x179439480d101b2 0xcd4498841509c6 0x1dc03c88df0666)) (q (w 0x166c2cc83970b4a 0xc4c1af86b3079e 0x132c3898733128a 0x1cd418e83510c52) (w 0x1a662ca87370d32 0x1a624a2c0e9082d 0x4c40ed495d937a 0x27ae2ad857493d3)))) (q (q (q (w 0x27b639b88d90e71 0x20b432e89e90c59 0xc5c0f9836d0d12 0x115c22e8043063e) (w 0xe4c1c885250a56 0xd44389872f0e66 0x27be2ac89a893d3 0x15b24f8c04f02a9)) (q (w 0x38431d49f38f7e 0x18f24fac16b01ce 0x213417e49f785ba 0xc5447e49f98f7e) (w 0x27b425f839113f7 0x27fe2de890c93fb 0x280618f83170ce9 0x252e22f84811295))) (q (q (w 0x23b24fec5d313f9 0x261437c8a0388de 0x1a6439c894b13fa 0x165439b83510626) (w 0x273e4e7839293fb 0x23aa502c399078a 0x1cb436e8a078856 0x5bc50186f9031e)) (q (w 0x1cf44a58a05097a 0xc4c34c89fd13fe 0x252e2ca873706a2 0x117429283cf1315) (w 0x18844d489070a76 0x252c39f88210b7e 0xd4418986990ba6 0x116a4a5c5950e6e))))))) (q (q (q (q (q (q (w 0x4bc157873f0c16 0x8ec29d872b1352 0x88c49587290a4a 0x167c36e873d097e) (w 0x10f445283ff0b36 0xc4c1a8894b07ee 0x1a642e985950e6e 0x252e25f85249257)) (q (w 0x1afc3df83ab0ad9 0x261437c498b8322 0x25ee25f897a9353 0xeec4fec1910979) (w 0x26141c980750d7e 0x24ac4a78a030df2 0x27fe2ca873706a2 0x24224a7c94f0e6d))) (q (q (w 0x64436e86bf01b2 0x280c37c8a09831e 0xee44a784bd02de 0x1cdc49589ff0e72) (w 0x6fc140494f8b2a 0x282e0c884b893ff 0x1aca506c4850776 0x263c47e83cf062a)) (q (w 0x180c2e989ed097e 0x18e2507c73706a2 0x1e41b786910252 0x27b40b584c500ee) (w 0x1cdc1a887130e5e 0x1b74396817b01b2 0x13642bf8a0f088a 0x165449583110d32)))) (q (q (q (w 0xf3c2cf4a0f929e 0x13dc0d284f29423 0x24c42f58269062a 0x284e394887101d2) (w 0x1dc50ac31711bd 0x5ac209841500f2 0x28662e5859e942f 0x28624f0c23b13c2)) (q (w 0xabc22e8223079e 0x2784395812f059a 0x180c2e9873d1426 0x14ec4a549e18e5a) (w 0x141c2ba89791297 0x283c1dc835113c2 0x1a642e9894f0832 0x165439b892b0622))) (q (q (w 0x1d41d58392929f 0x283e16282fa93c3 0x273a50dc06b02d1 0x1f7a4e7c3990776) (w 0x48c1b74a1d83ae 0x68c2a08524943f 0xfa44bc8689097e 0x117414984f709fe)) (q (w 0x241c2f485e508b6 0x1ccc4d786230b4a 0x1a642e987130e5e 0x1cf41a8848306be) (w 0x1cdc495894f0e7e 0x22f2510c72d0b2a 0x149425f88fd0366 0x11345098a210a76))))) (q (q (q (q (w 0xc4434c85d30832 0x24ac39b873d06a2 0x59a509c7390b2a 0x2884483845d0816) (w 0x12f40b787390c46 0x1cfc4e784831426 0x165439b8351129e 0x1a6c4b34a219256)) (q (w 0x13144bc869109ee 0x288429d8525097e 0x1ccc39c8a13097a 0x174c26c857f0e5e) (w 0x1cf4241835f0d32 0xd444a7873f139e 0x275c49585950e6e 0x1cfc39b8351139e))) (q (q (w 0x16562ca892b129e 0x283c142850f0bf5 0x111436e872d02f6 0xdf434c85d3097a) (w 0x165429685bb0c42 0x253c39f892b0906 0xa14507872c92cf 0x259c0b784ab0bfa)) (q (w 0x25742ca85bb0c42 0x174c4a7873f0906 0x1ce22cac92b0d32 0x1f9234cc7371132) (w 0x225c17e47e58446 0x253e28585749257 0x18324aec3dd1199 0x117c4e149678a76)))) (q (q (q (w 0xc4c24083d70df2 0x1cda4e7c5950e76 0x14ec29e8a13934e 0xf5c4e14a21897e) (w 0x288e2e7862a9387 0x184c512c53b0af1 0x1842513c8450416 0x161422c4a2985aa)) (q (w 0x184235ac6110d6a 0x88c2c54a2b8b0a 0x4bc3958a2d93c6 0x1cec2d383d708b2) (w 0x3642094a2f8b2a 0x1b74519c42b1463 0x15744d34a35831e 0x1aa251cc4cd146f))) (q (q (w 0x130c47e8691062a 0x28e426c8587097e 0x1cfc2d38a2f08da 0x147439e872f0e66) (w 0x1aa62ca873b07ae 0xf240c98a1f0db9 0xf5c22c4a2f82de 0x1be420281569473)) (q (w 0x46c48381230c42 0x23342138410920f 0x5a407080e7071e 0x1cb251dc45d02ce) (w 0xc5c2084a3d82ea 0x11f43438679084e 0x117451d8a3d069a 0x1cbc39989071472)))))) (q (q (q (q (q (w 0xf5c1f284930e26 0x48c51d46878c06 0x28fe51a8a3d8df2 0x1ccc354868702de) (w 0x273c18983e50e26 0x165439d83d70e7a 0x1aa629d85328d0f 0x169c23782df0c21)) (q (w 0x290e17486209483 0x161c522c4bf146d 0x2906520872c948f 0xc54524c8fd0e69) (w 0xd444f486b30982 0xf9425e839907ae 0x1cdc39d89cf0626 0x1a1e3438595099e))) (q (q (w 0x1a1c0b783d7147d 0xc4c1f287130e66 0x1a1e2ca873b0e7a 0xf5c51a8a2f0df1) (w 0x12d425b85950e76 0x1cf44e786870c52 0x28be29d85688d0f 0x1fda51fc0250015)) (q (w 0x10422e47f78446 0x10645184a4b8726 0x10f4527c6dd149b 0x165439d831307ae) (w 0xa3c2f446878d0e 0x294e507862094a3 0xc7c52ac3171199 0x284a52cc12914af)))) (q (q (q (w 0x281429d84bf0a3e 0xf5c2d3860f0b0e 0x161a28fc5950e76 0x1a2434e4a138b4a) (w 0x57409b80668d3b 0xb34065872b02ae 0x180c28f82c5109a 0xf5c1898a330dba)) (q (w 0x1cec4e784bd078a 0x1cf4343872d0b2a 0x1ccc4838a3a8a3f 0xf5c18983e50e26) (w 0x296c28f873e94b7 0xf1435f872d02fe 0x1cec39e89cf097a 0x179228fc6870b2a))) (q (q (w 0x2932343c58712f6 0x165439d897b87ae 0x294e529873e949b 0x147c21e8a4d0db9) (w 0x15444d3451f8626 0x28f60c78a3c949b 0x1c4c399842b0dba 0x1ccc51e4a5b82de)) (q (w 0x232251ec16f0e26 0x175c3154a5d852a 0x28c651886dc94bf 0x28f61eb8a5b147a) (w 0x7ec2a586890d49 0x191434b850094b7 0xc4c1f28a3c94c3 0x294a51ec5950e76))))) (q (q (q (q (w 0x147a529c29514ba 0x292228fc73d147a 0x59a51ec315063a 0xdba524c0d902e2) (w 0x290437c4a5d82f2 0x28a62378a2894c7 0x1f7a532c4bf1479 0x5b2533c5490a8e)) (q (w 0x1034534c8cd0252 0x28144d6831f062e 0x1afc03a87130e66 0xc741ca49ad878a) (w 0x57c18b841694d7 0x18f422c82fb0cfe 0x7e42a386050c0e 0xa1427b856f0ad2))) (q (q (w 0x16942d785fd0bf2 0x1cbc3998739148e 0x29b630183d70e26 0x29be00d80e114a9) (w 0x28144d6816b0822 0x1afc03a87130e66 0xf1435f817f078a 0xe641f2872d14da)) (q (w 0x165439d83d7097a 0x10ec4e784b70c52 0x28ba4d6c3130a3e 0x17e430e873909ee) (w 0x26b439f85c11106 0x12dc31484bd0732 0xc4c28f843b139e 0x28be29e8568935b)))) (q (q (q (w 0x13b448384f70e7e 0x1ce418a873508ba 0x27a450286b30982 0x26b439b84cf06a2) (w 0x12f4314839907ae 0xf942ca873b096e 0xc4c28f843b139e 0x26b62e088ae920f)) (q (w 0x1be42fe828511a5 0x29b452389850b4a 0x1cfc0b787390e5a 0x11bc5134a0587ae) (w 0x282439f86f9109a 0x18ac2568a050e5a 0x10ec4e783e5135a 0x241c0b783130a3e))) (q (q (w 0x1f224d6c5950e76 0x20b40c88739073a 0x18b437c84f70a0e 0x4b4094812312f2) (w 0xc7418b845d0e6a 0xd441eb86b3063e 0x1ccc4d68737099e 0xc4c1f287130e5e)) (q (w 0x165439d89070a3e 0x1b7406e84168f93 0x1ca418e894d07ae 0x18a42e785d10e6a) (w 0x147c21d89cf0f92 0x147e2ca873b0626 0x17f23e4c5590c39 0x241e30882850b4a))))))))) (q (q (q (q (q (q (q (q (w 0x1ad24a6c2cd05f9 0x271235ac46f024a 0xf5c28f845f090a 0x11624d6c5950e76) (w 0x26da4e7c12308de 0xe524dbc5a50b4e 0x1d44db858714ca 0xe641dd837d0d7e)) (q (w 0x147c1eb89ad097a 0x26b62ca873b0e7a 0x1afa4eec0c113b9 0x275436e4a059392) (w 0x5bc0c7872d0f7e 0x2904411873e93ab 0xee439c89d50df2 0x1cf428f83110776))) (q (q (w 0x2712513c5950e76 0x1162532c6f908de 0x1be40918a3b08d6 0x1ccc1eb846b946a) (w 0x1cec39e8a3b8e26 0x26b64d6816f0b2a 0x1be4536c19113a9 0x12145314a419482)) (q (w 0x290439c83b9096a 0x147c39e86291166 0x12d2520c5950e76 0x290439f8483144e) (w 0x147c4d686291166 0x289e11182be935b 0x2c40664a418236 0x15d2531c15d02b2)))) (q (q (q (w 0x128c3154a7189ee 0x274c1eb868694e7 0x165439d851f0832 0x1cec53985a70972) (w 0x1a1c4ce49d38b2a 0x154c490857494e7 0x1a1c39a49218b4e 0x1cdc1a886b3063a)) (q (w 0x12a41eb8a731242 0x169c20c851f13a6 0x1a1e39e85950e76 0x1ca420982610b15) (w 0x169c4ce85d71192 0x1cdc22f895493a7 0x274c1dc89210972 0x165439d851f07ae))) (q (q (w 0x1a1c20c86290e7a 0x133c51e84108d0f 0x274e28f85950aaa 0x274a51ec5c70c39) (w 0x28f42ca873b07ae 0x147c24185950622 0x18a409e84b893a7 0x1a1c39f848313a6)) (q (w 0x106428f83110b2a 0x146c2ac413d935a 0x1a1e18985bf1372 0x1ce41d3873b0936) (w 0xc7c02188de93a7 0x27a429587c10726 0xe9c389873306a2 0x1cdc26489a493d3))))) (q (q (q (q (w 0x1a2434884c513d2 0x179424d84ff08c2 0x1cec39e872f0e66 0x1cf44ce84d9074e) (w 0x26764e9835f0e72 0xd4404c806b0725 0x15b439b820b112e 0x14ec1c2855506fa)) (q (w 0x1ce41d3849b1372 0x29d61ba853294e7 0x274c4ce85a514e5 0xef44c082fc933b) (w 0x26062bb85750416 0x117c31182c50e5a 0xe642ba49d38aae 0x274e2ab89d30936))) (q (q (w 0x1a24262831b0821 0x166c0d1864d079e 0x75c25f82930c6a 0x1cac29485250e5a) (w 0x118c4dc88c50a76 0x1cec389872f0e66 0x132c26c850094e7 0xf3c325859b0d2e)) (q (w 0x126c22b83350736 0xc4c1f285bf14e6 0x17a42f284f713a6 0x1cbc399873706a2) (w 0x14d24e9c55f0e76 0x188c2c8890f03ce 0x115a539c45f1372 0x16444d94a778696)))) (q (q (q (w 0x29da4d9c18b0a36 0x269c299835914e6 0x146c0c583cf1366 0x274e39d873d13a6) (w 0xabc20881311401 0x230c2cd8223079e 0x149418981d9097e 0x155c39582c50a52)) (q (w 0x26e446286210a76 0x1ccc22f846307e6 0xd442d287130e5e 0x14940f9854e94e7) (w 0x12fc3518a798a56 0xe841cd859b0cf2 0x115c24d83cf07a2 0x1cbc399835114e6))) (q (q (w 0x29ce2d2855f0e7e 0x220c53dca75134d 0x29cc39b851b1366 0x1cec39f89d30b4a) (w 0x1cb428589809367 0x117c2ab8623058a 0x18741bd894e9303 0x26cc4ce494f8aae)) (q (w 0x243c311499d8e7e 0x174c49c490f88be 0x1cec4ce89398baa 0x88c13e8870933b) (w 0x26dc2f4858b050a 0x18ea4e9c41301a2 0x11740238a7d814a 0x18ea53fc3510a52)))))) (q (q (q (q (q (w 0x29c525c8cd1496 0x14ec53f84c30b1a 0x1a2433f869113a6 0xc7c22f846308c2) (w 0x104c24d831d062e 0x1ccc39c83a70822 0x274e1eb87130e5e 0xc7c2318a7f0cfd)) (q (w 0x10442098457062e 0xc4c39b83e506a2 0x1ccc29d85570aa2 0x104a540c7130e5e) (w 0x17a41428295123a 0x28f44db84050e5a 0x2a042bf845f1372 0x2476398873d07ae))) (q (q (w 0x104422b83890935 0xf5c4e9891d136f 0x19d2541c73d0e62 0x14042f24a8580f2) (w 0x29e426085810a03 0x192c33c86970d46 0x192e1a8895507aa 0x292a34bca830e7d)) (q (w 0x19fc2eb872901c6 0xc7418b831f0e6a 0xe9c1eb84110826 0x118c389872f0e66) (w 0x247439c4a4b88c2 0x228248ec7311496 0xe6c32587370aa2 0x1ccc24d83990742)))) (q (q (q (w 0x260c39c873f0e5e 0xf5c4db4a4b8e7a 0x1a5c48e8a4a9507 0x1a5e39f8731133a) (w 0x2476244848b0625 0x14ca4cec3cf08ad 0x13241e78a4b94ee 0x217434b4a778316)) (q (w 0x239439c46978e62 0x2a1e31e86a691cb 0x1ca426188850e55 0x175c53f8691118a) (w 0x1cd4344867f07fe 0x13fc22489d3063e 0xf5c208841309f2 0x1c4c39787330ad2))) (q (q (w 0x118423183a70832 0x221639c873d0e62 0x14ec4dc83ff1479 0x117c398857f110a) (w 0x23160da8924910b 0x1cec34383110891 0x1cfc39888e5110a 0x1a1e10f85788893)) (q (w 0x126c1cc83a90d7e 0x22e61fe88b8910b 0x239634b892d0e61 0x28f2492c3d71501) (w 0x15fc492892d9172 0x24e44d949258832 0x117c492873b0832 0x1cc434b844911ca))))) (q (q (q (q (w 0xaac22e44498e7e 0x1a5e097845c8557 0x126c1d0839b0c95 0x23960c482fa8c97) (w 0x16242f384f90985 0x1a440d1824b04a2 0x18442a485470d12 0x260c219842d0c1a)) (q (w 0x14f430649258b4e 0x11942d389251273 0x26ce1eb8586924b 0x1a440d184c30b56) (w 0x13e427f820f0d12 0x118c1d385690ada 0x124c22449d388c2 0x1cbc389873d124a))) (q (q (w 0x1efc4024a818e66 0x1be436e818d0e5a 0x127c2508467086a 0x108c4c14a8982de) (w 0x274c3964a8b8e7a 0xc3c2bf8a3d0a76 0x117c1d38a891502 0x1cf4492873f1516)) (q (w 0x2496399872f0e26 0x104c22e804114f9 0x1f041c9801707ae 0x19fc42e892506a2) (w 0xcac545846308c2 0x1ccc1d38a891502 0x249639e87130e5e 0x22124e9c6a30a95)))) (q (q (q (w 0x224a442c73f0aa2 0x169c2f2860d09ee 0x221624d8399110a 0x184412885450345) (w 0x169c46486890c1a 0x1cdc4aa864b07aa 0x126c1d0839b110a 0x1c4c397873310ba)) (q (w 0x192e49287390e7a 0x28f2442c1890e59 0x23ac3964a7d861e 0x154453f87369503) (w 0x29fe389872f0a76 0x1afc0c68a810db9 0x5bc25083990752 0x19fc53f8a7d0892))) (q (q (w 0x104c208831f062e 0x124c397873307ae 0x118c22f873d0afe 0x1cfc23386f908c2) (w 0x249439c864b08ca 0xc344d3444990ba 0xcf419c85748c97 0x15e41a08576924b)) (q (w 0x29fe16e81a294fb 0x192e264864b14ed 0x29de2e984c9131d 0x18b422d8041072d) (w 0x10542728019119a 0x1a244168691098e 0xf441ec849b0736 0x1cd4540c31d136e))))))) (q (q (q (q (q (q (w 0xc3c1958a771513 0x1ccc28e85510a36 0x112439d87130e5e 0x26dc1e78a8b0e72) (w 0x4c1cb4a8b90ba 0x237c546c31f082a 0x126c02383a10736 0x1cdc1a8845b0a52)) (q (w 0x1c4c399853b1516 0x1cd2545c85d136e 0xcac4d38a810992 0x1ccc28e818b061a) (w 0xf3c39d87130e5e 0xc742624a81936e 0x11c547c3970a56 0x1a44546862d0082))) (q (q (w 0xe841cd8689105a 0x1cdc1a8845b0936 0xf641e88a8b1502 0x1c4c3978733136e) (w 0x1cda540c85d0892 0x13242994a8b8faa 0x17ac12a85b69523 0x2a560da84f29527)) (q (w 0x1f02549ca930bc9 0x2a2a3e0c411089e 0x1cd42e984c513d2 0x1ccc34486910e76) (w 0x2a4c27b831d0e5e 0xc5418b830b0d5a 0x118c39787330f82 0x26924f4c46108ca)))) (q (q (q (w 0x1a44344832b14e6 0xd4429284bf098a 0x1ccc29d85510e6e 0x1cfc23084630e5e) (w 0x1cd439d85d308ca 0x2a0442e89e90e72 0x2a524d2c73d0892 0xc4c2858871124a)) (q (w 0x26e42d285bf0bd2 0x1cec4c085d3134a 0x1ce439a84650e7e 0x1124540885d13d2) (w 0x14a439b48718e7a 0x2732492c53b0aa2 0x2494311890f058a 0xe5c1d088df0086))) (q (q (w 0x113c2288a8d0722 0x1ce4438831d0822 0x1cf4389873313d2 0x119439f846308be) (w 0x112642e84491502 0xe4242ec1b50501 0x18ea438c36706c6 0xe541c880450026)) (q (w 0x1aac27b8a92924b 0x13142e9864d09da 0x1aae25f87350e76 0x174c28d85090fa9) (w 0x269634884c29303 0x15324dcc379012d 0x15362b4856f06da 0xd8c29249cd89f2))))) (q (q (q (q (w 0x19ec35149e986da 0x29ce31e869e8cf7 0x62a540c6150ae9 0x24e2545ca77061e) (w 0xc342ae4a958b4e 0x13ba54bca910a36 0x14d254cc4f5067a 0x29c426f458f8b1e)) (q (w 0x2a6e03b867494e3 0x2a4454ec375134d 0x9141614a9f8992 0xcfc1a288109543) (w 0x2a9609b82c09547 0x10644904aa783ca 0x147c39e83b9135a 0x12e2490c4490e62))) (q (q (w 0x110c5184aa99162 0x39c20b4a318832 0x130c11888cd063a 0x1a442c3858b08ba) (w 0x116423684690d12 0x1ccc09e832b025e 0x28d428e87130e5e 0x1cfc2d38a290df2)) (q (w 0x1cf4224873107ae 0xd4434b4a298e76 0x28a439b83d70d2f 0xd144f54a298e76) (w 0x1caa556c4b51557 0x259444b4a299452 0xb3417d82fd052a 0x1cc439e816f0e5a)))) (q (q (q (w 0x258417d48978892 0x12d43968443059a 0x1cf455488b102de 0x2abe18784490e62) (w 0x1cb24d8c9b10e69 0x5bc42c820b129a 0xc3c4588aa9096a 0x28d425d4ab18b2a)) (q (w 0x14243ea83cf0676 0x22c439e85d31516 0x1b72559c595061e 0x10642218415117e) (w 0x1cd418e893b0976 0x1cfc558848f1566 0xc3c458830d0e56 0x28a422487310b2a))) (q (q (w 0x142448d8a98917f 0x110c4af491b8992 0x11bc0fe495f8832 0x5bc49d86f90e5a) (w 0x1cbc3998957097a 0x1124398873d0e26 0x24d446f41fd825e 0x116c22c834d06a6)) (q (w 0x257c0fe845f126b 0x4bc48d8735063a 0x1c4c39988bf0c52 0x22c4195872b0e7e) (w 0x1cc45148595061e 0x2aac25d41fd8892 0x1cfc557848f1276 0xc3c458830d0e56)))))) (q (q (q (q (q (w 0x11243988a290b2a 0xf3c4c748bf83fa 0x4bc265845d1277 0x22fc31489eb0a12) (w 0x22c40fe873706a2 0x1654187830d0e56 0x7f622487311452 0x2a5c545834b1339)) (q (w 0x22fc52289b0917f 0x1654186873d12af 0x7f422487311452 0x14f4154845a933b) (w 0x267439b869906a2 0x7f439c872b0e7e 0xd6c00483e08553 0x131c4d88a971516))) (q (q (w 0xc342bf873d0a3a 0x1a2434881fd061e 0x11b4397873308d2 0x1654195873f0552) (w 0x1a6622487311452 0x117449dc4bf1275 0x1cdc097835111b2 0x117c45b86290d32)) (q (w 0x7f439c88970552 0x1cac5148595061e 0x7f639f84490e62 0x15f2154c9210e75) (w 0xbc4105860f0a76 0x13dc37c872d108a 0x11342f285e9031e 0x2aa425a816f0832)))) (q (q (q (w 0xee4188873d0b4e 0xf5c4aa46998a3e 0x1cdc34c845f112f 0x1cec22487310552) (w 0x1cb452986dc8553 0x12d40b784190886 0xefc187873d1552 0x28b234cc4490e62)) (q (w 0xf5c34c892188be 0x170c39e873b0b4e 0x1cfc0fe82a9061e 0x4f425589ac8553) (w 0x1cf451a8a648b87 0x1a661eb84490e62 0x12f24cec0e71199 0xefc51886991242))) (q (q (w 0x169c15483d70b86 0x7f439f873d0e76 0x1052154c4490e62 0xd1446a492181ba) (w 0x26b62f0861091ab 0x2acc36e89110e69 0x12ec24784190886 0xefc187830d1552)) (q (w 0xaa432787290b2a 0x1cd2514c4490e62 0x15d406e898111f2 0x110c19d83450dba) (w 0x26062ca83bf0832 0x1afc36e80751015 0x12d42478191031e 0x1ca4514816f1302))))) (q (q (q (q (w 0xefc187830d0c9e 0x112439882a90b2a 0xefc1868aac9017 0x260622487310b2a) (w 0x12ec504c16f1411 0x202c4c0848f11aa 0x16541df830f061a 0x202e22487310552)) (q (w 0x1be4467c46f119d 0x1cb450386dd031e 0x1c4c397873302de 0xf3c11d8a1891ab) (w 0x18a449884110e52 0x115c094899c9303 0x15d250cc459082e 0x137c27b85dd12ce))) (q (q (w 0x28641e7898f097e 0x12f422f8981083a 0x1cd418e895f11aa 0x1cfc39e87130e66) (w 0xefc195830f03fa 0x202c31482a90b2a 0x27aa46ac4490e62 0x18a446a85091236)) (q (w 0x165418683bf1016 0xaa622487310552 0x112439886990279 0x278a09ec73b0e7e) (w 0x88c34c88b708be 0x1cc409e83d70b16 0x1cec2d381fd0892 0x232209ec73d0e7e)))) (q (q (q (w 0x1a6620c844312c2 0x14f4405c3c113e5 0x1be4303898a91ab 0xa542f488d305f6) (w 0x1124398873d0e5a 0x106422186dd02de 0x1cb248dc4490e62 0xf044ea896193f2)) (q (w 0x22dc0b7891b096a 0xaa439c873f0e7a 0x1124398813d0b2a 0x1be442681849237) (w 0xaf44ed82be830b 0x1cb40c38960909b 0x1f520c3c6bf0df2 0x6144b249618ba6))) (q (q (w 0x13120c2c72d030e 0xd4431a89ed0c9a 0x22fc309873705ba 0x16cc2d8873514ce) (w 0xa542f585e909f2 0x1ccc20c84430dba 0x1cfc39e87130e5e 0x1654195857f0e72)) (q (w 0x1cda0c3c4490e62 0x15b445f89658a7a 0xf043fe87bf0e6a 0x1cb40c384bb0732) (w 0x165439c873f0e7a 0x1cd245fc4490e62 0xaa445f496792c2 0x29b409e891b08be)))))))) (q (q (q (q (q (q (w 0x1ce439e891b091e 0x1654187830d0552 0x4f62248731027a 0x1cd42b687d512c9) (w 0xd0419c87fd0f7e 0x1efe2ca83990782 0x1f562d985b114cd 0x23623fec6130c22)) (q (w 0x22fe1a889551276 0x22fe45f89570e6d 0x23520c2ca6d0309 0x291c25e87370732) (w 0x1cfc2d383d70d32 0x1a66396830d0e72 0x11b406c817b142d 0x106422181870dba))) (q (q (w 0x1a6439d87bf097a 0x1cfc39e87130e66 0x170c31482a90e72 0x1cb42248731027a) (w 0x169c1eb8a2c830f 0x1a6445f873a8d33 0x1cfc39e818708be 0x18a4154873903fa)) (q (w 0x4f42e1830f061a 0x1cda09ec4490e62 0xe541a8831d12ce 0xce435f80750726) (w 0x61e1cc83c10682 0xaa439c81850279 0x4f622487310e7a 0x26820c2c55d0a65)))) (q (q (q (w 0x14244f541fd873a 0xc4451e42a9861a 0x22dc25c851f06fa 0x121c4e186f88d33) (w 0x1cc409e869908be 0x28f234cc73b0892 0x28ec39846bf8aae 0x5bc39e873b0892)) (q (w 0x142426646998d32 0x1efe2a88811134e 0x12f439a834509d9 0x1acc22f8315063a) (w 0x1cdc267835112aa 0xc3431483bf0f7e 0x1a641eb813d0b86 0x22fe39d84490e62))) (q (q (w 0x12f429d83991015 0x2712405c30f147a 0x28c4405845f090e 0x4f42e188bf0e72) (w 0x1124398869907ae 0x5bc23545c38e76 0x1ccc39d83d70b86 0x1124398873d0e26)) (q (w 0x36c32b81a888d7 0x138c20a8693051e 0x13e418e84c70bd6 0x14744b087351362) (w 0x1ce4235857f0e7a 0x175411d827a8b87 0x1cd418f89888caf 0x192c466853309ee))))) (q (q (q (q (w 0xf641a585511022 0x116422d873707a2 0x121c37c812311da 0xcac389873308be) (w 0x149234cc595077e 0xc7429d83510d56 0x257c2ba873707a2 0xcec1a28aa31462)) (q (w 0x1cf434c84bd0832 0x16541df857f0c06 0x4f4224873108d6 0x61e0c385948d33) (w 0x237c096807702d9 0x233439b85250a7e 0xc7418f85c30d56 0x1b741e883d9081e))) (q (q (w 0xcec1a28a3112be 0x1c4c39984190886 0x15fc09e86030e7a 0x1ce423585950656) (w 0x170e22487310d32 0x121c37c81231269 0x61c2e184bd08be 0xcac09e87130e66)) (q (w 0x1124398846b0b2a 0x46405780ce827b 0x281437c40af822e 0x281c36e818f0326) (w 0x4f40b7873d0e5a 0x1cc42358595077e 0x220417d446b8892 0x25bc36e45c38bd2)))) (q (q (q (w 0x5bc0918a49138e 0x11ac39c8a6d0df2 0x1124398873d027a 0x112631e86b0827b) (w 0x11ae29983810ab9 0x1a66323865b03b9 0x1872355c69d0a05 0x91c141480b8aae)) (q (w 0x11c420d849a917f 0x13b419d897891ab 0x111c21f83129237 0x2a12223c6dd087f) (w 0x1004453493580ee 0xff41bd87c69277 0xc3c28988a68f8f 0x257e2a9857492af))) (q (q (w 0x17fa4b2c50d114d 0x141c4b7c5770392 0x17fa4c0c5cf0aa2 0x153427b89898542) (w 0xfb421284210dba 0x1cbc399849f0942 0x1554189498b8c06 0xe9c3eb872c9343)) (q (w 0xe6425047d78832 0x154428385751202 0x72453e49018832 0x270e16682fa9363) (w 0x9124e2c6530355 0x275615e82c1017a 0x276e1878341114d 0x184a4b2c5cf12c9)))))) (q (q (q (q (q (w 0x1cb416f88450aca 0x19640ed49e382de 0x4a446646598c6a 0x232c50c8459063e) (w 0x10841eb87130e66 0x1cfc2328a830836 0xa0a465c7310e76 0x249420b49f38472)) (q (w 0x233439c831f074e 0x16342d280ab121a 0x1c4c26c84c30b0e 0x1a24348867f07ae) (w 0x24363978733069a 0x1a442fc84c31425 0xc5c2a6868909ee 0x11844c584970f82))) (q (q (w 0x1474397873308c6 0xf5c2e784d90c06 0x15364c08739074e 0x115c210841b1219) (w 0xf5c2a68a8308b2 0x1cc428e873b027a 0x12fc481454d9196 0x254a486c5a50b0e)) (q (w 0x25aa4a9c5cf0a1e 0x29c394858b0ba2 0x108433f892501c6 0xc742088417092a) (w 0x1c4c397873307ae 0x25ba071c46108c6 0x1cc24b5c5510a2a 0x1cd439d813d01c6)))) (q (q (q (w 0x13dc40840e38a9a 0xe641d384e30e72 0x19fc46689250032 0x108420d80a5069a) (w 0x2a0c22c8457082e 0x1cbc39983d7063a 0x1cd4071873b0e26 0x38e39888cb0a9a)) (q (w 0x147c1888515114d 0x153609e80e312ae 0x232e18783110a3d 0xc5c20b80a71249) (w 0x25be34886930d12 0x6413183531245 0x105c2718391014e 0x162c4b784c3063a))) (q (q (w 0x26142b486050b0e 0x117c234846f0df2 0xf5c389872f0e66 0x278c37c492383fa) (w 0xdf42b484bd130a 0x28624b7c53b0702 0x1c4c39983a30712 0xe524c0c3d708ae)) (q (w 0x18b418b84170026 0x15a4107863514ce 0x2ac39689810ade 0x161c2c685ad0b5e) (w 0x1cbc3998533097e 0xd2c22c80490e26 0x147c4b783d708ae 0x229c27b892312ca))))) (q (q (q (q (w 0x1cfc2a687391196 0x1cec28e80e3027a 0x16b41d188cc92cb 0x64354860d0ad2) (w 0xc7420b84e3014a 0xd2c4b28735099a 0x13dc491845908ae 0x1ccc2a688a70e72)) (q (w 0x232c09e851d0e26 0x1cec1eb873f01c6 0x1aa618e89448a9b 0x173c2e887350e52) (w 0x4f439d83d70a9a 0x1554486861c8a9b 0x269a28fc51f1042 0x24342fc4923897e))) (q (q (w 0x38c2e7851f0a1a 0x1cec1eb854d027a 0x1b7406e872881c7 0x88c131827e8a3f) (w 0x3442d285f50b16 0x9fe1eb88af034a 0x9fc2a6c5d1137d 0x147a13fc4f709c6)) (q (w 0x15342ff829d0542 0x1cd418e841704fe 0x4f439d83d701c6 0x9fe458881081c7) (w 0x147e39b88970e75 0x38c398873f08ca 0x225e287813c8a9b 0x243c39583d70555)))) (q (q (q (w 0x1cd426085250a76 0xd44267873b1206 0x153439880e30e6e 0x38c28f42ab827a) (w 0x11bc4d442ab8556 0x1604306451f88be 0x27b42b4851f12aa 0x14f415583510e76)) (q (w 0x141c07187370e72 0x4f42e788a709ee 0x147e39f82ab1196 0x149429d831d14e1) (w 0x1cd426089ed1162 0xd4439d873f0a3e 0xaac46580e30e6e 0x38c26789028557))) (q (w 0x19ec2a7451f827a 0xda42b081f31326 0x137c292852b066a 0x1cd4260831d0722) (w 0xd4415586030a3e 0x176c39980e30e6e 0x71c73b027a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(87,65289816507427531120648328),(113,16242114734),(157,12483526811),(158,2031790),(194,9298240006267967471818),(195,133605763981486),(197,1094503916161794222),(209,1819509228529090594),(212,161631833481222),(213,161635054706694),(217,135252212392071),(237,1342104577746755594),(238,1342130966025822218),(254,68727060889677),(277,2028404386284037923462672724082694),(281,11289668611578937106450),(282,11289920813158069854226),(283,11289920815357093109778),(297,2028448957264014187374391117234197),(319,9335137998015416770772),(332,74957828291419568188260376),(340,9298244509318174605513),(389,14794739153262386675778),(439,2147696665),(483,68725986951200),(543,136903761952921),(547,1121515617918500888),(548,1679897640080605218),(565,9298240006267967611082),(609,194620672491619),(610,194621209362531),(611,194621209395299),(640,108807788399861599707005000),(641,1621361843598311496),(642,1621361844068098120),(653,1094505017351143598),(662,1139547611231781084),(677,13429734148749316948012),(679,13429788193594314162220),(711,9113795087927726661802),(714,133605763907758),(716,7181492304),(730,13724918087124272185396),(731,13724936101522781667380),(732,13724936103172250435636),(737,76472675203001665288863776),(790,14351864145614343323654),(791,563016481592983602),(792,14499438098204019736582),(793,14647012050793696149510),(794,1747451634491162658),(795,282280554242613596177798807570),(796,14942159955973048975366),(797,15089733908562725388294),(798,1842027226665943074),(800,2269453),(802,1769969632628015138),(803,1787984031137497122),(804,1805998429646979106),(805,8966180598543021359196),(806,3187043),(807,16309272759),(808,3186983),(811,1094477526137757862),(812,30225285546889652440678410),(815,3350827),(818,34458075451054643992690706),(821,3350835),(824,3350845),(825,130307833077937),(826,2028448957264014187361744988487686),(827,3252579),(828,14647165200672710262850),(830,62129319977034),(831,15052993570294320398402),(835,132506990542993),(836,14942313105852063088706),(837,3285347),(838,3285353),(839,1090000867430719627),(843,7181320251),(844,32040223802813787805073418),(845,14942407690241203339330),(846,13318999627365622546498),(852,6912884791),(853,297137347494842347175700660290),(857,5503533126),(858,563013179366924317),(859,1108019114164330709),(863,76473708765689470978261197),(991,76473487400253687496016073),(992,508960090448658502),(993,6980165699),(994,6980165667),(995,14832836817),(996,9335151511563212128460),(997,9150621011627119288416),(998,3959685142),(999,9150422796067836272662),(1000,102816283074587),(1001,123157785346075),(1002,2535600817311215543855833514786850),(1003,119308689481825),(1004,544999334170386520),(1005,126456320278555),(1006,846779546028261515),(1007,247613398103517356856889933858),(1008,1107986125593829526),(1009,135252212596886),(1010,1107986123713880115),(1011,119311240405195),(1012,1058448728514674830),(1013,307042076882518952194087419938),(1014,9076626847213594812551),(1015,1094478076094898346),(1016,1080949679992873053),(1017,3959873568),(1018,8855139778499468304443),(1019,1107986675684237335),(1020,3959685134),(1021,53330676506638),(1022,2535600816101810032318700660949026),(1023,123154966519841),(1024,66526963695648),(1025,4464621021529240969264),(1026,36574175444396339576045600),(1027,1094477525801844870),(1028,562985691509096496),(1029,1139544862318362829),(1030,53330005139470),(1031,725165861937872960),(1032,1139543212648366288),(1033,9076843046387410460847),(1034,1139543212648317130),(1035,851266649557827642),(1036,1139513522008596634),(1037,6752228991040782237832),(1038,8892344075504450085024),(1039,102814874558598),(1040,139103322218696),(1041,76473708765677925569274056),(1042,9076838516396282732694),(1043,1117015865104736310),(1044,1117015865104793657),(1045,8634085096041432768608),(1046,14315123807345938333762),(1047,1121531561642492071),(1048,103366643826827),(1049,1058448728581857446),(1050,1062978718233223343),(1051,9335174032860487893170),(1052,1094504467595583658),(1053,1139547611231748312),(1054,1108018014988058799),(1055,1044962120432017583),(1056,1040432130981970062),(1057,1134992872366907451),(1058,562985690770702365),(1059,8486340029205837258813),(1060,8929061886975671803965),(1061,16241025088),(1062,1053945679448522926),(1063,544997684231585830),(1064,123155772080155),(1065,842269899086741643),(1066,132505111232679),(1067,9076640358562769608851),(1068,132505715417264),(1069,4464634540573453688881),(1070,1108012514275680406),(1071,138554573168849),(1072,6494024117452704669832),(1073,1135039612953886896),(1074,136355885326525),(1075,247607957051759257103510880262),(1076,1053908840372183095),(1077,1117021357562339383),(1078,8633913992245169733770),(1079,1116976274834137143),(1080,6241755206),(1081,563016481593065532),(1082,6912868369),(1083,129207784136843),(1084,129207784038539),(1085,544971292731113504),(1086,1139543212648317098),(1087,1058448728581857422),(1088,139102985822269),(1089,1139544862318485724),(1090,95664021446681),(1091,16712130787),(1092,16577749175),(1093,136355885498585),(1094,11745443982),(1095,517946946456313882),(1096,37783396497502685851615297),(1097,132506722107501),(1098,128100017651782),(1099,15638257838),(1100,563012083009683516),(1101,1116927895785627673),(1102,563012083009585200),(1103,702630265642000443),(1104,16175169744),(1105,134704738697416),(1106,136904298930380),(1107,76171514222288910174322900),(1108,66528238567449),(1109,1053968764360220736),(1110,1121531561642492009),(1111,136905708437720),(1112,132506252378321),(1113,1013431976446238880),(1114,1094477526070542490),(1115,1013431976714641568),(1116,139104060383445),(1117,116561923940489),(1118,14564253830),(1119,74357866968201516813566098),(1120,1094477526070509718),(1121,1108019114164265138),(1122,1108012514208325782),(1123,1094498968359362743),(1124,563016481593032760),(1125,15101239470),(1126,30226244881179669325561862),(1127,309521583517061521460642988061),(1128,1108012515953549478),(1129,562985691307573277),(1130,68725986992208),(1131,134705811759192),(1132,563012083009732682),(1133,50582970908687),(1134,116560246309013),(1135,30226207992195121533763590),(1136,9596829718),(1137,9076748444953826705555),(1138,436884902009831449),(1139,123709622419609),(1140,132505111232617),(1141,72845455022300008735309849),(1142,7181402141),(1143,32437740740630),(1144,702645114417455128),(1145,68725986902042),(1146,9076897096180008706231),(1147,508966138433773641),(1148,6912933910),(1149,3959685145),(1150,135255434215622),(1151,544997684231815238),(1152,626472924403062546213675319393),(1153,136904701657304),(1154,136905574047960),(1155,75264709041941176388124729),(1156,2147663889),(1157,62129655578721),(1160,56630754861081),(1161,8966176068551893532811),(1162,1107994922089635975),(1163,563003285641101341),(1164,53332220125216),(1165,1108013067185963225),(1166,139103053611165),(1167,121502545149984),(1168,48383209693209),(1169,129758144331875),(1170,123615616849935886723506194),(1171,68725987016736),(1172,16712098014),(1173,8855220860884947009568),(1174,9335169527061367455961),(1175,247613095872062435605732253702),(1176,5906153527),(1177,1745010695),(1178,247613398103517356855681761295),(1179,6912933970),(1180,563013732679901276),(1181,623997044509004268445567262936),(1182,8302034751047790174353),(1183,3691249690),(1184,14026358854),(1185,292766415130460189),(1187,3691249678),(1188,3691249681),(1189,130307362480202),(1190,562985691509030944),(1191,1139544862318452941),(1192,5906251831),(1193,136904701575351),(1194,7181402194),(1195,76171514222288910778302665),(1196,6174621755),(1197,3959832618),(1198,284756435280554673344960806918),(1199,1085496718383513805),(1200,1094503917638443206),(1201,1067476821644869837),(1203,8966176093291911954534),(1204,1108013067185963191),(1205,9335174032860353749208),(1206,1022383643450728518),(1208,1107986125526712470),(1209,112163810771143),(1210,3758546994),(1211,9076843046387410600135),(1212,1108013067185963208),(1213,14563565593),(1214,4027015210),(1215,114906549289064),(1217,62128917282904),(1219,544757696257672149703024853132),(1220,1121531562716496025),(1222,1085497266327126161),(1223,76171477328801312108347602),(1224,1085489020191482032),(1226,9076897096180008911059),(1227,9187586568370404130969),(1228,2028461339082590766840669842800674),(1229,6980165730),(1230,30226244881179669325602834),(1231,66528037625954),(1232,1139541013624946888),(1233,68725987016769),(1234,222108463186019),(1235,129758144512204),(1237,1139544312227045589),(1238,4612231004565807792185),(1239,1139544861982859464),(1240,132506990485689),(1241,7785570402),(1242,1103448436743397464),(1243,53332488683602),(1244,62871706699349633019265160),(1245,14026596426),(1246,16309346526),(1248,1121528814205984976),(1249,562985691509096480),(1250,215511124467718),(1251,2147696657),(1252,2147721233),(1253,1107986675685277831),(1254,168800160858396484364908356664655144878146),(1255,8389279773),(1256,1121529912375050407),(1257,14610325769466728251436),(1258,1089974476467519658),(1259,139104395854029),(1260,20106703344301110340738612848971055138),(1261,76171514222288909100523721),(1262,135254091686035),(1263,8633918497494601515146),(1264,7583907857),(1266,11326598117525976858630),(1267,3691249693),(1268,58830449516621),(1269,9298244509318241714380),(1271,76473561182725834091962572),(1272,66497229585940075653529739),(1273,9076640358011872919699),(1274,15089733908563664945162),(1275,123617277192009961460629538),(1277,135255434215495),(1278,8302025743848535466129),(1279,9076838516946373886087),(1280,247613398103512853256054390794),(1281,8389484573),(1283,8892267458775312760857),(1284,123706736386205),(1285,8302034753246813462673),(1286,1013431975707648145),(1287,103908211359776),(1288,1108019665060642899),(1290,30226207992194571777949702),(1291,3689745173292842745878),(1293,9596829722),(1294,17780452892580513814275794922415415330),(1295,2147721241),(1296,7527055277135720456291),(1297,16711999710),(1298,132505111232621),(1299,103366643630131),(1301,4612203982967640916019),(1303,563012083009781840),(1305,8120844313),(1307,1135039063265132748),(1308,7718273050),(1310,9335169527061367455956),(1311,91819019985034),(1312,103366642786331),(1313,1139544860908806301),(1317,1062978719843057746),(1318,1139543212648317132),(1319,119308689801298),(1320,544999332492271641),(1322,30226244881179119569747974),(1323,3689727158347060494354),(1324,3689727158347060494363),(1325,2271899778577775247328590166507581),(1326,1745035281),(1327,15503966391),(1328,277330306866276256178634063906),(1329,66498742345056558871937164),(1331,2535581007852255610590876081225762),(1332,247613398066623851115271274502),(1333,6912868366),(1335,3689727158347060494359),(1337,1625854444552159266),(1338,1062978719844114637),(1339,76171477315286115515269330),(1340,110016824881923523581935690),(1341,129758144512221),(1342,132506990485680),(1343,122106119917491674992246818),(1344,9335156015712461103312),(1345,63228428910680),(1347,1643868843061641250),(1348,313088690588628876637883798684631195729954),(1350,5906186247),(1351,13060808273372721266702),(1352,1094504467595583690),(1353,112434676561689027271131220),(1354,4612231017211802509404),(1356,1108012517094400166),(1357,2028448957264014187361744988528646),(1358,1062978719844114635),(1359,1094504467595583709),(1360,8929066404872709161106),(1361,1139543212648243401),(1362,846779545692643467),(1363,1058449279075721355),(1364,8892344075504718610592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea155c3d512b9 0x119407184191506 0x15363eb80e28a3f 0x4f42a689010e71) (w 0x147e28f873f01c6 0x246a2a6c02b1179 0x173c44b851f099e 0x147e39880e3027a)) (q (w 0x1cd42c0c3d7126d 0x38c39d84190a3e 0x19ee458895e8a3f 0x147c1eb8445149d) (w 0x38e39d80e3027a 0x14b228fc4c91235 0x146e286851b153e 0x59a395c33f0551))) (q (q (w 0x3bc4ff47d781ae 0x240611d82be912f 0xe5c1d0839b125d 0xd4424d8a8d11e6) (w 0x62c39a8737063a 0x1c4c39983450a0e 0x260c39c80e3027a 0x1cc423289b7079e)) (q (w 0xcac544490d8832 0x1ccc28e818b0a3e 0x17342bf87130e5e 0x26dc1e7813d01c6) (w 0x2a3a487c4190e62 0x1a2402380410d22 0x23cc1d0839b11be 0x1cdc1a8849b151a)))) (q (q (q (w 0x26dc1e8890d121e 0x1c4c397873308ca 0x106439880e30afe 0x24be1d38a2e921b) (w 0x24da486c90d0e7d 0x146c0c58735079e 0x243a28dc419068a 0xc7420c87310f82)) (q (w 0x243428d851f0e6a 0x147e071813d0b9a 0x147c22f88830e71 0x4f42dd851b121e) (w 0x1ce228dc0e3121a 0x10643988983129e 0x38c486813d0b76 0x127444284468a3f))) (q (q (w 0x4f420c87310a3e 0xa8447286dc888f 0x143c2fd82850e5a 0x111c22f8621058a) (w 0x24342dd87310b9a 0x1042223c13d01c6 0x132c18e859b079e 0x16ec28d84470e6a)) (q (w 0x38c2e68419121a 0xe644494447827a 0x146e232849b0c1a 0x15a439b853b0c95) (w 0x141c39c83a7125e 0x1194071813d09ee 0xbd4396451f8e62 0x1b761d3856f093e))))) (q (q (q (q (w 0x62c1e785911495 0x38c23289b10317 0x106c1a686888b23 0xf3c20884570842) (w 0x1474263859b0d22 0x19d23e0c4bf0afe 0xe841cd8041002a 0x23cc1cb83d107b2)) (q (w 0x11941a889550b32 0x144c0c54885863a 0x62c36e87388317 0x169430686110a76) (w 0x138c44287370f82 0x147c39a831d09be 0x1c4c397873309ee 0x119409e80e30b9a))) (q (q (w 0x17342fc418b8e62 0x147e223813d01c6 0x108439682d914cd 0x1ce41d3898311aa) (w 0x1cbc39985ff0b22 0x111c09e85cd0e26 0x183429d80e30c22 0x11940c5851f0b4a)) (q (w 0x10244a045918e62 0x183429d851b0aea 0x255429e873908ca 0x18342c8873706a2) (w 0x1cc4232851f0b4a 0x259a0c5c73f0316 0x15ea28dc315063a 0x16ec457451f8392)))) (q (q (q (w 0x1734223818b0b23 0x166a0c5c13d01c6 0x137c25f8447932a 0x1cd427b88cb063a) (w 0x62c2ca86dd8a1a 0x1cbe09e80e30b9a 0xc743068a2109bd 0x1cd427b873f061a)) (q (w 0x38c0c585950a1a 0x1cbe39785a5027a 0x237c20b816508b1 0xe441ca835300f2) (w 0x151c29e87370a36 0xcac38987330c1a 0x1cbc2fc85a50e7e 0x17340c585950882))) (q (q (w 0x137a389c13d01c6 0x146c32587351246 0x14ec29e85610e6e 0x169439f830d0c1a) (w 0x1654220872f0bf2 0x4f407185cd0316 0x147c2ff451b8e26 0x146c39c88b10a26)) (q (w 0x165422088cb0b9a 0x146e09e818b01c6 0x110450481870979 0x11bc37c845f027a) (w 0x1cfc071818b0b2a 0x1b742fc41878a36 0x173422081870b76 0x4f4071818b0b2a)))))) (q (q (q (q (q (w 0x4f616a86b481c7 0x17ea0c3c15f08b1 0x1914330418b8b4a 0x28f228fc2170a37) (w 0x1232325c3130aaa 0x83c31e4661861e 0x1b7612486648d6b 0x1be634486af0b69)) (q (w 0x1be2224c4490b69 0x184c306825907de 0x99407581aa8e27 0x22e418940eb84ce) (w 0xb0a397c5511546 0x199c1194731847e 0x1cde34486ae8e67 0x14aa39fc33509bd))) (q (q (w 0x70427947c183b2 0x1afe18886be910b 0x22e62eb81b509e9 0x232e2e7850f1311) (w 0xc4a486c37d0625 0xc442ac490f93ae 0x17ac2b382fe9247 0xf5c20945678942)) (q (w 0x25161eb845c9283 0x15ba4a7c3d70821 0x201c15f495d89f2 0x259606c894092bf) (w 0x19fa325c8210c95 0x93c4b3c2330cd6 0x2606200831292df 0x12ec25c84411041)))) (q (q (q (w 0x262e2aa861c930b 0x264e18983810ae9 0x26562fd83ff0b91 0x19a4d4c5d10c55) (w 0x49422c437986f2 0x26de2e885fe9363 0x179a4dfc4c911f9 0x2ec00549e39052)) (q (w 0xba437d49ed8052 0x27e623284670eaa 0x94a4ffc1df0581 0x50c0fb836b07e2) (w 0xa543a941f7828a 0xdae0f082c284a7 0x184a1f8c4c90a71 0x7541024a0585aa))) (q (q (w 0x284e27f8a669413 0x2866093812b0c75 0x288614982d905f5 0xb6417d82550c21) (w 0x4a409686389453 0x12142408312945b 0xbea51ac4b51463 0x166a51dc2c70522)) (q (w 0x81a522c3ff07ee 0x12fc2764a4780fa 0x292e10e82049493 0x2912527c1e10581) (w 0xfdc1f04a538992 0x294e2e98a5287ef 0x13ba532c21d040d 0x16842ec4a6d8362))))) (q (q (q (q (w 0xddc1ad4a718996 0x2a4a541c5390a6a 0x8fc15f47378e6e 0x564058815c950b) (w 0x2a2e2ae8a909513 0xaf2547c1b10405 0x55254bc2c1017a 0x48c0b44a9f80ce)) (q (w 0x24ee49d85f89557 0x2a556c5c9115d 0x9042d14aaf8172 0x2ace2a2860e9563) (w 0xa0255ac1df1541 0x79c29c4ab78376 0x2aee116858a9573 0x2af61a5853b0a6d))) (q (q (w 0x219a55fc22d04c9 0x1722560c30709a2 0x9c27a4ac38c32 0xe644744ac5804a) (w 0x89416882ac91d3 0x2b262608588958f 0x14e2565c5bb088d 0xba1bbc53506ee)) (q (w 0xeac2b74acd864a 0x2b460f080e2959f 0x2b4e3b681810d89 0x2b562e68a45088d) (w 0x2b5e3b181210e15 0x2b562e68ad5115d 0xe4a3ffc7ff15a5 0xc741cb4ad3874e)))) (q (q (q (w 0xddc2ae853495b3 0x2b7616682ac95b7 0x2b7e0ed86390cb9 0x8141018053147d) (w 0x2b860ef800a947f 0x2a5c51f4ae38582 0x10042e34ae58582 0xa0a573c6230c3e)) (q (w 0x172a574c1b901de 0x13d2575c59d1186 0x2a641934aed8bae 0x2bc618e877095df) (w 0x80a579c4c909dd 0x80257ac1c90386 0x82257bc1c90386 0x22c42bd4af98372))) (q (q (w 0x1d6c23386fc95f7 0x2bfe2a8857695fb 0xe4a580c3510721 0x70c1034b0386a2) (w 0x12dc459848e960b 0x2c26260874a960f 0x25404d837f00d1 0xd4c1a688de9617)) (q (w 0x2c3e1c08558961b 0x14e2588c1e11505 0x174c5384b1383c2 0x28462d28a1094e3) (w 0x2c562e984cf09e1 0x2c5e186830f091d 0x188258cc1e115e9 0x12da587c61f161e))))))) (q (q (q (q (q (q (w 0x7844314b1b8832 0x6bc5234b1d8406 0x6bc03e8200963f 0xf041894b218432) (w 0xa41034b238776 0x2c9e5578b258046 0x2ca6314828104f6 0x24741bd88210919)) (q (w 0x71c2fd448d8802 0x17241ff882e9657 0xd9c4cc482f9656 0x18342b481f504a2) (w 0xf324ccc56b0c1e 0x29221e5c3cb061a 0xe9c24f43cd862a 0x81c02a81ea9493))) (q (q (w 0x7240e18af5165b 0x2cc627c856a965f 0x442599c5930999 0x22c41544b35806e) (w 0x12343114b37861e 0x1ac102448d8c3e 0x2cee45884b49673 0x116a59ec29d136d)) (q (w 0xf0c1894b3f86a2 0xd1419d89609683 0xd1628784ee8677 0x2d0e27781cb040d) (w 0x2d16193800707c1 0xbfa528c42b14a1 0x13925a3c1890516 0x10ac3704b498982)))) (q (q (q (w 0x10ac36f4b4b8ece 0x9c41044b4d8ea6 0xc3c18883c8969f 0x2d4e1a887b096a3) (w 0x91a02ac0550405 0x2d56140827b0172 0xc4423f85590c4d 0x15602a820696af)) (q (w 0x1345acc38500cd 0x2d6e0ab815d0c46 0x2d7618688e71039 0x2d7e0e581c7040d) (w 0x1f5a5b0c51510c5 0x6c426547d782e2 0xb040ef8aae96c7 0xc5c3554b65857e))) (q (q (w 0x1d3a355c4d30602 0x10045614b67874e 0x14602883789587 0x287a1bcc5cd106d) (w 0x67c560483782e2 0x1be626b86f8943f 0x1aaa560c19b15bd 0x135453346ab863a)) (q (w 0x26fe2e989be94cf 0x1f52509c4d31425 0x134c4ec47d589aa 0x204002808293b3) (w 0x3cc00380f48103 0x3ce0048ab48107 0x25da07ac30d0f7d 0x1efe4b085d30992))))) (q (q (q (q (w 0x80a4bbc4c109c1 0x22243154ab5965a 0x2da618e84e295bf 0x2dae03581a5040d) (w 0xd6a5b6c693098d 0xc743d44b6f86e6 0x9e42ea824696e3 0x17445954b738502)) (q (w 0x191433682969657 0x1ea427c87bc852f 0x2dd635b84468cdb 0x14d4299805d03cd) (w 0x79e32981a880bb 0x2ada281ca730a05 0x13e43dc4a738bae 0x13e43d74ab78f4a))) (q (q (w 0x2bbc27a4b778f42 0x2bbe1a8845c89eb 0x2b925bcc3510a55 0x2dc09c4b7b83c2) (w 0x2dfe1c2806896fb 0xafa5c0c135057d 0x14bc2bb4b83816e 0x2e1e11d8aea970b)) (q (w 0x195c57581b50995 0x2a5c4c23b0baa 0x78429a4a97952e 0xfee1fd85c89717) (w 0x1eca5c6c3ab0da5 0x19d25c7c7b70b4e 0x19243374b918a7e 0x2e4e2d387528cdf)))) (q (q (q (w 0x1d325cac4f90bcd 0x2e5e29d853d106a 0x18ea10ac51b0429 0x167a08ec11f023a) (w 0x1f4104411f8baa 0x195c014827c8a37 0x1ad433f4b998476 0x2e7621589409737)) (q (w 0x2c3c57389230b8d 0x9401182809247 0xd0419f85fe973f 0x2e8e01583269743) (w 0x15aa5d2c0b70585 0x21e43f44ba78a76 0x2eae32281e69753 0x2eb62eb81bb04f5))) (q (q (w 0x13d242ec5d710b9 0x28443084baf836a 0x108c24e4a1188b2 0x284c21385e49763) (w 0x3741344bb394ce 0x8b41334bb5851e 0xa6c0d68280976f 0x1d43fc4bb98c52)) (q (w 0x17342dd85fa9777 0x1a7634e8504977b 0x1e3c37884350939 0x55c0268066977f) (w 0x48c37e4bc182ba 0x2f1606c86e09787 0x2f1e07480d90dbd 0x9a25e4cb030e99)))))) (q (q (q (q (q (w 0x4843eb4bcb81d2 0x2f3e0e08208979b 0xbea5d3c20b174d 0x2f4e1458bd182f6) (w 0x1e8255dc3d71575 0xe541c9831d06a2 0x2f5e0bd86ea97ab 0x113208fc23b023d)) (q (w 0x6bc1034bd987fe 0x2f76238868897b7 0x27da472c29511c9 0x1ad435849f785b2) (w 0x27764ee83e097bf 0x2f8623a84710cfd 0x2f8e12a8bdf0b69 0x2f725f2c4331231))) (q (q (w 0x15fc5aa4bdd88ea 0x15ac2ef860e97cf 0x179c303856a97d3 0x2fb654c831297d7) (w 0x214a5f7c1e30409 0x2b1427a485380f6 0x10b42198a6697e3 0x2fd60dc820697e7)) (q (w 0x17f25fbc12b0c59 0x6c41a24bf9888a 0x274a5fdc4c9068b 0x14f429346478c8e) (w 0x2ff61e2857893a7 0x2c8a5ffc18305f5 0x300625d84b70902 0x2b3a601ca0d11ce)))) (q (q (q (w 0x230c1f04c058426 0x148c22d4c078b46 0x1ac5044c098c26 0x302e03582069413) (w 0x802596cb2d151d 0x9ac0358c0d834a 0x3046072862c981f 0x3da57fc50b15fd)) (q (w 0x304e08b81190192 0xac25cdc3ad1735 0xfac2dc4c1583b2 0x19463288634982f) (w 0x306615085150c01 0x12f260dc121055d 0x11142e08c1d9646 0x2aa421d84b6983f))) (q (q (w 0x12e421e8b229843 0xcc42824c23896e 0xc4a282c4e109ca 0x30962bc88590702) (w 0x18d45fbc12717ed 0x304606f8c10984f 0x2292614c8a50975 0x30ae25c84bb090a)) (q (w 0x305e2c48c170b19 0x68c26185ab0b11 0x3041204c2d8d22 0x30c6022845c985f) (w 0x15e2619c5bf0c41 0x16fc5f64c358aa2 0x282a5f6c5d30992 0xff46124a0b878a))))) (q (q (q (q (w 0x30de2d581a2984b 0x2baa61cc821096d 0xd444ac4c3b8baa 0x2d061de8b40987b) (w 0xac415680ab0db9 0x9ec02a8b268dbb 0x2ca2593c1bb14e6 0x30fe0d68b2980aa)) (q (w 0x2ad2620c4c10b19 0xb143134c43835a 0x175c0e78968988b 0x2fb62aa8bec92d3) (w 0x179c2f583ef0b6d 0x2a1e543854e988f 0x15ea624c3650a9d 0x14aa1e1c5090786))) (q (q (w 0x145c1894c4b8982 0x13e442d8b30989b 0x313e0d68b5490b7 0x2292628c8a5096d) (w 0x64c6114c538776 0x1c342d387109847 0x315e14686fa98ab 0x1ef211bc9e5046d)) (q (w 0x2d640ad49e588ca 0x2d661eb858a82b7 0x2a9262cc1b91651 0x18a43f64aa583be) (w 0x316e18a84f28fdb 0x13d262ec2ef057d 0xc3214c5f8376 0xc0418284168c87)))) (q (q (q (w 0x318e10380e298c3 0x82c632c06b034a 0x674055823698cf 0x31a628a857a846f) (w 0x92c173c66f05cd 0x31ae23286108cdf 0xb02636c2870c69 0x146a177c1e105de)) (q (w 0x86458f451b83c2 0x31c609186ba98df 0x273a639c1c70501 0x143c2794c7587ae) (w 0x21bc12986de98ef 0x21bc44d86e284a7 0x226e0d6820690df 0x25c41034c798432))) (q (q (w 0x272a63dc629035a 0x102c22c49cb8c52 0x1b442a886ce98fb 0x127463e816698ff) (w 0x18a414d827c98fb 0x59c22884129903 0xeb433a4451893a 0x1b5414686c09907)) (q (w 0x321e28b857a990b 0x1a82644c1230e15 0xec08a4c8b8c5a 0x11dc239867e991b) (w 0x11de0978c7c88e7 0x2d52647c223055d 0x134c2f24c91836a 0xb240d14c9389ae)))))))) (q (q (q (q (q (q (q (w 0x1b3a64ac6890526 0x141c2ff4c9786a2 0x326e09486749933 0x1834308836914b5) (w 0x127c0948c8294b7 0x320e20d842118fa 0x118c24f836108b5 0x140038138993b)) (q (w 0xafc5538806993f 0x32864fb8be0954f 0x328e0028007027d 0x552652c12f0e81) (w 0x14542ff4ca780ca 0x32ae0e282809953 0x3202656c29b10b9 0xcd437c4caf8476))) (q (q (w 0x2e0611c8b809963 0x2eba659c1350015 0x13ba5d7c6290992 0x32d631481cf0386) (w 0x25a5f8c62917e1 0xaac22c43838706 0xa846544cb788b6 0x154c4c64cb98c52)) (q (w 0xa3421185ea931b 0xff420181109977 0x139618e84e4997b 0x1c3a65fc0430c71) (w 0xc743af4c5798ae 0x330e06581129983 0x163248cc4211231 0x1f7a662c22d07ae)))) (q (q (q (w 0x331e39087990efe 0x332623184610cfd 0x1672665c4650f61 0x1676314859b185e) (w 0x18e25d7c1b3175d 0x252c2bb41338266 0xa6c65581169297 0x4c609881329957)) (q (w 0x1272099c8170dfd 0xf4c33a48179906 0x33360bb86fe9907 0x2702667c4670dfd) (w 0x119c47649c18aae 0xf5c0c3894099a3 0x4b41ab845c830f 0x231631488c486af))) (q (q (w 0x33463b08cd10df9 0x5a2669c5810f41 0xd444f04cd58242 0x1d8c5ca876693c3) (w 0x9042cf4cd78ebe 0x336e3fc876899b3 0x337656d85930585 0x272c66fc0ed0015)) (q (w 0x4e2670c62904fa 0x1b8a671c2bf1062 0x1142672c18302fa 0x1e8a212c42501b2) (w 0x2cc0664ce7863a 0x56420180cc99d3 0xfcc39b415382a6 0x33b62a8805c99d7))))) (q (q (q (q (w 0x3242677c0231181 0x1282678c4cd1112 0x4bc3b44cf3874e 0x1c5c3ac864299eb) (w 0x1d661d486d28c87 0x33de3db88c90f65 0x1ed2648c5d71921 0x13e42f54cf799ee)) (q (w 0x260c302856899f3 0x260e1d384f90fb2 0x1f641d683b119d5 0x33ae27c84a1093a) (w 0x1ecc3d58b8f1591 0x33f60e584ee99f7 0x1f6267fc5d7036a 0x9745e34d018b4e))) (q (q (w 0x2fee2e78bfa9a07 0x140a5c1c0b91705 0x66c32c450389a6 0x191e26a86468cb3) (w 0x2a1a601c18d1805 0x6741154a8789aa 0x1cde64987368457 0x341626485d30b35)) (q (w 0x23d25ccc5d51731 0x175c40948f58baa 0x2c9e2eb8b269027 0x276a4f7c5bf13dd) (w 0x17545c3433f867e 0x1ed467d87a293b7 0xc044a78780970f 0x1ed45c788a89a0f)))) (q (q (q (w 0x14f43c54d098dde 0x343623786fc9a17 0x343e2f588c90cd9 0x1c2a688c1790d75) (w 0x5c46884d1382e2 0x10f455448f191e2 0x14f45984aa9896e 0x34561d58a6a9a23)) (q (w 0x5aa68bc42b0dd9 0x6b44194d1981a2 0x347611c800a9a37 0x1cca68fc4230eb5) (w 0x343c55b40038006 0x10ac37547338bd6 0x348659380e29a1f 0x184c307846f18a9))) (q (q (w 0x348e21187d898ab 0x3c2399c73319ed 0x108c3c94d258176 0x344e68986ee9a4f) (w 0x1f7a694c1bb1569 0x7541584d2b89f6 0x343668688729a5b 0x1c424ccca671331)) (q (w 0x59a697c76919aa 0x108c3c64d3182de 0x347c3b34d338f6a 0x3c405b8b649a3f) (w 0x34de0d680549a6b 0x29aa5f7c07b17dd 0x34043bb4d39874e 0x34063b887750ef6)))))) (q (q (q (q (q (w 0x34ee680818319e5 0x340469d89a30f6d 0x10524d1c64f0846 0x1f844f94d0181a2) (w 0x132c60347e18472 0x2e040054d3b9226 0x195a5c0c2e9154a 0xb0c02981ad15ee)) (q (w 0x34ea57bc23b03be 0x34ee00485d50476 0x43a69ecd1d057d 0x2ec269fc0c9031a) (w 0x82c02a4d418fe2 0x2f7e5ef8c469a87 0xb0a623c42319e5 0x33326a2c1e10472))) (q (q (w 0x2e065c08ccd8306 0x108c20981831095 0x9e40d28b689a8f 0x35240688d469a93) (w 0x27a44e64d47848e 0x166c1d684bf0936 0xc6c1e783eb0e6e 0x13e40688d010826)) (q (w 0x15fc2d284231926 0xfdc6614d018baa 0x138425f859b088e 0x17546808281034a) (w 0x333467286031a8e 0xa1427c87c302de 0x108c3ec85a519f2 0x60c3b844e19702)))) (q (q (q (w 0x34f2270c4e10f87 0xd469f4b8185d2 0x108c67c8cc3850a 0x3b466684930ffe) (w 0x268c27087c319ca 0x1dca270cc4701c6 0x350c17e49a395de 0x77c16082c5035a)) (q (w 0x18ec48c867e9a03 0x27626a1c01301c2 0x239451d85eb0592 0x325417f48e5852a) (w 0x22e04583b305fa 0x63464ac2190131 0x1bbc04586d100c6 0x1284230839911ca))) (q (q (w 0x1e643bf8721093a 0x32746a08d3300d6 0x1d8c249812f0ff6 0x35063d187751a02) (w 0x6b43778cdf04f1 0xb145ff8285052a 0x1dd40718d3d0472 0x2ffa66fc4e10016)) (q (w 0x6340ab82c51986 0x22c37786d10192 0x1fec23080d111ca 0x1dfc39087f10f9a) (w 0x12841b3845f0f32 0x1dd42498d33093a 0x1eca3f8c7630016 0x1fc23fdc3d70c9e))))) (q (q (q (q (w 0x13843d18d4119be 0x1fec22e47f181c6 0x1dfc3908d43008a 0x5a464e81670f32) (w 0x34cc08d849d08c2 0x1fc627087f10926 0x1fee0d18013197d 0x13843ba81830fe1)) (q (w 0x80239ec73d09c3 0x84c36a807b035a 0xb0416282fd0416 0x77c27087b50ef2) (w 0x119c52447f18e7a 0x1ef42328a4891cb 0x1ed4472870f1702 0x34aa3f8c4e10fe2))) (q (q (w 0x29242b7846308c2 0xbf416482c7074e 0x1de43ce87830e4a 0x1fc43b387b50f4e) (w 0x1ec63c47f189c2 0x1fc410986d511cb 0x13843da873d0ef2 0x233400984168e7b)) (q (w 0x19f4524841b089e 0x33cc48c831d14d6 0x27c3ce8725074e 0x1ed43d3873d0016) (w 0x39c40b467d89c2 0x1e743c1872502ce 0x1ed409b870f08ce 0x19f401e811b09c2)))) (q (q (q (w 0xec421084a08e7b 0x38423086748fe3 0x32743e7847701ce 0x46c3ce87830e4a) (w 0x1cf43b387f1007a 0x19f427087790f6a 0x1c3c2338c7c8e7b 0x1cf4005811b026a)) (q (w 0x8d240bc67d09c2 0xac415983d7058e 0x18ec022804308ba 0x1184344867f0cd2) (w 0x1f3c63e87f901ce 0x1e0c3928c9d0fe2 0x1d9c04f811b0f3a 0x2c3bc87b504ba))) (q (q (w 0x138440b867d0e7a 0x8d627087790306 0x127431d831b1991 0x250407380e1129e) (w 0x1c643b887770846 0x1632270c76b0ede 0x18ec33ec19d033e 0x39c070831b0cfe)) (q (w 0x1cf61eb8941129e 0xf40718d0109c1 0x1ec52544e19a76 0xcb42d589668fe3) (w 0x104404f85870b1a 0x1ea400584c107ae 0x11842318ccb0f76 0x12844938d071926))))))) (q (q (q (q (q (q (w 0xf5c6204817893a 0x31066a2800a92cf 0x1c1a40bc423102d 0x1274233870d0b02) (w 0x138462088171702 0x108c071825d0546 0xc743d244e18c9e 0x237a40bc941082a)) (q (w 0x104c3918323065a 0x25043d28941082a 0x31066a187f88647 0x118439e87650e46) (w 0x32fe01e849d08c6 0x32fc38e8c410ebd 0x118c6838c930646 0xf424e84a108c2))) (q (q (w 0xc8e32784e10846 0xe6444188d71021 0x235e24e84a108be 0x25ba620c21b1a6d) (w 0x253c2c68587065a 0xd5c39e496f87ae 0x25ba65fc3d719a6 0x1d8404f896f8982)) (q (w 0x330e3af800b0eca 0x18b265fcc93197d 0x334c65f871d06ae 0x253c00d832d105a) (w 0x27c64983d71282 0x22c52586d2997f 0x1ddc39187f900d6 0x341c661800b197e)))) (q (q (q (w 0x128423084631926 0x8d412e81eb093a 0x138419180e30846 0x1eec5b8894e8117) (w 0xd6a191c423124e 0x13862a885330d7e 0x108c04588d70645 0x2a045c64f046a)) (q (w 0x8d4191c0e31882 0x86c0d6820291af 0x34f20f5c1eb197f 0x30447149ff93fe) (w 0x238e1eb8c308183 0x341c3d487bb0e7a 0x324c0b4892708c2 0x46c24e84a106ce))) (q (q (w 0x330e0f686649863 0x30c62118c310115 0x341c386873d0e0d 0x12841b3846108ce) (w 0x4dc649873d893a 0x3326045800b007a 0x1c34383896f0e11 0x41b3846108ce)) (q (w 0x12742508c930e7a 0x604f82a304ba 0x154443e82b915cd 0x332409a8001099a) (w 0x108c618808b046a 0x1dc42c087768003 0x7ae0f580e28e7b 0x411a88d70012))))) (q (q (q (q (w 0x14cc54e84e08003 0x22c000855110ee 0x193c11a8c31099a 0x2f405f85a28003) (w 0x13860c1873c8117 0x263a39ec2cd18d5 0x13045bc496f8996 0x108c32784e0953b)) (q (w 0xf6c64140018002 0x1acc4ce841689c3 0x160448c831d0836 0x1e7439287b907ae) (w 0x27c3bc81830f4e 0x235e327800111ae 0x165248cc1c9040d 0x15544d74ae7861a))) (q (q (w 0x2fac17c49af861a 0x320e4b48c909863 0x25a664c20b0405 0xb7c44c4cd380d2) (w 0x34062e688ae99bf 0x341e3608c050e9d 0x167a695c53d0a51 0x33c0884a7194e2)) (q (w 0x34ee43787429a6f 0x1aea69ecb3f0f61 0x11626a0c17f02ea 0x1d436b4d43825e) (w 0x1e2c0c187729a8b 0x1db40bd86e69a8f 0x1bfc0b886e29a93 0x352e0bd86d882e3)))) (q (q (q (w 0x2ffa647cc8f1421 0x26424d6c49d135a 0x2cfc3c5437b86f6 0xb540928c8e9323) (w 0x353659f86ce991f 0x352a6a7c17f1775 0x342c3c64d4b82ea 0x30f661e87aa9a17)) (q (w 0x24f26a8c35111b1 0x99c3a1493d8782 0x5d43814d539a76 0x2822666cccd0eda) (w 0xf0a6aac2b10416 0x154453e43c3843a 0x198618686609aaf 0x1dd26acc12f055d))) (q (q (w 0x94c17f47f58fea 0x5c66a581709ab7 0x352e38881750ef5 0x1c3c3a981230fad) (w 0x273c3844d5d8de6 0x257a6afc45706a2 0x6f4523495f954a 0x277e40389de948f)) (q (w 0x32ca6b0c06303d1 0x358e3f7890100b2 0x31da6b2c21b17b5 0x32cc4af4c778362) (w 0x342c3c9495f954a 0x342e0e184f29967 0xbec10582c515c9 0xfe4200811e9acf)))))) (q (q (q (q (q (w 0x35ae0bf89c69ad3 0x1bfa6b6c0750d85 0x359c17f4d6f9556 0x19de33b86a29acf) (w 0x1d1a351c1830f21 0x1643f74d718306 0xf146a049019202 0xbea6b9c16f0976)) (q (w 0x35de5398d75850a 0x35e60d68af50501 0x2cf46bdc1cb00a9 0x8c1044d7d835a) (w 0x35fe11c82710016 0x38a6c0c02315f1 0x38a6c1c06b1232 0x361e0358d85840a))) (q (q (w 0x22ba6c4c3510a49 0x1e411b4d8b8b7a 0x363e0bc86c49b1b 0x3646013801f0691) (w 0x2f0a6c9c1c70405 0x1c1a6cac1670f9a 0xf5c5b8831d139e 0x366605d83e29b2f)) (q (w 0x1ecc3d28b8d10e9 0x84c17e4b8d8da6 0x27061dc89c09b37 0xbec142820b1a41) (w 0x346c2674d2185fa 0x367653981c912d2 0x15b26cfcc250975 0xeb61d6849f06da)))) (q (q (q (w 0x127a456c8ad0ad5 0x1c326d0c39b08c6 0x1b4a6d1c7bb05be 0x7246274da58426) (w 0x1400480f09b4f 0x36ae31187ba9b53 0x34c08080a102cd 0x36b6211849a8143)) (q (w 0x2726d7c1830eed 0x46c0b64db182a2 0x36d6035816c9b67 0x1ff26dbc37d0a6d) (w 0x5fc3bb4db9859a 0x300c3864dbb8da6 0x1ddc6d7878f02ea 0x42c04e4dbb9b76))) (q (q (w 0x15b26dec06502aa 0x5ec3784dbf8a76 0x22326ddc7771b76 0x370e0718dc183c2) (w 0x239c25e4dc580d6 0x18f26e4c1931b8f 0x35fc1404dcb83ea 0x37360f081ad04f6)) (q (w 0x1b8a6e7c2391749 0x48c37f4dd182f2 0x9f40dc8d1c9ba7 0x169c3bd4dd58502) (w 0x174414e827c9baf 0x376e0dd8aec9bb3 0x38a553c81f154d 0x1ac6314ddd8436))))) (q (q (q (q (w 0x14546ee857a9bbf 0xc542768af09bc3 0x2c8c4fe4de38c52 0xc441dc890e93fb) (w 0x313413f490f861a 0x13346ee8afe84ff 0x145c6ee8afa9bcb 0x4bc09181329bcf)) (q (w 0x37a610180e28267 0x379c1894deb838e 0x32e26f6c5bf1bcf 0x13043d74def888a) (w 0x37ce1a887ae9be3 0xd6a2a7cc8b0a9d 0x2c440714c8b86ea 0x37de43f80e29beb))) (q (q (w 0x38a6fcc05501c5 0x8b43b14dfb95ea 0x37fe42080e29bfb 0x38a700c1bb01c5) (w 0x28fc0714e03965e 0x381e10480e29c0b 0x38a704c5cd0b35 0x75c2a74e0b843a)) (q (w 0x2224538454f83b2 0x1b52538c5a10b3e 0x7cc1584e0d90f6 0x94c69d4e0f83f6) (w 0x384624186be9a77 0x2b2a1a2c5cf0689 0x64425b4acb8b9a 0x2bc41ca4e13890e)))) (q (q (q (w 0x385e41f80e29c2b 0x30e270cc7e901c5 0x2a0459d4c39903a 0x17b62e085ed1162) (w 0x3d2540c83501c5 0x133a07ac8210962 0x20ec2e7890312d6 0xe641c9483b8a2a)) (q (w 0x223644680e292d7 0x1c0a70dc3d7082d 0x38763b6875b1286 0x123270fc8e1040d) (w 0xdcc4d34e218aa2 0xa7461f4e238a66 0x389e10c80e29c4b 0x38a714c1b101c5))) (q (q (w 0x7846b34e2b835a 0x25e419c84ec9c5b 0xc9c01387e89c5f 0x137a275c4eb0672) (w 0x3b46564e318636 0x38d651884bc9c67 0x178c2c383cd129d 0xf5c2b784f70bbe)) (q (w 0x16c64543cd8c52 0x38e616282fc9c6f 0xbfa71dc2130ad9 0x11bc64748039006) (w 0x38f65dc80e2991f 0x38fe3148bf11685 0x3906074822d04d5 0x390e06c817b02cd))))))))) (q (q (q (q (q (q (q (q (w 0x2eda722c4191281 0x4bc7214e4781d2 0x392e14589749c93 0x5ec17d87d11c85) (w 0x39361e784128fa3 0x161a727cad115b5 0x262c4524e518982 0x262e31485fd0946)) (q (w 0xe5a729c50f0999 0x326a72ac16d081e 0x11b4234845d06ae 0x1acc4aa831f062e) (w 0x13442c3435786a2 0x67c2954c9b89ae 0xc041ab4e578336 0x395c1eb86b31936))) (q (q (w 0xe3c20b435786a2 0x395e22e8c9b82da 0x3966140854d0bfd 0x26a72dce2d01c5) (w 0x329a72ec07d0062 0x28c45544ca7890a 0x3bc40d4aa996ba 0x2f6c07140338066)) (q (w 0x2d7672e80e29037 0x2725edc50b0af5 0x55a1dec065077a 0xc9a72fc2c508be) (w 0x14f43074e61804e 0x399663382689cc7 0x2a3a733c0bf07c1 0x24f267ec1b119fa)))) (q (q (q (w 0x39a6410893d8886 0x29c31b4e6b9846 0xbec13282690496 0x18da132c2ff041e) (w 0x169458746378496 0x14ec42d4e6d8b12 0x142457d4e6f8b4a 0x3982738c82108fe)) (q (w 0x2f6c10384f10672 0x2aa2278c50b0362 0x97c2824aa9831e 0x39ce1a8852884bf) (w 0x5a40b580e50239 0x81c4688e60823b 0x1d0a730cb63107a 0x212c4d14d079a0e))) (q (q (w 0x2bbe1eb8aee9097 0x39de3a88e758e9a 0x2a41f380450ce9 0x4c64e89b112b2) (w 0xccc090816702d2 0x1dc24d8c49f093a 0x75c4334e7991fe 0x5a415880430026)) (q (w 0x108433f4e7b82ce 0xe7433f4e7d8836 0x11e424f4e7f8746 0x7d412b886688f3) (w 0xbfc0508101001e 0x184a050c16b0206 0x169c3064867859a 0x3a0e2a888349d03))))) (q (q (q (q (w 0x1e8a742c8df0821 0x175c4124e8789be 0x3a260ba8942904b 0x1c2a745c3d71ca1) (w 0x5fc71c4e8d82ea 0x1b444ff87751d1f 0x80c03d80530416 0x77c00281ad0412)) (q (w 0x3a4e4918b869d23 0x88c4198203056a 0x1ac1a58ad89d2b 0x3a4c3f481e10a72) (w 0xbf2749c4cd0f46 0x3a3c7494e9782fe 0x3a5410582190da2 0x29cc6ea85d10446))) (q (q (w 0x1dd474881ad1182 0x2a1a749caf51d1f 0x180c2c4825906ca 0x130417d85270a56) (w 0xbfc3d1820d19f6 0x7843d584cf158a 0x1b440bf8e9303aa 0x1ecc390891900fa)) (q (w 0x3a4411c800b0446 0x3a3c13782850eea 0xa740d688c10f6a 0x2bd413c43659d1e) (w 0x3a32543c1ad06ca 0xa6c17d8d0905d2 0xa1446082c50eea 0x6b414185d104f2)))) (q (q (q (w 0x248c67b4cfb86ca 0x33ec14d86ef0856 0x17443da8a8703c2 0xd9413c8283050a) (w 0xbea1b2c1ad1182 0x2a1e02080a18142 0x1dfc0bd816b02ce 0x33ee3ba87990e42)) (q (w 0xd9414280d10856 0x342614d87b50dde 0x3422747c17b02d5 0x14c0054d09853a) (w 0x6b41b282091b02 0x3a461b28dcf0586 0x82c3688e970ee9 0x8241018d7f00f6))) (q (q (w 0xd941628e9104e2 0x8240298d7e9d23 0xaf41608d7f84e2 0x1c2a748c3651d22) (w 0x1bbc3c686d11806 0x5ec0c1817f02ea 0x81c10582fd1d27 0x9ea13bc62b04ee)) (q (w 0xad46848629035a 0x1dd416282771d22 0x132c463427786ca 0x78432b81bb13da) (w 0x3a3c3ba4e9583be 0x8c00580ed0dde 0x77c068827700d6 0x33ea13bce9106ca)))))) (q (q (q (q (q (w 0x1bbc2158775052a 0x2c747c0ef19f7 0x34413a82bf016e 0x9dc1b281df0f6a) (w 0x3a3c55742779d22 0x1ed4068827704f6 0x3a441b28d0903be 0x2c0768cfa84ef)) (q (w 0x1ed406882770372 0x9de748836503be 0x2e6474a8dcf0015 0x26da67dcd0906ca) (w 0x13047368995932a 0x88c15a87a316be 0x8c015827b15da 0x34241b28d810052))) (q (q (w 0x1ecc26782770ba2 0x16947454e6d8f56 0x9ec0dd8b2b0f46 0x34241b28e6d155e) (w 0x33ec3d982770ba2 0x36040054b2b8f56 0x2cac1b281e11b9e 0x2ea456487aa9657)) (q (w 0x1ecc59587a3099a 0x9dc2e8827b0446 0x33ee68486570b4a 0x17444a9854d18ed) (w 0x1dd40bf816a8a9b 0x1ac03d8dcf8da2 0x33ec2fd81cb0402 0x77c1b280d10a9a)))) (q (q (q (w 0x342413b85d11656 0x5d44224277835a 0x1ec4237870886cb 0x1c240ba87728a9b) (w 0x1d9c14687569657 0x1de40ba870e99f7 0x1d446dd89469a13 0x3a2e09787629cdb)) (q (w 0x191a747c36b01c5 0x173c64c4e9186da 0x3a6611682b29933 0x2a74dc21b151d) (w 0x2ea274ec05518b2 0xd5c367858d097e 0x350417486d707ae 0x1b143ee82c505fa))) (q (q (w 0x82c32b86d30446 0x18a413d82391d3a 0x62c36a4e9f835a 0x130417f82950b12) (w 0x20fc367817b0d9a 0x1fb40158dcd0d72 0x82c0e58e9f0016 0x88c11c86d31d3a)) (q (w 0x1b1413d86570502 0x30da0c5c629035a 0xbec1aa863903f6 0x14ac06985270b12) (w 0x1b340bd84c102d6 0x23046ce82230da6 0x1b2c0068b250506 0x1ae436286c70d7a))))) (q (q (q (q (w 0x30de367806b0daa 0x27cc69a82c517a1 0x77c0f08c370016 0x72448c86b903aa) (w 0xa1414d8af5053a 0x6b4314818b0d8a 0x2bce2e98af28317 0x183c2dac3f30b69)) (q (w 0x68a5e8c2cd10ce 0x8ac31c82af058e 0x5a406f80e500ee 0x309c0b44c3782ce) (w 0xbf407282870592 0x326269ac16b05fe 0xa3437887b9087e 0x18d26cec2850516))) (q (q (w 0x59460882af058e 0x99c5fb8c6c9b9b 0x8ae1158dcd02ce 0x8aa6e6c1f91d21) (w 0x34d4164807700f2 0x7d473d4d3585fa 0x37c69a8c370342 0x12c03441a182ce)) (q (w 0x77632e81dc80d3 0x1f324dcc3731371 0x63459a4c3781ae 0x3a460358e06966b) (w 0x12e274ec18f116d 0x1eca74fc487031e 0x13345884ea18436 0x78410c807b151e)))) (q (q (q (w 0x2440894ea39b82 0x110c3254091822a 0x1f1c6124ea5887a 0x3a9e0bf8d9a984b) (w 0x35ec4cac5d11329 0x35ee138826d0476 0x208431183ab1b7d 0x1984311444b8896)) (q (w 0x19c2ac819702a6 0xffc225830d0882 0x26dc2fd899504ee 0x31e40e5821b0316) (w 0x360410582b50576 0x8e411d87e918b2 0x34740778b9f04e2 0x388a0a9c26d0ba2))) (q (q (w 0x54c071419790be 0x112e6728d4882a7 0x26a2330c82b0f11 0x644628415382a6) (w 0x386a415ca31141a 0x9dc39c4c51863a 0x35264a0877699cb 0x32fa6c0c3731b6d)) (q (w 0x36de0a980e303be 0x1cea6dfc43f01e1 0x77c5a74ea99282 0x8e40784b4f82a6) (w 0x1f72755c153000a 0x1f76071815304e2 0xe1a6bdcd7b02a5 0x185c5a780570096))))))) (q (q (q (q (q (q (w 0x17ec1e58dbf1586 0x8ec0e58219136e 0x17446db80050472 0x35ec3ee815304da) (w 0x2384100404b81c6 0x1f741748ccd0096 0x54c0ef827101a2 0x54a025c0e31af6)) (q (w 0x12c22280e31afa 0xd6429b404b9d56 0x17440ef8d7882a7 0x38a136c0e30096) (w 0x38ac13d4359997e 0x2dd23eec6290797 0x16942f44b4f8c52 0x32fe2d38b5896eb))) (q (q (w 0x11da6bdc06b19a9 0x6d432b447788ca 0x36de1d583949afb 0x36fe14f8445136d) (w 0x3aae19683310ad1 0x552756c8a50bfd 0x1fdc1574eaf8236 0x12c14047f782ce)) (q (w 0x3ace59280e29d63 0xae016802b1181 0x33ba016c1b901c5 0x17543f14cef804a) (w 0x259c3bb4eb58476 0x1dda75bc7730ee2 0x2b263b987711592 0x2cea626cc4d15f5)))) (q (q (q (w 0x9ea75cc31310b2 0x38ac758c5d11d62 0x3af614e8eb09d77 0x1b1275fc07d01c5) (w 0x3b066a086ff02e6 0x31da33dc3110cf5 0x16ec7044c778b9e 0x27be18889ee9c13)) (q (w 0x35e2653c191194d 0x66c34c4d798c52 0x29862698a608d33 0x3a926bfc2bb1afd) (w 0x5f42124ea5888a 0x10960c68dbc82fb 0x1382278c21b09e1 0x66c2a744e1860a))) (q (q (w 0x17b631485ec8a9f 0x26dec5d11cb1 0x5fc48440018bb6 0x307e0c98c1e9cb3) (w 0x132a399c5db0e65 0x5411b4ec38a1e 0x82c6054ec58082 0x342e6858bbc9817)) (q (w 0x213a559c2d31565 0x280c3d74ec798ce 0x33e2764c7bd0e1e 0xa2c17d4ecb8856) (w 0x2c4443c8dc09d9b 0x154c71188a09d9f 0x5bc0ab81709da3 0x2a0c43b82c09da7))))) (q (q (q (q (w 0x3b561668d589507 0x57269eccf51a79 0x13609f813b009a 0x1d9a76bc2ed02ad) (w 0x257a76cc6e1052a 0x2f0c0b44edb85d2 0x21dc09f4bc38ff2 0x25c60e089709dbb)) (q (w 0x3b4e0b7804d1da5 0x1fa76fc053027d 0x334770c0070012 0x3b9609186fa9dc7) (w 0x3b9e3c58cb31ce5 0xd44774c1610725 0x92411b4eeb967e 0x3bbe13582691ddb))) (q (q (w 0x1d5a778c1d51b25 0x278a779c2fd0f9a 0x1f2e3c687910f96 0x1d02351c6a30ef1) (w 0xa343da49e399f6 0x26c267dc74f0eea 0xa1408b49b188ce 0x3bde7688a4c9deb)) (q (w 0x3be603580d118f5 0x28fa77dcc7b01c5 0xb0c09c8053179e 0x1e4467987b48273) (w 0xffe1ff85ca947f 0x364a77ec28d1385 0x364e2bc857b0a5e 0x3bfe3628bbb0ead)))) (q (q (q (w 0x6b468d81c90cad 0x86470686c09a37 0x1ac03a82070416 0x3c066e2816a9c1b) (w 0x2cb62658b631659 0x99c0b5812d1b19 0x2d8e06b8c3702ce 0x210c37e82df0ed1)) (q (w 0x13602681569087 0x38a6c6c9d914c1 0x29ec25e4f039626 0x1634111882494f7) (w 0x3c162bf84bf099a 0x264a783c0e90e95 0x1dd21fec3fd0f8e 0x14bc6fd47c7874e))) (q (q (w 0x31a610d8c689327 0x3c1a784c0e911dd 0x10462098411063a 0x2f82785c8f90ee1) (w 0x3c3624e84a10742 0x184c51481f90c69 0x7b434c4f0f85fa 0xabc15680471e23)) (q (w 0x7de19981f69e27 0x247418985570c45 0x24040f487ee9e2b 0xba45cc8d629203) (w 0x3c6610d8c3e9e2f 0x33a278dc2e902e1 0x33a60ab82bf080a 0x27415c8b7f0c45)))))) (q (q (q (q (q (w 0x43c25184a915ea 0x4d405b80b10222 0x39ca058c009006a 0xf044154b7f83aa) (w 0x169449c482b9856 0x384c45b88a29e3b 0x120462648a3890e 0xd41e283bd1b92)) (q (w 0x4bc604897c877b 0x174414f8bf89e3f 0xd2c25f846a9e43 0x12f2791c39109be) (w 0x1d32792c4411742 0x3c9e3a786c113c2 0x1eba794c0750da5 0x3cae3b9874d10f6))) (q (q (w 0x1dd43b8895d0ef1 0xc7426088fe9e5b 0xbfc14280ae9e5f 0x2e0e5c18ce29e63) (w 0x1a6241848700d1 0x272671c0571915 0x129c25280690392 0x1a40e4809a80d3)) (q (w 0x121c05784a7094a 0x1a625184a708fe 0x59c17f80d11de9 0x48c10584a3094e) (w 0x3bd603484871d82 0x3bd436280751add 0x35be03484871d82 0x11fc6b78f310dfd)))) (q (q (q (w 0x121c76084a3094e 0x3da6b7c0690416 0x2c140714eb39d66 0x129c23f8d6f015e) (w 0x5aa057c4870946 0x34dc068806b1d82 0x128c03480af1dc2 0x1a6243847f094e)) (q (w 0x2be091812f0df9 0x1a6034803b1041 0x1a4582c1711b29 0x37043844d6f890e) (w 0x1c341eb80e312aa 0x5ac0b3806b0246 0x1a40b8845f1ade 0x15ec4914d6f890e))) (q (q (w 0x73c14e82b503c2 0xa0414182031786 0x25c463d81ad00d6 0x2f1c63dc0e30c52) (w 0x5c42528d6f01a2 0x38a6b7c48700d2 0x250c36c4d1b9a36 0x59c06c8bc50dc6)) (q (w 0x23b43764ef582e2 0x2bc0b380d90db2 0x121c034817108be 0xf8405d88c09e63) (w 0x4ca799c11f036a 0x2c3c162816705f6 0x2f1c24381710c06 0x132c79980691a76))))) (q (q (q (q (w 0x164423f8f31088e 0x379c31484a31ade 0x31c2241c48308fe 0x38c0ef800b18de) (w 0xb041118d531cb2 0x59c08d8a85057e 0xa0a6f3c171178e 0x8ec4808b83035a)) (q (w 0x3cc424186191bce 0x35bc2c88069090e 0x167a241c6290946 0x35bc23f862913ba) (w 0x277619483488c33 0x7340e481cf164a 0x18a40d6827b0506 0x29ec264882101c6))) (q (q (w 0x35bc25386190c2a 0x186625284830946 0x38c0b38ef91785 0x5c430c823b015e) (w 0x18666b7848700d2 0x1a45e384871609 0x338c29b4a7b8c32 0x293c6e081e10c36)) (q (w 0x29ec0b3811b01c6 0x5c42418619178e 0x1bc2034c48700d2 0x120e3a8878116c6) (w 0x18660b880af06dd 0xabc06887e5178d 0xb2c0b881671dea 0x186437186d90dc2)))) (q (q (q (w 0x3bea30cc0af0c52 0x59c3a0806b01a2 0x1bf40ba89e71556 0xbf230dc0af0eae) (w 0x5d416587f91aaa 0x29ee14d8c4e8fcb 0x2c163868abb0df6 0x1ddc55d8a7b0e85)) (q (w 0x18a40718b050fca 0x18842d2861b015e 0x186e17580690c32 0x32623f2c2850fed) (w 0x5d462b4a7b888a 0x32665918dc8960b 0x6c45f64ce39d82 0x389c04e4bed81c6))) (q (q (w 0xeec01a83851aab 0x2f0c0b78ec119c6 0x18842df86230c32 0x35be30d806905d6) (w 0xeec1c28035012d 0x1a40b78ec119c6 0x32560c98c949bcf 0xb2c0d087f71e4d)) (q (w 0x1b1c36586bd0d9e 0x325435d86c50d86 0x15541be8385165e 0x38c03a80af0c52) (w 0x16fc6b7806b1bce 0x1a417586230c42 0x1b020d0c6190c36 0x59c06880e91772)))))))) (q (q (q (q (q (q (q (w 0x1d405781a11932 0x35bc0358de701c6 0xbac31186210b7e 0x68630c861b00d2) (w 0x188c31085571bd9 0x68430d806905d6 0xbae1e28dc88343 0x59c07489c70d81)) (q (w 0x186e2ab8c4c8c33 0xd241948d9118c5 0x1b543ec86cc8fef 0x6c471f4c958da2) (w 0x38a02ec4c900ba 0x22942c84d6f951e 0x1e446f4d918c52 0x21b40714de780ee))) (q (q (w 0x223c4408aba9bdb 0x3bd663c80e29103 0x3be603587430d8a 0x4bc721816d14ba) (w 0x1ac77a86b894bb 0x4bc3e6816d02fe 0x297436f8f318dc6 0x3cde26185869e6b)) (q (w 0x11f41f983ed0b02 0x18b431c86850d22 0x11746a1834d06a6 0x1bc409783d70d2e) (w 0x36407086db0dca 0x124c3018f3501ce 0x2972372c1a10282 0x1ac77d4a5d81b2)))) (q (q (q (w 0x18a43f14f358ff2 0x3b4c2df80cc8fc7 0x8f415782c50c42 0x34479a87e30446) (w 0x297436f812f1e62 0x1eba372c0690dca 0x237a52ec6ed1152 0x102403b807910e2)) (q (w 0x17a40b68b3f066e 0x1bcc09786970bce 0x5ec5b14ed38dd2 0x297476988a90ef2) (w 0x99c112819d18c2 0xc2a52ecd0310de 0x142c35687c906be 0xcbc1f784f30b6e))) (q (q (w 0xf3c20b8413062a 0x16942ce859f0996 0x8940d28a5d09ae 0x21bc13382690446) (w 0x15fc12e86290c06 0x342a185cd0318c2 0x132c20a850f062a 0x16ec457859d0832)) (q (w 0x340c12e86290616 0x14b42aa8d908617 0x17a43d34a5d80d2 0x2f4c3794b6391f2) (w 0x2e543774c618ef2 0x2d8c630842b1a1e 0x188c02e82c510de 0x243c4d785550b4a))))) (q (q (q (q (w 0x26be0348a5d1a06 0x22a43778b950dd5 0x1bcc0bd87cc9153 0x22a64548b638ef2) (w 0x9fe2a889ab04fd 0x1dc2630c17b0b85 0x10ac630877519f2 0x1bbc4cf86ea98c3)) (q (w 0x16942ce84bf18c2 0x26bc13f886f1152 0x9741858a5d16c6 0x22a63728d0300d2) (w 0x132402e8bed0b39 0x974034830b1152 0x5ec241405d8dca 0x8b411286f10eee))) (q (q (w 0x21bc185c25d04ce 0x120e02e86e51a06 0xc2a2cec6730979 0x2682454cd03050a) (w 0x1a431184830b82 0x26be14586f09343 0xc2c0978abb1096 0x17437289a11a06)) (q (w 0x146475649a18b4a 0x18a445489a1061a 0x2686241805d0dca 0x2aec3788bd30eed) (w 0x1b942d289a1058a 0x25044d749a180ba 0x17f420c830b1a92 0x17424189a11152)))) (q (q (q (w 0x17631486e51a06 0xa2c0b58e6505fd 0x31e4361430b82f6 0x38c03580750907) (w 0xc2c3a0817b02d6 0x1743708bc50eae 0xc2e01a811080bb 0x57400480b700ce)) (q (w 0xc44065804d02ae 0x32620abc5c71116 0x1a40ae8b5b00ca 0x5760d0805d031e) (w 0x168c1be89930ab1 0x43412083e1097a 0x73c57d815d0192 0x63c314829b0392))) (q (q (w 0x16fc31181a100ba 0x63c0ab80690c42 0x1a431081a100ba 0xe146518158821b) (w 0x13cc2ac8443064e 0x19cc0e5821b097a 0x18a407181b1156a 0x188c0d0805d031e)) (q (w 0x2ebc558415d80d2 0xf840ae86290992 0x1740c78b5b0192 0x1a431085bf0342) (w 0x310c083859c82bb 0x132c55880e31772 0x16fc5ad80c907c2 0x18840ab862902ba)))))) (q (q (q (q (q (w 0x68402e818f0c46 0x13c29c415d80d2 0x3b740ac805100ce 0x328c0338158809f) (w 0x1f7408b80f7000a 0x164c47383130076 0x16fc0ae8555009e 0x55c0868b5b0192)) (q (w 0x1740c786230c42 0x3b7a027c0690342 0xe1404b81591512 0x13c01a8c9906fa) (w 0x188c31081570b7e 0x68402e818f00d2 0x1941dd8d54809f 0x17401a81a1031e))) (q (q (w 0xa6c0e48eb280a3 0x44420381190176 0x326447385bf0196 0x63c034803500a2) (w 0x1fe2028c1a100ba 0x34543af877102fe 0x3b84603410d80ea 0x23fc0d284bf0412)) (q (w 0xabc27181d50446 0x4bc18e84f90562 0x43436186cd0daa 0x1dd46a786d082af) (w 0x38c0ab815d8ec6 0x3a4462874282af 0x1fe40bf816d01a2 0x3a9c3ab4539825e)))) (q (q (q (w 0x1b022cec0750a72 0x19ce06880e9118a 0x1ac6c38bcf01c5 0xac40ea867302da) (w 0x5742ce86c3025e 0x55e02e862902ae 0x12f4450855711cd 0x68402e818f00d2)) (q (w 0x38bc73080e28b3b 0x15cc1cc807517aa 0x1a5c63f45738ae2 0xf3c2af85730d86) (w 0x26ac065827f080e 0x12a445883b90b7e 0x18a402881570b3a 0x13c162805d00d2))) (q (q (w 0x2eec64240518342 0x1f3417d80d11c7a 0x5fc36041579dfe 0x3ca40b645738e86) (w 0x19ce074812f1102 0x70477b8d8717a9 0xa6c5aa8cf11922 0x19cc158857303aa)) (q (w 0xb143148157025e 0xe4c1f28a5882af 0x5fc4588169072a 0x1d5c361859d00ea) (w 0x1a40ab87170eba 0xbac028804f00ba 0x14403486bf00ba 0x55c1cc859c82af))))) (q (q (q (q (w 0x16760e784f282af 0x73c0e18ba309e5 0xc3c06581190222 0x6d40db8c128ce7) (w 0x19cc32588d10386 0x1a475284bd0c52 0x6de0d0805d031e 0xd0c01a8b510c95)) (q (w 0x4446cc84068687 0x13e4366464b8196 0x15a408686d50ce7 0x185c3258b2302ba) (w 0x6dc2668e230a76 0x3a9425e83990686 0x68402e818f00d2 0x13e0288157009e))) (q (q (w 0x34407487e31ced 0x2f40598154836f 0x27ec20a4247848e 0x32940db4343902e) (w 0xd0c06887e301d2 0xe1425e8419048e 0x171c51e87c906fa 0x1740c780690c52)) (q (w 0x13c26781570342 0x380c08c405180a2 0x32c25e83c9006a 0x1441878311087a) (w 0x1740c78069009e 0x3c92027c1570342 0xdf431483130542 0x63c22284bd0c46)))) (q (q (q (w 0x18842e081a100ba 0x22ba028c04f00d2 0x13320abc6290c2e 0x38a123ce231196) (w 0x1b96035864b96be 0xa8446585ff17aa 0x91c22284bd0732 0x111425e862902ae)) (q (w 0x1740c78069009e 0x11142c881a100a2 0x13e314805d009e 0x2bc46738c050d99) (w 0x30143694051863a 0x3c1a02ec7770f66 0x162c20b826309c6 0x341c028805d07ae))) (q (q (w 0x13dc0e38eb1183e 0x32e445785ff0b4a 0x13c31482a11196 0x31cc4db415780d2) (w 0xaf44ea804b053a 0x2d645c641a18c52 0x16942ff850f0a2a 0x56a123c223115e)) (q (w 0xa7412280090166 0xaec6748191048e 0x34c45ad415b915e 0x27f402782e900d2) (w 0x33408d829d178e 0x6840ad82bf026a 0x16440ab82e90c46 0x1a402788af0b82))))))) (q (q (q (q (q (q (w 0x64430c42478c52 0x9ec48684bd02de 0x91c2ff8519038e 0x6840ad82bf0236) (w 0x16440ab82e90c46 0x1a402788af0b82 0x1b940b5415b8c52 0x71c7588bc70343)) (q (w 0x91e0b8804f039e 0x70c131cd8302d5 0x18a42e0c5ff0a2b 0x5c41238b3d178e) (w 0x56c314859102ae 0x56e0138c6282af 0x18845e38f1b04c5 0x1a42fb829d0386))) (q (q (w 0x3b0a123c445009e 0x16ec5658bbd1316 0x3ac45e3881684c7 0x2f1a2ddc50f038e) (w 0x98c2fbc8171d76 0x13c20c84450876 0x155426747dd848e 0x18a43ee8979114a)) (q (w 0x10ec13185bb0882 0x13c20c8445048e 0x54c013807e8fbb 0x6c41048ea318ee) (w 0x229426780e303c2 0x11142dd844112f2 0x18a43ee85f70832 0x98c2228419009e)))) (q (q (q (w 0x54e0ab843b048e 0x62a0abc21b15fd 0x14c55082771b6e 0x13cc18a80270016) (w 0x3b840d88a8f0396 0x3b3c6e084cd00d6 0x62e31481e11d46 0x91e0038c9f1541)) (q (w 0x62e027818b01c5 0x59a131ce730f55 0x48c0ba81b7836e 0x39cc2ddc7730e12) (w 0x48c1e58c568bef 0x18a417d81b7050a 0x2c0c0e18d828797 0x12f401a83990232))) (q (q (w 0x1f760b781711d82 0xf2e0db83cb0265 0x16ee2dd82c50fba 0x1f221e5c2c50795) (w 0x12f459183bb080a 0x3b040b780690b76 0x13c17486030796 0xb0c02980848b77)) (q (w 0x32040ea8219048e 0x3442fb8097013a 0x239c1a1853b070a 0x16ec20c84a9125a) (w 0x5bc0b88ec1006a 0x133c31486030796 0x1a4027892305d2 0x3aa2123c1530316))))) (q (q (q (q (w 0x72410c810f01a2 0x3c9a1e5c035013a 0x34476080e918f6 0x23741e583430b77) (w 0xc341888385089a 0x12a4255892d0ab2 0xba426786290832 0x62c034804f1246)) (q (w 0x1f221a1c24702a6 0x2d4441185c7061a 0x59c4848c70870b 0x1a476083850b76) (w 0xf2e10c8d86870b 0x16ee0b5844d81c6 0x3445e38d7901c5 0x5bc0c985bb0b8f))) (q (q (w 0x34418585c68bef 0x2e414d82448617 0x171e01a81110232 0xc2c2e38f1b0b75) (w 0x2c8c1dd87c9080a 0xd0c1c285f7097a 0x248c1748247056a 0x1a40a9818b009e)) (q (w 0x81c0748db48317 0x86c14d81c31cee 0xc2e73986ce848f 0x39dc425893f02fe) (w 0x75412382eb19c2 0x213415e88310236 0x14ec35f804f057e 0x54c0c580690c46)))) (q (q (q (w 0x39cc5ac87ac848f 0xe161ac89d48687 0x91c111834303aa 0x1694311853b009e) (w 0x91e0c580690c42 0xe160c58385009d 0x1eb468b89650dd9 0x2dfc1c245bb8f5e)) (q (w 0x1a42dd86230a76 0x3b02123c153048e 0x2aaa1c2c17105d6 0x315c10585bb9b0e) (w 0xd641c282fb05fa 0x212a2e3c2c5056a 0x3c6407145f78266 0xbec091828518ae))) (q (q (w 0x17dc2e38385036e 0x180c12382e9058a 0x1a40c586bf009e 0x379452641b782a6) (w 0x1a40c586bf036e 0x16ec62b418b82a6 0x16fc46188f5056a 0xbf410582fb189a)) (q (w 0x54c0c58385058a 0x1a402782e90c52 0x2aac4e38ef8836f 0x1bfc123c16701d2) (w 0x180c0db85bb8266 0x1a402782e9070a 0x16ee30185ba836f 0x2f6c1878e610b29)))))) (q (q (q (q (q (w 0x132c17e820b189a 0x9fc1c281b70b76 0xba4162818b0c52 0x6de487804f00d2) (w 0x195a015c02b064d 0x165213fc1b50b3a 0x8ec6ba827b035a 0xb0a2cac30d0c52)) (q (w 0x2c40381ff0162 0x64c4298c6f1616 0x34ec1098c8501c6 0x54c17d82fd19f6) (w 0x6dc17482c50316 0x2c602781c1038a 0x7fe0748ee502d1 0x62c16285950161))) (q (q (w 0x7fc0b5459d809e 0x16740718e0d03ff 0x62c16282e90b2a 0x26e22cac04f02a6) (w 0x2a4426481c717e2 0x1c1a2cec30d0f7e 0x171e385870f0fb2 0x171c2f48e3318ad)) (q (w 0x31bc0ba8d090016 0x1064573821910a6 0x5c47608b23097a 0x62c0a9859502de) (w 0xc440db804f05d2 0x1656034861d0b4a 0x395427f807711bd 0xd4454689a30bca)))) (q (q (q (w 0x171e38c876f0ee6 0x171c2ce87d90ee1 0xd459184bd0832 0xc440b781711d82) (w 0x26fc578459d86be 0x16742dd45c7862a 0x16543bc87750266 0x54c301861d0b4a)) (q (w 0x13c03482e90316 0x36243b94595836e 0x1d340ba89e68b3b 0x16742fbcd890e12) (w 0x111c25f84cb1e66 0x165429d85550c2e 0xba40c586290622 0x2c46644595809e))) (q (q (w 0x346c07181e105fa 0xb140db85950ab2 0x167a35fc04f0316 0x80c403811713da) (w 0x7844298c6f15ea 0x82c07180350c52 0x37241cc8e8d0ada 0x5bc0b88ec111ce)) (q (w 0x14ec30b85590d7e 0x13c03482e90316 0x5c230bc595036e 0x239c64646bf99c6) (w 0x2ec05a80c11a76 0x2c40e940c1850a 0x82c189803b19c2 0xb1417d828505fa))))) (q (q (q (q (w 0x62c30b89ab0d7e 0x1a402782e90b2a 0x1f246be82528f93 0x3042d184cb0a22) (w 0xa1418988070016 0xb140a9862905f6 0x62c30b89ab0d7e 0x1a402782e90b2a)) (q (w 0x36a411d87e28183 0x2bdc07b47c984a6 0x326401d892b022a 0x2406787c911ce) (w 0xbec14283130182 0x1afc16281b702a6 0x16540c586171356 0x306034804f05d2))) (q (q (w 0x315c0718e0d1555 0xa140608b990162 0x16544d586bf05f6 0x13c17480690c2e) (w 0x2c60a9818b058a 0x30668d8d3b05f5 0x7846e08ee10271 0x164c0608c9901c6)) (q (w 0x26ac35f80b1134e 0x62c0a986170c3a 0x13c03482e9058a 0x14444b040b18b2a) (w 0x16ea060c31515e2 0x13c17480690d7e 0x37241cc8394819f 0x371412381711d82)))) (w 0x1bfc06789ef0b8e 0x6dc2ca80b10266 0x13c034860305d2 0xb18316)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(1,1338782651207984607975840436797446),(21,1094484673970004151),(22,12282290311),(25,824246703007891591),(37,1121499123834839191),(38,66497856892333821558685842),(39,139103322235066),(40,1080990364070641735),(42,96768768655499),(46,1090003060883603560),(52,139103322235101),(64,11678122127),(65,12215058583),(69,1108019114163789971),(72,65288783350142316842197135),(80,16617134962784302054722305859055173642),(87,12483526683),(88,139103322235069),(96,1094503915556757568),(113,174),(117,1324114369298489394),(121,8929066404873044705419),(122,76473487400253688637005985),(134,126456320368657),(142,123615100273530236125290510),(143,1099011913835569335),(152,14942159969718018203654),(157,12483526811),(158,68727194738717),(169,139104932864223),(171,1139543212648358063),(173,109413219483783),(174,131953878761584),(184,10470228001),(190,794649),(194,9298240006267967471818),(195,63228093333537),(197,139104463102175),(203,1135039063265132753),(208,15636627478),(209,1819509228529090594),(212,161631833481222),(213,161635054706694),(217,135252212392071),(237,1342104577746755594),(238,1819512526527094794),(243,215507903242246),(245,1085496165540487306),(251,1115162498626862554142646482961081441754259482),(254,68727060889677),(255,100066027372558),(266,30225506907821285801476112),(277,136123914217843328727649038129582143782918),(281,11289668611578937106450),(282,74962256289212361784475745),(283,282270278373146871828672757766),(291,35186519810074),(297,1116992773347090489),(303,891353100192596833955064766515),(305,1080992560946446378),(306,18943791099827918869356493720864964640),(310,1121499123834839179),(315,1080966727188471920),(319,9076892585981432520887),(331,247607352773361936419642425368),(332,74957828291419568188260376),(340,9298244509318174605513),(341,34760307036575336273035270),(371,307039355139028688265558638620),(373,8892344074404132757649),(375,9298217461878128607386),(389,1053921484889997328),(401,132503433265286),(413,1094503917571219657),(415,9298280544713001541833),(417,8929278037767150256170),(418,136904701657263),(427,8389550187),(428,16174735530),(434,68723839205405),(437,1058448728716075162),(439,2147696665),(443,129207784546474),(444,1139547611231699122),(445,132505983885488),(449,66800826302568819349110920),(450,8892344074404132782113),(470,508960089374588960),(478,72846082459336082959048849),(481,1085494517279613073),(483,68725986951200),(485,96218677125135),(486,571995700228919244502520504368),(504,1094503917571096746),(507,14564352146),(509,138554908754131),(510,1085495068377948360),(511,138555110105305),(520,126456051728466),(530,4462667441652123926058495919726737),(543,136903761952921),(547,1108019665061036244),(548,297140974715023048830643175458),(549,15033630753),(550,11409694735),(552,53332219789334),(565,9298240006267967611082),(569,123314123386407213708361757),(571,68725986779168),(572,563003285104230429),(577,6863013050368559366160),(582,1139540462124204220),(609,194620672491619),(610,194621209362531),(611,194621209395299),(624,284756435243629658348332335110),(626,6913015846),(629,71032915320553545561235631),(632,132506655146159),(634,1108012517094113414),(640,108807788399861599707005000),(641,36271648864101102147436578),(642,13282196226605725794342),(650,12415402006),(653,8670811983992216232071),(655,33853612532238480413310992),(662,1139547611231781084),(668,8523400148887315554318),(677,13429734148749316948012),(678,1135035759427666013),(679,20605305834445075151186452002658992134),(691,36574175444400737622622240),(697,100065222246433),(704,7718363224),(711,9113795087927726661802),(712,1139547611433165016),(716,7181492304),(718,128650109009984),(730,13724918087124272259124),(731,13724936101522781667380),(732,13724936103172250435636),(736,9187586561773534445590),(737,76472675203001665288863776),(739,133606433939520),(758,76473745681697816966865112),(763,8633895967397407113281),(780,100065222066202),(781,9335137999114458529968),(790,14351864145614343323654),(791,563016481592983602),(792,14499438098204019736582),(793,14647012050793696149510),(794,1747451634491162658),(795,282280554353321082217820340242),(796,14942159955973048975366),(797,15089733908562725388294),(798,1842027226665943074),(800,2269453),(801,10220333918252827754502),(802,1769969632628015138),(803,33853944816841031007174690),(804,1805998429646979106),(805,1908878),(806,3187043),(807,16309272759),(808,1328616869145706530),(811,1094477526137757862),(812,3689610052110553276426),(815,3350827),(816,8634112177563386011744),(818,34458075451054643992690706),(821,3350835),(822,9298276032309361516649),(823,307039355139028687715802824732),(824,3350845),(825,8486150858780772737040),(826,2028448957264014187361744988487686),(827,2990435),(828,14647165200672710262850),(829,1085496718383653069),(830,7718191139),(831,15052993570294320398402),(835,132506990542993),(836,14942313105852063088706),(837,3285347),(838,3285353),(839,1090000867430719627),(843,7181320251),(844,3911160132179417456650),(845,14942407690241203339330),(846,297139463225707137219013705794),(849,136354475212833),(852,6912884791),(853,540489685282684999),(857,5503533126),(858,123616834470152191827386402),(859,1108019114164330709),(863,8302025741649243766817),(878,282280554316432100969234661418),(882,1908751),(892,297140974714950986839901093940),(905,20771621605574722358532351492748804162),(917,9298244509318174679241),(919,1139543212648243404),(920,1094477525197996179),(921,76171255940843675956478008),(923,2515318406800537372743199611224130),(926,563013731605815355),(927,463924643125338182),(940,1089950282312065105),(991,1094503917638443208),(992,481939041164943371),(993,126450683093025),(994,6980165667),(995,131947905556544),(997,74962256289213461228847200),(998,3959685142),(999,9150422796067836272662),(1000,842270991215689753),(1001,123157785346075),(1002,309521584144435491191459954722),(1003,30238516133913),(1004,544999334170386520),(1005,126456320278555),(1007,247613398103517356856889933858),(1008,1107988324952490131),(1009,122607828877462),(1010,74355689684879089001037850),(1011,119311240405195),(1012,1058448728514674830),(1013,307042076882518952194087419938),(1014,8228076619822955438215),(1015,1094478076094898346),(1016,1085463728873414795),(1017,3959873568),(1018,1080949679992578107),(1019,574473699432974587808489717896),(1020,3959685134),(1021,2028404384168011874733154742976527),(1022,2535600816101810032318700660949026),(1023,15033565217),(1024,66526963695648),(1025,36574175408367542557081632),(1026,36574175444396339576045600),(1027,1094477525801844870),(1028,562985691509096496),(1029,1139544862318362829),(1030,53330005139470),(1031,725165861937872960),(1032,1139543212648366288),(1033,1044962122311065775),(1034,1139543212648317130),(1035,133056342720534),(1036,1139513522008596634),(1037,11812323463),(1038,8892344075504450085024),(1039,102814874558598),(1040,139103322218696),(1042,1040432131183337622),(1043,1117015865104736310),(1044,1117015865104793657),(1045,9187491980680044454033),(1046,14315123807345938333762),(1047,9298280544713001336999),(1049,1058448728581857446),(1050,1062978718233223343),(1051,237593),(1052,1094504467595583658),(1053,1139547611097522392),(1054,1108018014988058799),(1055,1044962120432017583),(1056,1040432130981970062),(1057,1135009371148263485),(1058,562985690770702365),(1059,8486340029205837258813),(1060,8929061886975671803965),(1061,133056610959386),(1062,1053945679448522926),(1063,544997684231585830),(1064,123155772080155),(1065,842269899086766219),(1066,132505111232679),(1067,9076640358562769608851),(1068,132505715417264),(1069,36574286196933771584348221),(1070,127005942538390),(1071,138554573168849),(1072,6494024117452704669832),(1073,1135039612953886896),(1074,136355885326525),(1075,563009333223759931),(1076,1053908840372183095),(1077,1117021357562339383),(1078,8633913992245169733770),(1079,136349642858551),(1080,6241755206),(1081,563016481593065532),(1082,6912868369),(1083,129207784136843),(1084,129207784038539),(1085,544971292731113504),(1086,1139543212648317098),(1087,1058448728581857422),(1089,1139544862318485724),(1090,1108013067185733809),(1091,16712130787),(1092,16577749175),(1093,136355885498585),(1094,1392782),(1095,517946946456313882),(1096,37783396497502685851615297),(1097,132506722107501),(1098,128100017651782),(1099,9076838516946373910663),(1100,563012083009683516),(1101,100617126535310),(1102,563012083009585200),(1103,702630265642000443),(1104,16175169744),(1105,626471714886888559583406825617),(1106,136904298930380),(1107,76171514222288910174322900),(1109,1053968764360220736),(1110,75264709041973613390823472),(1111,136905708437720),(1112,132506252378321),(1113,1013431976446238880),(1114,1094477526070542490),(1115,1013431976714641568),(1116,127008761233591),(1117,116561923940489),(1118,14564253830),(1119,74357866968201516813566098),(1120,1094477526070509718),(1121,1108019114164265138),(1122,1040454121751257238),(1123,1094498968359362743),(1124,563016481593032760),(1125,136904701575321),(1126,30226244881179669325561862),(1127,309521583517061521460642988061),(1128,1108012515953549478),(1129,562985691307573277),(1130,68725986992208),(1131,9150621010532305518689),(1132,563012083009732682),(1133,50582970908687),(1135,30226207992195121533763590),(1136,9596829718),(1137,63223663550475),(1138,100617059180683),(1139,123709622419609),(1140,132502963167313),(1141,72845455022300008735309849),(1142,7181402141),(1143,32437740740630),(1144,85772108693537),(1145,68725986902042),(1147,508966138433773641),(1148,6912933910),(1149,3959685145),(1150,135255434215622),(1151,544997684231815238),(1152,8966171565502290649262),(1153,136904701657304),(1154,136905574047960),(1155,75264709041941176388124729),(1156,2147663889),(1157,62129655578721),(1158,130306356682952),(1160,56630754861081),(1161,8966176068551893532811),(1162,1107994922089635975),(1163,563003285641101341),(1164,101716570980494),(1165,1108013067185963225),(1166,139103053611165),(1167,121502545149984),(1168,48383209693209),(1169,9335169527061636006076),(1170,123615616849935886723506194),(1171,68725987016736),(1172,16712098014),(1174,9335169527061367455961),(1175,563012083009781857),(1176,5906153527),(1177,1745010695),(1178,247613398103517356855681761295),(1179,6912933970),(1180,563013732679901276),(1181,76171514222288910174363864),(1182,1013431975439179921),(1183,3691249690),(1184,7718240278),(1185,292766415130460189),(1186,7718125594),(1187,3691249678),(1188,3691249681),(1189,8892375603447935623242),(1190,562985691509030944),(1191,7718240326),(1192,5906251831),(1193,136904701575351),(1194,7181402194),(1195,76171514222288910778302665),(1196,6174621755),(1197,3959832618),(1198,544997684231667760),(1199,8965964399368870273158),(1200,1094503917638443206),(1201,1067476821644869837),(1203,63229100089394),(1204,127008761127095),(1205,14026358798),(1206,1022383643450728518),(1207,623996742277540353190838042834),(1208,135252212588694),(1209,112163810771143),(1210,3758546994),(1211,517972787999858726),(1213,14563565593),(1214,4027015210),(1215,114906549289064),(1216,134705007132872),(1217,4612231016111619711064),(1218,9335174021314206367904),(1219,544757696257672149703024853132),(1220,1121531562716496025),(1222,1085496716571312273),(1223,76171477328801312108347602),(1224,1053965464550211610),(1226,9298280542513306992823),(1227,9187586568370404130969),(1228,1393954484703870320468655432288516498214256674),(1229,6980165730),(1230,30226244881179669325602834),(1231,66528037625954),(1234,222108463186019),(1235,129758144512204),(1236,16711925943),(1238,37783396411922745173442592),(1240,30226724455986042302103581),(1241,7785570402),(1242,1103448436743397464),(1245,14026596426),(1246,16309346526),(1247,133606435250374),(1248,9335174030110903509197),(1249,562985691509096480),(1250,215511124467718),(1251,2147696657),(1252,2147721233),(1253,1004403884255756423),(1254,168800160858396484364908356664655144878146),(1255,8389279773),(1256,1121529912375050407),(1257,563012083009732650),(1258,1089974476467519658),(1259,139104395854029),(1260,2454431560583041301546289728946210),(1261,9298276039463032807607),(1262,70126184012814280738013318),(1263,73450877460084016599351430),(1264,7584178193),(1265,1116994974383554617),(1266,1135043453593067613),(1267,3691249693),(1268,58830449516621),(1269,9298244509318241714380),(1272,66497229585940075653529739),(1273,9076640358011872919699),(1274,15089733908563664945162),(1275,15089999657227778498594),(1276,6973711533054597242934),(1279,6936818045462168944774),(1280,247613398103512853256054390794),(1281,8389484573),(1282,563009333223710749),(1283,8892267458775312760857),(1284,96768767647759),(1285,8892344075504718160017),(1286,1013431975707648145),(1287,103908211359776),(1288,74357903825628976409706522),(1289,2535600816102142132265419658395682),(1290,30226207992194571777949702),(1291,3689745173292842745878),(1292,15089733922307694616582),(1293,9596829722),(1294,17780452892580513814275794922415415330),(1295,3652689537965578338310),(1296,563016478237302816),(1297,16711999710),(1298,132505111232621),(1299,103366643630131),(1300,563000535318700064),(1301,4612203982967640916019),(1302,1823994135250690054),(1303,563012083009781840),(1304,123709890822301),(1305,8120844313),(1306,8302034751047790559389),(1307,1135039063265132748),(1308,7718273050),(1309,292766414929133593),(1311,9150666047623862616096),(1312,103366642786331),(1313,1139544860908806301),(1314,1108019114164297941),(1315,1040428282691068039),(1316,62128917282848),(1317,1085463728873414798),(1318,1139543212648317132),(1319,1058449279075868826),(1320,66528238559257),(1321,1094503917571219669),(1322,30226244881179119569747974),(1323,3689727158347060494354),(1325,20771540470983943131799324541116284994),(1327,15503966391),(1328,33853797224871843798024226),(1329,66498742345056558871937164),(1330,1085463728604979342),(1331,309519165997517732023196090402),(1332,247613398066623851115271274502),(1333,6912868366),(1334,1108013067185963183),(1335,3689727158347060494359),(1336,9150684072475383972018),(1337,1040432681274695830),(1338,1062978719844114637),(1339,76171477315286115515269330),(1340,110016824881923523581935690),(1341,9187564043226247004313),(1342,132506990485680),(1343,122106119917491674992246818),(1344,129758144315579),(1345,1058470169864003754),(1346,1094478076094660755),(1347,136127569615129002432285129598479695527951),(1348,8117414157133615882380),(1349,76171292834334579537576138),(1350,5906186247),(1351,127005405601962),(1352,1094504467595583690),(1353,112434676561689027271131220),(1354,4612231017211802509404),(1355,846779545692487814),(1356,1108012517094400166),(1357,2028448957264014187361744988528646),(1358,63229100089386),(1359,544755278406032920444406988938),(1361,1139543212648243401),(1362,846779546028187787),(1363,8966176069101917806726),(1364,1085491220153868441),(1365,2147721230),(1366,9298280544713001599188),(1367,98416425255046),(1369,563013732276854829),(1370,1053944579198673062),(1371,9150675058121249792105),(1372,8670987639222433071242),(1374,129204025663563),(1375,517946396499173414),(1376,19949416044135956002979846),(1377,134706416558269),(1378,1108012517093924999),(1379,562982392705753130),(1380,8929278100439850025010),(1381,1139547611231699156),(1382,69520614073150672412409991),(1383,62129386684433),(1384,15772115115),(1385,62128917135374),(1386,136905574211810),(1387,1080966175620202523),(1388,6912819214),(1389,1135039063265132714),(1390,562985691509047338),(1391,15235530935),(1392,842269349062525062),(1393,6936818041062713081990),(1394,846779546095444138),(1396,9076622340865188372615),(1397,9298276041113441419442),(1398,1040455772025577638),(1399,7718395930),(1400,15435620416),(1401,1094503917638443174),(1402,12416573610),(1404,824254950485901447),(1405,1085495068646342832),(1406,1008908581582118970),(1408,7181303878),(1409,7181303822),(1410,9150404801458388541473),(1411,76170628670472686065156252),(1412,8486321992267675230262),(1413,53198639723788536736989320),(1414,3689722654747500232710),(1415,1139544862251368636),(1416,1058470169796796554),(1417,1058470170803527855),(1418,9113745542284175786150),(1419,138553297805468),(1420,129205167136943),(1421,1013431976714305625),(1422,76171219011303095710113958),(1423,96768768483463),(1424,96218677125255),(1425,123709286916241),(1426,96768768532615),(1427,1040432681274704047),(1428,8228076619823022727334),(1429,128653330300961),(1430,1053967119858139311),(1431,128655344214191),(1432,544997684567400496),(1433,134705611301043),(1434,65289410557456870878118033),(1435,9298244509318174744777),(1436,96768768688143),(1437,8892344075504718643412),(1438,136904768684215),(1439,7181402138),(1440,132505379938449),(1441,9076838540035581329550),(1442,116562394153159),(1443,436884901674221593),(1444,517972787932479526),(1445,1116994972370542650),(1446,1116992773347287094),(1447,1099011914909606109),(1448,131955691233424),(1449,138554169589835),(1451,76473561182725834091962556),(1452,7785570354),(1454,7674638256168789745799),(1455,15637799054),(1456,1135044011470176432),(1458,6936818041062713122950),(1459,1080963972637270070),(1460,6980165670),(1461,96768767614991),(1462,224308023345251),(1463,14027415690),(1464,138553901154375),(1465,6863017558367844614290),(1466,134698295296056),(1467,9150639029324163661929),(1468,7181451306),(1469,1058449279075877039),(1470,85772310077578),(1472,76471457997153916479946886),(1473,846779546229506199),(1474,8892389116999019921579),(1475,623996742129952889802278699058),(1476,76171477315285562806436023),(1477,1062978719843836079),(1479,9298249016208954138736),(1480,153825742750172195952898288657786420150278),(1481,9150404784419448447030),(1482,544999334170386488),(1483,500184299868763656465291255862),(1484,1094477526137757831),(1485,153824247165813226898073070772647151149090),(1486,66528171204630),(1487,1107986675684991111),(1488,1121531561172869304),(1490,842270998262898835),(1491,130304007086184),(1492,8670987630975357599883),(1493,30225137972937062495830022),(1494,1040432681274720431),(1496,66526963793952),(1497,2535600817008984088943379725320226),(1498,66524144779289),(1499,517946396499173398),(1500,1004403333962866838),(1501,3959685137),(1503,73148276912643758413807648),(1504,66498447197151379519078544),(1505,102265050628110),(1506,102264782405655),(1507,12215058455),(1508,1053942373731975182),(1509,3758546982),(1510,32439284244505),(1511,97318524502158),(1512,921065172587917929112461074484),(1513,35738154885145),(1514,128658296143886),(1515,1035911484024561697),(1516,1117027412326547608),(1518,122408351372412926619615298),(1519,168800160878696225431341351199923669180450),(1520,123315045737123898500644930),(1521,19940793260981850140194676532354359330),(1522,66526963638304),(1523,9076635854963142344819),(1524,37783396483989134968823856),(1525,37783396483986936012668976),(1527,1058442681200550027),(1528,1040455773703159951),(1529,2535600816102142096239371418501154),(1530,824255500577259655),(1531,14351864159359312551942),(1532,9187586568371209437337),(1533,1121529913650503855),(1534,1085497267669303441),(1535,53330676514872),(1536,8302034751044568981649),(1537,1013431972486389905),(1539,1108019114163978386),(1540,4612167954169078308890),(1541,96218407903247),(1542,792729753094307879),(1543,53199193189111658608508943),(1544,14351864157160289263626),(1546,481918149437112331),(1547,112434676557185976996626482),(1548,1121530463808848025),(1549,32989308665885),(1550,8302025743848803926161),(1552,9187564039927511089312),(1553,1013431976714248337),(1554,132505983983792),(1555,247607957310049708431095586822),(1556,9187491980683266064544),(1557,9187491980683265704093),(1558,8194393096125310396387571234340898),(1559,116010960470195),(1560,37783396483986936281104432),(1561,1139544311153205436),(1562,1139543212648169648),(1563,32439284269081),(1564,9335137992517187469472),(1565,9298276039463032774834),(1566,1080992560946315323),(1567,1004403884255740079),(1568,132503433502859),(1569,1053944579668443311),(1570,1139544861982818365),(1571,66528037576736),(1572,13429788193594314154028),(1573,517972787932512298),(1574,1085491219483164848),(1575,9076888057641853968559),(1576,7718363158),(1577,1121520016837714065),(1578,76171255562483582897061948),(1579,9150404801458388541468),(1580,8228076619823022727303),(1581,1108013067185471559),(1582,1135009922381217946),(1583,9076838540036118274182),(1585,11812520078),(1586,11811479567),(1587,3288653839),(1588,136905372598447),(1589,68727262158908),(1590,117269494144199087408644130),(1591,11745239175),(1594,8389550109),(1595,136904701427887),(1596,100617059180686),(1598,53332488224794),(1601,1089998118584795319),(1602,9150404794861318774800),(1603,132505111437488),(1604,131951865233435),(1605,14832722058),(1607,1108019107385008157),(1609,8121000024),(1610,74962256289169476334321680),(1611,128652524740624),(1613,45085010116630),(1614,53331481591834),(1616,2535548817784198423396315115790370),(1618,102266795638811),(1619,8301958157414907936913),(1620,1121531563320475832),(1621,9076770962400664035478),(1622,127005875183766),(1623,8966122025356365078678),(1624,2434178864865653283477311055216692),(1625,9298240005718076661856),(1626,127008761438393),(1627,34760307077106081101725702),(1628,1121528813333446809),(1629,544992736026566711),(1630,8154420235271450837128),(1631,68727597850674),(1632,126456320024634),(1633,282280554095039643588458012690),(1634,63228495749175),(1635,72539681625894416395173932),(1636,96218677297201),(1637,1135035756072149085),(1638,15033663521),(1639,85768417288256),(1640,1053944577855856698),(1641,515044717463179285298995609736),(1642,32437740740622),(1643,74962256289192566078259256),(1644,74357941011897835161305234),(1645,1135009369000509454),(1646,623995835472481667524687380634),(1647,4612194984015327404061),(1648,8228076619823156764810),(1650,131953946189936),(1651,131956831289415),(1652,606657117106733172121756975256),(1653,20605488388512722794080815482061471776),(1654,9335137998015013798062),(1655,1094477526070321287),(1657,62128917250080),(1658,138550948364315),(1659,76171477310785256679997496),(1660,544997684231733304),(1661,1117024661197946937),(1662,1108012517094187178),(1663,127008761110705),(1664,136905574211800),(1666,1099011915513651410),(1668,136349911810081),(1670,56220806559247735596744762),(1671,1035911485299933273),(1672,4612231016111888195632),(1673,1080949682677350433),(1674,62129319321614),(1675,1053925883809448025),(1676,10133700622),(1678,842273747645841542),(1679,1117015865373171770),(1680,1040432123599093792),(1681,544999334170386529),(1682,116008678514822),(1683,1135030259722166361),(1684,8634116660276856488111),(1685,563012083009536042),(1686,94012271190042),(1687,9297996768450533654542),(1689,1117024664016519257),(1690,247607957531442168561255333920),(1691,534854175943384603354314457224),(1692,62129319976974),(1693,136351656902713),(1694,1135035761441079388),(1695,55616380669045303061651592),(1696,85771571175457),(1697,6174687291),(1698,138548129792015),(1699,128657893703713),(1701,138548935098401),(1702,1053921483816124432),(1704,68727060914274),(1705,9150404799259298119702),(1707,1139543212648112304),(1708,4027015218),(1709,9150404799259365212192),(1710,1116992773616238712),(1711,1053928083101024338),(1712,8633859946850014077069),(1713,8965964399369407144070),(1714,132502896361607),(1715,6899870506965013037088),(1716,1094496219781619895),(1717,4362289169),(1718,102264245534735),(1719,15503589546),(1720,1008906376451637281),(1721,72846082666532452075839521),(1722,101709188136992),(1723,69822218379288215059660832),(1725,78619041071133),(1727,6899906540717217112215),(1728,129206643695786),(1729,12416499727),(1730,11812552846),(1731,11812552719),(1733,1121531563454693589),(1734,20106845326115260061128723484765421602),(1735,79169132437529),(1737,8892389114248965783727),(1738,102265050628118),(1739,1135033560404484167),(1741,508942496047562769),(1742,599235825318070393513273925687),(1743,72846082666535204345479328),(1744,6510190624),(1745,9298248970028995584061),(1746,8928872712701510950961),(1747,9076888057641786810543),(1749,8929287102146378956914),(1750,66526963794000),(1751,133048558166049),(1752,547232368480420023590592848008),(1753,10402054158),(1755,62127104729102),(1756,20771641885506027784754795814830170146),(1757,133055806062625),(1758,9187523493234663153830),(1759,1121523865665069209),(1760,129205167054990),(1761,15772115086),(1762,15772114959),(1763,8302025739450220544153),(1764,8302025739450220486801),(1765,15089887045795744981026),(1766,33853944816850376856051746),(1767,1080943082922491918),(1768,83567178948625),(1769,10469507099),(1770,74355837817346210112127114),(1771,1134973634403524672),(1772,136901480038550),(1773,1040455772025577647),(1774,1974449),(1775,11812519951),(1776,16712081616),(1777,1044959373329752128),(1779,3689722655297256046607),(1780,11812552870),(1781,15637807274),(1782,1053944578527314058),(1783,1121528813467721881),(1784,9150638968851158327395),(1785,136355146301515),(1786,129207784398986),(1787,129205167063182),(1788,11812520075),(1789,1515690),(1790,8855274888140710928435),(1791,127005875323022),(1792,15503646887),(1794,96768433021074),(1795,11409866894),(1796,1139547611231699154),(1797,16174686353),(1799,59927343505434),(1800,9335169527061703041229),(1801,9335065933273478963345),(1802,126449206427662),(1803,127558852591799),(1804,129205166981262),(1805,7718092822),(1806,8264979100320919912480),(1807,792729752824971286),(1808,9335137998013873062076),(1809,129758144512209),(1810,1121518915044114607),(1811,1450129),(1812,1892519),(1813,1499303),(1814,8670811983985437507616),(1815,1108013067185963217),(1816,57181517660233),(1817,127005875183763),(1818,8302007725051442626717),(1819,14832722075),(1820,103908211294240),(1821,508966136890007569),(1823,1040455773703233702),(1824,63225878470694),(1825,4362289177),(1826,14563565590),(1827,63225878478903),(1828,4362559513),(1829,35737819299865),(1830,14160691222),(1831,1135039063265132731),(1832,522480785875066962),(1833,136905439912163),(1834,45634698821646),(1835,5503139862),(1836,4362256401),(1837,1058448721131798560),(1838,62870636662092568835793031),(1839,5903665253400881897533),(1841,563013732679901244),(1842,252231818991026191),(1843,14228807835),(1844,9335065933273814474897),(1845,1139534415682281617),(1846,1089993167829090318),(1847,74055450753084659509764157),(1848,9335137995815923720368),(1849,7248633898),(1850,1053942376080785434),(1852,8486047271590289784896),(1853,17780452848009836217045236452878925842),(1854,15052993577442018426946),(1855,15053052125886106181698),(1856,563016481593196636),(1857,9335137998013403193519),(1858,247614607029336973683879657478),(1859,8855473044874511269958),(1860,35738087784477),(1861,131953878499355),(1862,1080949679992610849),(1863,129205167079578),(1864,11409866767),(1865,1080985963876327457),(1866,73449143452635238231269527),(1867,35738154827793),(1868,517946396431958042),(1869,132506654728362),(1870,8302034753246343700633),(1871,9335065933272942092441),(1872,1089968428347703408),(1873,1090000314990715025),(1874,9335142501614574313625),(1877,62129655324743),(1878,9187586561774139834552),(1879,8117288054694178029595),(1880,1121499123901980838),(1881,100067370524818),(1882,133603213631638),(1883,1089999768119672882),(1884,72846082666534654858330288),(1886,136901748514982),(1887,9731956871),(1888,10470162465),(1890,282270278373146871829478203407),(1891,4464621029225151209487),(1892,1135043461243961464),(1893,544997684231471129),(1894,292766964819165209),(1895,129207784399023),(1896,132506923581645),(1898,68723839295538),(1899,76170444040871572367687828),(1900,9150422813657874776121),(1901,9335146978822566682758),(1902,1058470169729523858),(1903,102264984453263),(1904,9866182799),(1905,954846693886656655),(1906,100066027552795),(1907,9298240005718076555306),(1908,43985431437339),(1909,58830046756897),(1910,282270278373169389826809610246),(1911,2312358120432929795938135138451462),(1912,128104917229611),(1913,837702519261233174),(1914,12282110094),(1915,139104396075234),(1916,35187996098575),(1917,122607828648078),(1918,4612230989720387510304),(1919,102264245583904),(1920,129205165883414),(1921,129207784521915),(1922,8375646064413279936594),(1923,126456051843095),(1924,32439284269085),(1925,126449743298582),(1926,123315045737123898165051424),(1927,960679253107081232129213087776),(1928,3911160132179753000970),(1929,32040223838850831765356593),(1930,9335137985368885264541),(1931,9335146978823170875549),(1932,1085490118092316847),(1933,1139514622124163105),(1934,1103450635766685788),(1935,563008783467905083),(1936,1121530462734835865),(1937,623994324019973603642296631366),(1939,1080992565644361782),(1941,9150639002935414358048),(1942,9150666050919712948272),(1943,544998784414605415),(1947,13060817284972170494034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e3f7852f118d 0x1b145288dc90dc5 0x1d0c1ca8db70732 0x33e00383e1019e) (w 0x1bfc35f8123048d 0xc4c06080cf154e 0x15442aa8dc50eea 0x18842df85a50c46)) (q (w 0x1a40c5804f0162 0x3a42060c1530ef2 0x3a4135816d034a 0xb043a182230236) (w 0x39cc0ea87ef057a 0x62c02780c10ee6 0x1a405886230a76 0x8ec5c187e28183))) (q (q (w 0x4560748752819f 0x2a0a099cad1009d 0x13c09982bd0b26 0x62c03480b10c42) (w 0x4e6074816c8267 0x1ac09c85730c31 0x2b9410c81c10412 0x2c4160811b01c6)) (q (w 0xeac1854139809e 0x82c10d82630ada 0x6de1d58e3a82a7 0x18842df861b0c45) (w 0x91e0c580690162 0x91c13181b70615 0x188c29d815382a6 0x213409c81d50182)))) (q (q (q (w 0x1a402780b10266 0x22c25f85f6848f 0x91c6378edb0016 0x14ec15d8059109a) (w 0x1a405880c10c46 0x18a4027818b0266 0x31bc005408b8272 0x2a1409c80e303be)) (q (w 0x13c058808b0316 0x22c0a980e28117 0x188c29d813903aa 0x4cc03480b10182) (w 0x358c0e48b2480d3 0x1f8c48080cf1e2e 0x2c409980690476 0x1e8a027c04f0316))) (q (q (w 0x162a034c7ab12ce 0x22e1eb8a391482 0x225a058c2950dfd 0x93433240c18bae) (w 0x5140a181f10146 0x49416582b08147 0x2c605886d8819f 0x255a099c32f0cfd)) (q (w 0xda429241398afe 0x1224619415386c2 0x1d84260875e8317 0x91e584874c83e3) (w 0x105a126caf1072d 0xe541cb83a5161a 0x1ac03e86c515e2 0x98e00687190ede))))) (q (q (q (q (w 0x3ad2185c80706d5 0xd44126436b81a2 0x29d4526424d8ee6 0xc8433a452f8aa2) (w 0xf741ea8b79008e 0x2cfc1cb8153065a 0xd4458189550982 0x1dd40bf86d08b2b)) (q (w 0xbd43398bea8b77 0x321436b87fd137a 0x1b2c36386bd0daa 0x2aa46e845f782fe) (w 0x2aa435c46178d8a 0x185e30b817b02fe 0x121c22f832b0bed 0x1ffc30b85bb1462))) (q (q (w 0xd2c54545f79d82 0xeac58183930ee6 0x36da30dc6c500ea 0x1b1430d807515e2) (w 0x121430b85bb0bee 0x17de76087ff090e 0xcee529833b0625 0x1d5a30dc4651b59)) (q (w 0x14f43d446738fe6 0x33e235fc5291896 0x390c37647c9852a 0x82c5fa80e28fbb) (w 0x13444d9879a8fdf 0x32fc36b482389ae 0x34443d648318daa 0x21363d287b90f76)))) (q (q (q (w 0x22060dc821b040d 0x159a44bc1cf0501 0x5ec37948a9852a 0x3a2c72186ee91bb) (w 0x1bd467a836e91eb 0x301c05d8eb49203 0x231e11d85d5118e 0x1f862ea80b70fc1)) (q (w 0x3542487cbb30c1d 0x2bcc2778709097e 0x179c5ca84f70e0e 0x19fc35a8c3089df) (w 0x254421385dd03fa 0x16cc2d8859f079e 0x9a40d284ef0b4a 0x1c0437b87050dfe))) (q (q (w 0x13be4ba822301d2 0x116a2eec04f1cd5 0xc74791492b9dd2 0x1c24682870709f2) (w 0x1774684892b06a2 0x117c6a08171199a 0x10041fc8d010e16 0x308c25d8b070732)) (q (w 0x35040b885dd02de 0x219a495cccd1ae6 0x25964a6849f0aca 0x25e656281bd1685) (w 0x16c42f483ed0c19 0x13fc17c89f70cfe 0x210c17d45b18ad6 0xa4c2f189989317)))))) (q (q (q (q (q (w 0x126c2b08e809327 0x183c4fb86fe9333 0x158637b87050ac2 0x183c2b682511b95) (w 0x284c1248c2c9343 0x15844d0853d0a92 0x179427f8be117ba 0x1c0437b87050fb2)) (q (w 0x1bfa2b0c4710b4e 0x1c142b084331326 0x11c42d387010dee 0x180c42186fe8ac3) (w 0x108c464870e9343 0x1586381870f0ac2 0x2e54509824b1859 0x268e2a485a70bce))) (q (q (w 0x9444d082a305c9 0x1a2433889a31326 0x3a042a485470cfe 0x1c0437b870510e6) (w 0x10cc172c5a71272 0x1584381870f085a 0x19c44cc85e48ce3 0x1c3c2d387030ac2)) (q (w 0x130c1e985868ac3 0x1524509863d0d26 0x1c144398e8104a2 0x169c49c87010dee) (w 0x169c3ec85e90bca 0xbc437f46718e1e 0x13fc19985e70ade 0x1c0c20e82e48e07)))) (q (q (q (w 0x1c3c2d3867110e6 0xbf430581b685cb 0x64c35d86ff0426 0x11b433f467182de) (w 0x13fc4fb84690e07 0x1bdc382860b1122 0x23f46cb49398e02 0x14cc1a586b3062a)) (q (w 0x18a41eb8587097e 0xa4c2348a129333 0x12dc20c88c90bca 0x183c384853b1332) (w 0x1c0437b89391cc6 0xb94338845f0c06 0x1bfc38785a70ac2 0x1b6421588c885cb))) (q (q (w 0xb9638782e50162 0x2b6a2b0c28d12e9 0x84c3b9467183c2 0x16b479b49398d9e) (w 0xd4431c88cd0d22 0x1ac43f499986a6 0x67c5bc871e90ff 0x1ac45e849a18336)) (q (w 0x2b7435a85831347 0x398c29e8ac70a4e 0x1ad44d149ab859a 0xabc0af82669347) (w 0xb3414382251386 0x26de097888e935f 0x26e64d782cd1346 0x26ac2c18cb10ad5))))) (q (q (q (q (w 0xfcc563852715ba 0x219c1b382cd1cc6 0xcd450e45838a7a 0x22742b583670b06) (w 0x219c1668e6307e6 0x1c944dc85838a7a 0x1ebc29e879d0f06 0x26ae3b389af0ece)) (q (w 0x5ac0b3807117ed 0x66c0cf8526935f 0x15945f984a09373 0x2c8c4518b5693db) (w 0x121c02784b9141a 0xe64109889c9147 0x27be4158c2b0da6 0x2274581820b1b0d))) (q (q (w 0x28b42348b3e93f7 0xc7426286910d12 0x1e6c3c08723063e 0xf441ec893493fb) (w 0xe8c4fe86b3072e 0x35440ea89fb073a 0x1e0439183511ce6 0x1eec3d9853d0f36)) (q (w 0x11a41e88954926b 0x6446d2877693fb 0x28f651d8c26943b 0x1b4a526c0d911f1) (w 0x146e0de851b1ad6 0x146c40f83650e19 0xb0408d84cd0f76 0x108c3dc451b83c2)))) (q (q (q (w 0xcd41cd8d8c94a7 0x128412c81f507e6 0x2efc17f85e90bd6 0x124c3c0872305f6) (w 0x10d43bb82950312 0xbc436e41898de2 0x29666cf84b88dbb 0x255e22289571c69)) (q (w 0x117252ec14f0231 0x29d609481670152 0x1a72541ccbb0ea1 0x8da34ec3370bc6) (w 0x1dda007c00f054e 0x1d92454c4351152 0x24fc08d8a4f0f9a 0x95c0074aa181d2))) (q (q (w 0x40408182670082 0x36ec3c08e6d127e 0x1b4a007c75101d2 0x1e3c2ee82579212) (w 0x1ee46dd80e9188e 0x297c3a84ab19446 0x2ac63d98ab11577 0x121c70984190b85)) (q (w 0x212436988a90f1e 0xa5417f8e2d0426 0x3a454cdbb0e76 0x22a43bb4ac58856) (w 0x288c3dc8ab10de2 0xbc45ef48a98f66 0x1faa558c79b0e46 0x15ac2b787eb86d2))))))) (q (q (q (q (q (q (w 0x1c8c16482c71562 0x2e9c5c54ab18f36 0x13e4558876516f6 0x2ac6162851d0e76) (w 0x18ac2e88aa10ea1 0x1cec3bb8ab10f72 0x1ecc30182c51b76 0x2a8645484cd0f4a)) (q (w 0x59c563c2a704cd 0x23846e04adb81ae 0x1dda56ec73b01a2 0x2abc5d24ae785fa) (w 0x48c3864aaf8016 0xa401187e895ef 0x2b766dd8adc8053 0x95e39d885304ad))) (q (q (w 0x95c0b5806b179d 0x36ec39d81df01a2 0x1312557caaf15ff 0x18e441686910632) (w 0xf9403780730c5a 0x22c45818b010da6 0x1e043918399078a 0x85c17e406f8f36)) (q (w 0x1eec3bb853d0a8a 0x48c331870d05d2 0x24240b38079145a 0xb143c0872302d6) (w 0x1eb40688dbb1ce6 0x2d9455781d515ba 0x2bfc00580b70e76 0x5ac762816680e7)))) (q (q (q (w 0x9d412240b78f02 0x82c17e82c5057e 0x1c39d8b250c56 0x3440b3811b0eee) (w 0x27ba039cdbb00e6 0x25343bb4217831e 0xa34593875084eb 0x253417d820b050a)) (q (w 0x1d943dd82cd0e76 0x1cec69682048633 0x1eec386812105aa 0x82c13a46638eca) (w 0x1d943dd866302de 0x1d94386816f1af6 0x2abe1058ae68cc7 0x248256ec3a708f1))) (q (q (w 0x21fc0b449218856 0xac243fc2fd0416 0x3882573c777059a 0x12342bc4aff9aae) (w 0x199253eca7d091b 0x1e6c0b3893f01c2 0xacc158824b0592 0x69455a4b098eee)) (q (w 0x2d5655b856e9687 0x2d5e14f85d104f9 0x2d6e2af8a1d1145 0x1cec49181ad1d79) (w 0x2dc1334b638abe 0x2d8c3a8826501ae 0x1c3442482cb05ae 0x1b4c2ee8b5b0de2))))) (q (q (q (q (w 0x13c55082ff0426 0xb142af879b0e46 0x99610e8bfc816f 0x1eb473989350a76) (w 0xb1416e8a4f1582 0x1b4c31687771e1e 0x4a409680790eca 0x5ac3e689090236)) (q (w 0x1e6c3c0872302ce 0x2d6e02787bb0e76 0x18ec33f835f0ab5 0x87418f83170af2) (w 0x24d44fe8397078a 0x1e0439187ad06a2 0x13c3dd873b0f36 0x4b40b087651d46))) (q (q (w 0x1b4c39d812f0252 0x232c3d24b6382fe 0x1a4c3dc84c709be 0x18ec19b8419084e) (w 0xe3c03c88df082a 0x2cfc1ec8045069a 0x2d8c22c845b02da 0x1e04391817b0de2)) (q (w 0xe42465cb5b0f36 0x105420b8333089e 0x11a4236867f062e 0x1dc31d87771196) (w 0x1e04391816300f2 0x232e02787bb0f36 0x1bc43a88bb90e75 0x34406c80e916b7)))) (q (q (q (w 0x395a465c8cb02da 0x232c5bfc3d901c2 0x232c5b187769197 0x150c03788a09197) (w 0x24d47398b790a76 0x1cec0ea81e10f5a 0x1d94094804f0f76 0x6b43a8406f825e)) (q (w 0x82c6c38203128e 0xb043bb82c505fa 0x46c097876500de 0x2d6a037c8cb0e76) (w 0x59c1b7893f01a2 0x1be465806f126b 0x552465cbb90ea1 0x2440468419123e))) (q (q (w 0x24d408d80d11a7e 0x634037878f1b5e 0x1f403d800b0192 0x36bc470408d8e76) (w 0x1d92048c06f0f1e 0x36bc49a818d825e 0x20ba470c06f0f1e 0x1ee447082bf05d2)) (q (w 0x9a4135828d0446 0x81c0d2811b0c52 0x24d43bb80910e76 0x20be037878f1b5e) (w 0x2444178c790ea1 0x31e439d40918e76 0x20bc0748750905f 0x232a046c091011a)))))) (q (q (q (q (q (w 0x24639d80d101d2 0x23404881c31c3d 0x1bc3c78daf0e76 0x36bc49a8af70da6) (w 0x3bba046c06f0f1e 0x1040388207034a 0x1cec3c0816b00d6 0x1e3c6d7893501d2)) (q (w 0x34412b409180de 0x215c5dc8c590016 0xa8c04887510536 0x2346d786290e76) (w 0x24d40c6806f0f1e 0x236037878f1b5e 0x17fc14282ff0eed 0x15bc27b8a530c52))) (q (q (w 0x36bc25084190416 0x1cec750806f0f1e 0x1c431d4091811a 0x4a40968e7d13ea) (w 0x1e0439186d3075e 0x1e3c6d789350f36 0x86439d418d80de 0x1b4c1da8ea084af)) (q (w 0x1cec046809104ae 0x1272046c06f0f1e 0x1e3c6d7849f031a 0x3ac46d3409180de) (w 0xa543a887b90382 0x1ddc17f8b47050a 0x1e3c6d786290e76 0x82c04686f100de)))) (q (q (q (w 0x1e3c2328090831b 0xda437c409180de 0x18443098333085e 0x1e0424f849d177e) (w 0x36bc232878f0de2 0x170a12bc06f0f1e 0xa5421a836988be 0x10be378878f177e)) (q (w 0x20345a3828b1cc9 0x1ee4712875101ae 0x36bc39d8777085e 0x234378806f0f1e) (w 0x3b343a8442f831a 0x1e3c6d7873b1c4a 0x63404686f100de 0x88c7258750831b))) (q (q (w 0x10d639d82bf13fe 0x1d941668a3b04ad 0x1cec0488c6f086a 0x1e3c6d789350236) (w 0x1eec04686f100de 0xbea048c777085e 0x63412bc7b9052a 0x1bc43bb8091058a)) (q (w 0x1bc3c78daf011a 0x3a6c2858b8480df 0x2b9c3b2408d89e2 0x24639d81d503c2) (w 0x18ea046c21b0119 0x2c0c03b807914ea 0x4ce580813306a2 0x1e6c3c087230f5a))))) (q (q (q (q (w 0x128424f846307da 0x2c220c6c06f1b76 0xba45bd442f825e 0x81403587f8886b) (w 0x1bc6dd873b040b 0x20340ea842e901b 0x1eec39d84350eca 0x127c233870d08ca)) (q (w 0x18aa217c06f1b76 0x95417d443580de 0x203635a89f71cc6 0x1cec71689c30ec9) (w 0xa34417c06f1b76 0x636217818c90af 0x188c29d856d1d41 0x1c8c2108ca10f76))) (q (q (w 0x117c39d879b0f02 0x1ddc17e82c50416 0x128424f818d0416 0x19c20c6c06f1b76) (w 0x1c4c29e87ad0a36 0x1e6c3c087b3075a 0x1d9417e82c50e76 0x1bc6dd87bb129a)) (q (w 0x31a40c684950666 0x6341cc873b0bb6 0x36ec3dd892714a6 0xe9c3d943ad80de) (w 0xe6439d8c69085f 0x3b3c0fd83428a37 0x188413c85a50446 0x29cc00081b91112)))) (q (q (q (w 0x1ee443d87511baa 0x2a9417381ef0a36 0x1cec3cd87230282 0xbf412882c5031a) (w 0x180c6dd82ff050a 0x1bc03983ad0546 0xd0c233870c8687 0x1bc6dd849d08be)) (q (w 0x1cec2e88c4e8687 0x36ec1a182ff050a 0x34d43a8471380de 0x1e0439187131113) (w 0x36ec1a187650f36 0x6e45b9471380de 0x1f32465c00701de 0x232c0008a7301a2))) (q (q (w 0x21ec14a87510de2 0xd0c3b287130f72 0x36ec17f82850e76 0x26a43dc434380de) (w 0x1c4e03783430846 0x2222465c06f1351 0x1e0439187650e26 0x1c4e0378dbb0f36)) (q (w 0x1eb2444c5190bfd 0x24fc08d8a4f1ce6 0x50417381ef03f6 0xb1439d879b0e46) (w 0xa8c30182fd04a2 0x36ec17f83ad0e26 0x39f21d6c75100de 0x1c3416d863d0736)))))))) (q (q (q (q (q (q (q (w 0x1e6c3c08723075a 0xbfc17e8251031a 0xb6e03783431b76 0xd0c16d88cb14a5) (w 0xe9c42a87b285b7 0x2a0a1a1c18d0732 0x138c1d6c7a514be 0x80c0ea85290712)) (q (w 0x14ec037873b0686 0x13dc61a87ad0af2 0x1ee41d387b30af6 0xb6c105818d0732) (w 0xe2603783ac8687 0xccc21682590fbd 0xbec2f585e703ea 0x403e8758875b))) (q (q (w 0x13641d6828d0ea2 0x75429483610712 0xd0c0d28203040e 0x15ec29d87ad09ee) (w 0xe9c3d98579186a 0x1e6c3c087230f72 0xe640378dbb0e76 0xd0e16d820b031a)) (q (w 0x6341cc8c690e75 0xd0c28d818c86c3 0xe262eb89f28687 0x2f74344842d0939) (w 0x8341d983af0346 0x6ec00043ad9442 0x7d428f43af8372 0x1e6c391828d05f6)))) (q (q (q (w 0xece0378dbb1442 0x62407683890631 0x81c03e800b0002 0xecc3a883af00aa) (w 0xd843dc83ad0da6 0x1e6c3c087230abe 0x6340378dbb0e76 0xd0c3dd82db0416)) (q (w 0x6263bb818d085e 0x1ee20c6caff1869 0x72c44242db9446 0xd0e6c383948633) (w 0x9d63318a1d04e9 0x1d443b28dbb0fe5 0x2a3a1b0c06f14be 0x22a40f08dbb155e))) (q (q (w 0xe2639d806f06c2 0x1bc51188570f71 0x1d441c487770f76 0xe2457a8a728713) (w 0xd840f0806f00e6 0x78474d43618e76 0xbea1c4c3610e76 0x288c3dc83ad851a)) (q (w 0x1ddc1628dbb0ea2 0xece0378a5f00de 0x10be2bb84e70a69 0x10bc2a98d9d05f5) (w 0x36ec10181bb0ea2 0x1d943dd82d500de 0xe240c687770e1a 0x10be39d83b306c2))))) (q (q (q (q (w 0x1eec21781250121 0xe243b28361031a 0xd8410d870d0766 0x288c6ad40918e76) (w 0xd845548dbb14be 0x1e3c048877700de 0x288c12b442f8312 0x82c0c687bb059a)) (q (w 0x2aa43788777085e 0xe243b283b30122 0x1e3c0378dbb06c2 0x36ec76640918312) (w 0x398a12bc75100de 0x29ec5fc87b30b4a 0xa1414687b90b9e 0x1d4412b86f11386))) (q (q (w 0x6243c7806f1b76 0x95e16680910f5a 0xb3412b8d75164d 0x95e39d806f1b76) (w 0x2c9c6908285016d 0x1e3c0378dbb0e76 0x1fcc3a843618312 0x1eec0378dbb06c2)) (q (w 0x27043dc436184ae 0x6243c7828d1b3a 0x59c56382fa8713 0x36ec07483890767) (w 0x1ecc12b87bb00de 0x95e0378abb06c2 0xd861468e6510f5 0x36ec3a88e6d01d2)))) (q (q (q (w 0x225c409438980de 0x1ee2217c5d70376 0x1cc2178389068a 0x1cec03782570eca) (w 0x95e3bb8091099e 0x2e4424818f01e1 0x2bb4539891500e6 0x1e3c2eb81bb04f6)) (q (w 0xbf4267873b0312 0x1ddc04882ff050a 0x95c105806f1b76 0x2e41c482da8173) (w 0x95a05cc77700de 0x24604884cf19fe 0x12dc4598ba11301 0x173c5fc84450976))) (q (q (w 0xa1414587b90de2 0x2443a882ff0712 0x95c10587770172 0x6243c7806f1b76) (w 0x20845188da28123 0x36aa05cc1890f1e 0x12dc0c7870d05be 0xa2c37884450172)) (q (w 0x1ee417e82ff058a 0x1e3c0378dbb10f6 0xa3422440f18312 0x184c17d83e50a8a) (w 0x2e41898a290c22 0x1c8c25b88b308be 0x1e3c0378dbb0f36 0x95e3bb87ad0312)))))) (q (q (q (q (q (w 0x84c55b8c530da5 0x6243c7889d145e 0x205a16dc3990122 0x22c421e86f101ba) (w 0x106416d87b30713 0x2440c4878f04ae 0xe2212bc7770f5a 0x1e3c25b84190122)) (q (w 0x17aa1c4c06f0312 0x10f43dc8ab71a76 0x2440c4878f0876 0x84c078442f8832) (w 0x2c8c1be84498da6 0xe243d9842f0626 0x95c3dd8821096e 0x9740c4878f00de))) (q (q (w 0x258c22442578eee 0x1e3c03783131646 0x156407843898312 0xe2418886d30426) (w 0x1e3c12b84b30f66 0x2902078c7770312 0x2f4c1338765058a 0x35c3eb828b179a)) (q (w 0x6440c9870d0de2 0x24221c4c1890f1e 0x1bc406b806f1b76 0x2aa44e4870c885f) (w 0xe2436980f1085e 0x1bc6dd877704ae 0x2522078c1890f1e 0x95e369806f1b76)))) (q (q (q (w 0xe263098aaf1449 0x117c41080b90f76 0x6243c7806f1b76 0x1ee422286f0885f) (w 0x36ec17f887b0516 0x11260c4878f00de 0x1bc2178c2304ad 0x95e07881890f1e)) (q (w 0x106412b89110de1 0x1e94037842f096a 0x6243c780f10122 0x337c3bb42578eee) (w 0x2084259c70d0f76 0x1bc25a8a3508be 0x3c43d681890f1e 0x12ca273c2570f66))) (q (q (w 0x1e3c22f88211462 0x95c3d987ad0312 0x5ac1458a868967 0x64c37880d70fae) (w 0x84c50e86d30e1a 0x12cc25c87770892 0x1e0439184e70832 0x1e3c0378dbb0f36)) (q (w 0x95c3d980f10312 0x27bc56287b881af 0x1eec469870d0322 0x1bc414582fb016e) (w 0x1e3c0378dbb127a 0x35c3d6825d0312 0xb7c10b870c81e3 0x64e0c4878f00de))))) (q (q (q (q (w 0x1c3210bc4871d39 0x1eec10b825793ce 0xa2c3dc86f10326 0x84c17e82ff10f6) (w 0x1bc6dd80f10da6 0x35c3d681890f1e 0x1bc6dd89e681e3 0x12ce2ec862a8327)) (q (w 0x3a0c9c1930e19 0x12d41458bd30832 0x64c55484870de2 0x1ecc458825d00de) (w 0x1e3c06b830f01e2 0x145c4f5400f8312 0x3c43d988b1001e 0xc3c18681890f1e))) (q (q (w 0x1e92007c77701ae 0x1d43d980911a2a 0x1e3c1e086d3077e 0x9d43b240d78312) (w 0x36ec39d87bb0ce2 0x13340c4878f00de 0x1b4a078c7b30122 0x64e0378dbb1b36)) (q (w 0x64c49e8ecd0de1 0x1bc6dd87771542 0x1e3c00780f10f66 0x3d459d41938312) (w 0x1bc207ac30f1546 0x1ddc55482cd17a6 0x1e3c03787650cc6 0x293a13ac7bb0312)))) (q (q (q (w 0x51e58b814d028e 0x51c25a84410bb1 0x64c07a82750c56 0x2440c4878f00de) (w 0x35c39d800f04ba 0x82c224877681eb 0x1e3c037881d10b2 0xbea0a3c0f50312)) (q (w 0x1ddc14688571562 0x51c3d987a51b76 0x1ee404884cd001e 0xc3406b80f51852) (w 0x35e03781890f1e 0x24412e806f0965 0x63c12b40f58bb6 0x6243c7806f1b76))) (q (q (w 0x12dc2018112828f 0x7841bb8313028e 0x244266806f00e6 0x111406b873b001e) (w 0x6243c780f50f72 0x82c7788600829b 0x1c3417e8401019e 0x22cc51880b90626)) (q (w 0x1bc6dd873b096e 0x1d940a381890f1e 0xa2c3788445029a 0x35c0c4878f050a) (w 0x35e3bb80f50f72 0x82c3dd818d1541 0xbec17f882f058a 0x1bc6dd877701ae))))))) (q (q (q (q (q (q (w 0x23ac378400f801e 0x1bc6dd841911ce 0x35e3bb81890f1e 0x239c3dc87c90de1) (w 0x1e940c4878f114a 0x3d620c87770122 0x49406780a3055d 0x36ec3cd87651092)) (q (w 0x1c34007877700de 0x2de05b82fa8147 0x49614a842b0b85 0xe6404888750f49) (w 0x6243c783c50da6 0x2d547638a6a828f 0xc743dc81470f66 0x1d441cc84350ba2))) (q (q (w 0x53604887a5001e 0x1e3c0378dbb016d 0x1bc205bc7770312 0x13e414a805d0bba) (w 0x2443d281890f1e 0x1d4202ec55f0eee 0x64e037800f1352 0x95e05b805d0f72)) (q (w 0x133429788ed0f59 0x121c386845f0122 0x222213ac1890f1e 0xa1402e87b90ba2) (w 0x208413a87b3016e 0x6243c7806f096a 0x1760078751029a 0x15d455785f31889)))) (q (q (q (w 0x36ec45285570af2 0x5340c4878f00de 0x2de12b87b300ba 0x5343dc89d701ad) (w 0x95e12b87b300ba 0x95c4c284af016d 0x6243c7806f00ba 0x308c378405d829a)) (q (w 0x1ccc10982950da6 0x1e3c03787b9109a 0x106402e87770312 0x398a05bc0910f66) (w 0xbc435888990b6a 0x36ec3cd8723101a 0x1743dd877700de 0x15ac27b8994829b))) (q (q (w 0x1ddc1428291029a 0x1eec29e800f0ea2 0x1c320a6c5db00ba 0x53417f88d3143a) (w 0x1eb405b84450de2 0x1bc6dd87b301e2 0x1eec3bb81890f1e 0xb7c62a40b780ba)) (q (w 0x22840c7853b0e1a 0x1ddc6dd88eb0de2 0x2dc20c805d0f76 0x1bc0c4878f0972) (w 0x2e205bc1930f72 0x1ee417e80d7061a 0x82c3bb806f1b76 0xbf206bc0b7184a))))) (q (q (q (q (w 0x82c06b84410172 0x1ddc0378dbb184a 0x35e0c4878f016e 0x22640518b8b0f59) (w 0xc3424283810172 0x117c06b87b301ea 0x6243c7873b016e 0x1eec3bb8091099a)) (q (w 0x19c43b240a380ba 0xb6c10987ad129a 0x1ecc07a83bb0da6 0x1e3c0378dbb0e76) (w 0x1ddc04884cd0312 0x2de051805d0f76 0xee44738a4d0de1 0x1e3c20c80a3016e))) (q (q (w 0x28e04887a50312 0x1743dd8dbb0711 0x28c0a384b508be 0x2de0c4878f00de) (w 0x1ee428985d11275 0x1c3455486f1140e 0x12d421780b705be 0x1ddc0378dbb028e)) (q (w 0x1743dd800f0ea2 0x2de0c4878f0146 0x213429e85d11159 0x1d9414286710f5a) (w 0x36ec39d894d05fe 0x1eec3bb84cd00de 0x2dc3d980a300ba 0x2e600787510122)))) (q (q (q (w 0x234c3868a1d1055 0x1cec2e88dd5050a 0x1eec0c4878f1b76 0x1ecc10986d300ba) (w 0x3c3a88777016e 0x1c32039c06f00e6 0x12ec22f819119be 0x2adc5178399096a)) (q (w 0x19c442987ad00e6 0x6243c7806f0e76 0x28c02e87bb099a 0x84c369820b0122) (w 0x1ddc05b87b30172 0x1b740ea820480e7 0x83c03987651386 0x1cec3cd80b90416))) (q (q (w 0x1eec3bb806f1b76 0x3c05b87b300ba 0x1762de8b22801f 0x3ac2037caf51759) (w 0x16242d3877915ea 0x19c425f806f0446 0x78474d81bb0c06 0x6ec0e4820280e7)) (q (w 0x3b04484409183c2 0x1ec3bd82e90d8a 0x35fc0058073149e 0x2445398b9f01a2) (w 0x175c11c823b001e 0x78403781bb0fd2 0x3644a0800e80df 0x10ac4a9877880e7)))))) (q (q (q (q (q (w 0x369a039c0730832 0x1be2eb872d00de 0x1b8c037829b164d 0x2c9a037c72d00e6) (w 0x6ec57981cb039e 0x320a037c72d00de 0x2c92039c06f099e 0xaec44b8b6519fe)) (q (w 0x6ec2eb8073056a 0x1cb403784cf1026 0x1cc4b48bac80e7 0x33f4396806f099e) (w 0x1bc39685d7099e 0x9c620807e80e7 0x24639681cf107e 0x1cb4048821b164d))) (q (q (w 0x2c6778c428123 0x1bc39681bb00aa 0x13dc56740a380e6 0x36da05bc6c50eea) (w 0x2dc05cc83f062a 0x2443ba872d0416 0x24677080a30d8a 0x1b143ba81cb0171)) (q (w 0x1cb40dd8091040e 0x6ec04882070436 0x246432b40918e5a 0x256a051c06b10da) (w 0x7540e48bad0446 0x28c0ef8757040e 0x1ac42081bb00e6 0x246037872d0122)))) (q (q (q (w 0x6ec10385d712e1 0x24410c872c8147 0x47c2158b74816f 0x1b8c14e8b2f0ef2) (w 0x8f441280bb01da 0x15452382850016 0x1cc04880b7164e 0x15639681bb00de)) (q (w 0x167a037c5a71cc5 0x12da048c40107f2 0x5fc4a640b7890e 0x241c4e140b98426) (w 0x13046a840d7859a 0x1264586839081e3 0xc7447c84170842 0x1184231882c81eb))) (q (q (w 0x118c1cd849a828f 0x6260c186e6829b 0x1b520c9c0750d81 0x22c4615420580ea) (w 0x26f400742398902 0xc342ab848c84af 0xb6e2d1800e84eb 0xb3e1678229055d)) (q (w 0x34521c4c58f0c39 0x24a400743bf80ea 0x10be49f875287f3 0x5fc0358d1912e1) (w 0x10d602a807b0daa 0x82c36a8e970ef1 0xb14104820300f6 0x83463644418582))))) (q (q (q (q (w 0x1e0c60882fd05f6 0x5fc01e87250f3a 0xb04162817f1212 0x70442986d50ea6) (w 0x8363bc8441116a 0x5aa220cb030f5d 0xbf410580e9181e 0xb0c1118753058a)) (q (w 0x1b52224c8b50582 0x1de4224817f1642 0x836161820d100e 0x2be403e8e970da9) (w 0x9140dc87791992 0xb04003820d058a 0x86c59c4449952e 0x3c430287b50b2a))) (q (q (w 0x1624392879d0f06 0x13041a885250446 0x1c3c22f88ec88c7 0x118c3de82e90c3a) (w 0x11241a885250a76 0x1e9c26085890b4a 0x1ebc111820d001e 0x37040358ad88893)) (q (w 0x1e9c2248b130696 0x1eba224c20d099a 0x118e3de84631d9e 0x2b0468480791555) (w 0x163429281f307ba 0x1ebc260835116f2 0xba438781ad1752 0x1334151878308c6)))) (q (q (q (w 0x88c07982c1007a 0x112410687a7001e 0x25543028586807b 0x2c02106c3510a4a) (w 0x196c19086790e7e 0xd4429581db1582 0xf601e82c28893 0x21fa231c21915c9)) (q (w 0x46c0f08463058a 0x912231cd090ef2 0x1fc770802914e6 0x2bcc57a8dc10586) (w 0x2a3c10c81b10396 0x10d203fc1e1007a 0x2bcc03f80f30bae 0x370454781b10396))) (q (q (w 0x5a203fc1e1007a 0x46c035877902fe 0x118a21ac6d500fe 0x10d403e800b026a) (w 0x2a029c07f00a6 0x394203fc07d00f6 0x376c4aa87a707e6 0x3ad400784cf07aa)) (q (w 0x18b441680e90ea6 0x271c18a801b025a 0xe941cf80d1072e 0x1e0c220890914ea) (w 0x1ebc1a887250f3a 0x118e0bf8778886b 0x10d6029806b086a 0x4d4246c731001d))))))))) (q (q (q (q (q (q (q (q (w 0x1ef476481d506ae 0x296429d804f1ce6 0x87435187af17fa 0x2a3c01e44af82de) (w 0x1ef429e8e7303aa 0x342446e81350bba 0x1ed41d387910ef2 0x1ac2208399095e)) (q (w 0x86403f80530f5e 0x1272257c4350daa 0x51c416895507ce 0x5a400d812d0c5a) (w 0x5ac1d0839b072e 0x1e743c1806b0882 0x14c3d783510e4a 0x10d436a807f013e))) (q (q (w 0x103c4aa44b3895e 0x228a273c351072e 0x157c23487bd05d2 0x139c1b383b7105a) (w 0x18cc31681910d02 0xcb400d812d0e1e 0x5ac1cb81691556 0x1c943ce87830882)) (q (w 0x27c36a87af06a2 0x1fc25784b30f22 0x14c03584350daa 0x1fe23186d480a7) (w 0x1dec3b9806f0ee9 0x1fd474682fc86cf 0x1dca1dbc7630eea 0x3c7c502845b157a)))) (q (q (q (w 0xb5415881d508de 0x5c476085dd0ef6 0xb5637f8121199a 0x10d61578a2b08b1) (w 0x36fc231c1c71d61 0x37140b6429f853e 0x1dcc14f874301d2 0x1d5c6a581231406)) (q (w 0x5c437f82d50bba 0x2d3a14fcccd1d82 0xe6425e845f1e3a 0x39cc25f81d513f6) (w 0x1c1a257c53d1aa2 0x12fc26484f71336 0x11142e68ad50bf2 0xdd454088428967))) (q (q (w 0x117c24786110702 0x16942de8b23097a 0x24ac25787090966 0x5d474685dd1a96) (w 0x3b040b88445053e 0x24aa14fc16f199a 0x724585437582ea 0x100c65e81190046)) (q (w 0x5bc2ee8c23160e 0x5c47608031199a 0x32f40118cd28967 0xe0a273c0310622) (w 0x139c69b848f0046 0x1bea018c031094a 0x5d47468b0509de 0x17746a5829f1a12))))) (q (q (q (q (w 0x333431481711d82 0xe442138b0c8707 0x1d0c57889cf1262 0xe0c37f87190ede) (w 0x17746a5829f1a12 0x6cc66681711d82 0x139e3148171001a 0x5d474684af0e11)) (q (w 0x280c3b944ef82de 0x17746a584ef0dfe 0x13be66681711d82 0x2dbc2778a8b09cd) (w 0xc425e83990776 0x3b042ee800b0966 0xc6666816f02e2 0xe2c259cc670add))) (q (q (w 0x5b427c884f08b6 0x2bc4091846f01d2 0x1bfc3ba87430ee2 0x352c14f8d090706) (w 0x33340b88ec10bba 0x144e0f180e289cf 0x157442f83810979 0x177427785130a6e)) (q (w 0x5bc6668ec102e2 0x12f44dd87068a27 0x2bc22d845f08de 0x144c1a5805b1226) (w 0x3b042ee8d4b09ce 0x13bc666816f02e2 0xc3419389be80b7 0x13bc02d84c9146e)))) (q (q (q (w 0x33340b88ec10bba 0x73c08c405b800a 0x3bac595451383a2 0x82c0358df68a2f) (w 0x1dc4796875714d6 0x145c4b0837505aa 0xc9c1cc84030a26 0x24f425d8b0708be)) (q (w 0xa7c002805b1846 0x333476081710bba 0x25b42d0405b82de 0x171c54584010ee2) (w 0x177461188b3160e 0x1f8427344038eea 0x168c16284c9057e 0xd2c20186291422))) (q (q (w 0xf3c501845b0ee6 0x11bc3ab8459100e 0x342437f82d50246 0x5c42ee8d4b053e) (w 0x1c0b78ccd1d82 0x1c1a201c05b0062 0x30ec25f84c9133e 0xdd42778383047a)) (q (w 0xc420181751d1a 0xa7c68485dd00b6 0xc67608171199a 0xe8c2b782f70bd5) (w 0x181c2d8405b89fe 0xdd617a82f30bd2 0xbe41498a6717d1 0x1ad42d985e88707)))))) (q (q (q (q (q (w 0x11a433f838305ee 0x1c1402d83750ffa 0x5d474686f70e02 0x171c498874286eb) (w 0x22642d28773023e 0x237a1c1c7750c22 0x5b47558017008a 0x47c3a180e91262)) (q (w 0x1dbc38c85a50c0e 0x284c2f24403879e 0xe0c17084030c1a 0x11641e783d108b6) (w 0x1dd4091846f0eae 0x1bfc38c876b05aa 0x239c6a5835f06ea 0xc420c8d090bba))) (q (q (w 0xa7c66681711d82 0x88c4ba86fa8063 0x210c17980911ad2 0x14ec1c086130626) (w 0x117c0ba87111142 0x5c42ee8629162e 0xc46668ec1078a 0xa7e705837a8123)) (q (w 0x4b45468a15072d 0x357c59f835102c2 0x132476843759656 0x3b047058bfc86f7) (w 0x11721c1cccd0062 0x263c34883cf145a 0x14ec29284bf098a 0x2cac1a88a8d0706)))) (q (q (q (w 0x1bdc2bf84d906f6 0x17746f786290e02 0x10641c2831102ea 0xc41e28091097a) (w 0x5bc7608171199a 0x154c1e7896e86f7 0xdec38388a1126e 0xe1425e83110832)) (q (w 0x18a42ee83c50122 0x333401881751bde 0x2460b78ec102e2 0x35cc47383810d0d) (w 0xf140b880911846 0x2467608ccd0062 0xe042bc821d0e59 0xf1461184bb11ce))) (q (q (w 0x5c4760803102de 0x26321bdc091199a 0x1c641ba867b0396 0x17746a5846f0ede) (w 0xa7c25e841906be 0xf140b780910dfe 0x33340b880311d82 0x137c34e8974853f)) (q (w 0x1dc457882231262 0x34142cf84bf0e86 0x1adc6b48773069a 0x123c501845b0802) (w 0xa7c1e783d105d6 0x11bc1bd862908b2 0x17743ab8d4b0246 0x1bfc3b5876f05aa))))) (q (q (q (q (w 0x3334018855f0122 0x1b8a018cec102e2 0x3a406c8743195e 0x323c0b3875701a2) (w 0x13c3bd81230c52 0x119c0918c7c8123 0x2443b686ff0062 0x17fa048c0310dfe)) (q (w 0x18214fc2a116be 0xfc04480c50c82 0x184c51483d103f2 0x273c17e81450286) (w 0x20dc55582df08de 0xfe091816701c2 0x34401f8efb0ea9 0x279c555816700d6))) (q (q (w 0x1861af804f0246 0x1ac0718c790d75 0x5a44e386fb0113 0xdac0ff40c5927e) (w 0xccc33f414382d6 0x285c31d81338266 0x4b40a1816500f2 0x27f453a80c5015e)) (q (w 0x1c14388870906a2 0xc403086f70e02 0x186027835f0122 0x48c01f834d08b5) (w 0x1c243d8814588de 0x2c041cc8dc883ff 0x117c20786f50dae 0x11740b3836f138e)))) (q (q (q (w 0x280c1a8812311da 0x4cc50b42eb809e 0x39cc16e81da8267 0x4cc23685431e1e) (w 0x28b431d862d0cba 0x4b40a1816500f2 0x27f409780af0252 0x1c043828711018a)) (q (w 0x1840ff82eb0dee 0x18602780310122 0x9f4062c0d102cd 0x3172099c23b0c52) (w 0x271c04441438476 0x244018814502d2 0x7fe17780e28113 0x51604880310289))) (q (q (w 0x59c08d81ff015d 0xc40a286fb01d2 0x1d520a2c061009e 0xc40a2871113ce) (w 0x50c0574145809e 0x50e0a2804f0236 0x4cc0718b1900c1 0x4ce0a281430062)) (q (w 0x1da4175c7e505f5 0xc404481331086 0x51402780910c52 0x62437140898286) (w 0x1b340bf87708123 0x12a465c8b508267 0x5165e581928287 0x72c25486291311))))))) (q (q (q (q (q (q (w 0xbbc71280e285df 0x45c0648eb286d7 0x2ab404481d10232 0x17fc25682ef009e) (w 0x50c1b586290952 0x18a40ad84f28287 0x6f60de80e282b7 0x4620a1c2a10285)) (q (w 0x22bc20282a1006a 0x12a40278629155a 0x1d5a177c143095a 0x1745fc42d585aa) (w 0xa8417781430c52 0xbbe47a87748287 0x2c8c25486291b15 0xdd6254890486d7))) (q (q (w 0x2f0403380090199 0x3862033ca6306fe 0x217a1bdc1c31dc2 0x2a7c15c85371162) (w 0x12b4252804f16de 0x4dc57d8cdc8703 0xe021c1c04f03ca 0xbb41c1837b019a)) (q (w 0x13c252814300ce 0xdac0e484ad0112 0xdee1ba85bd0bea 0x2dbc1bd837d1501) (w 0x22403382ed0706 0xdd42de85f50392 0x50c25684a5009e 0x3b8c0aa437586d6)))) (q (q (q (w 0x19c0f482b9040e 0x2b320aac4a5095a 0x4d44ef415b82b6 0x2bd4040815b0016) (w 0x2240e681c302aa 0xc3404181c9039e 0x4dc4c3408186fe 0x12941bf80810012)) (q (w 0x2f52040c089095a 0x2041e488d11b06 0x22bc59e88630b7a 0x18a40e781c30392) (w 0xdac0a184a90732 0x3362040c04f06ea 0x36472c415587c2 0x56e37686cf0ee6))) (q (q (w 0x22417685bd00cd 0x18a41b58081115e 0x12a425684a5009e 0x73c45340818286) (w 0x20402786290952 0xdd66fc800a86d7 0x2ae4017898b04c5 0x1402784cd064a)) (q (w 0x98e04680e2805f 0xdd40028b6f005e 0x2f04478813b0186 0x10140418bc70486) (w 0x22bc59e8b6107f6 0x73c0e181c9039a 0xdac1888b5105da 0x50c25484ad094a))))) (q (q (q (q (w 0x18a4040833f050a 0x2c74071402f809e 0x70c0e488a716a2 0x18a404084a9039e) (w 0x38a017c02f009e 0x13342798327148e 0x377c5ea40838c52 0x7240418a371206)) (q (w 0xf141dd81cf0386 0x18a4040833f005e 0xbe2548399009e 0x2063d583570f6d) (w 0x18a4254802f1951 0xbb4066804c8107 0x1ac5f88bd48187 0x38c71181c7040e))) (q (q (w 0x15bc2b4820b0a76 0xbc2ff84f70732 0x20209dc6290952 0x20c027813b032e) (w 0xbc2ff8e53001e 0x251209dc6290952 0x36409783d71936 0x50e00786e30eae)) (q (w 0xe52121c1f90c8d 0x13dc1cc80510dca 0x12a401785ff0a1e 0x4ea028c0830c52) (w 0x12a401785fd00ba 0x132a017c0510c52 0x16412085371bfe 0xf8476f813f0b3e)))) (q (q (q (w 0xdcc1bf8a8902b2 0x22425684a50626 0xbc02785cb088e 0x16ec4a640518c52) (w 0x15bc3db87750ec6 0x90413881d30416 0x45c06483e10b3e 0xc341a0803b1782)) (q (w 0x19c254839900a2 0x1294256808905da 0xbc2e588b110be 0x1b42028c04f0c52) (w 0x43464a40599776 0x177c20a8315107e 0xbfc12882991006 0x3bcc2b681fb1dfe))) (q (q (w 0x1b0a02ec25d09ee 0x5fc041c6d71daa 0x4ec02a8f2c8277 0x74c105822100ba) (w 0x4142cf822304e2 0x344076804d07c2 0x12a425283991956 0x3e4044804f095a)) (q (w 0x22c4017815d09ee 0x14e4086405d8c52 0x4163ab86c500ea 0x20240978c6702d9) (w 0x321436b86c31796 0x4ee02780e902fe 0x4fe0178573020a 0x46c76b80c902a9)))))) (q (q (q (q (q (w 0x57402e813f0c32 0x224176806700a2 0x172c45884a5095a 0x146314802f009e) (w 0x84c67a89c30d85 0x4fc77f82ff0c32 0xa1414d815d009e 0xbb403388b100a2)) (q (w 0x22425684a5009e 0x5fc0bd86b880a3 0x8a4234890e80bb 0xb34097858b1472) (w 0x1b5c36186c70b4e 0x1b5436286d10d7a 0xf343b3406787ae 0x84c08687f905fe))) (q (q (w 0x5fc03a802f0732 0x13c017806702ba 0x1dd4082814280cf 0x144458800f00ce) (w 0x3a40c98bc880a3 0x33d46b5877a80cf 0x39c52a41058dae 0x5b45bf83950726)) (q (w 0x5fc09787190ede 0x32aa086c0751776 0x3b4191413f8c52 0x12b4254813f01de) (w 0x4bc72186b916a2 0x1441f2810d0d8a 0x29bc0b5410d8732 0x1d40bf83950726)))) (q (q (q (w 0x1d7438b86c30eae 0x1441f28399021a 0x18644a38ca4821b 0x1c543a488cc8287) (w 0x4bc0b68b7f01d2 0x1c5c0748a6882ab 0xc7c0aa87410eba 0x1d41ca8393062e)) (q (w 0x43402883e50732 0x1fcc09d86c480a3 0x43402886c30d82 0x182c7754051805e) (w 0x754367887b1ce6 0x319c10487e905f2 0x1b5c1468145034a 0x13c071806b0d82))) (q (q (w 0x4ee257800e821b 0x51625684a906ae 0x1441cc810d0d89 0x104a086c02f0daa) (w 0x55609488cd083a 0x5b418b831f08aa 0xe6408683950726 0x1af4365802f0daa)) (q (w 0x1d2a086c6c101d2 0x45c69d8a6b1796 0x6940e2802501ee 0x2bd46e082031dc2) (w 0xe640f0821b011a 0xbc02884ad0952 0x236071810d00ea 0x144027885f1501))))) (q (q (q (q (w 0x57620e88cc82b3 0xe4c046834b02b1 0x2361cc810d00ea 0x5520acc9bf001d) (w 0xd340b6879711be 0x268418b831f06a6 0xe541c980671606 0xbc1cc808d0882)) (q (w 0x1f42046c10d00ea 0x2e74086c00f0476 0x1c2a0aac0d9052a 0x46c0ff422185ca) (w 0x273c35d8709138e 0xd5c1eb80511d82 0xf8a0ffc04f001e 0x17142038cab01da))) (q (q (w 0x129402786290196 0x23401784ad0952 0x7fe0ff88b104a3 0x5ac5ea80d11959) (w 0xe64367807502fe 0x9c44684323811a 0x36041e4868f0586 0x32b4077800b03ca)) (q (w 0xc8c0cb84cd1c66 0x18a41ab81ff10be 0x3c0468051009e 0x1ea41e682fe83ff) (w 0x9c60278d150426 0x271c09182510e21 0x5fc13887b71162 0x7fc3de86d700ea)))) (q (q (q (w 0xbc1cc804f001e 0x207c4f888b483ff 0x4fc07780ed0016 0x12a425288b10196) (w 0x2340288089095a 0x172c1f0811e827f 0x2d440278eb501da 0x234028802f027e)) (q (w 0xf220ffc1ff027f 0x378c1be83410ae2 0x161c25f83951c46 0x1de42d383d70732) (w 0x1dcc027877b005e 0x1b143bd807506ae 0x13c09f800f03fe 0x1d402a8e14827f))) (q (q (w 0x13ac26741ff8d8a 0x230444b881309e6 0x2340dd80510c52 0x2340ff805d1a32) (w 0x94603a813f0732 0x5ac06c8a6b0dd5 0x2340ff805d04a2 0x38c03a813f0732)) (q (w 0x1b540aa86b884a3 0x2340ff805104a2 0x14609f8399005e 0x1a4431c8a2d16fd) (w 0x361c0ea8e73098e 0xc1c0cf807700f2 0x13c0cb8bd4827f 0x55602883c50732)))))))) (q (q (q (q (w 0x65c3d185990f55 0xe6409f820b0ada 0x13c02883c502aa 0x1ea425787a2827f) (w 0x12a41cc804f0b32 0x7fe02883c5095a 0x4fa128cb770f55 0x94409fce230a76)) (q (w 0x18a427b8e2f03fe 0x15fc02883c5005e 0x4fe2bf813e84e3 0x15bc18e8c6709c5) (w 0x4fc5ea87ab0f42 0x1441e2839903fe 0x38fc071413f84e2 0x18a409f8e2f038e))) (q (q (w 0xf140278196827f 0x2da43d0419780a2 0xd4435f41ff84a2 0x94425981fe84e3) (w 0xbc1cc815504e2 0xf1400781970102 0x35820ffc04f00a2 0x2544308b0b1c7e)) (q (w 0x71c19380270396 0x7fc71788fd03a2 0xf04256862903aa 0xd0a04ac19700a2) (w 0x38bc47e83150396 0x2dda0e8c3990c52 0x82c2b6856f0a42 0x7440aa81ff1b0e)))) (q (q (q (w 0x3c0cb8081012a 0xbc1cc804f027e 0x161a04ac051078a 0x1d3209fc3d70b4e) (w 0x3b543b088c70ac2 0x3c46182230ee6 0x1ebc3d88b23027e 0x254028802f0c52)) (q (w 0x7542264155809e 0x1441cc8b0316f2 0x2560cb8155012a 0x55623685470c19) (w 0x2c3446f80770725 0x11720cbc31f062e 0x2dfa0e8c12d06a6 0x7d402f41ff8252))) (q (q (w 0x184c1b8856d0246 0x18fc236854708b6 0x1dc31d86330cfe 0x1e540ff88cd0726) (w 0x3c26487a30e3a 0xc7418084bf027e 0x115a02fc31f062e 0x744466863b0e06)) (q (w 0x132400783d703fe 0x17c3ce87250f4e 0xc0418e8317063e 0xac4166877880bf) (w 0xc1e0178767025e 0x1d7a191ce790ee9 0x192c76311fe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(1,1338782651207984607975840436797446),(7,1982578),(20,1058448728514551943),(21,1094484673970004151),(22,12282290311),(23,136904298979537),(24,16308731937),(25,824246703007891591),(30,74961887160650264221007992),(31,562991739225505821),(37,1121499123834839191),(38,66497856892333821558685842),(39,16980386015),(40,123710025113744),(41,1116995523670302840),(42,15503646784),(44,1080943082922795040),(45,4464621020979015458849),(46,83572547919905),(47,5030631863957238534835936327950352),(48,1094503367412801692),(51,1053942378027155479),(52,8855491124144945102898),(55,4612231017211802509372),(57,133056410607680),(63,136349106503713),(64,1135039063197114480),(65,9297996761849504612368),(68,133605764096156),(69,846779542068420700),(70,1013432525732102288),(72,123155503128600),(74,124259915260113),(80,16617134962784302054722305859055173642),(81,1040432130981806222),(87,12483526683),(88,702645112874147868),(91,9335065933273478987933),(92,563012080190840849),(96,1040432681274515591),(97,623988278542167707908775805074),(98,10133700634),(103,35738087669789),(107,616568496471582116971853340704),(113,174),(117,1324114369298489394),(120,563013182924087399),(121,8929066404873044705419),(122,31133529640759300926390278),(130,138550948528252),(134,6899906504975706423321),(138,136351656640535),(142,123615100273530236125290510),(143,1099011913835569335),(146,9335043359739870445593),(152,14942159969718018203654),(153,126453501706273),(156,76171514222288359344644211),(157,557140423262578723791129419883),(158,68727194738717),(159,68727597850722),(161,837769595912978446),(162,8302039250793556484203),(163,14315123814493904764994),(166,6510280781),(169,58830449418317),(170,68727262289997),(171,1139543212648358063),(172,129208120033394),(173,128653062176874),(174,299611715936410646932009140230),(184,10470228001),(190,794649),(194,9298240006267967471818),(195,63228093333537),(196,1008889883777048600),(197,1139544310683238557),(198,1139543212648005808),(201,100065222246415),(203,3689722657496548040738),(208,15636627478),(209,1819509228529090594),(212,161631833481222),(213,161635054706694),(217,135252212392071),(219,62129655259153),(222,15503515783),(232,671755),(237,1342104577746755594),(238,1819512526527094794),(243,215507903242246),(245,1085496165540487306),(248,8634112156672665083962),(251,1115162498626862554142646482961081441754259482),(254,68727060889677),(255,19),(258,136349106503695),(262,563013182521360466),(266,30225506907821285801476112),(267,9335065933272472330393),(272,9150666010240803037212),(277,136123914217843328727649038129582143782918),(281,11289668611578937106450),(282,74962256289212361784475745),(283,282270278373146871828672757766),(284,75264524615086170910752925),(289,33853944816841031007215650),(291,8634112154473641828406),(294,128658296012814),(296,9150666053128802877545),(297,1116992773347090489),(299,15503966322),(303,891353100192596833955064766515),(305,16175161575),(306,1085497267669295249),(310,1121499123834839179),(312,9298194904293412003882),(314,1139543210634739888),(315,1080966727188471920),(319,9076892585981432520887),(331,247607352773361936419642425368),(332,74957828291419568188260376),(335,9187586552974690951310),(340,9298244509318174605513),(341,34760307036575336273035270),(359,517946396297633818),(362,102265050890273),(365,1108009767241400434),(370,9150287690829002579996),(371,307039355139028688265558638620),(373,74355689707397637027921946),(375,131953878827120),(387,68010305542534350628651050),(389,73450914353572713774268550),(396,135255433986225),(401,8855473049821910712384),(402,72544035516887714597748794),(413,1094503917571219660),(418,136904701657263),(427,8389550187),(428,16174735530),(432,4464404830052208001039),(434,68723839205405),(435,76171182126785859567484988),(436,76469022621574281231269920),(439,2147696665),(443,129207784546474),(444,1139547611231699122),(452,76473671876702175414157482),(470,544971293066715168),(471,8191178623677325320289),(473,2398342472750273396758),(475,1080966175620202544),(478,72846082459336082959048849),(479,7584145425),(481,1085494517279613073),(483,68725986951200),(485,96218677125135),(504,1094503917571096746),(507,14564352146),(508,16711925874),(510,1085495068377948360),(511,138555110105305),(520,126456051728466),(530,4462667441652123926058495919726737),(535,1116992771199336474),(538,4612203982966097403930),(543,136903761952921),(547,1108019665061036244),(548,145657968881091015157301359701183978160138),(549,15033630753),(552,53332219789334),(561,1121524412870754487),(565,9298240006267967611082),(569,123314123386407213708361757),(571,68725986779168),(572,563003285104230429),(577,6863013050368559366160),(582,842266599142613106),(599,601706869398268858855343399019),(609,194620672491619),(610,194621209362531),(611,194621209395299),(624,284756435243629658348332335110),(626,6913015846),(632,132506655146159),(634,1108012517094113414),(640,108807788399861599707005000),(641,36271648864101102147436578),(642,13282196226605725794342),(649,1049457471171797140),(650,12415402006),(655,33853612532238480413310992),(662,1139547611231781084),(677,13429734148749316948012),(678,1135035759427666013),(679,20605305834445075151186452002658992134),(688,66524816007218),(691,36574175444400737622622240),(697,100065222246433),(704,7718363224),(705,1393959929221801902705929776795895486736629794),(712,1139547611433165016),(716,7181492304),(718,128650109009984),(731,13724936101522781667380),(732,13724936103172250435636),(733,131951059927073),(736,9187586561773534445590),(737,76472675203001665288863776),(750,139103321661585),(758,76473745681697816966865112),(763,74962366933647457199980577),(779,8892344075500490194977),(780,100065222066202),(781,68727597703248),(790,14351864145614343323654),(791,563016481592983602),(792,14499438098204019736582),(794,1747451634491162658),(795,282280554353321082217820340242),(796,14942159955973048975366),(797,15089733908562725388294),(798,1842027226665943074),(801,10220333918252827754502),(802,1769969632628015138),(803,33853944816841031007174690),(804,1805998429646979106),(805,1908878),(806,3187043),(807,16309272759),(808,1328616869145706530),(811,1094477526137757862),(812,3689610052110553276426),(815,3350827),(816,8634112177563386011744),(818,34458075451054643992690706),(821,3350835),(822,9298276032309361516649),(823,307039355139028687715802824732),(824,9298240006267967332527),(825,102258876801056),(826,2028448957264014187361744988487686),(827,2990435),(830,7718191139),(831,15052993570294320398402),(837,3285347),(838,3285353),(843,7181320251),(844,3911160132179417456650),(845,14942407690241203339330),(849,136354475212833),(852,6912884791),(853,540489685282684999),(857,5503533126),(858,123616834470152191827386402),(859,1108019114164330709),(892,297140974714950986839901093940),(917,9298244509318174679241),(919,1139543212648243404),(921,76171255940843675956478008),(923,2515318406800537372743199611224130),(926,563013731605815355),(991,1094503917638443208),(992,481939041164943371),(993,126450683093025),(994,6980165667),(995,131947905556544),(997,74962256289213461228847200),(998,3959685142),(999,9150422796067836272662),(1000,842270991215689753),(1001,123157785346075),(1002,309521584144435491191459954722),(1004,544999334170386520),(1005,126456320278555),(1006,1053925882802479130),(1009,122607828877462),(1011,119311240405195),(1012,1058448728514674830),(1013,307042076882518954942866489378),(1014,8228076619822955438215),(1015,100614844506161),(1016,1085463728873414795),(1017,3959873568),(1018,1080949679992578107),(1019,574473699432974587808489717896),(1020,3959685134),(1021,2028404384168011874733154742976527),(1022,2535600816101810032318700660949026),(1023,15033565217),(1024,66526963695648),(1026,36574175444396339576045600),(1027,1094477525801844870),(1028,562985691509096496),(1029,1139544862318362829),(1030,8295815047059457006203898740097056),(1031,725165861937872960),(1032,1139543212648366288),(1034,1139543212648317130),(1036,1139513522008596634),(1037,11812323463),(1038,8892344075504450085024),(1039,102814874558598),(1040,139103322218696),(1041,1982565),(1042,1040432131183337622),(1043,1117015865104736310),(1044,1117015865104793657),(1045,9187491980680044454033),(1046,14315123807345938333762),(1048,9298275985029757026320),(1049,1058448728581857446),(1050,1062978718233223343),(1052,1094504467595583658),(1053,1139547611097522392),(1054,1108018014988058799),(1055,1044962120432017583),(1056,1040432130981970062),(1057,1135009371148263485),(1058,562985690770702365),(1059,8486340029205837258813),(1061,133056610959386),(1063,544997684231585830),(1064,123155772080155),(1065,842269899086766219),(1069,36574286196933771584348221),(1070,127005942538390),(1071,138554573168849),(1073,1135039612953886896),(1074,136355885326525),(1075,563009333223759931),(1076,1053908840372183095),(1077,1117021357562339383),(1078,8633913992245169733770),(1079,136349642858551),(1080,6241755206),(1081,563016481593065532),(1083,129207784136843),(1084,129207784038539),(1085,544971292731113504),(1086,1139543212648317098),(1088,1085468127255445639),(1089,1139544862318485724),(1091,16712130787),(1093,136355885498585),(1094,1392782),(1095,517946946456313882),(1096,37783396497502685851615297),(1097,132506722107501),(1098,128100017651782),(1100,563012083009683516),(1101,100617126535310),(1102,563012083009585200),(1103,702630265642000443),(1104,16175169744),(1105,626470204061668936626499461265),(1106,136904298930380),(1107,76171514222288910174322900),(1109,1053968764360220736),(1111,136905708437720),(1112,132506252378321),(1114,1094477526070542490),(1115,1013431976714641568),(1116,127008761233591),(1117,116561923940489),(1118,14564253830),(1119,74357866968201516813566098),(1120,1094477526070509718),(1122,1040454121751257238),(1123,133605830910135),(1124,563016481593032760),(1126,30226244881179669325561862),(1127,309521583517061521460642988061),(1130,68725986992208),(1131,9150621010532305518689),(1132,563012083009732682),(1133,50582970908687),(1134,1116976278525190177),(1135,30226207992195121533763590),(1137,63223663550475),(1138,100617059180683),(1139,123709622419609),(1140,132502963167313),(1143,32437740740630),(1145,68725986902042),(1147,508966138433773641),(1148,6912933910),(1149,3959685145),(1150,135255434215622),(1151,544997684231815238),(1152,1135009370880311328),(1153,136904701657304),(1156,2147663889),(1157,62129655578721),(1158,130306356682952),(1162,1107994922089635975),(1163,563003285641101341),(1164,101716570980494),(1165,1108013067185963225),(1166,139103053611165),(1168,66525151551513),(1169,9335169527061636006076),(1170,123615616849935886723506194),(1171,68725987016736),(1174,9335169527061367455961),(1175,563012083009781857),(1176,5906153527),(1177,1745010695),(1179,6912933970),(1180,1053921485226065969),(1181,76171514222288910174363864),(1183,3691249690),(1184,7718240278),(1185,292766415130460189),(1186,7718125594),(1187,3691249678),(1189,8892375603447935623242),(1190,562985691509030944),(1191,7718240326),(1192,5906251831),(1194,7181402194),(1195,41875732796355807495243333383950147737),(1196,6174621755),(1198,544997684231667760),(1199,8965964399368870273158),(1202,37783101264017565820608544),(1203,63229100089394),(1205,14026358798),(1208,135252212588694),(1209,112163810771143),(1210,3758546994),(1211,517972787999858726),(1212,1108012517094187143),(1213,14563565593),(1214,4027015210),(1215,114906549289064),(1217,4612231016111619711064),(1223,76171477328801312108347602),(1224,1053965464550211610),(1225,1393961290849851779343701017153408306982101026),(1227,9187586568370404130969),(1228,170160293181962032263434393246388942159878),(1230,30226244881179669325602834),(1231,66528037625954),(1232,1916963),(1233,170161124192880507379636556270046649131042),(1234,222108463186019),(1235,129758144512204),(1236,16711925943),(1237,614088988508747883508341940279),(1238,37783396411922745173442592),(1239,117570471193471488761184273),(1240,30226724455986042302103581),(1241,7785570402),(1242,1103448436743397464),(1243,63225945612343),(1244,7248633891),(1248,9335174030110903509197),(1249,562985691509096480),(1250,215511124467718),(1251,2147696657),(1253,1004403884255756423),(1254,168800160858396484364908356664655144878146),(1255,8389279773),(1256,1121529912375050407),(1257,563012083009732650),(1258,1089974476467519658),(1260,2454431560583041301546289728946210),(1261,9298276039463032807607),(1262,70126184012814280738013318),(1264,7584178193),(1265,1116994974383554617),(1266,1135043453593067613),(1267,3691249693),(1268,58830449516621),(1270,20771641885508748052289340172149211168),(1274,15089733908563664945162),(1275,15089999657227778498594),(1276,6973711533054597242934),(1278,8389484629),(1280,247613398103512853256054390794),(1281,8389484573),(1284,96768767647759),(1285,8892344075504718160017),(1286,1013431975707648145),(1287,103908211359776),(1291,3689745173292842745878),(1292,15089733922307694616582),(1293,9596829722),(1295,3652689537965578338310),(1296,563016478237302816),(1297,16711999710),(1299,103366643630131),(1300,563000535318700064),(1302,1823994135250690054),(1304,123709890822301),(1305,8120844313),(1308,7718273050),(1309,292766414929133593),(1310,16616688747295327807950938757071577094),(1311,9150666047623862616096),(1313,1139544860908806301),(1314,1108019114164297941),(1315,1040428282691068039),(1316,62128917282848),(1317,1085463728873414798),(1318,6912933913),(1320,66528238559257),(1322,30226244881179119569747974),(1323,3689727158347060494354),(1324,8892344075503913009312),(1325,20771540470983943131799324541116284994),(1326,547234786147519752868272906376),(1327,15503966391),(1328,33853797224871843798024226),(1329,66498742345056558871937164),(1330,1085463728604979342),(1333,6912868366),(1334,1108013067185963183),(1336,9150684072475383972018),(1337,1040432681274695830),(1338,4966318099),(1339,76171477315286115515269330),(1340,110016824881923523581935690),(1342,1139543212715114672),(1343,122106119917491674992246818),(1346,1094478076094660755),(1348,8117414157133615882380),(1349,76171292834334579537576138),(1350,5906186247),(1351,127005405601962),(1352,1094504467595583690),(1353,112434676561689027271131220),(1354,4612231017211802509404),(1356,1108012517094400166),(1357,2028448957264014187361744988528646),(1358,63229100089386),(1363,8966176069101917806726),(1364,1085491220153868441),(1365,2147721230),(1369,563013732276854829),(1370,1053944579198673062),(1374,129204025663563),(1375,517946396499173414),(1376,19949416044135956002979846),(1377,134706416558269),(1380,8929278100439850025010),(1381,1139547611231699156),(1384,15772115115),(1385,62128917135374),(1387,1080966175620202523),(1388,6912819214),(1389,2250768520160596983833),(1390,563012082338103325),(1391,15235530935),(1392,842269349062525062),(1393,6936818041062713081990),(1396,9076622340865188372615),(1397,9298276041113441419442),(1398,1040455772025577638),(1399,7718395930),(1400,15435620416),(1401,1094503917638443174),(1405,1085495068646342832),(1406,1008908581582118970),(1408,7181303878),(1409,7181303822),(1414,3689722654747500232710),(1415,1139544862251368636),(1416,1058470169796796554),(1418,9113745542284175786150),(1420,129205167136943),(1421,1013431976714305625),(1423,96768768483463),(1424,96218677125255),(1425,123709286916241),(1426,96768768532615),(1428,8228076619823022727334),(1429,128653330300961),(1430,1053967119858139311),(1431,128655344214191),(1432,544997684567400496),(1433,134705611301043),(1434,65289410557456870878118033),(1435,9298244509318174744777),(1437,8892344075504718643412),(1438,136904768684215),(1439,7181402138),(1440,132505379938449),(1441,1053944579198672935),(1442,116562394153159),(1444,517972787932479526),(1445,1116994972370542650),(1446,1116992773347287094),(1447,1099011914909606109),(1448,131955691233424),(1449,138554169589835),(1451,1121496924475826326),(1452,7785570354),(1454,7674638256168789745799),(1456,1135044011470176432),(1458,6936818041062713122950),(1459,1080963972637270070),(1461,96768767614991),(1462,224308023345251),(1464,138553901154375),(1465,6863017558367844614290),(1468,7181451306),(1470,85772310077578),(1472,76471457997153916479946886),(1475,623996742129952889802278699058),(1476,76171477315285562806436023),(1479,9298249016208954138736),(1480,153825742750172195952898288657786420150278),(1481,9150404784419448447030),(1482,544999334170386488),(1483,500184299868763656465291255862),(1484,1094477526137757831),(1485,153824247165813226898073070772647151149090),(1486,66528171204630),(1487,1107986675684991111),(1493,30225137972937062495830022),(1494,1040432681274720431),(1496,66526963793952),(1497,2535600817008984088943379725320226),(1498,66524144779289),(1499,517946396499173398),(1500,1004403333962866838),(1505,102265050628110),(1506,102264782405655),(1507,12215058455),(1508,1053942373731975182),(1509,3758546982),(1513,35738154885145),(1514,128658296143886),(1515,1035911484024561697),(1516,1117027412326547608),(1520,123315045737123898500644930),(1521,19940793260981850140194676532354359330),(1522,66526963638304),(1523,9076635854963142344819),(1525,37783396483986936012668976),(1527,1058442681200550027),(1531,14351864159359312551942),(1532,9187586568371209437337),(1533,1121529913650503855),(1535,53330676514872),(1536,8302034751044568981649),(1537,1013431972486389905),(1540,4612167954169078308890),(1541,96218407903247),(1542,792729753094307879),(1544,14351864157160289263626),(1546,481918149437112331),(1547,112434676557185976996626482),(1548,1121530463808848025),(1549,32989308665885),(1550,8302025743848803926161),(1552,9187564039927511089312),(1553,1013431976714248337),(1557,9187491980683265704093),(1559,116010960470195),(1562,1139543212648169648),(1563,32439284269081),(1564,9335137992517187469472),(1566,1080992560946315323),(1567,1004403884255740079),(1569,1053944579668443311),(1571,66528037576736),(1572,13429788193594314154028),(1574,1085491219483164848),(1576,7718363158),(1579,9150404801458388541468),(1581,1108013067185471559),(1583,9076838540036118274182),(1585,11812520078),(1586,11811479567),(1589,68727262158908),(1591,11745239175),(1594,8389550109),(1595,136904701427887),(1596,100617059180686),(1601,1089998118584795319),(1602,9150404794861318774800),(1603,132505111437488),(1604,131951865233435),(1605,14832722058),(1609,8121000024),(1611,128652524740624),(1614,53331481591834),(1616,2535548817784198423396315115790370),(1618,102266795638811),(1619,8301958157414907936913),(1625,9298240005718076661856),(1626,127008761438393),(1627,34760307077106081101725702),(1628,1121528813333446809),(1632,126456320024634),(1633,282280554095039643588458012690),(1634,63228495749175),(1635,72539681625894416395173932),(1637,1135035756072149085),(1638,15033663521),(1639,85768417288256),(1640,1053944577855856698),(1642,32437740740622),(1643,74962256289192566078259256),(1645,1135009369000509454),(1648,8228076619823156764810),(1650,131953946189936),(1651,131956831289415),(1652,606657117106733172121756975256),(1653,20605488388512722794080815482061471776),(1654,9335137998015013798062),(1655,1094477526070321287),(1657,62128917250080),(1658,138550948364315),(1659,76171477310785256679997496),(1660,544997684231733304),(1661,1117024661197946937),(1668,136349911810081),(1670,56220806559247735596744762),(1671,1035911485299933273),(1672,4612231016111888195632),(1673,1080949682677350433),(1674,62129319321614),(1675,1053925883809448025),(1678,842273747645841542),(1679,1117015865373171770),(1681,544999334170386529),(1682,116008678514822),(1683,1135030259722166361),(1684,8634116660276856488111),(1685,563012083009536042),(1686,94012271190042),(1687,9297996768450533654542),(1689,1117024664016519257),(1690,247607957531442168561255333920),(1692,62129319976974),(1693,136351656902713),(1694,1135035761441079388),(1696,85771571175457),(1697,6174687291),(1698,138548129792015),(1699,128657893703713),(1701,138548935098401),(1702,1053921483816124432),(1704,68727060914274),(1705,9150404799259298119702),(1708,4027015218),(1710,1116992773616238712),(1713,8965964399369407144070),(1714,132502896361607),(1715,6899870506965013037088),(1717,4362289169),(1718,102264245534735),(1719,15503589546),(1720,1008906376451637281),(1723,69822218379288215059660832),(1730,11812552846),(1735,79169132437529),(1737,8892389114248965783727),(1738,102265050628118),(1741,508942496047562769),(1744,6510190624),(1747,9076888057641786810543),(1752,547232368480420023590592848008),(1753,10402054158),(1755,62127104729102),(1756,20771641885506027784754795814830170146),(1758,9187523493234663153830),(1760,129205167054990),(1761,15772115086),(1763,8302025739450220544153),(1764,8302025739450220486801),(1766,33853944816850376856051746),(1767,1080943082922491918),(1769,10469507099),(1771,1134973634403524672),(1772,136901480038550),(1773,1040455772025577647),(1774,1974449),(1775,11812519951),(1776,16712081616),(1779,3689722655297256046607),(1780,11812552870),(1781,15637807274),(1782,1053944578527314058),(1784,9150638968851158327395),(1785,136355146301515),(1786,129207784398986),(1789,1515690),(1790,8855274888140710928435),(1792,15503646887),(1794,96768433021074),(1795,11409866894),(1796,1139547611231699154),(1797,16174686353),(1799,59927343505434),(1800,9335169527061703041229),(1801,9335065933273478963345),(1803,127558852591799),(1804,129205166981262),(1805,7718092822),(1806,8264979100320919912480),(1809,129758144512209),(1810,1121518915044114607),(1811,1450129),(1812,1892519),(1813,1499303),(1816,57181517660233),(1819,14832722075),(1820,103908211294240),(1823,1040455773703233702),(1824,63225878470694),(1825,4362289177),(1826,14563565590),(1827,63225878478903),(1828,4362559513),(1830,14160691222),(1831,1135039063265132731),(1834,45634698821646),(1837,1058448721131798560),(1838,62870636662092568835793031),(1839,5903665253400881897533),(1841,563013732679901244),(1843,14228807835),(1844,9335065933273814474897),(1847,74055450753084659509764157),(1848,9335137995815923720368),(1849,7248633898),(1850,1053942376080785434),(1853,17780452848009836217045236452878925842),(1854,15052993577442018426946),(1855,15053052125886106181698),(1856,563016481593196636),(1857,9335137998013403193519),(1858,247614607029336973683879657478),(1859,8855473044874511269958),(1860,35738087784477),(1861,131953878499355),(1862,1080949679992610849),(1863,129205167079578),(1864,11409866767),(1865,1080985963876327457),(1866,73449143452635238231269527),(1868,517946396431958042),(1869,132506654728362),(1871,9335065933272942092441),(1873,1090000314990715025),(1874,9335142501614574313625),(1877,62129655324743),(1878,9187586561774139834552),(1879,8117288054694178029595),(1882,133603213631638),(1883,1089999768119672882),(1884,72846082666534654858330288),(1887,9731956871),(1888,10470162465),(1893,544997684231471129),(1894,292766964819165209),(1895,129207784399023),(1898,68723839295538),(1899,76170444040871572367687828),(1900,9150422813657874776121),(1901,9335146978822566682758),(1902,1058470169729523858),(1904,9866182799),(1906,100066027552795),(1907,9298240005718076555306),(1910,282270278373169389826809610246),(1914,12282110094),(1915,139104396075234),(1916,35187996098575),(1917,122607828648078),(1918,4612230989720387510304),(1919,102264245583904),(1920,129205165883414),(1921,129207784521915),(1922,8375646064413279936594),(1923,126456051843095),(1924,32439284269085),(1925,126449743298582),(1926,123315045737123898165051424),(1927,960679253107081232129213087776),(1928,3911160132179753000970),(1929,32040223838850831765356593),(1930,9335137985368885264541),(1931,9335146978823170875549),(1932,1085490118092316847),(1933,1139514622124163105),(1936,1121530462734835865),(1939,1080992565644361782),(1941,9150639002935414358048),(1943,544998784414605415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1441e282cd0645 0xc944be8095097e 0xc1c09f800f0992 0x14dc0ea8835097e) (w 0xe441a580e310be 0x25459183e500be 0xbc0288087078a 0x2eb202fc04f0732)) (q (w 0x163411183078536 0x254264800f097e 0x1da4662875501c6 0x3c1eb804f097e) (w 0xe4a19fc0950992 0x3a8c19f434194ae 0x3c1eb8a330dea 0x17c07187bd0992))) (q (q (w 0x13c0288095005e 0x1ea45b884de867f 0x17c3db833f0cda 0x1441e28095097e) (w 0x9fa02fc04f005e 0x1441e086290056 0xae04a84cb099e 0x24c400684271199)) (q (w 0x9fe18a83270722 0x179c2f584270fa9 0x9fc27984f70ad2 0x7fc4348bcb034a) (w 0x1ebc38f87970efa 0xf0431481450e9a 0xbc0288b2307ca 0x25402f84cb0732)))) (q (q (q (w 0x20fc5748326805f 0x1f74065851301c6 0xb3409782af0446 0x22425787730ec2) (w 0x12a4314802f0056 0x14459183c1095a 0x25402f84cb099e 0x7fc2a18a9a8057)) (q (w 0xc5c18f85250726 0x1e643d58b0106a2 0x12fc015877f0e42 0xf1404a8b2307ca) (w 0xae02f839900a2 0x7fc29280771721 0x2c0418b831f1606 0x1e143db87b116a6))) (q (q (w 0x17c015879f0e4e 0x25459183e5097e 0x13c1cc8051078a 0x8b41438f128057) (w 0x14614d8f18805f 0x3a02fc839001d 0x173400740958baa 0x9fe2cd800e828b)) (q (w 0x3a193c59f001d 0x15fc2e4433f8992 0xdae403800e8687 0x3a1b8c57f099d) (w 0x165c00743738b26 0x9162bf824486eb 0x3a1bdc5bf001d 0x174c007437f87be))))) (q (q (q (q (w 0xe0e2bf85d88703 0x3a11dc23b001d 0x8fc00743858b7a 0x8f611e800e847f) (w 0x13321ddc9d1001d 0x15fc44543c18afe 0xf7e2bf88a6879b 0x3a1f1c98f001d)) (q (w 0x14b400743e58c9e 0x100e460800e87f7 0x3a202ca77001d 0x2a4400744078d6e) (w 0x111e223800e8883 0x3a226c57f1259 0x15fc45f448f948a 0x12a6545800e894b))) (q (q (w 0x24ea079c57f01e5 0x15fc56144ad8afe 0x12ce542800e895f 0x3a264caeb001d) (w 0x276c007437986f2 0x133e3df800e899b 0x3a271c57f171d 0x195c00744e79732)) (q (w 0x13be5c4800e89d7 0x3a27fc57f1245 0xfc4007411f823e 0x144e5fd800e87e3) (w 0x1cca28bc57f13a9 0x15fc67b451b8afe 0x14b62bf8b868a43 0x3a297c57f1905)))) (q (q (q (w 0x358c007453792be 0x155e2bf8e108a73 0x369a2acc8b5001d 0x2a9c007455d8afe) (w 0x163e565800e8aeb 0x3a2c9ce09001d 0x3a54007459594e2 0x166e579800e8b2f)) (q (w 0x3a2cfc57f1d6d 0x15fc56445a1969e 0x16c675a800e8b47 0x3a2d9c57f1d49) (w 0x15fc42545b599de 0x16fe76d800e8b7b 0x3a2c8c591001d 0x62c00745c59e2e))) (q (q (w 0xcee19d800e8317 0x255a2e3c57f1045 0xc2c00745c98afe 0x17362fb800e8617) (w 0x1ca2e9c8c7001d 0xe2400740738afe 0xc6018800e8713 0x3a030c061001d)) (q (w 0x3214362400f8112 0x12dc04684bc8113 0x15fe3fa8762811b 0x2b8a2eaca9d0ee1) (w 0x169c2f345d98966 0x17d62d286108bbf 0x1d322fbc4c10a4d 0x13e44bb45f99ce6)))))) (q (q (q (q (q (w 0x18161d88b9a8bfb 0x181e3a1822d0b45 0x182e3b18cf30eb5 0x1d3a30ec1770939) (w 0x119c37d463399e6 0x1bec20c861c8c7f 0x14ec0db461d8c7e 0x1b042ab844d0e9e)) (q (w 0x110c47385dd1042 0x2f1c30e8747088a 0x6de3a184191282 0x59a30ec445178d) (w 0x5dc48b463f8236 0x1bec20c87470c83 0x6dc722861d0eaa 0x1d3c1dc857c8c9f))) (q (q (w 0x183c10585630a76 0xd9627b82df06ca 0x21ca1dcc06f0e9d 0xb8c14b465788de) (w 0x239c1b2865705c2 0x1c543a48bc701b2 0x23245c985e50df6 0x6dc3aa864f0ea6)) (q (w 0x106432042978832 0x6de0db87550df6 0x6dc3a382971281 0x305426141b78832) (w 0xa5e326862d17ee 0x1a5431a85490a01 0xa5e166860f052e 0x130c28082dd00dd)))) (q (q (q (w 0x199c345868d0c92 0x161c26d82970466 0x1d2420783310c5e 0x169c2f287450e2a) (w 0x39c20c88c90526 0x1d0c4a7894101c2 0x2f1c4a042978832 0x1d4c171c44505c3)) (q (w 0xb8214bc419052e 0xe6458142e18832 0x177474f874d0326 0x1d5402782e10b66) (w 0x5a20dbc1b7052e 0x51c316812d11c6 0x39c250849d065a 0x1d0a14bc94101c2))) (q (q (w 0xcb62ee82e19ae2 0xcc636f817b0e85 0x308a196c573065a 0x1d0a1b2cdc90056) (w 0x12f2207c6fb02ea 0xb8226dc8e714ba 0x239a280c40f1806 0x53c60e4641994e)) (q (w 0x42c60e414f8196 0x32e01b8a310196 0x28c403280931b8d 0x14042b94093806e) (w 0x1940e484da8217 0x25e01a80970136 0x13cc29d8b310e95 0x111445e83870ea6))))) (q (q (q (q (w 0x3dc08b84a311ce 0x1d3c042800900ae 0x87c0e582190382 0x18a410581c9011e) (w 0x1d0202bc0350056 0x4441958b651b72 0x52c51881510ea6 0x214150814f08be)) (q (w 0x136c3a788e706ca 0x2741de806500c6 0x1d1438a874900ae 0x1d0c01a832d0eaa) (w 0xb84085802b012e 0x44202bc16f081e 0x18e03288e7029e 0x15cc02b8c6f0e51))) (q (q (w 0x88c19340578662 0x12dc2408342810b 0x17fc3008629028a 0x9fa047c1c90396) (w 0x34ec05040f7879e 0x10ac1b7812d0e86 0x1c543a480f901b2 0x2863a980570e8a)) (q (w 0x82c3a08e5d0a6d 0xbec17f89c3058a 0x190408c410b80ae 0x207c00580c9006a) (w 0xac0c888531cba 0x7b415841118432 0xb3476a812f0cca 0xa140888741129a)))) (q (q (q (w 0x15c3a48a210216 0x1b7c0ff87530056 0x64402787550142 0x14da085c7290e86) (w 0x144c04e8b2f02a2 0x12f45188a470072 0x18a42ff802b0322 0x2c7c4ee41118216)) (q (w 0x12f451881110072 0x1d0201cc02b0322 0x1f40a887f90a6e 0xd1c04d809d00d6) (w 0x12f451880570072 0xe610c802b0322 0x86452388bd18ed 0x11145e388f90e96))) (q (q (w 0x1ca408580390832 0x14341e081848073 0x22a085c4ad0272 0x1d4c5c98873058a) (w 0x350c1a587410216 0x117c518848508ae 0xd5c1eb84bd0e9a 0xac3aa8039036e)) (q (w 0xe60c88629009e 0x1b7a085c1911801 0x2f1c0b540a18142 0x300c41580a08223) (w 0x44201cc0390322 0x286360807500ae 0x11045e441118072 0x1b0208ccd150e96))))))) (q (q (q (q (q (q (w 0x1d2c3a78039077e 0x2860c780a08297 0x57422b414f8072 0xf5c2c080e70ea6) (w 0x2074314813903fe 0x121c518816b0656 0x53c046819308be 0x1d243a5814b0072)) (q (w 0x4e60db80570e2a 0x1a4c3a984c3027d 0xd5c4fa818f0b92 0x13c0158755178e) (w 0x13643a287150c52 0x271c09689090272 0x52e02b80390d82 0x24240a58aa9178d))) (q (q (w 0x15c01c86c10326 0x163412780028297 0x28b434884c30b0e 0x294096801b08aa) (w 0x36dc3fc8b030726 0x1b040c98909138e 0xeac02b87450e2a 0x52c3a780390d82)) (q (w 0x50a00dc13909b2 0x4e601c819300ae 0xba474f837d0c45 0xdf408c4143809e) (w 0x12e43a783990fce 0x64c21e86c11552 0xe4046801b11ce 0x1d2c18a81588233)))) (q (q (q (w 0xeac68a8db700ce 0x2282033c1930d82 0xe94416414b8056 0x154c3a68bc913fa) (w 0x464033874f0296 0x294073812d0c5a 0x50c3aa816b0c32 0x234473835f0326)) (q (w 0x15c3a287150e92 0x6c09c80390d82 0x132c1e783e280cf 0x4663a682a912aa) (w 0x18ec742841d0cfd 0xe7c05280e7025a 0x29ac18e816b0c32 0x15ec0e0859a814b))) (q (q (w 0x464052874b0a12 0x1d1438a87490ea6 0xcac22f86c100ae 0x32e40c986291162) (w 0x121c00d80391552 0x19c51884430902 0xe4c1a584a8814b 0xeac535874b1792)) (q (w 0x1214052874f0326 0xe43608067090e 0xe405081110036 0x1a7c12f8c168073) (w 0xa1c324863d0d5a 0x2864148e1c80cf 0x321a052c7c30f11 0x1ffc48e8b41043e))))) (q (q (q (q (w 0x112a088cccd0912 0x13c7348171090e 0x21208ccccd1d82 0xfcc2c340858b4a) (w 0xcd4718414b87a6 0x5762d38a50829f 0x61602b86330e8d 0x115a0dbc4211199)) (q (w 0x7841b8425f94aa 0x7860e48cb5151e 0x2c27a81e306e1 0xcb64f2879085c3) (w 0x152a198c3670ef1 0xf7a19ac4c30cee 0x1dea1a1c30f0a1a 0x28e21a3c843113e))) (q (q (w 0x18242c5437d88de 0x8b41eb888f1472 0xe7e29e85f6870f 0x127a1d2c4190bc9) (w 0x106449843d38c0a 0x1ac0688db287bf 0x11060c18774881f 0x1d5a221cd270f79)) (q (w 0x16421a3c3471086 0x31bc0714489828a 0x14063f98746895b 0x2f8a284c82912e9) (w 0x226417d82fd07e6 0xd041ca45539cc6 0xe561c084f28683 0xeb410582c50319)))) (q (q (q (w 0xbfa0c6c28d05fe 0x13c12b457382fe 0x166e24784468b17 0x5aa2e4c2cb1835) (w 0x1aca300c2ff1816 0xc0618283030602 0x50c25c8aa90791 0x121c02788b70bba)) (q (w 0x13c30a84b48287 0xc0c48184048607 0xd6c223800907c2 0x17c1c083130672) (w 0xcfc1bb833b07e2 0x25cc1f8405f82b2 0x17c187815906ee 0x17cc267405f867e))) (q (q (w 0xe045a2827f080a 0x9fe2c58159067e 0x9fe13f833f1205 0x9fe13f8b450809) (w 0x56419f89a7061a 0xc444d343058b16 0x133a182c33f060a 0xc44254830f0a16)) (q (w 0x17c18285310b16 0x162c13f8158861f 0x70457d427f861e 0xc3454c833d0952) (w 0x162c0ac833f0702 0xc3c02f83050a62 0x22f4481405f84fe 0x241f083e311fa)))))) (q (q (q (q (q (w 0x7a20acc381000a 0x5660ac81b100be 0x13b4089850d1a75 0x105c5e58315050a) (w 0x3804518813901d2 0x6940ac848d001e 0x399c00380b509ea 0x101c1e783e10176)) (q (w 0x2d625184a70702 0x101c05a890307c5 0x5a205ac4a30702 0x139a05dc077025a) (w 0x1b320acc81f1bf6 0x84c2b941e99ad6 0x9de13b876284ff 0x3bb2182c60101c5))) (q (q (w 0x251c1358bcb0082 0x28c2187c301127e 0x11142ff84bd0a32 0xa861508629001e) (w 0x17602e8d8f0dc5 0x934188c8f917ad 0x71403582ed1066 0x2f1c04e809914c6)) (q (w 0x31dc4528e2500ca 0x17410c8c6f117a 0xac00784a30876 0x5bc20c844b009e) (w 0x14dc59641c581c6 0xca40a88513068a 0x22ec28c8349013a 0x1742428a3118de)))) (q (q (q (w 0xac00784bd011e 0x22bc1c2859102de 0x38c0e2844b0c52 0x124401582a0811f) (w 0xa82047c08f02de 0x1244015800f031e 0x3441408bc6838b 0x17fc0d0824d8c52)) (q (w 0x1cd2140c6290776 0x105c578831d0c02 0x99c11182db079e 0xa740e18bc70072) (w 0x18a4265800f050a 0xe340aa81968543 0x10543ca87a30f52 0x65e47c816b0826))) (q (q (w 0x1f8c11e85d30185 0x3c02780d1178e 0x111c2d281970187 0x106424784ab0946) (w 0x132c4d082a10502 0x18a402781c5011e 0xa8606c8a16832f 0x1bd219cc6ed0f2e)) (q (w 0x1ce2150c79f0542 0x75415088d9151e 0x268419c835116f2 0x6d46de84f28543) (w 0x6d62878629053a 0x246c1af84bf0541 0x2d841408ead0832 0xa06314850f009e))))) (q (q (q (q (w 0xa02150cab501c5 0x65c0da8bc70a2a 0x13c5b081c5011e 0x3c49880388503) (w 0x65c0da84f3062a 0x72c2ff84190382 0x377414081c90c52 0x33a437041978502)) (q (w 0x59c14582c50236 0x2dc417f82fd129a 0x13c01c841515e2 0x33476e8ed6836b) (w 0x9ec11e804b1666 0x17c02781c512e2 0x17ec0e0800f032e 0x17fc21d84a30956))) (q (q (w 0x6d40e486290396 0x17ec20c84ab0946 0x7240e5824d0bfe 0x23c314820b0382) (w 0x3c0cb805f038a 0x70c0e687f68097 0x12f451885190bfe 0x1d7a066c02b0c52)) (q (w 0x1f3447c806b1b82 0x33420c80e302d6 0x10ec1b980c2819b 0x71c1dd85fb0946) (w 0x2f1c6ec829d049a 0x71431480cd01a2 0x65c02f804b001e 0xeec126404b811e)))) (q (q (q (w 0x1702061cbc7053a 0x12c25580c30342 0x12e04781c50c52 0x123c2c7408f8922) (w 0x336314859a8187 0xf4a0cbc28b1385 0xb9c233830105ea 0xcbc2f241b5841e)) (q (w 0x19d20e0c4fd09be 0x115c22e804110e2 0x109c20e88cd072e 0x1c720e1c30107ae) (w 0x7360cc819f09ca 0x51a13dc62905d5 0xe84140c0bb1822 0xbae18084a1093a))) (q (q (w 0x12540a3832f1601 0xd5c3d443398602 0x124419ec04f0677 0x118c59e435b8f42) (w 0x1ac77a4373853a 0xe361808a0086ef 0x37021ddc3c11e05 0x33521e4c94700d6)) (q (w 0xedc11481ed0ff6 0x1c840b382af0562 0x15fc38587630f32 0xede18087751d1a) (w 0x3a3a1e9c11b127d 0x14dc071436b86d6 0xf8e67d852087c3 0x1eaa1dbcad7076d)))))))) (q (q (q (q (q (q (q (w 0x24c03143f18982 0x24e314834280c7 0xe441a1c44f126d 0xd02202c7a319ce) (w 0xb1476643418732 0xf8421dc17b080f 0x1e8a1f0c0070eea 0x13dc18a84dd072a)) (q (w 0x2ed42f58921034a 0x42c3da8419051e 0x30dc0bc86d11056 0x373a1cac3e10ec6) (w 0x300c36880e900ea 0x1d3a1cac3950dde 0xc4a1cac39507ca 0xdfc6538641166a))) (q (q (w 0x3242dd8327017e 0x4d420385d8817f 0x1bbc071816f000e 0x63c1f2874f0eea) (w 0x2b6c5e94313872a 0xa2c189876306ff 0x1bbc3ba83e50e9e 0xc4e1ca816f031e)) (q (w 0x11b425e838d07bd 0x3a1a1cac45f08d2 0x131c02f8931066e 0x2cfc61e838f161a) (w 0x1a4c1ca8d4308b6 0x24cc0b780770c76 0x1d8c74587f302da 0xc0407487990e42)))) (q (q (q (w 0x2740a8836487bf 0x16ec1058ca7006a 0x1ed467d83ad05f2 0x1bbc0e280c9031e) (w 0x12cc3ba82c50876 0x27c3a783df026a 0xc4c02787b70056 0xffc20084bc82a3)) (q (w 0x3b45ab80bf0b96 0x18a40b7817b0dde 0x8f4189804f0056 0x1d8a05fc1510eea) (w 0x1c16282cd0a72 0x3a2c13d41c58eea 0x71467287750ec6 0x13c3db8151017e))) (q (q (w 0x109c4a740bf8626 0x20b45ab831b0f6a 0x11476b862d017a 0x63c22f846908da) (w 0x28e44a280e70192 0x27c3e682ef0ff2 0x1e8c30187990e42 0x2fc74580e31aee)) (q (w 0xc043ba8763059a 0x5466728e8b018a 0x2400381351701 0x7160a887b705de) (w 0x16cc03a8b030f55 0x177425b83990da2 0x13c0e2818f1d3e 0x2fc0a887b7090e))))) (q (q (q (q (w 0x1bbc60185ba82a3 0x7163ba815102f6 0xc4e25e8b351461 0x1904544881f05d9) (w 0x71401583130946 0x32407685dd00c6 0x5bc2dd817b0dde 0x546003877502a2)) (q (w 0x5443a7841912a1 0x1ed20e2c0bf07ae 0x12fc1e08093027e 0x12f45188c8b08d6) (w 0x240158081038a 0x17743db818f017e 0x3b846e143139806 0x2fc0a1831b8102))) (q (q (w 0x1f320a1c313031e 0x1d3c07483130b76 0x50e0a1876302a2 0x121c3e6831b0ec5) (w 0x5e40a8874f01d2 0x2fc0a186ef0da2 0x5e44bd808c82f3 0x5440a186ef017e)) (q (w 0x1ed404983c082f3 0x28c4645815d08d6 0x13c04084bd0f6e 0x240e2810b0056) (w 0x1bbc0a8874f017e 0x289a004c1790286 0x20614582670876 0x20205fce8b02cd)))) (q (q (q (w 0x1bbc3ba80bf026a 0x50c074800902de 0x59a004c1510e9e 0x1dd2040c0091912) (w 0x3a400480811d1a 0x339404f83b68103 0x20600480810e9e 0x24fc3a7414387ca)) (q (w 0x1b440a1817302a3 0x24644870b0bba 0xfc18488ce8287 0x1c843da81430f6e) (w 0xc43ba870b0f32 0xfe418080090102 0x204004800f0102 0x50e1a88a78807f))) (q (q (w 0x24040800f07c9 0x322401f8d1302a2 0xc0414040098012 0x206180869a807f) (w 0x18ea0aec3010c71 0xc044fa41738602 0x71618089cc82f3 0x19fa140c3011059)) (q (w 0xc0431643098602 0xc6e18086308627 0x1be21b2c3011249 0xc043fe43e18602) (w 0x101e1808a2c8803 0x2b0221dc3011431 0xc0439b44478602 0x11ae18089d888c7)))))) (q (q (q (q (q (w 0x2f82246c3011765 0xc04608448f8602 0x129e1808bf6892b 0x296a239c30108e5) (w 0xc0411b44a98602 0x4c61808130846f 0x153a255c30119d5 0xc0473d44b38602)) (q (w 0x8ae180822a899f 0x34d208ec3010239 0xc0473e44dd8602 0x139e1808e7e89cb) (w 0x7da276c3011361 0xc0478641f78602 0x13f6180858289eb 0x28f2286c3011325))) (q (q (w 0xc044cc450f8602 0x145618089ec8a27 0x26ba001c3010005 0xc0422445198602) (w 0x14861808ca08893 0xa5a0a3c301028d 0x2b8407142978602 0x5660ac85588603)) (q (w 0x11aa298c5d901c5 0x16fc071454f85ba 0x17a404282668ae7 0x160e0278e12810b) (w 0x22da2c5c04f1d3d 0x13c61c458f809e 0x85e02782168b23 0x132a11cc2391841)))) (q (q (q (w 0x5dc276459b9b26 0x13b606c8f0082ef 0x12922dfc28505fd 0x3b02252c5d7037e) (w 0x1d0a2e0c7ff0c2e 0x175e17e8757111e 0xbf417d82131909 0x1d8477e87ae8bb3)) (q (w 0x17ce3d8874d0ee6 0x1c9c3cf84cf0f61 0x17fe67987b68bf7 0x111a302c3130501) (w 0xd445bc852503e6 0x9f42cb80e283e7 0xa6c0ac823b012a 0x1dec0bd80310dea))) (q (q (w 0x209406886008c13 0x132c11d877b0376 0x1da4266828501c6 0x1da458c80e28c2b) (w 0xa76151829d0c2a 0x3442cb863f0ab1 0x8ec04a829d04fa 0x77c071409581c6)) (q (w 0x256304809483bf 0xea40438d4514d5 0xa7643884e484fb 0xa342f4858504cd) (w 0x1da46a287f88b0b 0x1dec0bf8087012a 0xef437a45978eaa 0xf9400781911c86))))) (q (q (q (q (w 0x33d436b80e3043a 0x1dec04a825d0b2e 0x16602c8762812b 0x164166827f0d85) (w 0x20a02cc2fb19b6 0x20e02c85bb0756 0x16ec535827f0d99 0x17477f80590106)) (q (w 0x6cc279857b095a 0xa1411181c9039e 0x9c0118b9f0506 0xac314806b004a) (w 0x3b5437a4025809e 0x33e42158b4b00b3 0xbfa041c8dd17ae 0x20e17780830fde))) (q (q (w 0x1bd20d9c6290365 0x2f5c0bd84f917d6 0x1fbc17f82f911ba 0x1b8c7658778877b) (w 0xef617783bd0ee2 0x1dc43ba83bf0d89 0xa140d983bc8b2f 0x38a0d9c04f004a)) (q (w 0x392402c43bd8fda 0x941de80831db2 0x6cc4e58223009e 0xacc0ea8e0680b3) (w 0x1de4427812f034a 0x2bc43ab87710eea 0x6cc4e5822300b2 0x20e02a8059804a)))) (q (q (q (w 0x14252805f1bd9 0x6ce0df8025000e 0x38c1668d2d0411 0x390c0d980ef0dea) (w 0x4bc0df8025009e 0x17a041c08300b2 0x38fc43684bf027e 0x20c3b4876701c6)) (q (w 0x6fc012804f000a 0x88c76a405980b2 0x9444080e28107 0x9477d405980b2) (w 0x2c942ae804a804b 0x9407180590c52 0xe342368456804b 0xa41b88aec80b3))) (q (q (w 0x7840df8a73122a 0x6ce012862901c6 0x6fc27585b51231 0x6ce07181b3004a) (w 0x2ee4111896702b5 0x18a462880d10506 0x1f463c415b8372 0x174c1ad80e302b6)) (q (w 0x56e01281b30996 0x16d20dfc07d14c9 0x56c58887e90782 0x940d980e30372) (w 0x2b7c5884025800a 0x17a0adc025000a 0x1ae20d9c007094a 0xbfc109816b01b2))))))) (q (q (q (q (q (q (w 0xa6c02e82ef1dfe 0x1f40358b73050a 0x56c00380230372 0x1d7c5e28c5083c3) (w 0x17477f89011386 0x3bdc5b982850536 0x6e400383c103c2 0x8c0ad81b300fa)) (q (w 0x2dca011c02507ca 0x8c3f482070392 0x1b1203ec0070372 0x242437f84190216) (w 0x1543b888ef11f2 0x1720adc0250eae 0x1f3476c41b398f2 0x17440d9815b05fe))) (q (q (w 0x34407780250c56 0x1fa403e82070416 0x38c011c1b90046 0x24dc2d280f680fb) (w 0xd543e040ef8fb2 0x56e24a863481ef 0x59a0d9ce930ee9 0x19a0dcc2af04c2)) (q (w 0xbf417f84c10592 0x1e643d5887b129a 0x3a2c49f41c98e42 0x826021869883c3) (w 0x1d5a130c3130c69 0x60c3bd42838306 0xc74211893085df 0x129622f8a38877b)))) (q (q (q (w 0x2332275c53d1ce5 0x7fc35984210836 0x157618e858107ae 0x51a2dacdfd0e9d) (w 0x1e7c05d8be5092a 0x179a2e8c4650e4e 0x7dc17e460994c2 0x48c24e849f17fe)) (q (w 0x1856094831283ef 0x5ac3e680790005 0x1e465b46178176 0xc841cb462d82d2) (w 0x4bc3ab432180f2 0x59c01f862c8c63 0xcbc1898146807f 0x114c1c88393002e))) (q (q (w 0x3a021c8c0bb0252 0x10b4140445388ca 0x18b605d849505d6 0xfa319c87b0d89) (w 0xb2428f403f8742 0x18e61d6887b058e 0x176c439846f05c9 0x886110871085cb)) (q (w 0x1e4a141c2830eb5 0x5d437e42ef85de 0x223c1798bb688df 0x18fe0bf86ce8c77) (w 0xe5a320c8dd0ef1 0x1db2326cdb7192e 0x169c229860f059a 0x193e31e830888a7))))) (q (q (q (q (w 0x34ea32bc7f101c5 0x38a32dc29500aa 0x5fc04440f381e6 0xe841f783e08cbb) (w 0x31ac21a89ad1452 0xb3423283c7124e 0x15541fd43e1993a 0x7760ae81dc87f7)) (q (w 0x1f342aacda10c59 0x19d631681668cc7 0x17aa21dc0790875 0x59a33bc4a111d2) (w 0x5c5a446798252 0x124295467b802a 0x10341b24047808e 0x9b468e436581c2))) (q (q (w 0x19fe25f889484db 0x4bc340c2cd04f5 0x185c07380028d0f 0x1a04371400396b2) (w 0x1f340978bc70c2f 0x13c5a5890111f6 0xddc10246818922 0xdde21580d902d6)) (q (w 0x7fc05d8a210005 0x1bcc37a86e30b4e 0x13c12e83770db6 0xe24886810546) (w 0x644344c39508ad 0x357410281ff071e 0x2692347c7bd0e4a 0x101c09f8c5106ae)))) (q (q (q (w 0x1a3c21586db0dea 0x386c0208409002e 0x2d345e3816b02ce 0x13c01585c70006) (w 0x1f3424140038922 0x38c0b5807500d6 0xc20c837301b2 0x185e09786168907)) (q (w 0x1bd430b83730dc1 0x124402784190906 0x233402c44838006 0x30dc0ff84170e2e) (w 0x1e41b7804107ae 0x171c6ca813902d6 0x12445e3804f1202 0x166241841f0852))) (q (q (w 0x13c5b88c7701c5 0x31dc3d04139862a 0x31441ab80e309da 0x4e41eb8417062a) (w 0xc02c83d7082e 0xe2488483178e 0x1ac0718dc10dd9 0x1fcc0b583570dc2)) (q (w 0x2f1c00186f50dbe 0xe248804f0906 0xf5c0ff831f04bd 0x107c07d87251c36) (w 0x22c5a540598856 0xf5c6a185a7058a 0x16437986f510e6 0x5bc25e845f009e)))))) (q (q (q (q (q (w 0x12442e384190056 0x18c451c40598006 0xdca09cc45f0117 0x22ba12fc0590832) (w 0xdce31482bf095e 0x88c1b9811b1471 0x4e412f805704ce 0x5bc25e845f02f6)) (q (w 0x16420c84910056 0x3ee00180ff01f6 0xd2c51880930775 0x115c36c86e10dda) (w 0xf5c4e78d4306ae 0x13c02c80fb0dea 0xc0b784bd08be 0xe20c84910056))) (q (q (w 0x75414085431ce5 0xf241e583130f5e 0x4b4071820500f2 0x2d340b3867902d6) (w 0x1c9406c868106ee 0x10a420f87bd0f3a 0x166248804f0856 0x1da43b1813b0ec1)) (q (w 0xc0254093809e 0x16602c80fb8922 0x82c0d0857b0ddd 0xbf406885e10a1a) (w 0x14e416285b105f6 0xac012800f0dc6 0x1bd436d86e90006 0x1bcc340841d084e)))) (q (q (q (w 0x3fe248804f00b2 0x69469d86010dc5 0x251c03c80e3061e 0xa8c07f8b4d178e) (w 0x12c02c80030d02 0x190202cc0030922 0x3ee07d80590856 0x350c586840b1265)) (q (w 0x47a07fc12f12b2 0x14e443285b11a4a 0x2d2c0018025001e 0x1b6c379842701fe) (w 0x12f422f80fb0dd2 0x1064248802b02de 0x2cdc518413980b2 0x354450186ef0db2))) (q (q (w 0x17c05a8d17097e 0xac0b784bd0006 0x3ec02c86f50832 0xc9a05ac491009e) (w 0x120413382230b96 0xc314800f1a76 0x1064015816f097a 0xc7420b83cf169a)) (q (w 0x16437980b51a1e 0x13c07d8139178e 0x1244001804b0922 0x16606c89410007) (w 0x43205ac3690939 0x25e407140fb852a 0x116406d81308273 0x16dc1e883f30826))))) (q (q (q (q (w 0x1d6a06dc259059a 0x68c35880db01f6 0xbec0fa82590c7a 0x16400185e905fe) (w 0x1e4414a87870e36 0x36e225817d0eda 0x38a07dc33f1ded 0x359c07141318792)) (q (w 0x18a472680848343 0x1d1c14780dd04bf 0x164001817d0f22 0xa3c12f40db81b6) (w 0xa3e52687a682fb 0x330219fc8f90e95 0xc48084151386 0x15d21b4c295009e))) (q (q (w 0x3c0128369141e 0xc02f8f0b052a 0x36402f8003067e 0x36c02c805f051e) (w 0x5f4147433f8006 0xcfc06e805900be 0x3c2a06ec0db0006 0x17c06c817d8622)) (q (w 0xc06d80dd00b2 0x1ebc1ab87bc81bb 0x82c0dd8b288623 0xcfe16682fd01c6) (w 0x1ef419f84ef0ecd 0x4343b3433f8ea6 0x1d4c19f82851386 0x4363bc804f0f7a)))) (q (q (q (w 0x65c11187d10ecd 0x1904086886f04ce 0xa3c3de80590ef2 0x36c06e80d9009e) (w 0x196c785410d8006 0x47c321428f852a 0x96c1fa83cf018e 0x40420a84130022)) (q (w 0x19e402085a50206 0x59c0b585e90f9a 0xe2008c0610282 0x434147801104be) (w 0x36c02c80610006 0x196c086401181ba 0x186001801102fa 0x13dc20a83151c2d))) (q (q (w 0x97c02b40c78bd6 0x440be8061018e 0x46001810d00b2 0x270c16285391789) (w 0x42030cbc705f6 0x3b940b3401181b2 0x38ac12640c78072 0x17a06dcbc7050a)) (q (w 0x37647c86eb1282 0x1bac42e82850bd1 0x1bcc00185810b4e 0x182080c0110dea) (w 0x2db40a7406181b6 0xd4c06dcb0d02e6 0x1840b18ad914d6 0x17c00786eb126e))))))))) (q (q (q (q (q (q (q (q (w 0x38407380250202 0x1bd406e80d1178e 0x1ba40018491009e 0x44371851d0db6) (w 0x3762c2841280c3 0x624080c297129d 0x1ba4001804f0dce 0x40e00886e30db6)) (q (w 0x4403083570dd9 0x40e00881030dea 0x18d415981d90625 0x38407382c90cca) (w 0x1b8409787cd04f6 0xa4c23386d90b8a 0x1274142828d04a6 0x1b6c3748003016a))) (q (q (w 0x1b9c08186ed0de6 0x184371804f0312 0x11c0b440b58022 0x1f3426281f2821b) (w 0x2a3405d8a7511f2 0x16c4370414f86a2 0x53c0688bc70c2e 0x2ec54681730d26)) (q (w 0x1b6c001835114ea 0x2d437a81030dda 0x1b820a7c0610022 0x18a408f83270106) (w 0x183c44986ee8107 0x179417984f71cc6 0x1bd437180030bd2 0x1bb40a780910056)))) (q (q (q (w 0x18400880b50de6 0x1b7c69d82668123 0xf3c19380830446 0x1b8c00186290826) (w 0x4405a86f50206 0x1172041c0910b4a 0x20c0af81631caa 0x184376814f06a2)) (q (w 0xe400740118022 0x23e4228878880c3 0x16404780108107 0x18040d2826880b3) (w 0x5a40248ad88123 0xe8449b84e100ee 0x127425080e710e2 0x209205ac31d11f2))) (q (q (w 0x185c37080e304da 0x25040688bc7004a 0x1bac02786f50022 0x16424880030b02) (w 0x253c2348a548207 0x39c0af818708ba 0xf5c4a0810301c2 0x1bd436d86e90006)) (q (w 0x12c02c8491009e 0xb82001c4910022 0x21040608a7301da 0x5ac300806b050a) (w 0x460dd80030c52 0x4600880d11189 0x540d5815d0ca9 0xbe178802e8097))))) (q (q (q (q (w 0x4ac0b64059976e 0x6ac329831b00ee 0x2f9a060c22d04d6 0x6b400186290536) (w 0x14602880028207 0x108c49387270201 0x4ae2118926823f 0x2d20a7c5010eb5)) (q (w 0x3a43a480e90e2a 0x105c43884e0816b 0x1e74524831d00f2 0x10842118d330e4a) (w 0x6260b581670082 0x29220d5ccf30f45 0xe9c2068365053a 0x34cc0c487250f3a))) (q (q (w 0x1c8408041898846 0x16941118b5883b3 0x1a62da8068849b 0x6aa12dc3b10941) (w 0xa7a05ac083016a 0xc314894700d6 0xc008807284db 0x3b3c081401181c6)) (q (w 0x38c00883c104f7 0x13c3388102851f 0x31440688bb88207 0x44147835b0006) (w 0xbc4e1401181c6 0x1fcc3b4428f929a 0x251a14ec755052f 0x1d543bd80e906c2)))) (q (q (q (w 0xb861ab874c853f 0x1d54179c0e918a1 0x1d541e4829c864f 0xe463a86fa867f) (w 0xe541c7845686b7 0x1c5c1eb81ff082e 0x18c4057828f031e 0x251c49f83c900ee)) (q (w 0x147419f835b01d2 0x171c027802b0006 0xcfe248801101c6 0x13c14f83450621) (w 0xdc4248801101c6 0x63c344429f867e 0x7fc20b8709071e 0xf5c4f389a106ae))) (q (q (w 0x3a42e3802b0006 0xcfc170894700ee 0xcf2188c0110922 0xc443d88327053e) (w 0x1244008804f067e 0x57c25284bc8023 0x5bc4a784170832 0xd8c23e429f87ae)) (q (w 0x4bc6a185a9128a 0x93c79082330f7a 0x130c2c685870b4a 0x57434286910cd2) (w 0xa7c18e831f0626 0xf5c0ff814103a2 0x9742498d4b0e4e 0xf0413d80e2849f)))))) (q (q (q (q (q (w 0x1a0c21c426384c6 0x6742d689410626 0x4fc2c6858701a2 0x3e408184bf1e0a) (w 0x38c1eb84930006 0xa7c0e8831f062e 0x93c01583d703fe 0xac02780110a3a)) (q (w 0x3e624882630006 0x117c0af8e450979 0x2d4c1eb8457128a 0x22e43d0410382de) (w 0xa7c18a8357063a 0x4407c810306e2 0x3e6248802b009e 0x115c2c383ef14a9))) (q (q (w 0x12f4348845f0986 0x74418f841902ba 0xf5c14f894103fe 0x3a40b78727064e) (w 0xc7c289424f80ae 0x19f44a0832f18a2 0x28e422b812907ae 0x250420c84bd08be)) (q (w 0x98e0b783d7053e 0x1474127805701d2 0x13c00885c701f2 0x98a127c4910056) (w 0xac02781030b8e 0x3e402b80e9049e 0x317a008c4910022 0x1bea07cc629004a)))) (q (q (q (w 0x209c0c241038072 0x93e49f8e74830b 0x5de3a081770df5 0x23a131c4230955) (w 0x154c665427b8022 0x154a188c2cd12ca 0x1e4c3c58327859a 0xcf638d87870f1a)) (q (w 0x1ebc19fc3a70b31 0xc2a1a2c7b50f4e 0x268c27e430b903e 0xd86211820486b7) (w 0x3aa1b2c3bd0149 0x25346b640eb8ca2 0x231410580d102d6 0x4402f80031886))) (q (q (w 0x13c08280550922 0x86459643698922 0x17c07c836906e7 0x278a1b4c0110922) (w 0x59c31880910f9a 0x1244008806101d2 0x23c07183690123 0x1443b143698022)) (q (w 0x1a1c3af86c3077e 0x13c1b48eff020a 0x20434843778922 0x7f425f84c701de) (w 0x9dc18e84f911fe 0x1d743b3875f0ed2 0x124402780110c52 0x131c0b9869284ef))))) (q (q (q (q (w 0x2ec0ff88ff0026 0x1ea43db8cdb0f9a 0x7340088b710f7a 0x30fa1cac491009e) (w 0x25344e1820b050a 0xec477c87f88763 0x21c0288277072a 0x147412e836906ee)) (q (w 0x5cc273405181c6 0x7fc077801307da 0x34f43e680bb1602 0x1ea43db87b119b6) (w 0x1da43de87270f3e 0x44314809516e2 0x21e248804f0996 0x25611e88e50015))) (q (q (w 0x1d41e786c305b6 0xc741a88ad90d66 0x44314875f0ec2 0x3be24884cb004a) (w 0x25211ec6871dfd 0x25624880250022 0x13c00886290991 0x25411e42778922)) (q (w 0x21c071836901de 0xda402884cb04ee 0x14404880e280a3 0x8ec183405184f6) (w 0x812043c0110006 0x25c10589090c66 0x1ac04781b1040e 0x21c03080e902d6)))) (q (q (q (w 0x3c0c780510056 0x21e00884910006 0xc047829b09dd 0x44248805f009e) (w 0x21e04380e28123 0x132c0f2829b19c1 0xc2e9823b02b2 0x242404440958022)) (q (w 0x25c264822304ce 0x5ac03583c90996 0x3a4001818f0056 0x144007809500c2) (w 0x44248804f010e 0x86c2cd40898c52 0x9b204bc4910056 0x1840018089088a))) (q (q (w 0x44248800f012a 0x146071808700a2 0xdca043c0910129 0x124407c801100be) (w 0x209408484bc8113 0x3024111845f175a 0x4bc16682b1055e 0x22408286c30c7e)) (q (w 0x13c0b7802b0006 0x5fc008849100be 0x1002044c05100aa 0xb3443389ab09aa) (w 0x26840ff809307be 0x1440b7802b0022 0x246248804f1a7a 0x2441ef813b0ee5))))))) (q (q (q (q (q (q (w 0x34f419582a903fe 0xac22f84a31462 0x18402f800f02de 0x124402780510022) (w 0x2cc05e8ed68123 0x104c1e785950482 0xac25e841907fe 0x44007816f009e)) (q (w 0x17c04880510922 0x1244008806101d2 0x2c32048c011011e 0x22407140938f2e) (w 0x72c1a440898122 0xa6c0d6803b1652 0x94194802b0006 0x3c2518a310922))) (q (q (w 0x9624880890022 0x2ee407681070099 0xc01284bd05da 0x3c028816f0056) (w 0x96248804f0022 0x5fc366899f0da9 0xee02885970b76 0x1682012c02501c5)) (q (w 0x13c00884810b96 0xffc066404d8922 0x1b0a048c04d097a 0x1440bf865d1012) (w 0x1d5c07f8f0a812b 0x87408280950ede 0x9403080e90416 0xcac22f8089039a)))) (q (q (q (w 0x44007804f1462 0x1244015859b0922 0x73c26d40958112 0x864194809d0692) (w 0x25401d803718de 0xac001804d097e 0x128c044805102de 0x440078a31090a)) (q (w 0xa34042404d8922 0x3c2c47c83cf0f4e 0x13425e84190822 0x5bc015862901c6) (w 0x9403080e90112 0x23c02884910022 0xc5441e40258022 0x28c425e84191262))) (q (q (w 0x18a40b7802b0552 0x21c030804f00be 0x1244008800f004a 0x2cfc049404d80a2) (w 0x216499845908b6 0x19340d8851118b5 0x16ec4d0808502c2 0x18402f80e90c52)) (q (w 0x440078025010e 0x21619580510922 0x31bc10c8db10a6d 0x117c5188085006e) (w 0x1440b7802b0006 0x442488025001e 0x118c6a8886a806f 0x16ec1e8807f04be))))) (q (q (q (q (w 0xd7c4a8805f01d2 0x23f425f831711ce 0x6c427984f70006 0x12f420c8931062a) (w 0xac314804d006e 0x94043806102de 0x442488051001e 0x80c2ca82bb084a)) (q (w 0xf3c0d8831907fe 0x239c4988951062a 0x13401b84bd0832 0x18a40b7802b0006) (w 0x21c030804f00be 0x1244008800f004a 0x324c3ce400380a2 0xe00180e2806f))) (q (q (w 0x1ec185403b8076 0x25c01d8dc118de 0x12440078ecf097e 0x9600180250022) (w 0xac01284cb0121 0x3c028816f009e 0x38c00180110922 0x5da001c011011e)) (q (w 0x127a007c7490e2a 0x18e4387401191b6 0x2bf423386f70e0a 0x2840078011199e) (w 0x5a44e3806b0146 0x157c0b380e301a2 0xf92007c0af199a 0x1ac05140258006)))) (q (q (q (w 0xae0b3816901a2 0x181201dc00314bd 0x19dc0b5842d00f2 0xbfc5f2820b0c5a) (w 0x1d7438b89e30ece 0x4bc0948ca51b42 0x13605d87d30c62 0x1d9c3a08be50c59)) (q (w 0xce2027cda10eba 0x1ebc1758051892a 0x18605d879d0ea6 0x1a8426881430f2d) (w 0x1340ab824e80f7 0xb74304407f8076 0xeb42d38a2117ca 0x33d438b89e30ece))) (q (q (w 0x1f4c318812f194a 0x11942e88754810b 0x5a40b38011065a 0x1d1c77e8792810f) (w 0x21c3b6875b0f22 0x136403f8085010f 0xcd203fc03b0abe 0xbbc229813f1c1e)) (q (w 0x11746a3834d02ae 0x1a8c1eb812f0d2e 0x157c26c807f0506 0x13c3ad407f81c6) (w 0xd4453a8312809f 0x2ec3a4874d0502 0x198c24a807a810b 0x1842308be5010a)))))) (q (q (q (q (q (w 0x2ec4d08da10022 0x460b4807902ce 0xf0c162818b1e29 0x1e443a386c9075a) (w 0x271c02780110eda 0x157c52f804d02ce 0x3ec4d08603001e 0x3e071800300fe)) (q (w 0x1fc026c0250099 0x3c03f8025010e 0x38c4a58a6c801f 0x351c1a8850b043e) (w 0xc2e0838101f6 0x23cc1c5861a80c3 0xc6c4e2826880f7 0x1dc03d871b1052))) (q (q (w 0x15c074816d1266 0x1ee35181ff025e 0x15410182cd1a59 0x136410e807b0376) (w 0x38c001812f0b82 0x3c141806105de 0x297c3a0400f80fe 0x180202ac003031a)) (q (w 0x2aa41cb8ed902ca 0xac6ed80af062a 0x1b82030c0030376 0x2aa403dc0e9173a) (w 0x3a46ca407f8006 0xd44030874100fe 0x1d9c02a83710ec2 0x10dc530405581c6)))) (q (q (q (w 0xbec46485e705ba 0x169c38b86e11db2 0xd1c68640618ece 0x1da451080611552) (w 0x13643ab876700aa 0x156001800f0abe 0x6342a882650325 0x1ac051812f049e)) (q (w 0x1d0a030c0e301a2 0x454030807f81d2 0x34403580e30146 0x15400787cd0ff2) (w 0x8a43a48f1080c3 0x35642eb89b712fa 0x3a401c4087868e 0x147417087548113))) (q (q (w 0x2241a38087136e 0x1fe403b812f0f9a 0x34403580e30146 0x15403087cd0ff2) (w 0x10640c34055801e 0xf1425c84bb08be 0x3c02a816f0b82 0xc12b40558006)) (q (w 0x18841bd8eb880c3 0x82c1628e7104ea 0x297c3a0887b075a 0x1e411b40878006) (w 0x3a40b5816704ce 0xbfc1058d290e82 0x288437e8aa91db2 0x2ec04387691406))))) (q (q (q (q (w 0xc3b087670eae 0x3c02a805f01c6 0x17741298e88810f 0x1d0c044c1930df6) (w 0x40a047c7f30072 0x17cc14e80e91406 0x1ac07180a3011e 0x21c3e687f901a2)) (q (w 0x21e007805500be 0x12ec243872b1461 0x170401883c50972 0x15402f808702de) (w 0x38a007c003001e 0x347c080402b8056 0x17e2ee86c280ab 0x1d9c4f188c90ed1))) (q (q (w 0x23e001862a810f 0x1b4038824b046d 0xbec0b5816704ce 0xf1c11381b480e3) (w 0x21ec02782fb04ce 0x1d6c3b1842d074e 0x182c3b3874113c6 0x56a048c75d0e2e)) (q (w 0x1f3416482c70086 0x8b415782b30ff2 0x1e7439287530127 0x10cc1754095825e) (w 0x1e6405f80978cc6 0x3c04a874f0e42 0xec0488095188e 0x1e1c049409d801e)))) (q (q (q (w 0x4bc04e87470e36 0x24601d800f0122 0x68a03dc5dd00f5 0xb640aa80938102) (w 0x1ec3b480870b4e 0xbec13f820f0d86 0x1d044f1876310f6 0x2763ae87170ece)) (q (w 0x3c01d81e10e9d 0x3a400d80888147 0x1c9c3cf822a8113 0x2ce16482cd0eaa) (w 0x223c00d82e50ea9 0x1dc03c80890166 0x25405187f90f9a 0x24401d809d025e))) (q (q (w 0xed4402401b801e 0x3c0d940898426 0x105a007c0030036 0x3c140a580d1071a) (w 0x246071852f097e 0x2560c187870e36 0x15c04ec0e90c75 0x11740e8834d012a)) (q (w 0x1f4c1eb8a3903fe 0x25600d81830506 0x2040ae831f129d 0x7fc0e884c30d22) (w 0x169c1ab813f02aa 0x1b0c37085dd0ed2 0xf5c3ae87170ece 0x7fc0e880908147)))))))) (q (q (q (q (q (q (w 0xf5c22e83630cfa 0x28c2e3812f1472 0x5fc0bd800f012a 0x18ea048c4d90036) (w 0x5ec0bf80a3025e 0x254048805701d2 0x3e00d84d9001e 0x18c43e6802b00fd)) (q (w 0x24cc060401b8eae 0x7fc039805701d2 0x1d5c318871909b2 0x1f32007c00f0036) (w 0x3c030401b812e 0x134c26a856a801f 0x1ce00181b28057 0x2463208c030da9))) (q (q (w 0x2561cd8475093d 0x25e4a6887b0ea9 0x83c03b80790455 0x372051c4dd02d6) (w 0x3a41d940b381d2 0x2fe2ee86ba817b 0x1b12060cb4b0b85 0x29243da40cd8bba)) (q (w 0x8b42e440dd9762 0x3be3b387530e1e 0x242a07cc0e90145 0x13d207dc4d309aa) (w 0x2545f28309085a 0x4160eb82ac81ff 0x48416581b91d11 0x426072816a820f)))) (q (q (q (w 0x4560b5843b02cd 0x45407280df02e5 0x1ac44d80e2822b 0x92405384ce8277) (w 0x172447787490e2a 0xbec62b8121020e 0x3a46a94155868e 0x3c2437f41578e86)) (q (w 0xc7c253415b8eae 0x1d46db863502da 0x2c8c44e86c50422 0x1dbc38c80e90732) (w 0x5ee668875a82ef 0x29d400683130d41 0xd4405d80010286 0x1d843a081f11b42))) (q (q (w 0xc38b87670eb6 0x61e00188d68287 0x3bdc0c3800503d5 0x1e2a002c00f0782) (w 0x143e9818795de 0x1600783c11dee 0x143a38ca50021 0x3c1e08ef70286)) (q (w 0x3bda002c55f0c06 0x6a0a1c00f0782 0x3a64083819b0e0a 0x2bc0bd80a101de) (w 0x7b4337401b84ba 0x21ec1d68a9d04ce 0x1d844f1875f009e 0x9743ae87170ece))))) (q (q (q (q (w 0x6e00d8141001e 0x4612e812f0021 0x1e1c3c889c70c71 0x6c00887d30e36) (w 0x157c30180050286 0x149453a84b2800b 0x1f343fc80130a56 0x46292895906da)) (q (w 0x38a00dc22d0ac1 0x1d7402a404f981a 0x157202ac75b0e2e 0x1e9c3e787f90026) (w 0x762050c79d0e4a 0x2842e3842319e6 0x70a002c00f000a 0x3841eb8937063a))) (q (q (w 0x1e243fc87cd00f2 0x1438d87870f22 0x712002c055001e 0x33cc5248be5085a) (w 0x183a02ac0fb074e 0x9f436b40a18486 0xc00083af037e 0x18446e6860e81df)) (q (w 0x169c166894d1442 0x1d6c38d87910f26 0x279409784348287 0x1ef40bdc2cd0f7a) (w 0x10cc254418b8ece 0x11941e38927085a 0x1d743b485a7031b 0x1e7c08f41ad8a3a)))) (q (q (q (w 0x6c62d3873c823f 0x129c31a41b5823e 0x62c0da81ac8377 0x157c28e80050286) (w 0x10cc28685e68287 0x13e42d387d9085a 0x1d9c3b187690ebe 0x1ef20c5c75d0e2e)) (q (w 0x11944b2411f823e 0x62c08f81b10f6a 0x47e0028143001e 0xbec1f682930919) (w 0x13e4166889110e6 0x1e343c985a70fb2 0x1d6c38d87910f12 0x140078143023e))) (q (q (w 0x50e33580fe823f 0x10b42358153093d 0x21c2f382dd0a42 0x8cc12e828d075a) (w 0x7042c480ad0286 0x7c42d385871442 0x1d9c3b087690ebe 0x1ea2043c75d0e2e)) (q (w 0x1d52077c0e301de 0x21c3de80ef0036 0x6e0078005023e 0x3be0eb85450a4d) (w 0x47c043817b0035 0x2820a1c00f000a 0x26b417d84750526 0x28638f82cd129a)))))) (q (q (q (q (w 0x38c00183af1569 0x193a0bdc94d0416 0x1d2c3a487150382 0xa341498ab3048e) (w 0xbec050847508e2 0x5ec2d382cd135a 0x21c2af801b0286 0x6e0078005023e)) (q (w 0x2863db844319e5 0x203429e88f7091d 0x1e9c3d787b51132 0x14520a1c79d0e4a) (w 0x7020bdc7ab0e3e 0x1bc3d18cc70982 0x11d423881f902f6 0x169c51089ad0c1e))) (q (q (w 0x284166894d0286 0x1400780870036 0xfa4327401b823e 0x28840e08ab313d2) (w 0x169c166858710e6 0x1e1c3c887890f26 0x19843c5875b0e36 0x3c002811f0036)) (q (w 0x12d4102896a800b 0x33c38784870b06 0x754397834b0006 0x154443e85570a66) (w 0x3124295401b8782 0x1ac460b82a50a4e 0xb1c164863d0d4e 0x8a409784ce810f)))) (q (q (q (w 0x1c943ce85890462 0x75c0fc85268143 0x1a7c5a18504823f 0x95408f863d01c6) (w 0x21c17e820b0142 0x13042af87250f3a 0x1ef400d87a70f5e 0x21c17d40a18ece)) (q (w 0x1ebc05081438982 0x1e74002855f0036 0x1d9c00787a70e4a 0x36428c401b8f7a) (w 0x18d40c886f30daa 0x15b41cc84b90b16 0x1c3c24386230a76 0xb2c16382c905e2))) (q (q (w 0x1d9c392879d058a 0x23ec37940a18006 0xbf410986d50bba 0x2f62050c7670142) (w 0x160c0c886210b1e 0x1b5438785dd090e 0xbec13f8943058a 0x572050c7670142)) (w 0x5a42958013008a 0x8c415382a502ce 0x18f40d186b1182e 0x6cc2c70592)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8486502173637977514081),(1,223),(2,9150593969138768027680),(4,131956496031856),(7,16644890810),(8,37480832960665056520396832),(13,614091104128927705509904523296),(17,1058469619772547207),(18,1499250),(20,1058448728514551943),(21,7584129072),(22,12282290311),(23,284758249259498832057036365873),(24,10469916705),(25,824246703007891591),(27,16643825752),(28,123707273224246),(29,1892535),(30,74961887160650264221007992),(31,284756435760161001064487976986),(35,58830448975883),(37,3763311450115121733642),(38,74962293155659115598708763),(39,96768432914471),(40,2170465444918468432320408863301642),(41,1116995523670302840),(42,37481165029084381049528352),(43,12214255649),(44,284758249259498832056902098966),(45,4464621020979015458849),(46,10201727009),(47,9335065913478040993808),(48,1892466),(49,68007981018575742337949837),(51,1382809556954945009567326466928780366997454882),(52,72544183289034427643879536),(55,4612231017211802509372),(56,282269976141709984769247461393),(57,16107044897),(61,626465668818597625884127477815),(62,129207717257351),(63,12214337559),(64,1824024376250146892),(65,1035951065503367190),(66,4746534482819037198918998869409798),(67,168799994745476686947124851222146577817634),(68,4464621025926280642577),(69,102262299656256),(70,8302025743846790660240),(71,246),(72,74961702850825615122374672),(73,36573695793019426213036066),(74,68725986926624),(75,76169041795535761282826272),(78,4243043903368260231194),(80,626472621581091094786059280416),(81,279804674422328780055678025750),(82,126458870415393),(87,12483526683),(88,702645112874147868),(89,544998782736539703),(90,594280740356571436511614664736),(91,9335065933273478987933),(92,563012080190840849),(93,262155),(94,292766415130648608),(95,9335065896985366331408),(96,42041865949029508039382608112559521824),(97,9335174032859346968690),(98,10133700634),(99,1013409975340630038),(101,68007981018575742270840969),(102,1139534411051040784),(103,35738087669789),(107,616568496471582116971853340704),(108,168799994745464305431037877496514831728672),(109,155186373676227891746793393486143007309830),(110,1117024655493529632),(113,174),(117,252569993225991004634422280226),(119,563008783870550061),(120,563013182924087399),(121,842273196212314227),(122,31133529640759300926390278),(123,58830449238027),(124,34155844045694431159140384),(125,7584129121),(127,15053106180627580592160),(128,4243201550248153727008),(129,123707272380444),(130,481918149437308973),(131,292766415063351325),(132,30238717362183),(133,1013431976445845649),(134,481939038346002443),(136,1139543211910078497),(138,15089702394911279808522),(140,139103053250593),(142,15089684368967763992590),(143,481939040158228525),(146,9335043359739870445593),(149,68727597703200),(152,129205166071840),(153,126453501706273),(156,135255434215559),(157,12282363919),(158,68727194738717),(159,68727597850722),(161,1382809556954945019471753549363510932488339488),(162,16712130674),(163,1747451637511462984),(165,63228496027733),(166,6510280781),(167,1008908583326973984),(168,1080963973643501594),(169,58830449418317),(170,5111781294601472424994514294759456),(171,1116992773347082290),(172,842273747042017394),(173,837755296893296672),(174,1823976541990764550),(184,10470228001),(185,1841990940500246534),(187,37388837769783452602147443464020090932),(188,1841990941439803402),(190,1035911483084775446),(194,1117024664017092662),(195,1053965465825312794),(196,614090803299384809710833836064),(198,309521584107537497797025341472),(201,100065222246415),(203,4611978784842451255321),(208,842266593169178656),(209,1819509228529090594),(212,161631833481222),(213,8855473039376483287072),(217,131956294418465),(219,247617327592100498460278669318),(220,2213875032562933694490),(221,30225322440377799255744518),(222,15503515783),(223,1085463728604979335),(224,544999333499256905),(225,299616249814125620708295983110),(228,39881586242154793436902133908132724768),(230,1884195),(237,1342104577746755594),(238,32038157726939636452900870),(239,12550758539),(243,215507903242246),(244,1035907085978050586),(248,8634112156672665083962),(249,3948044616424371601414),(251,247617327702695386263278845981),(254,68727060889677),(255,19),(258,136349106503695),(260,3911160132179417456655),(262,563013182521360466),(266,30225506907821285801476112),(267,1139534414273028249),(272,9298276037809067155484),(281,11289668611578937106450),(282,74962256289212361784475745),(283,34456525915544701768908806),(284,9187564039927510597789),(285,102816619585650),(287,102816350888050),(289,33853944816841031007215650),(290,100067571810419),(291,8634112154473641828406),(294,16443138163),(295,1053942376080605210),(296,9150666053128802877545),(301,508960090112991264),(304,30225064149926471671037958),(305,307045703955184262902748815392),(312,9298194904293412003882),(319,62126769504273),(320,1747451636638908488),(321,123157785034785),(327,309519770349819128640803627040),(331,1135009369000697888),(332,74957828291419568188260376),(334,1135009372893577248),(335,1013424273085743137),(336,128655344140454),(341,34760307036575336273035270),(359,517946396297633818),(362,102265050890273),(369,9187491977932741435480),(370,5755947167478973341756),(371,307039355139028688265558638620),(375,138553498501153),(377,7718363191),(384,102815814008966),(385,9335156013512968044752),(386,747633276029763606),(388,1837523629186318408),(391,34456525929048354161082374),(392,2810212420081918119811535736815624266872799264),(393,1751918947952836614),(400,6912819207),(401,8855473049821910712384),(402,72544035516887714597748794),(403,20771621605576233774097302412889178144),(406,1135043460572577885),(408,76171477301774759091503164),(413,1135033557652955238),(414,41875550224953369056560098454446497824),(415,62129588461665),(416,7711189428955099840526),(417,56631090675787),(418,9150666053128802992225),(419,138550948626493),(427,8389550187),(428,16174735530),(429,1393959929388077116456099580447658356863565858),(432,1116971878935371791),(434,8486511146749888225313),(435,76171182126785859567484988),(437,8670811972445465002098),(439,2147696665),(440,15705333875),(442,135804921208946),(444,1139547610090455154),(445,139104664330354),(446,68727194492954),(447,2398342472750273396761),(449,1117028512710443123),(450,136905641074802),(451,563013179299782682),(452,76473671845176427259707506),(456,247617327739696971796871118875),(463,4612203994514123972650),(466,119305132736616),(470,544971293066715168),(471,8191178623677325320289),(473,2398342472750273396758),(475,8855274910680901091346),(476,594266229594006014790428229686),(478,66527366488119),(480,15436898419),(483,68725986951200),(486,136355885293683),(489,10402324512),(496,4612122903329330429978),(497,76171477301746171789574232),(504,8855491060922825105507),(507,14564352146),(508,16711925874),(509,9335174026811630264434),(510,1085495068377948360),(512,309521583996802982460778840098),(513,842273746773524594),(514,8855473044873772990544),(515,222653386547206),(519,10403111055),(520,126456051728466),(535,1116992771199336474),(543,136903761952921),(544,131948912320545),(547,2140020494574620327942),(548,17780513779430055561194009236412186634),(549,15033630753),(550,9335169523761758806131),(565,299613227610234533879222730786),(567,837755296960430113),(569,15052993577442286829597),(571,68725986779168),(572,563003285104230429),(580,139104932790386),(582,309521584107542003044846043170),(586,1751930493898776586),(595,1751932692922064902),(597,2515318406800869481699318296150048),(598,1187975),(611,194621209395299),(614,9298276030114566692978),(615,2170465433734650055643345528766482),(625,9298239943588489093232),(626,1837523630058840140),(627,1837530777085706321),(629,68727060914218),(632,132506655146159),(639,9335169525961721348211),(641,36271648864101102147436578),(642,13282196226605725794342),(644,9150593966938469621810),(647,2028401910403553447764710110994438),(649,20771520163813724641532518704686972934),(651,846779546498056307),(652,14351832620417891352593),(653,76171182108771461058199608),(655,33853612532238480413310992),(662,623996742056138889702935494706),(664,846779544618713202),(677,13429734148749316948012),(678,1135035759427666013),(679,20771641865699893555423531057457561634),(681,20771621605576233774097302412956287008),(682,299611716231545031966631133207),(683,9335169526510873321587),(684,842273747041992818),(686,4243215062696907259910),(688,66524816007218),(691,36574175444400737622622240),(697,1139513520599122034),(703,1080966175620202557),(704,7718363224),(705,1139534415279661201),(709,1139534414742790297),(712,1139543211977146528),(713,1139547610090717298),(715,131956831551552),(716,7181492304),(718,128650109009984),(719,1053968764359934002),(721,8634112118189757825074),(729,9335110970919087186035),(732,13724936103172250435636),(734,128650578493466),(735,101709188038688),(736,132506050494497),(737,76472675203001665288863776),(739,942181),(740,35738087735325),(742,74961592165871318744317985),(745,124257364795506),(746,1035891143394983978),(748,74960116079530312219459616),(750,139103321661585),(751,563016481593163832),(758,76473745681697816966865112),(762,134698563764284),(763,517973337956999210),(764,1053942375611023402),(765,5111746613537520787886677141176338),(766,4464630041924447559718),(767,9298239945236414136352),(771,70730646769448624687939643),(773,8855446063957603205152),(778,1751918948556816390),(780,100065222066202),(782,1121520016837492759),(790,2454419179368964552395970591326231),(791,563016481592983602),(792,12482773019),(794,1747451634491162658),(795,282280554353321082217820340242),(797,34759015656392787813941270),(798,1842027226665943074),(802,1769969632628015138),(803,33853944816841031007174690),(804,1805998429646979106),(805,1908878),(811,132502560841867),(812,3689610052110553276426),(815,3350827),(816,8634112177563386011744),(822,9298276032309361516649),(825,102258876801056),(826,2454419179368964552395970591326234),(829,517972787932028935),(830,7718191139),(831,128108339191878),(837,3285347),(838,3285353),(849,136354475212833),(852,6912884791),(853,540489685282684999),(857,5503533126),(858,123616834470152191827386402),(994,6980165667),(995,131947905556544),(997,74962256289213461228847200),(998,3959685142),(1001,123157785346075),(1004,544999334170386520),(1005,126456320278555),(1013,307042076882518954942866489378),(1017,3959873568),(1020,3959685134),(1023,15033565217),(1024,66526963695648),(1029,1139544862318362829),(1030,8295815047059457006203898740097056),(1031,725165861937872960),(1032,1139543212648366288),(1034,1139543212648317130),(1036,1139513522008596634),(1037,11812323463),(1039,102814874558598),(1040,139103322218696),(1043,1117015865104736310),(1044,1117015865104793657),(1045,9187491980680044454033),(1048,9298275985029757026320),(1053,1139547611097522392),(1058,562985690770702365),(1059,8486340029205837258813),(1063,544997684231585830),(1064,123155772080155),(1065,842269899086766219),(1069,36574286196933771584348221),(1073,1135039612953886896),(1077,1117021357562339383),(1080,6241755206),(1081,563016481593065532),(1083,129207784136843),(1084,129207784038539),(1085,544971292731113504),(1086,1139543212648317098),(1089,1139544862318485724),(1091,16712130787),(1094,1392782),(1095,517946946456313882),(1096,37783396497502685851615297),(1100,563012083009683516),(1102,563012083009585200),(1105,626470204061668936626499461265),(1106,136904298930380),(1109,1053968764360220736),(1124,563016481593032760),(1130,68725986992208),(1135,30226207992195121533763590),(1143,32437740740630),(1148,6912933910),(1149,3959685145),(1151,544997684231815238),(1156,2147663889),(1158,130306356682952),(1171,68725987016736),(1175,563012083009781857),(1176,5906153527),(1179,6912933970),(1180,1053921485226065969),(1183,3691249690),(1184,7718240278),(1186,7718125594),(1187,3691249678),(1190,562985691509030944),(1192,5906251831),(1194,7181402194),(1196,6174621755),(1198,544997684231667760),(1203,63229100089394),(1210,3758546994),(1215,114906549289064),(1217,4612231016111619711064),(1224,1053965464550211610),(1227,9187586568370404130969),(1230,30226244881179669325602834),(1232,1916963),(1236,16711925943),(1241,7785570402),(1242,1103448436743397464),(1243,63225945612343),(1244,7248633891),(1248,9335174030110903509197),(1249,562985691509096480),(1257,563012083009732650),(1264,7584178193),(1265,1116994974383554617),(1266,1135043453593067613),(1267,3691249693),(1268,58830449516621),(1275,15089999657227778498594),(1276,6973711533054597242934),(1281,8389484573),(1284,96768767647759),(1285,8892344075504718160017),(1286,1013431975707648145),(1293,9596829722),(1295,3652689537965578338310),(1296,563016478237302816),(1297,16711999710),(1300,563000535318700064),(1308,7718273050),(1309,292766414929133593),(1311,9150666047623862616096),(1313,1139544860908806301),(1316,62128917282848),(1317,1085463728873414798),(1324,8892344075503913009312),(1333,6912868366),(1334,1108013067185963183),(1338,4966318099),(1342,1139543212715114672),(1343,122106119917491674992246818),(1350,5906186247),(1353,112434676561689027271131220),(1354,4612231017211802509404),(1358,63229100089386),(1364,1085491220153868441),(1365,2147721230),(1374,129204025663563),(1375,517946396499173414),(1384,15772115115),(1385,62128917135374),(1388,6912819214),(1390,563012082338103325),(1400,15435620416),(1415,1139544862251368636),(1418,9113745542284175786150),(1421,1013431976714305625),(1424,96218677125255),(1429,128653330300961),(1432,544997684567400496),(1437,8892344075504718643412),(1439,7181402138),(1440,132505379938449),(1444,517972787932479526),(1448,131955691233424),(1449,138554169589835),(1454,7674638256168789745799),(1456,1135044011470176432),(1459,1080963972637270070),(1461,96768767614991),(1464,138553901154375),(1470,85772310077578),(1481,9150404784419448447030),(1482,544999334170386488),(1483,500184299868763656465291255862),(1493,30225137972937062495830022),(1505,102265050628110),(1507,12215058455),(1509,3758546982),(1514,128658296143886),(1515,1035911484024561697),(1522,66526963638304),(1527,1058442681200550027),(1532,9187586568371209437337),(1535,53330676514872),(1537,1013431972486389905),(1547,112434676557185976996626482),(1548,1121530463808848025),(1553,1013431976714248337),(1557,9187491980683265704093),(1559,116010960470195),(1562,1139543212648169648),(1563,32439284269081),(1569,1053944579668443311),(1574,1085491219483164848),(1576,7718363158),(1585,11812520078),(1586,11811479567),(1589,68727262158908),(1602,9150404794861318774800),(1604,131951865233435),(1605,14832722058),(1614,53331481591834),(1618,102266795638811),(1625,9298240005718076661856),(1633,282280554095039643588458012690),(1634,63228495749175),(1635,72539681625894416395173932),(1637,1135035756072149085),(1638,15033663521),(1639,85768417288256),(1642,32437740740622),(1643,74962256289192566078259256),(1645,1135009369000509454),(1650,131953946189936),(1654,9335137998015013798062),(1657,62128917250080),(1658,138550948364315),(1660,544997684231733304),(1661,1117024661197946937),(1668,136349911810081),(1672,4612231016111888195632),(1678,842273747645841542),(1679,1117015865373171770),(1681,544999334170386529),(1685,563012083009536042),(1687,9297996768450533654542),(1692,62129319976974),(1693,136351656902713),(1696,85771571175457),(1699,128657893703713),(1701,138548935098401),(1702,1053921483816124432),(1714,132502896361607),(1719,15503589546),(1730,11812552846),(1741,508942496047562769),(1744,6510190624),(1761,15772115086),(1769,10469507099),(1771,1134973634403524672),(1774,1974449),(1775,11812519951),(1776,16712081616),(1779,3689722655297256046607),(1780,11812552870),(1781,15637807274),(1784,9150638968851158327395),(1785,136355146301515),(1786,129207784398986),(1789,1515690),(1794,96768433021074),(1795,11409866894),(1797,16174686353),(1804,129205166981262),(1809,129758144512209),(1811,1450129),(1812,1892519),(1813,1499303),(1819,14832722075),(1820,103908211294240),(1824,63225878470694),(1827,63225878478903),(1831,1135039063265132731),(1837,1058448721131798560),(1839,5903665253400881897533),(1841,563013732679901244),(1847,74055450753084659509764157),(1849,7248633898),(1856,563016481593196636),(1857,9335137998013403193519),(1858,247614607029336973683879657478),(1861,131953878499355),(1863,129205167079578),(1864,11409866767),(1868,517946396431958042),(1869,132506654728362),(1877,62129655324743),(1879,8117288054694178029595),(1887,9731956871),(1888,10470162465),(1893,544997684231471129),(1894,292766964819165209),(1895,129207784399023),(1898,68723839295538),(1900,9150422813657874776121),(1904,9866182799),(1907,9298240005718076555306),(1915,139104396075234),(1918,4612230989720387510304),(1919,102264245583904),(1923,126456051843095),(1927,960679253107081232129213087776),(1928,3911160132179753000970),(1933,1139514622124163105),(1939,1080992565644361782),(1941,9150639002935414358048),(1943,544998784414605415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef400d80a10f69 0x2aa4375401b800a 0x188a050c0030e0e 0x5ee0f185511916) (w 0xbf41058e231869 0x20540bd82c50aa2 0x3c1e08ced10fa 0x574036816882f7)) (q (w 0x146406a80d30a1e 0x34e0d186350a3e 0x35636b84190215 0x1bd414a80d305fd) (w 0xd1c16382c91552 0x1c9c3cf87690abe 0x10c788418b8006 0x2aa43888d2f019e))) (q (q (w 0xbf414982950dea 0x1e7c3b4818b05f6 0x6c28e817b0006 0x1d45e1417b800a) (w 0x1b0c0d6c0031552 0x242428f41b18bba 0xb5c621874101d2 0x1c5c3ae855f0dfa)) (q (w 0x3b6417f81f50416 0xb9c1258266836b 0x504621874101d2 0x82c38b875d036a) (w 0x6c476c82ff03ea 0x310c071414181c6 0xbec17e89e30416 0x5060bd80050282)))) (q (q (q (w 0x6a42f1801911f1 0x130418e8b4909be 0x1ba436d86450ca6 0x1aea00cc0a10dda) (w 0x2aa40d6c5dd035a 0xc00780190363 0xb2c002828d052a 0x1b6200cc2c9058e)) (q (w 0x6d637b870501a6 0x391c0da8c430071 0x6c417f820b0abe 0xc50541b18006) (w 0x640d880e2836b 0x1416582c70592 0x660a0817b0036 0x4842e48231099d))) (q (q (w 0x2c437686e90db6 0x6c617d82950526 0x6b40678a0919a9 0xbf40d880e30416) (w 0xe41058c42835b 0xeb40d680e3000a 0x140a0801905fa 0x17ea00cc17b0036)) (q (w 0x1c4409085c90462 0xa4c14a86f51552 0x643b4818b05f6 0xc00d800502f6) (w 0x15bc0fd87ea8033 0x13e414982f11662 0x14ec27385688283 0x16ac2d4863d0c3e))))) (q (q (q (q (w 0xbfc66b820f0b4a 0x1c5c3ae82c50282 0x6c00c876309f2 0x5ee28e800f0ebe) (w 0xbf476c821300bd 0x15045d5405f85f6 0xa3414982f11662 0x62e02f87170eba)) (q (w 0x1914329807b0351 0x9fc10785ab0d86 0x740c582ff19ae 0x1d840f885fd064a) (w 0x1d7c3b1805f02f6 0x6c002875d0e2e 0x1baa03dc00f0032 0x1bbc37486db0282))) (q (q (w 0x63c05b417b852a 0xc383818b8b66 0x1bdc38281408353 0x5ec0d4818b0afe) (w 0x4920bdc0030a3a 0x49638386eb090e 0x6a62bf8ecb0db1 0x1c843cc80d30ddd)) (q (w 0x18842d28b95035b 0xb1409281a9090e 0xbfc16482c70596 0x15fc13f80be824b) (w 0x63c58d85c28353 0x5ec09281a9090e 0x3352092c0030596 0x25fa0bdc0cf0412)))) (q (q (q (w 0x113425c81b18a76 0x2c424385830322 0x84c10786b902f6 0x1bbc37486eb09f2) (w 0x71600182950526 0x2fe3858213017d 0x10c009823103b9 0x33542e4819b03da)) (q (w 0x2fa0e7c0cf11de 0xbf40e281cf0316 0x6c28e812505f6 0x1ec002800f0032) (w 0x2044da41258006 0x121c29d853f0c4e 0x1bac0588b310346 0x1bb437786e90db6))) (q (q (w 0x23fc00e81e68163 0x13042fe818b8c8a 0x211c38486f70e0a 0x74614681c58afe) (w 0x7662ee812f03d1 0x78674584051471 0xe6420c81d912ba 0x121c0c7858b096e)) (q (w 0xa5417880b103a2 0xb2416382cb058a 0x64445140b18006 0x6c431341d18d9a) (w 0x2e5420c85a5096a 0x9fc0e884f919f2 0x391c0e28487035a 0xb2416382cb058a)))))) (q (q (q (q (q (w 0x6b600180b105fe 0x76420c8cf903c1 0x63c2c584b70732 0x2c40d681a9090e) (w 0x62a058c0030596 0x1bac26085fd023e 0x1bb437786e90db6 0x6942fe87948317)) (q (w 0x38c10083b7099e 0x66c0ea806b0462 0x33c66a85c9039e 0xbec14980bf0242) (w 0x11320d4c2fd0416 0x162c25b843d121a 0x6a4243818f042e 0xeb414982950316))) (q (q (w 0x49405882fb05fa 0x6400d800500f6 0x35203dc003001e 0xd1c0a0851b04fe) (w 0x1edc393879f0f52 0x882058c0030a3a 0x73c37a86d71806 0xbec17e82950426)) (q (w 0x6c002851d0162 0x1ec3db8769001e 0x2eaa058c0030032 0x74393879f051a) (w 0x3563b482c9058e 0x4960a9853f0ad1 0x1ad41f7832f0611 0x35417f851b172a)))) (q (q (q (w 0x1c9c3cf8769058e 0x1ec426088ff0bfa 0x2eaa06ac7b70f52 0xbf41d68293041e) (w 0x7409280d505f6 0x1ec426085fd11fe 0x1c9c3db866d0162 0x3c03d87a90f3e)) (q (w 0x34a00cc0190036 0xb3409782b103da 0x2aa43798a3b129a 0x1d9c4a681cf0e1e) (w 0xc2af879d0e4a 0x3a041b183928037 0x1b0c1cc853b00ea 0x11ac085857b0aee))) (q (q (w 0x82c20c843109ee 0x23242f3834705ba 0x3b6437082fb05fe 0x28842d380050c06) (w 0x3c3af87170032 0x11ec121401d8006 0x1bf417e88730c1e 0x1c5c00e8aa9068e)) (q (w 0x28842d3855f0c06 0x64002851d0036 0x13dc3e2401d8006 0xdb405085770c8e) (w 0x73c14a853b03f2 0x270c439860f0416 0x288400e82cd129a 0x64007801b0b4e))))) (q (q (q (q (w 0x6e28e80050abe 0x34a00ec0031551 0xb3c14c407b8522 0x554387825d0242) (w 0x47c03d86f31552 0xb344a684c105f6 0x1c943d387670f5e 0x180c002800f0f3a)) (q (w 0xc00d855f0032 0x183c2a2864880f7 0x2aa411983470cce 0x1d743018ed9051a) (w 0x3a02058c0030e2e 0xf9c235854313d2 0xbec46485e705ba 0x28842c480ad0162))) (q (q (w 0x1d7c3b081f10b0e 0xc22056c5a70e2e 0x130431e81c10296 0x2c637686db0dd6) (w 0xe92069c71f0c8d 0xc2be84b509ee 0x335453580a081ab 0xe6400781550276)) (q (w 0x2c406980d51552 0x14ec26a836d03f2 0xa4c14a845f0c1e 0x253417d88730416) (w 0xb342d3855f0c06 0x1400d807b015a 0x6e0018019001e 0x3aba03dc8fb0ecd)))) (q (q (q (w 0x28a403182af08be 0xa6407680c90452 0x2fbc005807b0de6 0x8843a981910046) (w 0x180c28e81cf051e 0x2e436a80e30f3a 0x83c16682fb0416 0x8e3da8767129a)) (q (w 0xc2427d8eab09bd 0x398c40689e90b5a 0x1ebc29e84c11132 0x1ed4166894d0046) (w 0x1e7439287a70ece 0x151c2a480928047 0x1f6427c88911442 0x1d7438b875f0ec6))) (q (q (w 0x2042f240638b4e 0x1e8c38e85630346 0x191a03dc1f909aa 0xfb424640938e42) (w 0x24c27c87d90f8a 0xdb417d829300f6 0xb3430781f910e6 0x1ee4a680230b4e)) (q (w 0x161c0e083e9198d 0x1ec29e87a30982 0xa4c307836d03f2 0x169c4a682fb10e6) (w 0x140118063059a 0x1600c800f0036 0x1544311845f12b1 0xac200cc8150696))))))) (q (q (q (q (q (q (w 0x75400c82c50c62 0x143ab83c110fa 0x8a42674019801e 0x6e0b382af014e) (w 0x1752011c8ab0b39 0x1d5c01180110a46 0x1dcc00788ab0abe 0x46002877b0032)) (q (w 0x1de43ba80550ed9 0x147400780110ee2 0x3c5784019800a 0x377c0b44023800a) (w 0x213c31881a50416 0x1de43ba8b310046 0x1400780110ee2 0x256419582aa8047))) (q (q (w 0x188c22f882108b2 0x14ec3bd876f0e32 0xac40ea853480c7 0x5a40098063058a) (w 0x8c29d863102ce 0x143ab83c10032 0x2bc41914019801e 0x1de400880191156)) (q (w 0x632008c00f000a 0x1de400885a70ede 0x662af851d000a 0x1bfc554836f0dc5) (w 0x18c40018757027a 0x1400880190eda 0x1dc469187748033 0x1de400885a7001e)))) (q (q (q (w 0x32c77f4023800a 0x1bfc4078113022e 0x3443b68757027a 0x59c07e86e302ce) (w 0x106414280230c62 0x643ba87d9172a 0x1de400885a70ee2 0x4fa00cc00f000a)) (q (w 0x1de400880191156 0x12aa002c00f000a 0x132008ce8b1a3e 0x292200cc493000a) (w 0x42011c3a70722 0x1d9c3ae84930032 0x4600780050ebe 0x1d9c5548ed90181))) (q (q (w 0x188200cc003090e 0x17c16286231cde 0x1d6c24380191d16 0x3c3b3875f0022) (w 0x460978cf5015e 0x440028025085d 0x32745f28e848033 0xc7403b8747104e)) (q (w 0x3c1c3a487150bba 0x4c5e3893f0c32 0x14012816702d2 0x14012404d801e) (w 0x44026801880bf 0x662ee8d3a8023 0x46008805f0539 0x13677b867f1021))))) (q (q (q (q (w 0x17c3a981b905f5 0x443b382cd025e 0x4b40d3823680c7 0x278c49f8bcb12ea) (w 0x14007875f0e82 0xac40708cc280f7 0x32943a48167055e 0x1ec16680971dfa)) (q (w 0x140318a2100be 0x99a008c0110c06 0x1354307405f8c6e 0x2ac31b406389ae) (w 0x1ee17d826705ba 0x1fa049c45f0be9 0x443ab87cd004a 0x1f1c4004005800a))) (q (q (w 0x314407381c28023 0x1fe2c0831d03fe 0x1c6c351800f014a 0x25e00281830f0e) (w 0x2860af8c510fb5 0xa7c1f681630681 0x28e462881ff0b02 0x171c39287a7063a)) (q (w 0x2b66018bd68157 0x25c0ba81330e0e 0x1fc001800f000a 0x28405585c7039a) (w 0x25e0078005012e 0x1e2c035835115b1 0x13618e804d0136 0x16641bd88831a8d)))) (q (q (q (w 0xd402683991682 0x112c0b78111043e 0x2af430940358ffe 0x109c46f404d88b6) (w 0x58c03c807711f2 0x267204dc45d15b2 0x113c49b8417084e 0x7fc23684690136)) (q (w 0x1344c840a1863a 0xb3415881d50142 0x1e1c38d803505de 0x20454940358306) (w 0x116422d83d1069a 0x13634586ad0d22 0x21c404d80810685 0x13618e8691009a))) (q (q (w 0x2cfc1a888710135 0x20402d40af863a 0xb3405081fd0802 0x2bc2638691009a) (w 0xd43c684f911fe 0x60c3c3871b063a 0x237c00a884e806b 0x102c213840902da)) (q (w 0x29404b803480b7 0x1f4c351875b001e 0x4ca01ac0050306 0x25c018800f015a) (w 0x2060018035000a 0x25c018817f0121 0x2460018005006a 0xc7456c8455082d)))))) (q (q (q (q (q (w 0x14040815f02c2 0x39c06d8a6a815b 0x2bc47c835302c6 0xdc058c3d9039a) (w 0x117c20c845908b6 0x17041e281b50976 0xde001803102de 0xe6467c82f70add)) (q (w 0x121c05b84b90832 0x2e600184f902de 0x1f14057804d098d 0x2dc447f879f009b) (w 0xc403984f90172 0x2b401b81b2815f 0x25c01a80810122 0x2e6001800f000a))) (q (q (w 0x7f41a9805b0161 0x116c22c84f90f8a 0x2b401b80af00b7 0x25c01a80810122) (w 0x28405c800f000a 0xd40568037015e 0x2e427c87c5012e 0x3c00280810122)) (q (w 0x135442d80628183 0x2bc05c80c109ae 0x20404880ad006e 0x3c0028097006a) (w 0x20652580e2806b 0x53449b80b10135 0x1c64318842300fe 0x1db400787710ede)))) (q (q (q (w 0x24600280350ef2 0x13e402680a100b5 0x1fc01b87750646 0x1de43b787190c62) (w 0xd457880910ee2 0x288c002c00f000a 0xc51140358006 0x13603c8108806f)) (q (w 0x1d7c62880e70ab9 0x26a202dc75d0e2e 0x25e00280918006 0xa7204dc0c30911) (w 0x3bdc02d812f07c2 0x8c49f40a18782 0x1c5c3b187410c16 0x19f40db40ad8eba))) (q (q (w 0x251405a841b01c2 0x4bc00985c707ae 0x28405687cd0ff2 0x12050c097006a) (w 0x28600180a107f2 0xd402d812f049d 0x105202dc0a1012e 0x5cc18e80e909ca)) (q (w 0x29d46d080bb009a 0x1d7c3a0876106a2 0xa72056c75d0e2e 0x132c05684770136) (w 0x28402d809b828a 0x53c04b8035000a 0x47c0334035812e 0x1ec202dc4c10286))))) (q (q (q (q (w 0x12a050c797051e 0x16c0e4404b8332 0x1c7c4e9872680b7 0xfe2056c19b033e) (w 0x12c72040af8006 0x5ac0b38041024e 0xe144cb404b81d2 0x5ac00b884e8163)) (q (w 0x77200bc0e5034e 0x37c0cd804303de 0x2e6009888f1d32 0x9aa060c43304b5) (w 0x5a2061c16b16d6 0x12456940cb8172 0x1d7a024c07702d2 0x249c2ff407798a2))) (q (q (w 0x34e06e832d0846 0x3561bc8c2f0b25 0x12d206dc0030975 0xc25b40dd8006) (w 0x3b60018a0c81c3 0x308a07ec0031675 0xc61541098006 0x44e0018c028223)) (q (w 0x8d2000c0030001 0xc41541178006 0x49600185cc823f 0x8e2093c00314b1) (w 0xc1d7413b8006 0x42e001810a827b 0x2da0a0c0030b81 0x106447c40038006)))) (q (q (q (w 0x52e0d780e2816f 0x38a0a6cb2101c5 0x13c4071414f972e 0x58674180e282ab) (w 0x38a0b6cd6501c5 0x29b4071418b9d36 0x6a642980e2833f 0x38a0d6cecf01c5)) (q (w 0xf407140298052 0x14e02980e2807b 0x38a09ec13d01c5 0x30c07141af837e) (w 0x38e1058c628187 0x5bc001811901c1 0x1da42d38cd68007 0x125c04584888363))) (q (q (w 0x19cc07488f90832 0x22e00287710eda 0x1f4c31d41b3806a 0xa0c045818301d2) (w 0x122c1fd408b8366 0x33340458489087e 0x6ce00281b30896 0x6d626b84d10b11)) (q (w 0x6ea03bc0e900ed 0x390449f80150332 0xbf41648015928e 0x6d405e8287005e) (w 0x19cc03b802f845a 0x3b40b840bd8a3a 0xc22288a500ba 0x6cc00280bd01db)))))))) (q (q (q (q (q (q (q (w 0x1d5a0d9c005015e 0x129c06541b7806a 0x7d416380e50c6a 0x6d45ff82ff0766) (w 0x1fcc0db40cb845a 0xbbc09783868377 0x4be0dd81b30506 0x5bc16a811f0b2d)) (q (w 0x6fe002812f0ce6 0x336c67a80b902cd 0x147411681b5051e 0x2e603b81bf0366) (w 0x11bc0bf811f0d85 0x33d404e41c182de 0x27416689b6813b 0x1409781b30382))) (q (q (w 0x1d5a05cc0b9037e 0x2e405741b38382 0x1e407a40b9800a 0x1db43ba8d3901d2) (w 0x2bc00240f58ede 0x1409780ae837f 0x1bd4145837e825f 0x1405e80ae8383)) (q (w 0x70e0d98004817b 0x26da0e2c0bd025e 0xf0477b81c5068e 0x2f40b7813b0172) (w 0x2bc05c8005025e 0x2f600780b9800a 0x463bc80110ed9 0xb24163819901d5)))) (q (q (q (w 0x8b40da82fb157e 0x2f401b80b881d7 0x2f602481148173 0x19ec20386af0b71) (w 0x24fc113895107de 0x259c1eb89b3128e 0x1d7c38b85db0c06 0x45605c876103e2)) (q (w 0x29414184c11989 0x4be05c81bb1a8e 0x1eac3d780550f41 0x16c3d141bb8f16) (w 0x16e11681b50e42 0x189a0e2c3f10f45 0xe4c22f85651c72 0x11240238043167e))) (q (q (w 0x16241f583dd0b4a 0x150429d8a9d0b1a 0x7261a885250a7e 0x11741c983e909cd) (w 0x18f40238043167e 0x15040e482270cb2 0x1c5c54e83510a4a 0x1d840f8875f0eba)) (q (w 0x11e3ab80b90ec6 0x1d8c02380f10ed1 0x11e05c875f0ec2 0x1eaa0e4c22d0b3d) (w 0x28a07cc71f01f2 0x8b40da80e9039a 0x142ed805b0147 0x180c11681b501f2))))) (q (q (q (q (w 0x16e05c80470392 0x1dca07cc19b1539 0x1dc43bd877501e2 0x2e402d80a301e3) (w 0x2e412e8069008e 0x4bc0768004808f 0x278c0d8405b808e 0x4bc12e81b30ece)) (q (w 0x982034c05b008e 0x16bc5a483db034e 0x2bc407780f70b1a 0x1dec3b988ab0c0e) (w 0x6d412e87190ee2 0x47c36740a3845a 0x3be0b78b2b02fe 0x14051809d06ae))) (q (q (w 0x11c034812f00b6 0xdc00780478172 0x70c141400f808e 0x5fc08f86d6808f) (w 0x35202dc16f1a96 0x132a034c00f04ba 0x2e4002806900c2 0x19647394069801e)) (q (w 0x14f44a3893f0082 0x176c2a982dd05b2 0x1d8c3ae8717000a 0x1da405c8761001e) (w 0x106023875700d2 0x2f423883370611 0x33cc524892f012a 0x1dd43b787190082)))) (q (q (q (w 0x1a43b6877b0ee6 0xb4c10a40478172 0x125c44e889905a2 0x2bc449840958932) (w 0x1c640208181012a 0x1dec3b987750ede 0x2e403480470eda 0xb441698502812b)) (q (w 0x27624b84211132 0x24c424d84750d55 0x1f1c49788d5013a 0x1c6400285db0082) (w 0x1db43bd87730eea 0x136405c8069008e 0x1a414b4047812a 0x176c0568310812b))) (q (q (w 0x6e204ec2cd00c6 0x10416682fb1d16 0x3c002809d008e 0x1a40208047012a) (w 0x104007833d0172 0x142ed80b900d2 0x8944ba4095808e 0x32cc3c9835b050e)) (q (w 0x60c38d87870f1a 0x176c02380951a8e 0x3c05c8069000a 0x42c77f40478082) (w 0x11c002844502b6 0x1b8c61b8040812b 0x35c14e4095812a 0x63c089808d08be)))))) (q (q (q (q (q (w 0xc9a04ec445028a 0x1c2438587050dee 0x974083809d0e22 0x2540238041001e) (w 0x2e403480050bb6 0x1bbc36d8326813b 0xb340cb80630dda 0x142ed809d0382)) (q (w 0x3c020809500d2 0x117c30940958172 0x11140bb80e105a2 0x47c29e805d16a2) (w 0x5bc3b9877b0222 0x1874133409d80e6 0x117c12a822501c2 0x18c3098e6306b6))) (q (q (w 0x16c07782cd0a7a 0x176c03980ad013a 0x3c12e8031000a 0x2540b780470082) (w 0xa82007c0b900d2 0x1e2a020c1a50416 0x3ac0cc81430196 0x11e11681b5157e)) (q (w 0x19a017c02f036d 0x130406c8063820a 0x6da033c22d036a 0x1a3428240698096) (w 0x19c60b81990d5a 0xa1c01780690982 0x180c2af80b9008e 0x8b4002800f0bb6)))) (q (q (q (w 0xbfa017c673036e 0x10605c8abf0082 0x6d4260808700c5 0xbc0574047845a) (w 0xdc40cf402f800a 0x1428385cf0172 0x4540024063801e 0x19c020867280cf)) (q (w 0x17dc0fd82ac8083 0x305c356864903ae 0x168c3b888ab04aa 0x1a60da87190ee6) (w 0x11c164805905f9 0x3a402580150332 0xa1c11681b51c82 0x104034800f0abe))) (q (q (w 0x142ed8067045a 0x132c06a80b90c06 0x5600280b904ba 0x544e088a51075) (w 0x56002800f005e 0x1400a80ed0115 0x2e412e84cb01aa 0xbe0318015800a)) (q (w 0x10618683fd1015 0x5600a802f00c1 0xbe3bc8dd70b45 0x99a025c06d0219) (w 0x69c0ae8495045e 0x68c31a869f0a0a 0xbec16c82dd13ee 0x18e1058b6080b3))))) (q (q (q (q (w 0x11e39380470f51 0x11e02380631299 0x270c07587270285 0x11e023822d036a) (w 0x2e400a80a30ead 0x1b0c025805880c7 0xbec1a3813b0322 0x1d7438b800f0abe)) (q (w 0x543b480b90ec2 0x1bf2025c0050bb6 0xa2c370801d1406 0x18c007812f0096) (w 0x1d7c05c81f10ec2 0x11a025c0150ed2 0x3c2af80050bb6 0x5402580630142))) (q (q (w 0x3b5402d40478172 0x18c00a812f000a 0x11e03b822d008e 0x2e412e809b0009) (w 0x1b0a025c75b008e 0x4ec0c880e900e2 0x11c00782fb068e 0x1660028757002a)) (q (w 0x2c41a3809301f9 0x1b8400e844517f2 0x51402c82850516 0x1da43ab8047000a) (w 0x1fcc025800f002a 0x264032855a8097 0xe6456c857900d6 0x294705859906a2)))) (q (q (q (w 0x351c0b780310ffe 0x54023800f00b3 0x1200ac04b0172 0x11c00780310276) (w 0x3e00a804b02de 0x561e28e0b024d 0x3a00ec01d1d81 0x5ea007c005006e)) (q (w 0xabc17d81ed0492 0x48416580cf05fa 0x12e1e68302808f 0x1d0a031c3f70911) (w 0xd604b800f006a 0x6a032c3c70ea9 0x1bec02381210596 0x1d0438a87490072))) (q (q (w 0x14048800f0e86 0x15a002c1bf006a 0x16002800f012e 0x3e000813d035d) (w 0x1ebc36783a91001 0xd662886ea8037 0x396a023c2a30009 0x23a033c00519f6)) (q (w 0x47423940698706 0x1ef2036ca49071e 0x177a038c7a7073e 0x1ebc3d8825110d6) (w 0x1c9c03640778e9a 0x14ac47f84d50eaa 0x30426085f7073e 0x1b456e87a880db))))))) (q (q (q (q (q (q (w 0x14ac1c5811c80db 0x1edc0e280ff08f2 0x1b43a787210f32 0x21e03887b480db) (w 0x1bc1b383ad0ea9 0x24e56880048117 0x1204ac2bb0009 0x4dc0024097856e)) (q (w 0x26e09a80048133 0x1204ec2bd0009 0xafc00240a18582 0x2b617480048147) (w 0x76a058c2c30009 0x8ec00240b9808e 0x32e0ef8004817b 0x12067c23f0009))) (q (q (w 0xae400240d5856a 0x366201800481af 0x12075c9f90009 0x11c22340f381e6) (w 0x3f66fa800481ef 0x12082ce190009 0x11c32c4107829e 0x44602382e6821b)) (q (w 0x1208ac81f0009 0x684002411d899a 0x4862ac8004823f 0x12093c5170009) (w 0x3394002412f9d1e 0x4de0b08004826b 0x1209dcdc30009 0x6a4002413d9cb6)))) (q (q (q (w 0x5160d680048287 0x120a7cf1b0009 0xdac002415b9486 0x586727800482bb) (w 0x120bbc5d30009 0xf400240298052 0x14e0298004807b 0x120bdc5730009)) (q (w 0x14c400241818602 0x64668e8004831f 0xc3a0acc1590009 0x4c40024197808e) (w 0x66e02381f28263 0x1ea002c8190009 0x11c02f407b808e 0x11e023863680bf))) (q (q (w 0x1d0c3a78d9b0d81 0x2a4123858c833f 0x3da053c0df014e 0x34ac3de40a98086) (w 0x3a403d41a18f5e 0x1dd43db8cfb127e 0x1ee3a787210f32 0x251c135806b009d)) (q (w 0xbec3b6404f81d2 0x1aa43d341a39052 0x69620888270846 0x2720d3cdf10f4d) (w 0xeb43a741a9858a 0x54c2a7408b8116 0xf1c11385e7085a 0x14b41f181c50f6e))))) (q (q (q (q (w 0x1e8c3a784e319f6 0x54e03b808b0e42 0x4420d6c2710a59 0x92c0ce853d0a82) (w 0x1b40458153035a 0x39cc26a808701e2 0x82c6f4406d80ee 0x1c3c23381f680ef)) (q (w 0x1c943ce82c5015a 0x1ffc256817a810f 0xeb4075408b999a 0xb140568a49199e) (w 0x8c6d0867481d7 0x1dbc38c87710956 0xc120a9c0c10e86 0x1af436086cb0aaa))) (q (q (w 0x2240a584ad190a 0x304075818f02a6 0x237c0d240898c06 0x2ec6d0804d17ca) (w 0x22439087990e9e 0x1440b3408980d2 0x28fc02480231492 0x1e7439287b50ea6)) (q (w 0x24c30181bb0112 0x29419f84408113 0x22604980891a8e 0x2ec53a8259143d) (w 0x1e443a381a3002e 0x15043e5808b0f12 0x1e2c1a88e730a56 0x75404980890f1a)))) (q (q (q (w 0xeb43ba408980d2 0x22e16280eb0e9e 0xf2033c0670ee9 0x2840568ccd0116) (w 0x2b466681a30112 0x22604480a1058a 0x682032cb6700c9 0x22406940eb9be6)) (q (w 0x1cc4c180a48297 0xd140cec42305de 0x6b604480930296 0x6b401e819d0295) (w 0x24c773414b8112 0x1234307419d83aa 0x23e414485e1083a 0xb1411180e912ea))) (q (q (w 0x1e4c0ce80a10162 0x1e343c887890e36 0x226044814b0e8e 0x1d2a0a5c08b024d) (w 0x117c31241ad953a 0x15942f3849f0b4a 0x1e8a0d7c53b0ac6 0xa340d741b1953a)) (q (w 0x2a743d341af90f6 0x17540d681b1035e 0x1b430181bb1ce6 0x2240ea809301ae) (w 0x6ce43b80fc8363 0x39402480a70335 0x1ed43a981a702ce 0x46c30181bb0296)))))) (q (q (q (q (q (w 0x2241e081b30362 0x7b40f782fc8297 0x39402180a701ee 0x1b4078816702d2) (w 0xf040d9814b00ca 0x1d2a021c0890236 0x54c09e828d00aa 0x4c43a940558a3a)) (q (w 0x180c02a806680db 0x156021806d01a6 0x10b424a834f0501 0x26e42948567008a) (w 0x11606081af051a 0x37c022820f0151 0x1d2a022c01310f6 0x59c0b4804504c6))) (q (q (w 0x22c0a980fb0c06 0x1160a886030376 0x59c524804900a1 0x1143928753147e) (w 0x180c0dd815101f6 0x22408d80550086 0xd94351404381a6 0x222021c04300ae)) (q (w 0x10e021874707a6 0x33343ff84ad0229 0x67a021c0890086 0x3f2022c16b01d2) (w 0x221c028c1b301e6 0x1d3a02ac08f015e 0x19f401187a305e6 0x171c05a824f07ae)))) (q (q (q (w 0x33c031402380aa 0x132c01183790b26 0x93a011c04300aa 0xa408a40638236) (w 0x29d40cd402996fa 0x1304024804d00cf 0x1edc3d487b116a6 0x115a036c3c102c2)) (q (w 0x11941eb89470716 0x196032806d078e 0x2ba036c06b0275 0x8e021802300ca) (w 0x60c052871901e9 0x12011c02300ae 0x259c08d88510446 0x1963a380af127e))) (q (q (w 0x379a021c0550085 0x2b643598333073a 0xd4418e859911f2 0x1c6c07480430f16) (w 0x1d1c3c687890f0e 0xa3409e40238046 0x4f43b640438ef6 0x38dc09740559052)) (q (w 0x4dc1e083750712 0x24c047887d0aa2 0x1461e080508113 0x10e3aa80430f79) (w 0x249c0c685e1023d 0x4c43a487530e86 0x24c28e855f0086 0x2bc02a80230112))))) (q (q (q (q (w 0x4540ae404380a2 0x1ffc32b80811d7e 0x24c0288043199a 0x11c4ba40438046) (w 0x2aac3938110808f 0x1ac26b85a704b2 0x218c27b864b0bce 0x21ec1d6820b03ea)) (q (w 0x15140864055851a 0x135c26a860c8103 0x1d0c1de87708113 0x21c051408b8ef2) (w 0x20c08d82230846 0x21e074893f0186 0xd446d08a8d0109 0x1d343a9882717ca))) (q (q (w 0x382c1b040858e2a 0x3a44a380870106 0x6941e8808b010a 0x5ca041c0430046) (w 0x3fc02680bb045e 0x1d0c3b78719005e 0x66a017c77b0ef2 0x13405d808587ba)) (q (w 0x27943d781a712aa 0x197c05c405580aa 0x2ec07f8c6b03de 0x1d4c3aa8b93035a) (w 0xbc02a87490e9a 0xbe02180830046 0x2f9453a862d00bd 0x1e7c3d883511b42)))) (q (q (q (w 0xeb40fa812b0e4e 0xa0202ac28d10f6 0x25541f383a10c2a 0x13405d8da1167e) (w 0x27943d78927078e 0x1543ce87250f7a 0x1d4c095875480ab 0x20c017808b00aa)) (q (w 0x2a74023402f8086 0x13405d81f501ee 0x1db44148a7510f6 0x1e2c3c881a306a2) (w 0x1d1c3c487870e36 0x5e2017c043005e 0x19f4272817300f2 0x4a40968da10822))) (q (q (w 0x11e12785c707ae 0x11c3c480650f15 0x2141064047815e 0x22ac3b980bb009a) (w 0x130403340558ef6 0x2ec3d487b116a6 0x18344aa854a80bf 0x3c3c2d683d505ba)) (q (w 0x5cc18986a50612 0xe8401f8129080e 0x17c23283c70112 0x268405d8da1009a) (w 0xfe057855f00aa 0x11942928a290101 0x1d0c0d683510176 0x1d243a682470eaa))))))))) (q (q (q (q (q (q (q (w 0xfe02380af007e 0x2ec026835100cd 0xfc3a3878b0cc2 0x10c011802f015e) (w 0x31440bd8058805f 0x382c1cc80e916ba 0x112c66687ff0b32 0x5bc02b8d47014a)) (q (w 0x8e0118043005e 0x8c01283c10289 0x3e40c48100805f 0x6aa01fc13501f6) (w 0x19a01fc03f0846 0xfc0d383510092 0xfe08b800d026a 0x2922021c6030376))) (q (q (w 0x4d4021803f1996 0x29479786a2807f 0xfe09a803f1a8e 0xc240a383d512a9) (w 0x2f9453a81730626 0xd444d08da10176 0x3c00685c70036 0x7541ac40018002)) (q (w 0x6e3d387af153a 0x6c00787ff0001 0x60178023007e 0x1e1c38d807f0f21) (w 0x8c01280010f12 0x66a000c0230122 0x3e1a884c10642 0x1dca00dc0d509fd)))) (q (q (q (w 0x6417d40238baa 0x71c63140198bb2 0x21ec3bd402f90c6 0x10e08385f8807f) (w 0x11e3a189e70dfd 0xb1400480498032 0x1560c7818102f6 0x1ac02cc9471e4d)) (q (w 0x165a032c81b095a 0x64c1028975051a 0x19402a406780b2 0x15603480010126) (w 0x24fc43d80051ba5 0x19c0c982050446 0x1541058e2700b2 0x14f401f40558126))) (q (q (w 0x105c22a85290342 0x1d5201fc0e9127e 0x1d0c01c86fb108a 0x3cac01f807a80b3) (w 0x3a40268196807f 0x19e4a38c6500cb 0x1ec03380430ea9 0xd7402a81d500d2)) (q (w 0x1dea021c0cb0126 0xbf43bc87711a22 0x63c0c082c50012 0xa1c53f40798002) (w 0x2dc420382fd05fe 0xfc015819915e2 0x3403d893f00ca 0x82c795805900f2))))) (q (q (q (q (w 0x1a400080550086 0x64a006c09303aa 0x31c5558bc70bba 0xae03380390df6) (w 0x1a4000800d1bba 0x251c0918102807f 0xbc035804382d2 0x3401f8ddd0002)) (q (w 0xdd40a2400d8126 0x1a400680b1011e 0x55c4f080cc807f 0x54202ac0190ee6) (w 0xb1405680551912 0x1bec501875480ab 0x7b407b40598e9a 0xd447398b3114ea))) (q (q (w 0x1dcc05d80170a7a 0x5e1d687710ef6 0x1dd201cc03900b1 0x401c83ad002e) (w 0xfc02a80a1058a 0x2c4111803d0002 0x218a00bc00d0142 0xdd46f581450056)) (q (w 0x2c400b808f1bba 0x360008069001a 0x1d3200bc35504c1 0x643a1402b835a) (w 0xee43aa40198e9e 0x5a201ec7530e9a 0xfe006811b00da 0x8600f80210209)))) (q (q (q (w 0x24fc5e385dd0071 0xfc02ac61902ce 0x36000800d0236 0x37ec0878e2700b9) (w 0x17201fc16f0292 0x560b78015003a 0x42c089841902f9 0x4cc05b808c803b)) (q (w 0x5bc074801d024a 0x60200ec03100ae 0x740004059895a 0x2c3a006c069001a) (w 0x2fa00ec0a3049a 0x3b3417e803513ce 0x3a400e82c5015a 0x1440ea802b0046))) (q (q (w 0x13c063401d8002 0x154021820b02ca 0x88c162859f05fa 0x400e80b10142) (w 0xcec3d0401d80a2 0xe4074802b98a2 0x760288001003a 0x46c02880550001)) (q (w 0x17bc020401d803a 0x65201ac8a50be2 0x3740ad83c51832 0x1042588de08083) (w 0x23c01a85910bda 0xd600e8001001a 0x3401a8ddd16c1 0x34057801d00a2)))))) (q (q (q (q (q (w 0x227417a8898803b 0x1cc07880ef00b6 0x117c06d839901da 0x14400a816f01c2) (w 0x76000800d003a 0x3400e841905c5 0x3600680af0002 0x28e44a283510a99)) (q (w 0x6441e08878803b 0x1f409d812f0242 0xd6049800d0002 0x340d983c10049) (w 0x377c0b54035806a 0x13e00d80bc8083 0x82c13c80d10081 0x10617d82fd050a))) (q (q (w 0x1460a785dd1a81 0x38ac0bb80230082 0x13c0518005058a 0xd400684cb0002) (w 0x38ac020404f83aa 0xb140ea802300ab 0x2d4c03f851280b7 0x2f5422e80ab0746)) (q (w 0xf5c0b1815f01ce 0xae2e389a10056 0x132c0bb813500b6 0x3400080a303fe) (w 0x1d41d58bd480b7 0xae0ff802a80cb 0x16e01a804f00b5 0x88c0c884ad1061)))) (q (q (q (w 0x13c0bb806500b6 0x4d401a84cb0196 0x144000404f801a 0x1dc17e4051815a) (w 0x88c715859f00a2 0x48405080b1058a 0x14601a800d009e 0x50c6f4802d0321)) (q (w 0x88c03288311c4e 0x13c09080510162 0x2440068135006a 0xb1402a404f801a) (w 0x15c402540518146 0x7c23f81d30c42 0x9cc53e8c4d02da 0x377406a819104de))) (q (q (w 0x155c047802300a2 0x40278025002a 0x32c0ea8035001a 0x10416280a2803f) (w 0x1c7c03f87a08083 0xe642bc853b1ce6 0xbc035805317aa 0x1041118ddd036a)) (q (w 0x75400f80231c56 0x40278025002a 0x3a00fc035001a 0x1dcc1a880bb14ea) (w 0x7c1ac400f8ee2 0x34048800d009e 0x35c01a84fe803f 0x4c0b3402f803e))))) (q (q (q (q (w 0xbc012401382d2 0x1c43d7402f801a 0x9e410585be8083 0xb7c172404b98c6) (w 0xb4025404f8442 0x17c027809b0302 0x59c009806b01a2 0x104011802b02d2)) (q (w 0x2540ea811b0002 0xd40068135003e 0x34017811d005e 0x12a009c0350996) (w 0x59c03580d11c56 0x46c01a800f02d2 0x4c0128015012a 0x3e006801f0002))) (q (q (w 0x9e2009c09709fd 0x38ac4468dfb081e 0xd4007801f0026 0x31406c4013801a) (w 0x4c0ac80311c56 0x34007801f0236 0x82c50d8d848027 0x46c0d4833105fa)) (q (w 0x3c01a8013003e 0x534019805c8047 0x5bc00681490016 0x27400f80990136) (w 0x3c401181750442 0x2e01a8013001e 0xb4011ce9102d1 0x64404c801c804b)))) (q (q (q (w 0x7c007811b004a 0x3401a80130016 0x2ac3178b52803b 0x88c00e83d7128a) (w 0x7c08d80010016 0x4c08e8013006a 0xd6401a84cb001a 0x34048800d001e)) (q (w 0xbf403580e28003 0x1ffa005c011128e 0x6f40c2800b00b2 0x40c080a3058a) (w 0x8141d68046801b 0x1400c8059008a 0x10c02c8204801f 0x3c01e8331075a))) (q (q (w 0x3409780a3058a 0x1402c8ec0801b 0x1b5c1ab86ce801f 0x3c198817f00b2) (w 0x4bc05182c5001a 0x38a40058184801b 0x2e05182c50002 0x5a007c0050091)) (q (w 0x1e7439281a1009a 0xeb44358287041e 0xcc401e82fb05fa 0x4bc0ea82c5001e) (w 0x340058009013e 0x1dcc275877a8017 0x1b5c2758938801f 0x2e00580a28023))))))) (q (q (q (q (w 0x1cc0378e5f1529 0x1a8c064800505de 0x4bc6a3844b199a 0x424760401382de) (w 0x16002811902e2 0xbe420c810b0021 0x5d414680b30442 0xb1419880eb02fe)) (q (w 0x28c002812f03aa 0x2c02b80130012 0x2c40008061001a 0x6a005c245000b) (w 0x46002800d8126 0x4e06985090e8d 0x3c07585610071 0x34009800b0012))) (q (q (w 0x24c00281d50446 0x3ac146800e8013 0x24c0ea897500e6 0x88c00480570022) (w 0x260008061000a 0x3b82005c4e9011d 0x35bc1228e071c4e 0x2400280011c52)) (q (w 0x552002c00100c2 0x4002809306e2 0x40c580048013 0x1600080610012) (w 0x36049800980c6 0x250420c8003030d 0x46c2de80e90306 0x42c22f8d4c8007)))) (q (q (q (w 0x10640ce822101c2 0x25040c1817f02ea 0x15c00180e90b7a 0x1408d800d02de) (w 0x554000400d8126 0x1840498371001a 0x2c011400d8002 0x1400681b30236)) (q (w 0x49a004c0090002 0x38140148021007e 0x2e04d8099022a 0x352c68484bf027d) (w 0x5c476085dd02c2 0x34002800b199a 0xdf46a5400b8012 0xc08d81150442))) (q (q (w 0x9c0e58b148007 0x6f409c8e051c0e 0x2c1b88003000e 0x15c00680050002) (w 0x26c70240038012 0x540a08ccd1c16 0x3400280090006 0x401d800100c2)) (w 0x1006e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h23 h31 h39 h43 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1176 u95 95),(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1392 u95 95),Z2368,Z3691⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1663 1) 34),(R Z2670 u20 20),Z3947⟩,⟨(R u15 Z786 15),(R u98 Z1948 98),Z2920,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1232 u86 86) u96 96),(R u43 Z2228 43),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z411 1),(R u84 Z1440 84),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3810⟩,⟨(R u15 Z621 15),(R u39 Z1765 39),Z2707,Z4009⟩,⟨(R u18 Z894 18),(R u39 Z2016 39),(R Z2963 u125 125),Z4153⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1282 u81 81) u90 90),Z2266,Z3415⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2499,Z3901⟩,⟨Z671,(R u98 Z1837 98),Z2757,Z4034⟩,⟨(R u84 (R u82 Z997 82) 84),Z2055,Z3003,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R Z270 u2 2),Z1344,(R u45 Z2330 45),Z3546⟩,⟨(R u43 (R u15 Z525 15) 43),Z1519,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3924⟩,⟨(R u15 Z726 15),(R u34 Z1906 34),Z2871,Z4060⟩,⟨Z1064,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3087,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R u43 Z2172 43),Z3196⟩,⟨Z356,Z1398,Z2374,Z3756⟩,⟨Z601,(R u34 Z1719 34),Z2679,Z3956⟩,⟨Z796,(R u39 Z1959 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4135⟩⟩,⟨⟨(R u65 Z128 65),Z1242,(R u43 Z2232 43),(R u127 Z3258 127)⟩,⟨(R u1 Z421 1),Z1455,Z2466,Z3823⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4017 u23 23)⟩,⟨(R (R Z938 u20 20) u23 23),(R u39 Z2020 39),Z2968,Z4157⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R Z2270 u107 107),Z3491⟩,⟨Z486,Z1502,Z2525,Z3909⟩,⟨Z703,Z1850,Z2768,Z4042⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2060 u103 103),(R (R Z3016 u90 90) u114 114),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2335 45),Z3560⟩,⟨(R u43 (R u15 Z531 15) 43),Z1536,Z2635,Z3932⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 Z1917 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4064⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2122 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1198,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z384,Z1406,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3773⟩,⟨Z613,(R u98 Z1739 98),(R u84 Z2683 84),Z3960⟩,⟨Z818,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2946,Z4139⟩⟩,⟨⟨Z172,Z1254,Z2239,Z3319⟩,⟨(R u65 Z437 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2476,Z3849⟩,⟨(R u45 Z637 45),(R u34 Z1802 34),Z2736,(R Z4025 u23 23)⟩,⟨(R u84 Z950 84),Z2028,Z2977,Z4161⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R u45 Z2283 45),Z3498⟩,⟨Z512,Z1507,(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z717,(R u45 (R u39 Z1866 39) 45),Z2781,Z4047⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u45 (R u43 Z2065 43) 45),(R u127 Z3051 127),(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u15 Z305 15),Z1381,Z2341,Z3604⟩,⟨(R (R Z560 u79 79) u107 107),Z1617,(R Z2643 u119 119),Z3937⟩,⟨(R u15 Z778 15),(R Z1929 u166 166),Z2897,(R Z4073 u96 96)⟩,⟨(R u18 Z1082 18),(R u34 Z2132 34),Z3105,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1214 84),Z2223,Z3222⟩,⟨Z403,(R Z1418 u20 20),Z2453,Z3795⟩,⟨Z617,(R u39 Z1752 39),(R u84 Z2693 84),(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z2958,Z4145⟩⟩,⟨⟨(R u84 Z186 84),Z1273,Z2249,Z3325⟩,⟨(R u65 Z446 65),Z1481,(R Z2485 u128 128),Z3895⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),(R Z4030 u23 23)⟩,⟨Z960,Z2051,Z2991,Z4165⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3517⟩,⟨(R u43 (R u15 Z519 15) 43),Z1513,Z2594,Z3918⟩,⟨Z721,Z1888,(R (R Z2802 u86 86) u114 114),Z4051⟩,⟨Z1043,(R u45 (R u43 Z2077 43) 45),(R Z3068 u107 107),Z1043⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1388 u95 95),Z2345,Z3635⟩,⟨Z565,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2652,(R Z3943 u23 23)⟩,⟨(R u15 Z782 15),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),(R Z4077 u96 96)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),(R Z3118 u128 128),(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3177⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1393 u95 95),Z2369,Z3725⟩,⟨(R Z590 u140 140),(R u34 (R u1 Z1666 1) 34),(R Z2671 u20 20),Z3952⟩,⟨(R u15 Z787 15),(R u98 Z1949 98),Z2921,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R u43 Z2229 43),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z414 1),Z1447,Z2462,Z3813⟩,⟨(R u45 (R u15 Z622 15) 45),(R u43 Z1766 43),Z2710,Z4011⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z2017 39),(R Z2964 u125 125),Z4154⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1283 u81 81) u90 90),Z2267,Z3417⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2511,Z3902⟩,⟨(R Z694 u142 142),(R u98 Z1838 98),Z2761,(R Z4035 u96 96)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2056,(R Z3012 u114 114),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨Z275,Z1355,(R u45 Z2331 45),Z3550⟩,⟨(R u43 Z528 43),Z1520,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3925 u96 96)⟩,⟨(R u15 Z729 15),(R u34 Z1910 34),Z2872,Z4061⟩,⟨Z1065,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3091,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1182,(R u43 Z2174 43),Z3197⟩,⟨Z363,Z1400,Z2375,Z3765⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),(R u84 Z2680 84),Z3957⟩,⟨Z797,(R u39 Z1962 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4136⟩⟩,⟨⟨(R u65 Z129 65),Z1247,(R u43 Z2233 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u1 Z423 1),Z1464,Z2468,Z3842⟩,⟨(R u15 Z632 15),Z1799,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4018 u23 23)⟩,⟨(R (R Z940 u20 20) u23 23),(R u39 Z2021 39),Z2969,Z4158⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1293 18),(R Z2271 u107 107),Z3493⟩,⟨Z498,Z1503,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3910⟩,⟨Z706,Z1852,Z2776,Z4044⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2061 u103 103),(R (R Z3017 u90 90) u114 114),(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z300,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2336 45),Z3561⟩,⟨(R u43 Z532 43),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2636,Z3934⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u34 Z1918 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4065 u96 96)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2125 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1202,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z392,Z1407,Z2435,Z3774⟩,⟨Z614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,(R Z3981 u23 23)⟩,⟨Z821,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2947,Z4140⟩⟩,⟨⟨(R u84 Z175 84),Z1256,Z2240,Z3321⟩,⟨(R u65 Z440 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2479,Z3854⟩,⟨(R u45 Z638 45),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),(R Z4026 u23 23)⟩,⟨(R u84 Z951 84),Z2029,Z2978,Z4162⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1302 18),(R u45 Z2285 45),Z3500⟩,⟨(R u15 Z513 15),Z1509,(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z718,(R u45 (R u39 Z1867 39) 45),Z2782,Z4048⟩,⟨(R u84 Z1021 84),(R u43 Z2067 43),(R u127 Z3055 127),(R u84 Z1021 84)⟩⟩,⟨⟨(R u39 Z307 39),Z1382,Z2342,Z3613⟩,⟨(R (R Z561 u79 79) u107 107),Z1618,(R Z2645 u119 119),Z3938⟩,⟨(R u15 Z779 15),(R u98 Z1932 98),Z2901,(R Z4074 u96 96)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3111,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1215 84),(R u43 Z2224 43),Z3223⟩,⟨Z404,(R u84 Z1428 84),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3797⟩,⟨Z618,(R u43 Z1754 43),(R Z2694 u114 114),Z3999⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2013 39),(R Z2959 u125 125),Z4147⟩⟩,⟨⟨(R u84 Z187 84),Z1274,Z2261,Z3327⟩,⟨(R u65 Z447 65),Z1490,(R Z2486 u128 128),Z3896⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1827 98),Z2753,(R Z4031 u23 23)⟩,⟨Z961,Z2052,Z2992,Z4166⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1308 18),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3521⟩,⟨(R u43 Z521 43),Z1514,Z2597,Z3920⟩,⟨Z722,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2804 u86 86) u114 114),Z4056⟩,⟨(R Z1044 u23 23),(R u43 Z2080 43),Z3071,(R Z1044 u23 23)⟩⟩,⟨⟨Z329,(R Z1389 u95 95),Z2349,Z3637⟩,⟨Z572,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2653,Z3944⟩,⟨(R u15 Z783 15),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),(R Z4078 u96 96)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),(R Z3119 u128 128),(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3194⟩,⟨(R (R Z352 u79 79) u103 103),Z1394,Z2370,Z3742⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),Z3953⟩,⟨Z789,(R u98 Z1950 98),Z2922,Z4101⟩⟩,⟨⟨(R u65 Z126 65),Z1236,(R u43 Z2230 43),(R Z3228 u125 125)⟩,⟨(R u1 Z417 1),Z1452,Z2463,Z3816⟩,⟨(R u45 Z628 45),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4013⟩,⟨Z917,(R u39 Z2018 39),Z2965,Z4155⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u81 81) u90 90),Z2268,Z3488⟩,⟨(R Z483 u2 2),Z1500,Z2512,(R Z3903 u96 96)⟩,⟨(R Z695 u142 142),(R u98 Z1839 98),Z2762,Z4036⟩,⟨(R u84 (R u82 Z999 82) 84),Z2057,(R (R Z3013 u90 90) u114 114),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨Z288,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u45 Z2332 45),Z3553⟩,⟨(R u15 Z529 15),Z1521,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3926⟩,⟨(R u15 Z735 15),(R u34 Z1911 34),Z2875,Z4062⟩,⟨Z1069,Z2117,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1069⟩⟩⟩,⟨⟨⟨Z88,Z1196,(R u43 Z2179 43),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z380,Z1401,(R Z2377 u109 109),Z3769⟩,⟨Z607,(R u98 Z1735 98),Z2681,Z3958⟩,⟨Z814,(R u39 Z1965 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4137⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2235,Z3317⟩,⟨(R u1 Z426 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2470,Z3847⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1800 34),Z2732,(R (R Z4019 u23 23) u96 96)⟩,⟨(R u84 Z948 84),Z2025,Z2971,Z4159⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1296 18),(R Z2273 u107 107),Z3495⟩,⟨(R (R Z509 u66 66) u90 90),Z1504,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3912⟩,⟨Z713,(R u45 (R u39 Z1854 39) 45),Z2778,Z4045⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2062 u103 103),(R u127 Z3045 127),(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u15 Z302 15),Z1370,(R u45 Z2337 45),Z3582⟩,⟨Z541,(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z2641 u119 119),Z3935⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1922 34),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4070 u96 96)⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3099,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1203 u20 20) u23 23),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3220⟩,⟨Z400,Z1413,Z2446,Z3793⟩,⟨Z615,Z1746,(R u84 Z2691 84),Z3983⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2952,Z4141⟩⟩,⟨⟨(R u84 Z184 84),Z1259,Z2242,Z3323⟩,⟨(R u65 Z441 65),Z1478,(R Z2482 u128 128),Z3866⟩,⟨Z650,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),(R Z4028 u23 23)⟩,⟨(R u84 Z952 84),Z2031,Z2989,Z4163⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R u45 Z2294 45),Z3505⟩,⟨(R u15 Z517 15),Z1510,(R u34 (R u18 Z2560 18) 34),Z3916⟩,⟨Z719,(R u39 Z1868 39),Z2787,Z4049⟩,⟨Z1023,(R u45 Z2070 45),(R u127 Z3057 127),Z1023⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1383,Z2343,Z3632⟩,⟨(R (R Z563 u79 79) u107 107),Z1620,(R Z2646 u119 119),Z3939⟩,⟨(R u15 Z780 15),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),(R Z4075 u96 96)⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3112,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,(R u43 Z2226 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z405,(R u84 Z1429 84),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3799⟩,⟨(R u15 Z619 15),(R u43 (R u39 Z1763 39) 43),Z2700,Z4005⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2014 39),(R Z2960 u125 125),Z4149⟩⟩,⟨⟨Z194,Z1277,Z2262,Z3328⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R Z2487 u128 128),Z3898⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1828 98),Z2755,(R Z4032 u23 23)⟩,⟨Z962,Z2053,Z2994,Z4167⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3524⟩,⟨(R u43 Z522 43),Z1515,Z2604,(R Z3922 u23 23)⟩,⟨Z723,(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z2805 u86 86) u114 114),Z4057⟩,⟨(R Z1046 u23 23),(R u45 Z2083 45),Z3085,(R Z1046 u23 23)⟩⟩,⟨⟨Z332,(R Z1390 u95 95),Z2355,Z3639⟩,⟨Z575,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2655,Z3945⟩,⟨(R u15 Z784 15),(R u98 Z1943 98),(R Z2911 u128 128),Z4093⟩,⟨(R u18 Z1095 18),(R u98 Z2154 98),(R Z3120 u128 128),(R u18 Z1095 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1180 u95 95) u119 119),Z2166,Z3195⟩,⟨Z353,Z1395,Z2371,Z3745⟩,⟨Z595,(R u34 (R u1 Z1669 1) 34),Z2678,Z3955⟩,⟨Z791,Z1955,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4133⟩⟩,⟨⟨(R u65 Z127 65),Z1239,(R u43 Z2231 43),(R Z3229 u128 128)⟩,⟨(R u1 Z420 1),Z1453,Z2465,Z3817⟩,⟨(R u15 Z630 15),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4015⟩,⟨Z937,(R u39 Z2019 39),Z2966,Z4156⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1286 u81 81) u90 90),Z2269,Z3489⟩,⟨(R Z484 u2 2),Z1501,Z2513,Z3904⟩,⟨Z701,(R u98 Z1841 98),Z2767,Z4041⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2059 u103 103),(R (R Z3015 u90 90) u114 114),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u45 Z2333 45),Z3559⟩,⟨(R u43 (R u15 Z530 15) 43),Z1525,Z2624,Z3931⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z2878,Z4063⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2119 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1197,(R u43 Z2185 43),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z382,Z1404,(R Z2380 u109 109),Z3771⟩,⟨Z612,(R u98 Z1736 98),(R u84 Z2682 84),Z3959⟩,⟨Z816,(R u39 Z1971 39),Z2940,Z4138⟩⟩,⟨⟨Z139,Z1251,Z2236,Z3318⟩,⟨(R u65 Z434 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2474,Z3848⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1801 34),Z2733,(R Z4020 u23 23)⟩,⟨(R u84 Z949 84),Z2026,Z2972,Z4160⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R u45 Z2281 45),Z3496⟩,⟨(R (R Z510 u66 66) u90 90),Z1506,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩,⟨Z715,(R u39 Z1855 39),Z2779,Z4046⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2064,(R u127 Z3049 127),(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u39 Z304 39),Z1371,(R u45 Z2339 45),Z3602⟩,⟨Z546,(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z2642 u119 119),Z3936⟩,⟨Z777,(R u34 Z1924 34),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4071 u96 96)⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3100,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1205 u20 20) u23 23),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3221⟩,⟨Z401,(R Z1415 u20 20),Z2448,Z3794⟩,⟨Z616,(R u43 (R u39 Z1751 39) 43),(R u84 Z2692 84),Z3985⟩,⟨(R (R Z828 u79 79) u96 96),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2953,Z4143⟩⟩,⟨⟨Z185,Z1260,Z2243,Z3324⟩,⟨(R u65 Z443 65),Z1479,(R Z2484 u128 128),Z3868⟩,⟨Z652,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),(R Z4029 u23 23)⟩,⟨(R u84 Z953 84),Z2037,Z2990,Z4164⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1305 18),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3506⟩,⟨(R u15 Z518 15),Z1512,(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨Z720,(R u45 Z1872 45),Z2793,(R Z4050 u96 96)⟩,⟨Z1032,(R u45 (R u43 Z2076 43) 45),(R u127 Z3062 127),Z1032⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1387,Z2344,Z3633⟩,⟨(R (R Z564 u79 79) u107 107),Z1623,Z2647,Z3941⟩,⟨(R u15 Z781 15),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),(R Z4076 u96 96)⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),Z3113,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u84 Z1227 84),(R u43 Z2227 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z406,Z1430,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3800⟩,⟨(R u15 Z620 15),(R u43 (R u39 Z1764 39) 43),Z2706,Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2015 39),(R Z2961 u125 125),Z4151⟩⟩,⟨⟨(R u1 Z195 1),Z1280,Z2265,Z3375⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),Z2488,(R Z3900 u23 23)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),Z2756,(R Z4033 u23 23)⟩,⟨Z963,Z2054,Z2997,Z963⟩⟩,⟨⟨(R Z268 u2 2),Z1343,Z2329,Z3525⟩,⟨(R u15 Z524 15),Z1516,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3923⟩,⟨(R u15 Z725 15),Z1905,Z2859,Z4059⟩,⟨Z1063,Z2100,Z3086,Z1063⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1391,Z2367,Z3641⟩,⟨Z584,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2664,(R Z3946 u96 96)⟩,⟨(R u15 Z785 15),(R u98 Z1944 98),Z2912,Z4095⟩,⟨Z1167,(R u98 Z2157 98),(R Z3122 u128 128),Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
