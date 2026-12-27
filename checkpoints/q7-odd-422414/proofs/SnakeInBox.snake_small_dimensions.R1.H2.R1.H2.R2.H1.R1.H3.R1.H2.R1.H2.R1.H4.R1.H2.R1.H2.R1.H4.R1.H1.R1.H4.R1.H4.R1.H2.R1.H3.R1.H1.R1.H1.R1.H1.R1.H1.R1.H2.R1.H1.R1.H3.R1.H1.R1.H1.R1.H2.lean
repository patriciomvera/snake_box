import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030833297) (lf 14698569931) (lf 3408249)) (node (lf 97316510998665) (lf 94300641405253634983526424) (lf 66527500754985) (lf 126456051843126)) (node (lf 981870491076804746) (lf 5436416071) (lf 7852679221) (lf 981870491076804746)) (node (lf 12416524425) (lf 53331750363153) (lf 3359031) (lf 12416524425))) (node (node (lf 13356032135) (lf 102816619585683) (lf 6241820701) (lf 3473791)) (node (lf 10403111059) (lf 1414162721943142426) (lf 7315677259) (lf 123159932829786)) (node (lf 2214830097) (lf 120410416455883) (lf 1693419988130267192) (lf 2214830097)) (node (lf 1417261) (lf 132505178546321) (lf 3522881) (lf 1417261))) (node (node (lf 11476770955) (lf 12685090997) (lf 53332555800657) (lf 100065759117336)) (node (lf 954862087519248530) (lf 499741) (lf 1974385) (lf 954862087519248530)) (node (lf 1482925) (lf 14832771277) (lf 208914994790492) (lf 1482925)) (node (lf 1433647) (lf 6241820755) (lf 3318163) (lf 1433647))) (node (node (lf 1171471) (lf 828762948696850582) (lf 1982691) (lf 136349911810076)) (node (lf 101715094446217) (lf 1679561) (lf 1990771) (lf 101715094446217)) (node (lf 127005338427527) (lf 114912858267791) (lf 3277079) (lf 127005338427527)) (node (lf 1450033) (lf 14094483606) (lf 3539307) (lf 1450033)))) (node (node (node (lf 9799024774) (lf 32439284441139) (lf 1810525) (lf 3219847)) (node (lf 7674566190327676371080) (lf 136901614297257) (lf 136905372803303) (lf 119859250413626)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 136905641320661) (lf 85837127663781805736280084)) (node (lf 3154485291) (lf 114912858316945) (lf 3522871) (lf 3154485291))) (node (node (lf 92919001391241) (lf 1089971177462849682) (lf 123709890977949) (lf 85771570872336)) (node (lf 14161240211) (lf 12550824107) (lf 199018852991018) (lf 136354072559706)) (node (lf 6509830169) (lf 113263389532298) (lf 136905574121656) (lf 6509830169)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 3227973) (lf 4094042157))) (node (node (lf 13624270987) (lf 16443220149) (lf 12986944728738600517664) (lf 123155503644696)) (node (lf 10268893331) (lf 103916332548252) (lf 1657386792527921200) (lf 10268893331)) (node (lf 56628540153895) (lf 14832738445) (lf 3129438) (lf 56628540153895)) (node (lf 1360113478899417102) (lf 14832804051) (lf 3514795) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 101167352037526) (lf 1612345848116068390) (lf 1687630)) (node (lf 828746454143238280) (lf 1630279) (lf 1666395641519816754) (lf 828746454143238280)) (node (lf 3288670247) (lf 114363102478478) (lf 3309861) (lf 3288670247)) (node (lf 7583703087) (lf 53332287234073) (lf 3441009) (lf 7583703087)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 53332555816989) (lf 3441021)) (node (lf 7674638256168252833928) (lf 833265998702641304) (lf 136904835915945) (lf 133053390143546)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 136355885498580) (lf 8117288054694580748428)) (node (lf 10994520702001000833034) (lf 132506252353743) (lf 3473723) (lf 10994520702001000833034))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 123709890863261) (lf 102264245534736)) (node (lf 86321931657363) (lf 1548349) (lf 893005) (lf 131956831289446)) (node (lf 123705863938193) (lf 6241755211) (lf 1990875) (lf 123705863938193)) (node (lf 15906218155) (lf 14698586323) (lf 3162439) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 1396146674501828646) (lf 123709890896033) (lf 136349643374616)) (node (lf 12282159251) (lf 4094107681) (lf 132507057856689) (lf 12282159251)) (node (lf 10847144907794660253702) (lf 44535523139655) (lf 3293443) (lf 10847144907794660253702)) (node (lf 97318524510351) (lf 14832803989) (lf 3457383) (lf 97318524510351))) (node (node (lf 113811198697607) (lf 3825655849) (lf 127558852821158) (lf 1966192)) (node (lf 50031738724379) (lf 13893181639) (lf 134706483716307) (lf 50031738724379)) (node (lf 7046832169) (lf 53331750412365) (lf 3244331) (lf 7046832169)) (node (lf 3288670225) (lf 51133398278171) (lf 3359091) (lf 3288670225)))) (node (node (node (lf 11208351879) (lf 102816619602099) (lf 53332555767837) (lf 3359103)) (node (lf 5570453523) (lf 32439015923739) (lf 136904835670185) (lf 126457662455886)) (node (lf 8117414157133615890572) (lf 1663051) (lf 66528306077753) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 123709085556881) (lf 3408193) (lf 102816082649227))) (node (node (lf 2885902347) (lf 12416622771) (lf 6510338127) (lf 131951059927056)) (node (lf 117108525670547) (lf 499771) (lf 132507057627309) (lf 136355548954736)) (node (lf 123156108083344) (lf 6241755149) (lf 7852630109) (lf 123156108083344)) (node (lf 12684992653) (lf 16309248211) (lf 3211609) (lf 12684992653))) (node (node (lf 95118293049483) (lf 101717107957927) (lf 123709823778976) (lf 113260167282716)) (node (lf 48932092846089) (lf 175925887434784) (lf 1085497268139327664) (lf 48932092846089)) (node (lf 100616656707719) (lf 12322848423588720623630) (lf 3514795) (lf 100616656707719)) (node (lf 96768768688294) (lf 1720518) (lf 3359083) (lf 96768768688294))) (node (node (lf 44533509398543) (lf 8120639541) (lf 1908841) (lf 102266795671606)) (node (lf 102814874558603) (lf 13893165191) (lf 1099011914909499570) (lf 102814874558603)) (node (lf 11342766217) (lf 62127843434513) (lf 3457327) (lf 11342766217)) (node (lf 132503030849709) (lf 12765570287405265141786) (lf 3309941) (lf 132503030849709))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 14698569883) (lf 3424633)) (node (lf 114910844559497) (lf 101717107974297) (lf 13282160193960348811304) (lf 131953610063926)) (node (lf 981886983818403986) (lf 5973286983) (lf 8121131093) (lf 981886983818403986)) (node (lf 15637881001) (lf 62128917192721) (lf 3408183) (lf 15637881001))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 6241755165) (lf 3506559)) (node (lf 12013723795) (lf 12685107379) (lf 7315480619) (lf 126458467762266)) (node (lf 53328528777233) (lf 113813212455051) (lf 1693419988130136120) (lf 53328528777233)) (node (lf 3288703019) (lf 132506252353681) (lf 3547567) (lf 3288703019))) (node (node (lf 13624254603) (lf 12416622741) (lf 53332555800609) (lf 102264782405656)) (node (lf 1237015) (lf 103916399665309) (lf 62129722499121) (lf 1237015)) (node (lf 12081004712) (lf 15906513101) (lf 208914994790460) (lf 12081004712)) (node (lf 26941189349415) (lf 6241853525) (lf 3375457) (lf 26941189349415))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 1892455) (lf 1425454)) (node (lf 6789122479188201341064) (lf 1745097) (lf 64329148555347) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 113813078204559) (lf 3490077) (lf 819750800968704134)) (node (lf 3288719405) (lf 66526963769429) (lf 3285391) (lf 3288719405)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 53332555817045) (lf 3375485)) (node (lf 7674638247921714299016) (lf 136901614297241) (lf 132506789404873) (lf 123157785346106)) (node (lf 121506572181645) (lf 7047159881) (lf 136905641320629) (lf 121506572181645)) (node (lf 3959791659) (lf 123709085573321) (lf 3211577) (lf 3959791659))) (node (node (lf 110511187435657) (lf 1089973376486105234) (lf 121510733455517) (lf 1179664)) (node (lf 14161436819) (lf 12550824091) (lf 199018181902378) (lf 126458870415456)) (node (lf 6509830161) (lf 119860459298954) (lf 16712106168) (lf 6509830161)) (node (lf 7315267629) (lf 1728595) (lf 3260741) (lf 7315267629))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 12986944728738600452128) (lf 126454038577176)) (node (lf 100615582834823) (lf 103916332482716) (lf 1657386792527724592) (lf 100615582834823)) (node (lf 30239724199943) (lf 15906480269) (lf 3162371) (lf 30239724199943)) (node (lf 1360113478899384334) (lf 16443416787) (lf 3359079) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 100617260679318) (lf 1612345298024710182) (lf 1785946)) (node (lf 828750302635278472) (lf 56630151012359) (lf 1666395641519685682) (lf 828750302635278472)) (node (lf 3825541159) (lf 114363102445710) (lf 3326245) (lf 3825541159)) (node (lf 62125695688721) (lf 66526963769369) (lf 3457393) (lf 62125695688721)))) (node (node (node (lf 10134560903) (lf 11289668611578937106450) (lf 6241869901) (lf 3473789)) (node (lf 1204243) (lf 1116994424628740264) (lf 136905372803273) (lf 136351925076026)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 134706416484532) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 123709085573265) (lf 3506491) (lf 102816082665643))) (node (node (lf 1138699) (lf 7852171315) (lf 1008927827197329612) (lf 113259361976336)) (node (lf 99516071190675) (lf 4094124085) (lf 892973) (lf 133056342933606)) (node (lf 123705863905425) (lf 6241787981) (lf 1990843) (lf 123705863905425)) (node (lf 12685025453) (lf 16309199059) (lf 3359055) (lf 12685025453))) (node (node (lf 86321394720907) (lf 1396146674501828630) (lf 15101296848) (lf 1277980)) (node (lf 12282159239) (lf 4094042145) (lf 132506789224625) (lf 12282159239)) (node (lf 100617059377319) (lf 44535523106831) (lf 3350935) (lf 100617059377319)) (node (lf 97318524477583) (lf 16443416725) (lf 3539303) (lf 97318524477583))) (node (node (lf 783705509597364358) (lf 3825655833) (lf 1044962122311188646) (lf 1982578)) (node (lf 50031738707987) (lf 15503794375) (lf 134706483585203) (lf 50031738707987)) (node (lf 7046897705) (lf 53331750412361) (lf 3309867) (lf 7046897705)) (node (lf 7583703081) (lf 12765570287955625001034) (lf 3391859) (lf 7583703081)))) (node (node (node (lf 13355835527) (lf 100617462112403) (lf 6510321741) (lf 3383707)) (node (lf 10134659219) (lf 1414163272303001642) (lf 1080992019110232232) (lf 131955220676686)) (node (lf 1318945) (lf 6107537483) (lf 66528305946681) (lf 1318945)) (node (lf 102266259734699) (lf 132505178579089) (lf 3440961) (lf 102266259734699))) (node (node (lf 5033517067) (lf 12685058227) (lf 6376087631) (lf 133050571571216)) (node (lf 99516339658901) (lf 4094124061) (lf 16108069068) (lf 136355683172466)) (node (lf 160532187676712) (lf 14027432139) (lf 7852630077) (lf 160532187676712)) (node (lf 15906349229) (lf 14698569875) (lf 3359067) (lf 15906349229))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 1859683) (lf 119857237147676)) (node (lf 84122774184073) (lf 175925887369248) (lf 132506990543024) (lf 84122774184073)) (node (lf 127005875314855) (lf 12322848423588720590862) (lf 3547567) (lf 127005875314855)) (node (lf 96768768688270) (lf 14094483606) (lf 3391851) (lf 96768768688270))) (node (node (lf 82209907429036952849055752) (lf 3825541145) (lf 66528037642343) (lf 113261912113206)) (node (lf 120407060603019) (lf 15503777927) (lf 2007157) (lf 120407060603019)) (node (lf 15637749927) (lf 62128917192781) (lf 3522863) (lf 15637749927)) (node (lf 97318524493969) (lf 121510733439179) (lf 3342709) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 1080961228892078224) (lf 14698504347) (lf 3449251)) (node (lf 114910844690577) (lf 136901614297269) (lf 13282196222757367775272) (lf 136351656640566)) (node (lf 981886983818403978) (lf 7047028807) (lf 8121131061) (lf 981886983818403978)) (node (lf 8560118009301034123400) (lf 123709085573325) (lf 3424567) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 133602945163411) (lf 123709890978005) (lf 3539327)) (node (lf 14161207443) (lf 12685107371) (lf 199018853187658) (lf 131956025983066)) (node (lf 6509830173) (lf 120410282221707) (lf 1693419987324829752) (lf 6509830173)) (node (lf 4094009387) (lf 8265082710607389065360) (lf 3178821) (lf 4094009387))) (node (node (lf 10403045515) (lf 16443187381) (lf 53332287299617) (lf 113259898847256)) (node (lf 1252013892092182534) (lf 103916399599773) (lf 62129454063665) (lf 1252013892092182534)) (node (lf 1368103) (lf 14027432077) (lf 208914994659388) (lf 1368103)) (node (lf 26941189349391) (lf 7852466261) (lf 3408225) (lf 26941189349391))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 1612345848116297798) (lf 1490998)) (node (lf 720660063086346376) (lf 1745101) (lf 64329148555315) (lf 720660063086346376)) (node (lf 1035923583082487942) (lf 114363102478534) (lf 3178789) (lf 1035923583082487942)) (node (lf 3288719401) (lf 53332287332377) (lf 3375473) (lf 3288719401)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 53332555817037) (lf 3391869)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 132506789404841) (lf 126456320278586)) (node (lf 121508719730837) (lf 14027399367) (lf 134706483601589) (lf 121508719730837)) (node (lf 3959808043) (lf 132505178595529) (lf 3359035) (lf 3959808043))) (node (node (lf 110512261177481) (lf 1089973376620322962) (lf 121510733389981) (lf 95667175669776)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 1941613) (lf 131956428636256)) (node (lf 88521223381137) (lf 1679437) (lf 136905574121656) (lf 88521223381137)) (node (lf 11879686315) (lf 63228026200147) (lf 3293509) (lf 11879686315))) (node (node (lf 13624369291) (lf 1499191) (lf 12986944728738332016672) (lf 131951596797976)) (node (lf 10268893319) (lf 103915929829532) (lf 1657386792259289136) (lf 10268893319)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 3219847) (lf 56628540203047)) (node (lf 1360112928808026126) (lf 14295916693) (lf 3408231) (lf 1360112928808026126))) (node (node (lf 113811198713999) (lf 1515577) (lf 128108608413863) (lf 1835104)) (node (lf 828750302635262088) (lf 1468216364308684806) (lf 1666395090623021106) (lf 828750302635262088)) (node (lf 7046766631) (lf 113813011087502) (lf 3162407) (lf 7046766631)) (node (lf 3288702993) (lf 66526426767385) (lf 3482023) (lf 3288702993)))) (node (node (node (lf 13355786375) (lf 11289920813158069854226) (lf 6241869853) (lf 3506557)) (node (lf 3422773267) (lf 1116994424494424216) (lf 136905372803241) (lf 119860592590926)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 2039929) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 132505178595473) (lf 3522875) (lf 96218878664843))) (node (node (lf 2885804043) (lf 4094107701) (lf 995415378645057692) (lf 119856431841296)) (node (lf 117108257235091) (lf 4094124077) (lf 7584194637) (lf 136354877866086)) (node (lf 88521156264080) (lf 7315529805) (lf 1794235) (lf 88521156264080)) (node (lf 11879686285) (lf 14295916691) (lf 3457359) (lf 11879686285))) (node (node (lf 95117487743115) (lf 1396146674501730326) (lf 15101296800) (lf 100066027552796)) (node (lf 819738705199775878) (lf 3825606689) (lf 132506990739664) (lf 819738705199775878)) (node (lf 96218610196615) (lf 43435743043599) (lf 3449251) (lf 96218610196615)) (node (lf 96218744414351) (lf 1098999269653364884) (lf 3211625) (lf 96218744414351))) (node (node (lf 927820697673220230) (lf 8120639543) (lf 127558852591782) (lf 2031736)) (node (lf 102814874558611) (lf 13490512007) (lf 16309182643) (lf 102814874558611)) (node (lf 11879653543) (lf 62128917192783) (lf 3359023) (lf 11879653543)) (node (lf 7583703057) (lf 12765570287955625000986) (lf 3424627) (lf 7583703057)))) (node (node (node (lf 11208417415) (lf 133602945179827) (lf 53332555702301) (lf 3408255)) (node (lf 10403094675) (lf 1414163272303001626) (lf 1117020816129196200) (lf 133054732320846)) (node (lf 18143888220177) (lf 6107553867) (lf 66527500640313) (lf 18143888220177)) (node (lf 95669055742090) (lf 132506252353737) (lf 3473729) (lf 95669055742090))) (node (node (lf 9597722763) (lf 12148170901) (lf 1843297) (lf 136349106503696)) (node (lf 117108525703317) (lf 499765) (lf 16108069036) (lf 117108525703317)) (node (lf 1417385) (lf 14832738507) (lf 7852499005) (lf 1417385)) (node (lf 15906218125) (lf 16309182611) (lf 3391835) (lf 15906218125))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 7718363235) (lf 123155772080156)) (node (lf 101715631349911) (lf 175925618933792) (lf 132506722107568) (lf 101715631349911)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 3383707) (lf 100617059360903)) (node (lf 96768768655502) (lf 1720470) (lf 3441003) (lf 96768768655502))) (node (node (lf 97316511015049) (lf 8120639529) (lf 62129454243913) (lf 119858981978166)) (node (lf 120409073868947) (lf 1035941177416278150) (lf 8121131123) (lf 120409073868947)) (node (lf 12416589993) (lf 53331750395921) (lf 3162419) (lf 12416589993)) (node (lf 132503030849705) (lf 14832853203) (lf 3252619) (lf 132503030849705))))) (node (node (node (node (lf 1204363) (lf 1466419) (lf 990912328639266970) (lf 3187075)) (node (lf 6493974569610265067656) (lf 101717107875993) (lf 13282196226605859799080) (lf 113262180548666)) (node (lf 981886983751221386) (lf 5973352521) (lf 13724918087124272185396) (lf 981886983751221386)) (node (lf 1400875) (lf 132505178595533) (lf 3473719) (lf 1400875))) (node (node (lf 110511187370119) (lf 837769598330101906) (lf 123709890977997) (lf 83572547584016)) (node (lf 12013756563) (lf 102816351084699) (lf 199018853187626) (lf 133055537627226)) (node (lf 2214797329) (lf 120410416439435) (lf 16712106216) (lf 2214797329)) (node (lf 7315234859) (lf 8855378520966094717072) (lf 3195205) (lf 7315234859))) (node (node (lf 11476787339) (lf 12685058197) (lf 12986944728738600517712) (lf 119856968712216)) (node (lf 100615582834835) (lf 103916332548268) (lf 1657386792527921232) (lf 100615582834835)) (node (lf 56628003282983) (lf 15906611405) (lf 208914457788476) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 7852499029) (lf 3490145) (lf 1360113478899417126))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 1612345848116297766) (lf 1523770)) (node (lf 828750302635278484) (lf 14228750536) (lf 1666395641519816786) (lf 828750302635278484)) (node (lf 1035927981128999046) (lf 936862535504150670) (lf 3195173) (lf 1035927981128999046)) (node (lf 3288719377) (lf 66526963769417) (lf 3408241) (lf 3288719377)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 6510321755) (lf 3416479)) (node (lf 7674638256168252850312) (lf 136901614182553) (lf 136904835915977) (lf 131953878499386)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 136905641074869) (lf 6936696433977169445004)) (node (lf 3154468875) (lf 114912858284177) (lf 3391803) (lf 3154468875))) (node (node (lf 900812294115631238) (lf 1482805) (lf 123709890928797) (lf 100065222246416)) (node (lf 1220629) (lf 846779546229620890) (lf 925805) (lf 136354475212896)) (node (lf 123705863938201) (lf 5436448843) (lf 16712007864) (lf 123705863938201)) (node (lf 12684992683) (lf 63228026183699) (lf 3342661) (lf 12684992683))) (node (node (lf 13624500363) (lf 31339772796967) (lf 12986944727638820388896) (lf 133051108442136)) (node (lf 12282175639) (lf 4094107697) (lf 132507057856721) (lf 12282175639)) (node (lf 56628003266567) (lf 1695823) (lf 3260675) (lf 56628003266567)) (node (lf 97318524510375) (lf 16443482325) (lf 3424615) (lf 97318524510375))) (node (node (lf 113811198697611) (lf 3825655861) (lf 127558852821190) (lf 1884262)) (node (lf 1269787) (lf 1468229558448218118) (lf 16443662563) (lf 1269787)) (node (lf 3825606697) (lf 1712209) (lf 3162411) (lf 3825606697)) (node (lf 7583703085) (lf 12691900403601361141784) (lf 3539313) (lf 7583703085)))) (node (node (node (lf 10134610055) (lf 11289920815357093109778) (lf 6510321749) (lf 3539325)) (node (lf 5570256915) (lf 1531963) (lf 132506789159081) (lf 123159127523406)) (node (lf 8117414155484147122316) (lf 1044949476249747592) (lf 66528306077785) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 132506252353741) (lf 3375425) (lf 102815948431499))) (node (node (lf 5033287691) (lf 7852204085) (lf 6510338139) (lf 123154966773776)) (node (lf 99516339626131) (lf 4094124061) (lf 7584194605) (lf 133057014022256)) (node (lf 123156108116112) (lf 7315628109) (lf 16242131130) (lf 123156108116112)) (node (lf 15906250925) (lf 133604958691475) (lf 3490127) (lf 15906250925))) (node (node (lf 112709673787531) (lf 1396146124410372118) (lf 15101198496) (lf 102265050841116)) (node (lf 1253401) (lf 175925887434800) (lf 132506990739632) (lf 1253401)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 3482023) (lf 127005338443943)) (node (lf 792729753094504590) (lf 14161600663) (lf 3342697) (lf 792729753094504590))) (node (node (lf 44532435656719) (lf 3825639449) (lf 127008761233574) (lf 131953073193006)) (node (lf 120407060603027) (lf 15503843527) (lf 133605898215603) (lf 120407060603027)) (node (lf 12416524455) (lf 53331750412305) (lf 3440943) (lf 12416524455)) (node (lf 97318524526737) (lf 12765570287955624935450) (lf 3539315) (lf 97318524526737)))) (node (node (node (lf 13355901063) (lf 102816485367955) (lf 6510321693) (lf 3441023)) (node (lf 12013707411) (lf 1414163272302936090) (lf 1117024664621220008) (lf 136353267253326)) (node (lf 2214830105) (lf 6107521035) (lf 1693419988130267224) (lf 2214830105)) (node (lf 102266125508746) (lf 123709085524113) (lf 3506497) (lf 102266125508746))) (node (node (lf 10403029131) (lf 16443154611) (lf 53332690018385) (lf 1245208)) (node (lf 954862087250813074) (lf 499757) (lf 15906472108) (lf 954862087250813074)) (node (lf 1482921) (lf 15906480331) (lf 7315628093) (lf 1482921)) (node (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3490139) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 1884387) (lf 126454307012636)) (node (lf 101715094462601) (lf 178126521466952) (lf 1085497268139327664) (lf 101715094462601)) (node (lf 127005875364007) (lf 114912858300615) (lf 3490065) (lf 127005875364007)) (node (lf 96218677297294) (lf 1622166) (lf 3457387) (lf 96218677297294))) (node (node (lf 97317584773263) (lf 8120639513) (lf 66527500755017) (lf 123157516910646)) (node (lf 120409073868939) (lf 1646665) (lf 7852679253) (lf 120409073868939)) (node (lf 15637815465) (lf 62128917192777) (lf 3277107) (lf 15637815465)) (node (lf 132503030849681) (lf 14832853195) (lf 3375481) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18b235ec3b907b1 0xda2316c1f503d2 0x172a35fc36d061a 0x18142bb46c18c36) (w 0x11ec35745778b9e 0xfac32546c38d56 0x165a363c47b0d8b 0xfac32646c98c36)) (q (w 0xda2365c6b90d5a 0x1682366c06d0712 0x1b1435545a18ab6 0x181430146c58d6a) (w 0xb74290859b0c07 0x1b3e30d85748b37 0x1522368c47b0a3d 0x1862369c55d0c32))) (q (q (w 0x15242e186d58c36 0x17fa36cc44d0daf 0x11ec36884650d82 0x163630d858c8db7) (w 0x1b7633883830c55 0x4ec2d685c10ad1 0x155c2e846df85be 0x992371c46b0dc3)) (q (w 0x1b542ff46e582ee 0x15d2373c5490dab 0x5ec24f45758d92 0x1bae00b836a8dd3) (w 0xb9a376c61b0bc9 0x157a377c389071e 0x5340e3455f8b92 0x188e31185488de3)))) (q (q (q (w 0x3341ef45598ab2 0x19b421b866a8de7 0x1bde0c681c88deb 0x133237cc6630cce) (w 0x179416e844d0a3a 0x15f237dc5970b86 0x8542b2857d8c0e 0x9d412842158276)) (q (w 0xc3c236849c8dfb 0xe1c19183648dff 0x1c0e15c82d68e03 0x172a382c30d07bd) (w 0xe1c17345cb8dda 0x1c1e18682fd0ddb 0x165a113c239044d 0x57c23847098b1a))) (q (q (w 0x1c36244852e8e17 0xfba387c39108ad 0x182a1f7c54d0b72 0x17242e3454d8aba) (w 0x112c2dcc59f0abb 0x16d62f685b48b8f 0xe7422b47118c42 0x16de2e485b68e27)) (q (w 0x166238ac5550b09 0x2238bc60d0c1e 0x1c6e07b871981f6 0x170c2ddc61b0b75) (w 0x163e307858e8e3b 0x1c7e07a80f90011 0xd92390c38b05cd 0x109c390472385ee))))) (q (q (q (q (w 0x187e30f85488e43 0x155c2bc45558aaa 0x41400381028e4b 0x4161c282e68207) (w 0x16062cb861b0b01 0x1c9e266855b0bdd 0x15242bc85ed0c41 0x15ea394c1cb0af3)) (q (w 0x57c135472b8ab6 0x1cbe307860c8e5b 0x19fe33f82750d5d 0x15aa398c5a505bd) (w 0xb6a2a9c13b0aa6 0xeec1ee456b8b72 0x16ce30d85b28e67 0x14aa2dec60f0b79))) (q (q (w 0xfbc2d3473584da 0x43406043ef85be 0x1ca086c24707a2 0x91e1b583650092) (w 0xcf4213810300a1 0x1cde0af81de8b4f 0x152416d86c90c31 0x762364c2c10c33)) (q (w 0xe440fc84db0362 0x1cee23d84688e73 0x30239ec45d0ce5 0x6640ed473f847a) (w 0x13723a1c06f0e83 0xed41ee47458e0e 0x135c189849c8e8f 0x155c2f5474989b6)))) (q (q (q (w 0x197420a86a08e97 0xb8c17283a88e9b 0x176630d85d88753 0x1d3e15d818d053d) (w 0x17d23a8c1e705b9 0x11c04345f58c0a 0x186c2f847538082 0x151438b82d88c37)) (q (w 0x1c5e092841f0582 0x12942ecc5d90c15 0x1d5e30d85e48eab 0x160a3acc3b105cd) (w 0x17c22c1c5f30c1e 0x13a42a2854d8a9a 0xc5a2f8c20f0576 0x1cbc300475b8306))) (q (q (w 0xb62300c5210a82 0x1c2414e475d8b2e 0x152e303854a8e13 0x1d7e09d80010aca) (w 0x19d20c7c189031e 0x183c2f9476189fa 0x1d960f084da8ec7 0x17ce2f9860f0b99)) (q (w 0x1d9e0e4857505b5 0x9823b4c1e70572 0x113a3b5c145040e 0x1cbc2f3444f87d6) (w 0x1db627e84ea8bcf 0x19423b7c1ad033d 0xb9a328c27304ea 0x156c2ca4771871a)))))) (q (q (q (q (q (w 0x107c15d85448ab7 0x1dce0a6846a8b2b 0x161a3bac58d0c15 0x7ac26645878aae) (w 0x155c2ce41eb8706 0x19b421c86688aaf 0x155e2ab85ea8eef 0x1604129477985ba)) (q (w 0x11e418b458185b2 0x177e2f685de8ef7 0x6cc0ed45918b22 0x5d40ed477d835e) (w 0x161e2c385d08eff 0x17462548591053d 0x129a2edc60f0bb5 0xa6a2c8c29f0b22))) (q (q (w 0x109439047818ab6 0x114a390c45508ae 0x79c31c47838722 0x19de0e081e90cee) (w 0xf7a3c2c4af0a8d 0xd7c1ef478785e2 0xf7417383c908a6 0x12bc26547898f0e)) (q (w 0x173e30285ce8f17 0xdb2302c6e502c9 0x109c17346e585ee 0x1e3e17883648f1b) (w 0x12723c8c02107bd 0x1e4e26a84db02fe 0x1d923cac2f907c1 0x81c1354797895a)))) (q (q (q (w 0xa5609e82948f33 0x144a3cdc3c905cd 0x1e76293852f048a 0xf623c6c4250f19) (w 0x11e4297479f86be 0x60c24d47a184da 0x14ba3d1c5270a56 0x1d542a347a582fe)) (q (w 0x1e9e2ef84a88eab 0xd92082c38b0209 0x1c9c2bd47a98722 0x1c9e0bb81648af7) (w 0x1692302c60504d5 0x152e16f80010a96 0x826104820d0ebd 0x8361ee83c908a9))) (q (q (w 0x11522d2c39d05cd 0xb9a3d5c4570682 0x15ac224402d805a 0x1c2638482da8ad7) (w 0x1eb629381830a55 0x1b562a486d50a45 0x1b5c22447af89fa 0xfcc2de861c8f63)) (q (w 0x10dc20787b38a92 0xc4c18684748f6b 0x115409883a68f6f 0x1ee617282e308a6) (w 0xf523ddc347097d 0x12bc25243d587ae 0x5418880308f7b 0x13723e0c1810f7f))))) (q (q (q (q (w 0x11e426e47c38912 0xe5c2d247c583c2 0x13540db87ba8b4b 0xbdc1f047c789ba) (w 0x1dfe3bf81de8f93 0x1f2e026804506d1 0x1f3623e837f098d 0x155612985550b09)) (q (w 0x11c22c2c05300a1 0x11323e7c15b091a 0x5d40b247d186e6 0x1f5630e85488fa7) (w 0x1ec23ebc41f0f61 0x183c30e47d9881e 0x1504306c5490c1a 0x16be2d782de8c1f))) (q (q (w 0x119230ec60b0a85 0x18923edc4c70b96 0x152415087dd8ab6 0x1f7e17e83d88543) (w 0xf722c4c5a30b11 0xd9200fc3d9003e 0xdb22d1c3690036 0x1e563ca82f9002e)) (q (w 0x14ba3efc01f0fbd 0xdd426547e18512 0x1b4637386d08fc7 0x98c132801d02c9) (w 0x188631085488fcb 0x131c2f5c5eb0bda 0xd1c1a184528bdb 0x1b9e37385248fcf)))) (q (q (q (w 0x14ba3f4c47b08c9 0x1fae248847102ee 0xb7a3f6c15b08e1 0x179c2a045a98b52) (w 0x1ba423b47ef898e 0x122429346e988de 0x1fce01180888fe3 0xb7a3fac17b0935)) (q (w 0x17242df45ad8b5a 0x1f763ee85488fef 0x45a3fcc47908c9 0x1f7414e47fb80be) (w 0x1b5e36b844a853b 0x13523eec2f707b1 0x15642df47fd8912 0x16fe38885488ab3))) (q (q (w 0xcec229471186ae 0x27c39f47ff867a 0x200606487468e7f 0x169a3dcc42f0f71) (w 0x10dc3ec45a78862 0x15462a880008fb3 0x4ea000c54f0001 0x159c09d454f8aca)) (q (w 0x4ee2b4813a8acb 0x152216fc5ab05bd 0x17242b145498c4a 0x159e30385b08ac7) (w 0x15ba2b4c6070ad9 0x18242b2456d8c0e 0x15be2fe85a88acb 0xb7a000c5e30001))))))) (q (q (q (q (q (q (w 0x17042a842df8bc6 0x16a62e085ac8aa3 0x169a2d5c17b0dfd 0xcf422943498692) (w 0x16b625784c68b4f 0x6dc09e849d09b9 0x17063c985b1897e 0x13242a182cf0a41)) (q (w 0x1b4c3a5872f0bfe 0xb622e4c6210faa 0xc743d945e3856e 0x181e1a384da8bfb) (w 0x1b7a304c3070dbd 0x9aa312c47f0902 0x29430246ff8e4e 0x1b4c2cb4727800a))) (q (q (w 0x200e2f584ca8f67 0xcaa402c58904a5 0xdac1b288078092 0x13740db84be9013) (w 0x7d4265480b89aa 0x203e1d987dc901b 0x1fc2408c2bf0aa5 0x155c16d48138a12)) (q (w 0x16fc1ac48158572 0x179e2f385428b7f 0x1f1a40bc7b305b9 0x12bc40148198912) (w 0x206e17d83e09007 0x136a40ec7b305b1 0x207e0f08547095a 0x1502410c60d0a89)))) (q (q (q (w 0x20963068823895e 0x22413c0c307bd 0x13ec27348298032 0x15942ea84829057) (w 0x20be0248008905b 0x1c42418c3b10fbd 0x12d436f4711863a 0xeac1ee44b7896e)) (q (w 0x9b427d852a9067 0xae430c48358a8a 0xb742ab84cc906f 0x1c9e05587269073) (w 0x20ee17483ab07b1 0x34177483d87e6 0x20fe09482d885df 0xefa411c4fd1045))) (q (q (w 0x21061ef83d9014a 0x122c237484385e6 0xc3426a484585e6 0x78416e4847861e) (w 0xd6417783569093 0x212e06783de85df 0x2240dc0d31035 0xae42a1484d8776)) (q (w 0x1292428c4a1109f 0x175a429c3370662 0x16e422448558aa6 0xa40c2485785b2) (w 0x216639f80e8830b 0x216e23b830f08e1 0xb7242ec2fb07bd 0x324004485f8b2e))))) (q (q (q (q (w 0x2c40564861819a 0x219625684de90c7 0xb5a433c51b0a89 0x140c25b827d03e6) (w 0x21a62a385450a0a 0x2102435c4b5098d 0x210a436c2e3061a 0x11e4432484385c6)) (q (w 0xb84245880a90cb 0x21c61d584ea90df 0x21ce1bc81f50999 0xb9a43ac26d05b1) (w 0x58a43bc42d0856 0x21e6238846f0042 0x9ac13482390455 0x212642484de90f7))) (q (q (w 0x14a243ec26d05b9 0x124c173487f84da 0x2176069885c9103 0x1fc4441c3cf0f39) (w 0x124c3ce48858912 0xae416c488785c6 0xf7c23682689113 0x222e14580cf0a5e)) (q (w 0x1e72446c2b905b5 0x642447c2e30626 0x139a2b6c54f0ada 0x1174448c61f0bea) (w 0x2256110826a9127 0x144a44bc2850a55 0x12443f048998492 0x227601480ea9137)))) (q (q (q (w 0x144a40ac8150999 0x227e3d1849b027e 0x225a2b5c2b90ad5 0xdd42d648978a16) (w 0x228602d80868b5b 0x202a2f5c5eb0999 0xbdc23748a38926 0x229e22e8464914b)) (q (w 0xf7a454c50f0a55 0xb72375c2f90dd6 0xf2c17344c5898a 0x125424481649157) (w 0x1bac417836a915b 0x13a2417c2f70e46 0xf7a457c5010416 0x1f7417b882f014a))) (q (q (w 0xb8c1788840905f 0x22ce02383689163 0x2b245ac6eb0011 0x13f42a240b5816a) (w 0xf861d583e0916f 0x22e60f781f30aa5 0x526240814908cd 0x852240c24f0a41)) (q (w 0xc641b448bb8462 0x22fe1748464917b 0x17e62d485f90a0d 0x23061de80d107b9) (w 0x1dc2461c33f09a9 0xe344514771870e 0xe343c748a385ce 0x231e1de83dc918b)))))) (q (q (q (q (q (w 0x13e429980a3044d 0xdaa113c3dd0a56 0x201e17b8723100e 0x202a2d8c33f0b61) (w 0x16c43c948c39186 0x2024187880a8b63 0x23261c682e10a62 0x22923cdc33d0f35)) (q (w 0x11e440548cb8912 0xda4174832108ca 0xc2423248cd86d6 0xe1c1c68758919f) (w 0x160610785808eb3 0xbdc1ef80a50fb9 0x2a405087c891a3 0x234e12e852a8f93))) (q (q (w 0x154a46ac17502c5 0x131429248d7834a 0x15743018597089a 0x1316311861f0da6) (w 0xf62292c10508ad 0x39246cc2f1077a 0x41422948db8192 0xfee1fd83d891bb)) (q (w 0xf6246fc2f106ca 0x1841b348e185e2 0x85e2be821691c7 0xa7a472c3c90fbd) (w 0x161c23248e78ab6 0x140c25b48e984a6 0x19fc29044b78a0a 0x7405280088a07)))) (q (q (q (w 0x23b617c83de91d7 0x1a122b5c40f0ad5 0x171c44648ef84fe 0xaec2a345c7881e) (w 0x155e2ab878a91e3 0x215a479c06f06d1 0xb6242bc3eb04fe 0x151247ac279057a)) (q (w 0x23de15e82d9046e 0x23e60f181e50a9d 0x10c6218842f05cd 0x9dc16c48fb88a6) (w 0x79409d48fd8566 0x74c46a413b83c6 0x1a40ee41d38032 0x23fe0ff81da91ab))) (q (q (w 0xdb2480c1f903b5 0x59c0ef490380de 0x1dbc0ef49058efe 0x55c238490783ba) (w 0x242e19d832a9213 0x243608a809d0231 0xf7a487c17b02cd 0x55c0ec49118036)) (q (w 0x44c0dc805e9227 0x1dbc0ee405f8222 0x245e0ef8662922b 0x1dda48cc8ed0eed) (w 0x1bd417383b10f3e 0x3ec38b86528f3f 0x9b420380a10012 0x1e8c29784fb079e))))) (q (q (q (q (w 0x1f6c23c847b0cea 0x1f74174866f0e7a 0x1e7c3ca83d907ba 0x19c41d88531095e) (w 0xe241c7839505ce 0x19b437a877706de 0x101c05080088713 0xda41e780670e2f)) (q (w 0x1ddc39186f50f46 0x1f6a3cfc3dd003e 0x11743b086db087e 0x19ca21fc67508f6) (w 0x12bc21f86db8a62 0x1c8c337866d0dea 0xba433883890eee 0xb9c1c483d90f3e))) (q (q (w 0x3dc15d8652887f 0x12bc0c680090b22 0x168c3e586670e7a 0x101c29a853101de) (w 0x1ddc391866f0dea 0x1e142ec84a68b23 0x1cf415d84af031a 0x1bd429a85310cce)) (q (w 0x1d3c3ba87848bb3 0x176432947758576 0x198c2c8840910ee 0x19bc37a843f0d9a) (w 0x1ddc1c486710e46 0x10fe1c487770f1e 0xe243bb806706d1 0xbe403583668b23)))) (q (q (q (w 0x7243cb84a68f1f 0x174c2e6872b0bb6 0x1cf423c818d08ca 0x101c29a87c70cce) (w 0xba4391866f0a62 0x1ddc1b2836900c2 0x2841ee47978dea 0x1b433187970f3f)) (q (w 0x1bd41dd843f06d2 0x2221fc3890eee 0x1ddc3c7843f0b22 0x1ac1b5443f8712) (w 0x63448b459185f2 0x344255890f030e 0x199c2e683dd0bb6 0x1cf429a880b119a))) (q (q (w 0xdac17b866f0a62 0x241dd83210632 0x10fc19383890b22 0xf623c7c6f50eee) (w 0x241dd878f06c6 0x10fc19383890b22 0x223c7c7770dea 0x1e7a3cbc0d101a6)) (q (w 0x2454482479f8776 0x5140a686630a6a 0x173c3cb846b0cca 0x1cf43de85dd07ba) (w 0x19bc00483bb0a62 0xba417b82f906c6 0x1ddc37a83270632 0x1e3e21f878f0ce2)))))))) (q (q (q (q (q (q (q (w 0x2248ac3bb07b1 0xc9c1c489150b22 0x1e3c21f87770dea 0x1ddc3ca87168713) (w 0x1cbc3c2443f8dea 0x9b447445918b8a 0x1d84293852b08f2 0x199c10785f109f6)) (q (w 0x194c339873d0a6a 0x199420488770a62 0xf740618797087e 0xf6417882e90dea) (w 0x21d4295443f8eee 0x1cbc2ca84fb0ec2 0xaec2e985cd0b42 0x1c5e44185268b8b))) (q (q (w 0x15741b7844f0c7d 0x199430a87c7019e 0x11ec2f885950ce2 0x11e438b86750ec2) (w 0x102417485c508ca 0xbc443b86530246 0x18ac33686f50eee 0xf7439e86730712)) (q (w 0xf6429885350cce 0x13ec1ea444f8dea 0x4242ca80af0be3 0x163438385630c16) (w 0x17643a786710b26 0x11ac0a281df0cc6 0xbe417484630b8a 0xaec29886730eee)))) (q (q (q (w 0x48c37a85350cce 0x19b420f83890c56 0x11439e865307ba 0x3bc07d87cb0096) (w 0x10fc22784070a62 0x2be1ec86f50eee 0x1cbc04d85f10b29 0x19c446685cd07ba)) (q (w 0x107c15d8755095e 0xb9c1b1835f0632 0x13a2084c2f10642 0x4e402f4123841e) (w 0x1cf408486530172 0x14c420283ff0cce 0xb9c00488010a6a 0xbc40578321064e))) (q (q (w 0x1bd43bb83d905f2 0x1e7202fc3890cda 0x1d5c26340af913e 0x1d8423d84e70173) (w 0x118c05741098cea 0xe0c25781090762 0x19c433683890c56 0x1bd41dc86730e7a)) (q (w 0xd921b1c05f0756 0x4241b182f1111e 0x1ddc3388383095e 0xeac1c4862b0cda) (w 0x10041dc873d0ce6 0x1192084c05f0dea 0x1cac2e786f90f8a 0x129a1b1c5e10bba))))) (q (q (q (q (w 0xd340c68363095a 0x24037803d0cc6 0xda42d182e900c2 0x2314173838706ca) (w 0xff420086670212 0xec41dd87770a6a 0x1bd402f83b90e7a 0x4262f984e680bf)) (q (w 0x2ba1b1c0171231 0x160c12a440585e2 0x14bc27d826d09ce 0x23ac1ef443f8a4e) (w 0x118423b844f87b2 0xc9c02f866f05ee 0x1bd435e87770dea 0x1ddc02f866f05ee))) (q (q (w 0xf641b1884c8ac7 0x19bc3bb82f706da 0xd8e37a856300be 0x1bd4298846108ed) (w 0x1ddc02f866f05ee 0x1c040f586708b07 0xc4c36782e70bca 0x63423781cd08f2)) (q (w 0x18ac29a866708c2 0x14c403087230712 0x1bc33186f50cda 0xbdc2b1836d06c6) (w 0x5143bb805f0cde 0xec43ee43638b06 0x1ddc02f866f06c6 0x161c235405f8dea)))) (q (q (q (w 0x182c3c2436384aa 0x158e2bd81ca8713 0x15ee1b288c50dd9 0x184c3a581f50f15) (w 0x28c00445838f0a 0x59c09e819e8b0f 0x24140258907120a 0x1656485836a8b27)) (q (w 0x22322e2c0a907b9 0x101a2abc1f50aae 0x57c13443298652 0xbdc02789048bb3) (w 0x58a2eec36b06d2 0x1786237847702f6 0x218a2f8c0a70c09 0xbdc23b45f3877a))) (q (q (w 0x185617b85e08c27 0x4fc0bb822b04c9 0x71a367c87b02ca 0x51c3af46ed83d2) (w 0xecc1ee4147829e 0x139e22e84e6829f 0x11e427d85e70991 0x13aa2f3c52f0a56)) (q (w 0x1cac0e346f58ec6 0x1c1e10782508e03 0x71a3a7c2f707bd 0xc8c1b445758aea) (w 0x1d5e010844e8eab 0x21ea3bbc2fd07bd 0x11da3c7c6cf0032 0x14823cac0190036)))))) (q (q (q (q (q (w 0x2ac1ee479789fa 0x1da60c687688f8b 0xdaa426c36f1179 0xe361c6880b061e) (w 0x412431c48908e1 0x17a43ac457085e 0x5143cc488388aa 0x6fe0df81428f33)) (q (w 0x13a244fc3cf0a55 0x18c31548cd88ba 0x15e40e648e98cd2 0x534394490b829a) (w 0x1e063c085488e53 0x15442b949158572 0x11441445518322 0x8a22b9c1db03b2))) (q (q (w 0x12fa414c2af0a66 0x246626b84dd0686 0x5dc11c82590525 0x5f40bb81d88527) (w 0x9e01380e49237 0x247620f840f0cb5 0x1a6e1bb83830d35 0x247e35483eb0c8d)) (q (w 0x112a490c5a509b9 0xc741ab4923881e 0x249618e835886af 0x1a72493c15d04d5) (w 0x1eac21a469d89fa 0x28c414492988aa 0x1174340492b855e 0x24be15681de925b)))) (q (q (q (w 0x24c617082e30869 0x3523a6c91d0e99 0x77248ec3dd003e 0x2352499c79502c2) (w 0x664004814302aa 0x19400441558326 0x5540ed893580d2 0x14cc230847082ab)) (q (w 0xe641cf82e6926f 0x5c00e81dc8733 0x24ee0fc81429273 0x1fd4297493d83fa) (w 0x1fd6295851305c6 0x5bc11a83330c11 0x150c2a084c70352 0xb941d241a98992))) (q (q (w 0x18260e78262874b 0x1ae033806b0011 0x67a49fc3750895 0x4f448d81dd008e) (w 0x132248dc17d02ee 0x250e0f4894188f6 0x251610082030285 0x21ba4a3c02b01c9)) (q (w 0x153a437c2e30b4a 0x122426b49498ace 0x10ec18e85be89af 0x252e2d284528b7f) (w 0xfda4a6c31d0cd5 0xe84173494f863a 0x254e25787da92a3 0xbf2084c10908c9))))) (q (q (q (q (w 0x25561df8841000a 0x15aa2f6c4af0bd9 0x129a2b5c43d00be 0x103c3354957831a) (w 0x256e026810692b3 0xb2a4aec52f0ce9 0x1882164c2c90282 0x127a165c45d0dc6)) (q (w 0x6ec3a446e38626 0x13cc055822a92bf 0xb941d344f3847e 0xf724b0c45305c6) (w 0x8fc13144f389e6 0x2596068800892c7 0x259e1ec830f0fbd 0x8aa4b4c04703b1))) (q (q (w 0x25ae13482630146 0x7722eec06f0bb9 0xe8c474496992d2 0x5ec0ee496d8722) (w 0xb841c6496f82fe 0x25c624a8918871b 0x25ce1ec830f0a5d 0x25d6315812b0cd9)) (q (w 0x25de34183750cf5 0x3b24bcc42908a9 0xf3c44c497b8176 0x249e069892692fb) (w 0x25c22eec0030bb9 0x10dc2e34971827a 0x24fe21c893e8b8f 0x215a2fec43b0bf9)))) (q (q (q (w 0x57443d48578252 0x260605085c492ff 0x1dba4c1c45d08cd 0xda40ee81df009e) (w 0x84236890e8edf 0x18a41bb8658930b 0x26260d8819e930f 0x25a44c4498b809e)) (q (w 0xb8425f498983b2 0x263e23c8918931b 0x15ca4c6c98d0939 0x216c24f49918096) (w 0xe9c229449f88e2 0xe9e17182e50792 0x14a2242c8550909 0xde434b45298912))) (q (q (w 0x1bc00446378c6e 0x18fa4c9c07110b7 0x11ec35d4995819e 0xc7425546bb8d66) (w 0x143628684f8932f 0x9924ccc4fb09f1 0x8640a1499b819e 0x267e1e58512933b)) (q (w 0x1ada4d0c52b12ce 0x6942b649a389fa 0x26961e780ae834b 0x7a4d3c47b0a41) (w 0x164449f49a98772 0xb0c10c82ae8b23 0x26ae0688264927f 0x740ac899d04c9))))))) (q (q (q (q (q (q (w 0x26be45c85ae935b 0x224d8c0a1055d 0x249c4b249b3808a 0x88c10c851292cb) (w 0x24fe07c893e936b 0x26ca4d0c9a10a5d 0x263448c49b3802e 0x26de0af8262931b)) (q (w 0x94a306c60d116d 0xf2c00f49b9841e 0x19c09a49bb8a26 0x15de2bb81ca937b) (w 0x1a8a2e8c18d0ba1 0xc7435049bf88ba 0xe6c17346978d2e 0x21e624488789383))) (q (q (w 0x19a24e1c0f10ca5 0x249433d49c58876 0x1c063808548924b 0x250a35ec30d0d79) (w 0xb6a3bcc1e90ef2 0xa1406a494383d2 0x271e0038003051a 0x44c087805d0865)) (q (w 0x11c01e81be9393 0x205e13a8816837f 0x200a14ac1410529 0x6dc04649cb86f2) (w 0x105c2d441bd837a 0x20fe13f883e939b 0x21aa408c2bd1021 0x22e42fd486b86f6)))) (q (q (q (w 0x106c20b85ae8bf7 0x8dc2fd8506939f 0x17ee40885428a0f 0x27323e8c3e70fa1) (w 0x3c0a849cd8836 0x11c44b7849e82a3 0x2746029810e92df 0x129a3a0c0650e81)) (q (w 0x1bc0ed49d38bbe 0x182c43387b093ab 0x1f442a989cf0da6 0x1b4c2e188f505b2) (w 0x23aa433c6d30b2e 0xc9c1b448eb864e 0x78441b49d780ce 0x135c0d8891893b3))) (q (q (w 0x27761d184da93b7 0x115a473c8e70a91 0x10bc1cc49df8726 0xfda4f0c45708aa) (w 0x248a1fbc5470946 0xdec4d749238706 0x278e00c890e86f7 0x21c22b4c5690a9d)) (q (w 0x124c490487189f6 0x11ac182848693cb 0x6343c049e788ce 0x27a61d184568f03) (w 0x4ea4f5c39109b9 0x7940e349ed939a 0x22020e3c215028e 0x27be26d84dd0972))))) (q (q (q (q (w 0x27bc4a8c39b12a1 0x27ce0c6829a93e3 0xcd41e285f90466 0x163439785470a8a) (w 0x15ac2cb8599060e 0x103c15c82db0b8e 0xa6c04a88ba8467 0x16c0464307853e)) (q (w 0x25a449c85868ad7 0x16660af85d904c6 0x17e64b4819f03b1 0x279a3f6c1830fd9) (w 0x20da45dc5530bae 0x54c4b549f583d2 0x27e6099845493ef 0x1aa232ac2750ca9))) (q (q (w 0x77433149fb881e 0x7c60f882dc93fb 0x135a4ffc041022d 0x77a500c1bb0366) (w 0xdd431c4a0380e2 0x26d2319c69b0c66 0xddc34a4639879e 0x1a6e224844d081e)) (q (w 0x1372410c40f1041 0x28161ca84950406 0x190632888ef0c81 0x1d9a328c1e90c31) (w 0x18ba477c1e700c6 0x1f8a503c63d04ea 0x103c31a47e383d2 0x28263d987508c6b)))) (q (q (q (w 0x106620e84190b5d 0x199433a82751039 0x282e13e8810883b 0x11a60a6857708d1) (w 0x25aa140c58b0501 0x8042b5457782b6 0x162e1b780908ad7 0x19824b5c811139d)) (q (w 0xe542b54a0d8582 0x283e02e81108ad7 0x28461a6890d12b5 0x284e21580bd0221) (w 0x14ba50ac0bb01c5 0xa1c44e4a17892a 0xa0c10e899a913b 0x286e0f488169433))) (q (q (w 0x14aa50ec0530111 0x284408a4a1f936a 0x2886107829c9423 0x18a6092812b0c51) (w 0x288e146850b0a55 0x50a512c28d0285 0x1982513c2c50586 0x9d434f46558caa)) (q (w 0x6e40884a298cf6 0x142c29441b9858e 0x6b60d681429457 0xd32516c14d1305) (w 0x1a3a040c0830102 0x21644cd4a2f831a 0x51423a4859819e 0x28ce094863e9463)))))) (q (q (q (q (q (w 0x191632283eb0d3d 0x1a4a51ac3750db1 0xfac3134a3787d6 0x112c32283770c7a) (w 0x28dc32146278892 0x191620f86608c7b 0x2fa51bc40f0c4d 0x2fe087811507a2)) (q (w 0x28dc31a891f0d35 0xf5c23b46278c4e 0xd04219463584ba 0x15602a808a8d37) (w 0x1ada48fc0fb080d 0x23ac3914a378f5e 0x1ba437187dd1086 0x1b8e24f82f7114a))) (q (q (w 0x1c9c43d80210d9d 0x4fc2bb402187be 0xf8617483e08aef 0x2102475ca370d71) (w 0x28de17b87dd0796 0x246251cc47b0dcd 0x13d41ee4a3b891a 0x1cfa51ec0cf1336)) (q (w 0x266c1ee80e7079a 0x33c44e473f819e 0x7ae23d81ea913b 0x23322f5c47b0bd5) (w 0x1e2a51fc6b71346 0x5fc23843838706 0x107c4c34a4182b6 0x6f220fc7b10db2)))) (q (q (q (w 0x6f625e84bb0686 0xd5a25dc4fd0da1 0x10e43e843578876 0x1f4621b89228873) (w 0x2782491c2e313c9 0x2844d94987825a 0x10ee21d894e9367 0x20824a7c20113e1)) (q (w 0xb8c1d24437886e 0x1ae451f86b0874b 0x27960d881429043 0x223bac0f10ee9) (w 0x57c24f49f18442 0x1b9c3d786ba947f 0x26364c687489487 0x23aa314c6290cd9))) (q (q (w 0x1f5c32b48eb9486 0x257c4c647d78d16 0x26340bd85f892bf 0x172c2354a439232) (w 0xdb41b782e90f16 0xba441345cb86d2 0x27de09f89f6948b 0x1b8a3c8c79102c9)) (q (w 0x2294309874f02f6 0x19ac20a87748dc7 0xe623bac6670ca6 0x474315420d841a) (w 0x11aa08ec63f0ca6 0xeac17484ed0f32 0x19aa3ccc3dd07be 0x64c0a14a479386))))) (q (q (q (q (w 0x292e0a989689493 0x17fc327847b0f2d 0x1b4c1f586c50d96 0x34439948eb91d6) (w 0x29360bc81648e67 0x193432584bb0c9d 0x14c43444a4f84fe 0x193415c883e94a3)) (q (w 0x293c475464d8d1e 0x3443024a4f887a 0x12bc0d44a538442 0x147428d83e30d96) (w 0x23ac52785e50c16 0x14cc0d4c43d0da6 0x191c13f8a3891d7 0x1934298840f0d46))) (q (q (w 0x28cc36987b10b2e 0x22e20d4c8eb0352 0x16bc221883711ea 0x165c305886b10d2) (w 0x188415c86d30e96 0xf9c31e86cb0d8e 0x10f447581a907c6 0x19bc25d86728353)) (q (w 0x4ec30c44bb8ce2 0x1ec44e789cd1022 0x3a605980e88c8f 0x21ac35989af1281) (w 0xf8c28b84fd095e 0x12bc2e4464d87ce 0x273c41145c98d76 0x266c13682dd1172)))) (q (q (q (w 0xeac2e484eb040e 0x23d432680cf07ba 0x182c2f2859707ce 0x13ae3ea87630da6) (w 0x179441285050c99 0x13ae27584430da6 0x33c1ee83ab1125 0x13ac35889a30d6e)) (q (w 0x14cc25dc1a90976 0xb6415c869089d7 0x21ea2e4c51b09fa 0x12da326c26b0156) (w 0x1b444a084cd06fe 0x9f436985e508f6 0x1f6452844b79472 0x7bc47a86de8d67))) (q (q (w 0x106c20b837f03e6 0x1ec436c88370b2e 0x12da359c6b30da6 0x1acc3378a3905aa) (w 0xb5633884eb0976 0x16bc13488b910f9 0x11ec39d886b028a 0x103c3c244b791ea)) (q (w 0x1ace34686a30572 0x11ec25b84450bd9 0x179430585cf0d66 0xf8c369861f0b2e) (w 0x33c1ef82e907ce 0xb5406783dd0772 0x12de0d484eb0976 0x145c2a384a108c9))))))))) (q (q (q (q (q (q (q (q (w 0x187c21b860b0b9e 0xae420787b50da6 0x12dc358868f0d4a 0xf7c1d583b905d2) (w 0x12ec16a80cf07ba 0xb6a0d4c1a909d6 0x293404542d58aea 0x4b408744a18fa6)) (q (w 0x4960928652896f 0x8ec11e811b13a2 0x3d400444bb8456 0x6a433a44eb824a) (w 0xfd641983f48353 0x1dda28bc3d3022d 0x15d61ee83bf05c6 0x17d41f589950f31))) (q (q (w 0x1cf430f87b10b9e 0x14cc4ac866f0ce6 0x1aee02788b28d67 0x1d12363c06511fd) (w 0x1b2e3d982dd03c2 0x147c13e847f0c8d 0x180c27e87af11ea 0x1d1636985970c3e)) (q (w 0xb720f8c27d03e1 0x16a409d86191416 0x23d43da831b0b5e 0xf9c1f186d30b2e) (w 0x16a62fe86688637 0x26541ee83ab0635 0xc6e3ec866307d6 0x1ed42d4831911e5)))) (q (q (q (w 0xdbc4ca83dd0756 0x1f6420783eb0dae 0x7f4525431b8636 0xb8419f87928eef) (w 0x1b2a3ccc80906ca 0x19344d585ab04da 0xf741ef83b50156 0xc6c359800901a2)) (q (w 0x230400446cb8352 0x189218dc31b0d96 0x23d428f85430356 0x105c27e82b9106e) (w 0x1b4c30585ff0b2e 0xcce36c87b10666 0x105e0fe815303b1 0x23d430683e713d9))) (q (q (w 0x165c15c8745106e 0x9f436f46258da6 0x6ac1f183e70836 0x23d430682d90a86) (w 0x13f415c88370666 0x1a8c369860b0b2e 0x1acc18d86890d4e 0x146c4e685448667)) (q (w 0x20dc47a82d90276 0x1b4c30585970572 0xc6c335413b87ce 0x146e433869c8637) (w 0x1a8e28f88650a85 0x1b52353c5350635 0x1ec413f883f0a7a 0x193a29ec6d30b2e))))) (q (q (q (q (w 0x190c32586258c4a 0x14f636780cf0a7a 0x1a3444688f513d9 0x1a3427386908c9f) (w 0x1ace2e485450572 0x193a09dc13b0d21 0x1724359813b09ce 0x1b4c305859707ce)) (q (w 0x14f209dc61f0bea 0x102433184070e4e 0xbfc323453d8f62 0x11e437385b104fa) (w 0xdbc29e88f51186 0x1b4c2cb81a90db2 0x14f635386630636 0x33c31e86250d89))) (q (q (w 0x14f41f587330d9e 0x1a9c18d843d0cc6 0x273c25685fa8a7b 0x9f423c830909aa) (w 0x182c27e87af0a3e 0x17ee36985ff06de 0x26242d583650a35 0x136c26e86a30342)) (q (w 0xb640f0827d1486 0x17ec34882b9106e 0xdbc3d8860b0b2e 0x146e36985ff0db2) (w 0x273c254818b0aa5 0x14e427e82ff0d22 0x1b9c28f85b104fa 0x146c18c88c308f2)))) (q (q (q (w 0x17fc2ed836f11ea 0x1f543d886d90b2e 0x1d641b4451b8da6 0x1a9c28d853c8a73) (w 0x20dc333451b8352 0x12402781db03c2 0xf74067863c8bf7 0x1acc2a283ab0572)) (q (w 0x1bc29c45458b92 0x1a6442882ee8a73 0x1cc42b3845d0d1a 0x16dc369860b1122) (w 0x12b43a442ef8c46 0xae441b854303c2 0xeac29c82ef0d22 0x1024220841b080e))) (q (q (w 0xf8c2e485fb0a8a 0x182c2cb877707ce 0x2430f85f50da6 0x1a9c29e851b0e66) (w 0x1b3a177c1a90636 0xfac31f44418e4e 0xc6c29882ee8a37 0x125c016831685df)) (q (w 0x3f407f8008805b 0xae40c688e681fb 0x1f2a18bc43d0fae 0x1b1c36c841f06de) (w 0x12c07d83170cc6 0x13f4351431781de 0x7840b781a3042a 0x186447382d90462)))))) (q (q (q (q (q (w 0x182c1b782b9053a 0x1f5c36c85970bfe 0x24c07b843d0da6 0x3bc12683170012) (w 0x21f439f409381fa 0x1b1c2b9813703c2 0xeac28d813b0cc6 0x1b4c4ca859707ba)) (q (w 0x3ec025843d07d6 0x24c39980090e66 0xbbc0d4833301fa 0x24c298831a8127) (w 0x3f621d86688127 0x10da09bc7611121 0x19cc33387610572 0x25144ba413b8cd6))) (q (q (w 0x12ec13341a3887a 0x12840d1893f0506 0xe5435d8067011a 0x46c004857500a6) (w 0x33c092843d12ea 0x294c09d41a39466 0x68e04981a90346 0x85609280f909d5)) (q (w 0x242ba83950f95 0x28cc067843d12ea 0x68c51980cf0be2 0xfd20d1c0930352) (w 0x12cc0e3429d881e 0x141415c818d0f02 0xa7421b854701e6 0x182c27089590572)))) (q (q (q (w 0x16f42a4872b0da6 0x199c33580330faa 0x28cc1268009019e 0xa7604981c78cde) (w 0xa7411280c70be5 0x198c51981250a66 0x71a14ec1a30126 0x38a0e3c093042a)) (q (w 0x27437f8267149a 0x198c0e380a70142 0x46c0d1829d1466 0x33c302409d8126) (w 0x2429a84bb1466 0x24c21e809d12ea 0x274298809d0e66 0x24c04e81250e36))) (q (q (w 0x38e22e8996813b 0x654015849d1231 0x46c3bb86c70ea6 0x10f44ba81ff1466) (w 0x19cc39e81368347 0x19bc11080ad0756 0x28cc00480b1018e 0x2740d1813b024a)) (q (w 0x136209bc1a90126 0x10cc1708341093a 0xb1c02d81bb0222 0xedc0a982831392) (w 0x894056826b04ca 0x31c05881370a66 0x4940ff81a30012 0x46c21e8a3312ea))))) (q (q (q (q (w 0x4de0d4809d0126 0x7fc4c089910011 0x24c21e813712ea 0x270209bc1a9013a) (w 0x1d4c509808d0056 0x7fc363805300ca 0x2406383dc8277 0x25d4092811b0276)) (q (w 0x6a404e8a33087a 0x241dd8093026e 0x25d4092811b0276 0x6a404e8a33087a) (w 0x49438d8093026e 0x275a049c093026e 0x1c8402f4137872a 0x68e4e2866a8277))) (q (q (w 0x71e06983df05f2 0x241a10ac0d311d9 0x7a038c15d00e2 0x144bf80d30042) (w 0x2922010c9a901a6 0x99e0ee81df02fa 0x195a010c5350041 0x8214ec2b90582)) (q (w 0xae4384402190ba 0x8601081c685df 0xd920e3c2b913e5 0x1241b54317820a) (w 0xecc1eb83168637 0x9fc41c431780be 0xc6c18b433388f6 0x17c1d9810507ae)))) (q (q (q (w 0xede4de81a2862f 0x97c0ef87750cc5 0xd2421a83cf09f2 0x115c17888fb076e) (w 0x17c35d83d908a6 0x2418b8533019e 0xede0d1802101a2 0x1e8a1fac21d0a19)) (q (w 0x6540a1441f8a12 0x18b44b481db02a6 0x128608d833303c2 0xccc0f089690c59) (w 0xf3c08e84f904be 0x19d42508455085e 0xf641b083f5083e 0xdbc1c9838b020a))) (q (q (w 0x18fc22f8317076e 0x19bc0d180090ce2 0x8402f80d1019e 0x53c082411d8a62) (w 0x181419188f2862f 0xf741d984f505ce 0x8418b88c10012 0x68c02f811d0f0e)) (q (w 0x12bc3bc411d8a62 0x1fa441d84e68667 0x117430586c10c36 0xeac27343b79046) (w 0x128641880ae87eb 0x139a1dbc4fd076d 0xf6225dc5410a9a 0xf3407243f587ea))))))) (q (q (q (q (q (q (w 0x13ae0ed866289b3 0x1794174861b07e9 0x114c1b784c70fb6 0x13f41db84af0812) (w 0x19cc33a847b08ba 0x47402f866f0ce2 0x101c38c813487eb 0xf741ec80cf06be)) (q (w 0x4ec1c981050762 0x8402f84530e66 0xff420283d88277 0x47402f813b084a) (w 0xff44b3413b87ea 0x223c3ce8453080b 0xfd409d84a105c6 0x139a09dc11d00be))) (q (q (w 0x11ec1d584af0172 0x19c4229836f0cde 0x47433984fd00be 0x4ec08e85368173) (w 0xba422e895287eb 0x114c1b780b907b2 0x11ec08e867300be 0xeda05cc66f0ce2)) (q (w 0x19c433780b90812 0x14205cc11d0ce6 0x4d40cb805901f2 0x1f6c23c87e10286) (w 0x241fa845d095e 0x33c174835f06c2 0xf641b7839301a2 0x143c229888307ba)))) (q (q (q (w 0x1e8c05783cf0796 0x19cc45880b90cea 0x4ec33781a30ce2 0x2e608e802100be) (w 0x170208ec72707b9 0xbc409dc793068e 0x231417343f58f32 0x1e0c213842507fe)) (q (w 0x1521ffc0b900be 0x2403381430402 0x33c3e08285026a 0xf3c1ee852b01a2) (w 0x1c3c40484350792 0x1f1c24988fb092a 0x17c1c880210f06 0x4d414588588403))) (q (q (w 0xda426d807f005e 0x80417287ff0fce 0x1f1c24a849311f6 0xffc010839107ea) (w 0x17c05c87830e1e 0x806229805e80ff 0x8041fe89670f8d 0xffe03f80b90346)) (q (w 0x169221ac30f05f9 0xe7403f81a31062 0x1fe02f80b907fe 0x2205cc1e90395) (w 0xdac02483ff91a2 0x8439182f70943 0xff41ec450580fe 0x109417382f30a1b))))) (q (q (q (q (w 0x17c100851b884e 0x141628281a300fe 0x109422a83a30269 0xb9c1d883dd019e) (w 0xe440d18397073a 0x1da229cc50500be 0x13c39b866312da 0x3ec33384070092)) (q (w 0xec403f85390a6a 0x115408d87330012 0xe5c1ce82e7084a 0xe8c31581a30042) (w 0x14e6282805f0722 0xdbc29ec5570c55 0x14d433385390ce2 0x15160d185050236))) (q (q (w 0x198c0f4818d05a9 0x19c403f814502be 0x68c29a86670a72 0x198c0f4881485ab) (w 0xb54238896908f2 0xdbc03f80850572 0x14d433385390ce2 0x141439980090236)) (q (w 0x11842a280210346 0x68c298805f08aa 0x1fc02f81a30a36 0x2161d881048043) (w 0x1fc282805f0fba 0x18d429542d58042 0xf7c23087dd0dc6 0x14e417b82d5146e)))) (q (q (q (w 0x41216ac02100fe 0x1414010807f101e 0x15da010c2d500be 0x84332407f8fda) (w 0x1c050832885ab 0x9d438686748653 0x35406e82b90b02 0x7c1ee80c30652)) (q (w 0x8408d894b0762 0x20c402f839705aa 0x17c1ce84550b4a 0xca419d8406873b) (w 0x841ee891d0142 0x18ac1cc89f90762 0xdbc02f811b0aae 0x199c100839d0ce2))) (q (q (w 0x17c22a86730a6a 0x11e40a284728653 0x11ce13a82d4873b 0x84177820f0cc9) (w 0x1adc2ab863a85df 0x11742e542ef85de 0x1a44346868f029a 0x198c33b82ef0cf2)) (q (w 0xd7c20380ef0b26 0x7c3ee83d906c2 0x14d401081050762 0x114c1c9836f0f06) (w 0x17c22a811b0652 0x119c24088cc85df 0x17a4360861b0c06 0x11ec22e84c70bca)))))) (q (q (q (q (q (w 0x19c437184af0cde 0x1184100836f0722 0x13f416a81a300be 0xca617786730cea) (w 0x14ac00e80dd01a9 0x28dc468861307be 0xd7e0d1802105ee 0x5140a682670cc5)) (q (w 0x9b41b1853705aa 0xd843ed84790a5e 0xf741ec80c305d2 0x1e8c22e83cb0a1e) (w 0x1184257835f0cde 0xdbc44782d50ce6 0x68c02f81050ce2 0xca422984550f06))) (q (q (w 0x99e17781a300be 0xc8c1ff42ef8a62 0x2662194c723100e 0x11cc1298521040e) (w 0x17bc2f485890c06 0x12bc33a847b098e 0x1f74337845f083e 0xc5c33883b30186)) (q (w 0xdbc1c8838b020a 0xb540d1805f0402 0x19ba100c26705de 0x13ec24784af0976) (w 0x14ac29786710756 0x11cc33a888712e6 0x9b433982010812 0x9541ce852084cf)))) (q (q (q (w 0x185c30885890c06 0x19c41ef88230186 0x102402f886f05e6 0xbbe27e82d50402) (w 0x80421389671015 0x11e4424435f80be 0x12b42d085ff0a42 0x139c25d85f70c36)) (q (w 0xedc338835f0756 0x13f422b811b0812 0xbbc337820100be 0x804213842505ce) (w 0x123c20242ef80be 0x19cc17786750f3a 0x1094173826708c2 0x99e100805f084e))) (q (q (w 0x53412a8a450e75 0x109c46f82e685df 0x17c1008267084a 0xc3428642678a62) (w 0x804212842705ce 0x201a133c26700be 0xe441fa8723067a 0x99c0d1820100be)) (q (w 0x1b8c1db866e86bf 0x1024230835f0ce2 0x8040d186730cea 0xccc331436384ce) (w 0x13e2199c4730236 0x241de83dd0b0e 0x117c01083330bba 0x11ec239860109f6))))) (q (q (q (q (w 0x68c1b183290cde 0x19d41af8671095e 0x1bac100840904ce 0x17c22b82670346) (w 0x17bc23988048667 0x11ec27c84c7040e 0x1f74257866f08be 0x19c41d983cf0186)) (q (w 0xdbc1c88105062e 0x68c100805f0666 0x99c1b1867505aa 0x7444d88008862f) (w 0x199c0e5866300de 0xf74466820f049e 0x1840f0872b0ec6 0x136c2e985cd0756))) (q (q (w 0x8fc232810906d2 0x144c174833d068e 0x25f41e7884105ce 0xb54136852b09f6) (w 0x19cc22e81a30dd6 0x99c18b871708f2 0x1d940e541098402 0xda41738061068e)) (q (w 0x30c1ee879b0792 0x174c395858904aa 0x68c100814d08ce 0x3a2127c26705aa) (w 0xbc09a80c9051a 0x2426d814303fe 0x8439c85dd0f76 0x1bac47d820108ae)))) (q (q (q (w 0x99c02f83170346 0x42412780e98cc6 0x19bc339845d092a 0x80438b890f08f2) (w 0x68c18b86eb0652 0x1e8a084c02104ce 0x804084824f934a 0x68c18b86eb0652)) (q (w 0x11a4074410984ce 0x136c174806103c2 0xcf41a387a906d2 0x11e424a866f05aa) (w 0xca410087c7121e 0x68c18b805f0dd6 0x89a074c02104ce 0x80401083b3079e))) (q (q (w 0x53405c4227862e 0x4d205cc67105aa 0x241de83dd0192 0x2e433186cd00de) (w 0x13ec2a086170e56 0x19c43d18061095e 0xb9c19e80e906d2 0x19bc22f8109044e)) (q (w 0x68c20486eb0652 0x80418b88fb08ae 0x24c205cc26700be 0x1bac06a40e9825e) (w 0x22c446c878701d2 0x80401084570172 0x86133805f0346 0xf241e787dd0f45)))))))) (q (q (q (q (q (q (q (w 0x841c8838b020a 0x80413381a3062e 0xde42ab402180be 0x2e610586fc80bf) (w 0xf6a074c11b08ad 0x5d44b8410985ea 0x21e424484710347 0x143c148852e8403)) (q (w 0x89e3f887eb0912 0x2412133c43108a9 0x1e3422a42918332 0xc5e18683d885ab) (w 0x1e32194c2c10b05 0x90c06043338d7a 0x1b4a060c0e501d6 0x156421d435f8042))) (q (q (w 0x8415c881c86c7 0xede0108836873b 0x841dec2b90839 0xfd6010841c87b7) (w 0xffe00d801707bd 0xf7c27a85ab04d5 0x270c1b1440587ba 0x1024010866b0cd2)) (q (w 0x19a21b1c5330cce 0x1076010866b0e22 0x1f1c21884930779 0x841b1811b08a2) (w 0xef42d28456877b 0x18aa1dec363085e 0x17e334867100be 0x46c1b184278262)))) (q (q (q (w 0x16a433543bd877a 0xf64239c3ab08d3 0x115c218830d0903 0xef61b18409077a) (w 0x199a247c3ab0bf9 0x12021dec533077a 0x11443e38431061e 0x10bc2d284570812)) (q (w 0x120408d84268903 0x49c31f442786c6 0x18ac067805f0977 0x10bc21883990e0a) (w 0x12041de842708ae 0x17e299866706c6 0x136a1b1c2b910ad 0xf24219834713b2))) (q (q (w 0xd1e40c84930fbe 0x1c0a1d2c3a50d35 0xae42cb860b103e 0x16ec41e8356877b) (w 0x109e010831d0b66 0x33c51e828b0809 0x1f1c1a383da880b 0xd1e0108975074a)) (q (w 0x19b433a83630c7d 0xf6e20283638042 0x198c33582330cd9 0xf244f781f903c2) (w 0x125444b89670286 0xd1c1ed85151032 0x1f1c270840912ea 0x1072119c05f074a))))) (q (q (q (q (w 0x10cc1e483d905d2 0xef21a3c36f0682 0x199433a86d304ea 0x11cc4b343a58042) (w 0x10243e383a51032 0x253a1a3c05f068e 0x225c4b381430792 0x10241b18819092a)) (q (w 0x8cc02f87c7080a 0x1fc41b143a5868e 0xf3c1ee87df019e 0xd041d084330792) (w 0x17c2048347074a 0x109c1c442338466 0xd8e1ba8670868f 0xae43388375068d))) (q (q (w 0x102433686690cd6 0x14cc333805f0466 0x8ce0f083b680bf 0xd1e21d80210ab1) (w 0x136a1c4c0210f61 0x8448542338466 0xd061a08606874b 0x1e8a1dec4950fc1)) (q (w 0xa2c4cd43db89f6 0x10762578670880b 0x1fca213c0210dad 0x12bc356442f87fe) (w 0x1a541ba86a48867 0x120618e87bc88e7 0x139e1cf813308ad 0x19b227ac2f50de5)))) (q (q (q (w 0x7fc0ee4505824a 0x146e05888da8a1b 0xb5a1b1c3630cd1 0x190416e453983d2) (w 0x151601086188a83 0x153631f811f0ca5 0xca22acc0210fa9 0x4f451d432986f2)) (q (w 0x15de01085788acf 0x11da2bcc16111a9 0xd7217dc2fb02c2 0x222c0c021063a) (w 0x53434145838332 0xf3c3d145938d62 0x16ae010861e8b53 0x18aa2d9c021102d))) (q (q (w 0x2552090c6530242 0x16ee02f87df11ca 0x11322e4c96504d5 0x84224444d8042) (w 0xfce01083f28893 0x111a225c0210895 0x841fc44478042 0x172e01086fa87f3)) (q (w 0xd6a1acc02106b1 0x841ae435b8042 0x173601086c886bb 0x15222aac0210aa9) (w 0x8431145498042 0x177601086208ba7 0x1b62150c0210541 0x8448a45e98042)))))) (q (q (q (q (q (w 0x17b601085ec8bdf 0x2242165c0210595 0x8436845f18042 0x17de01089248be7) (w 0x18322fdc0210c1d 0x844e546018042 0xfde01083f68c0f 0x27d2306c0211005)) (q (w 0x84380460f8042 0x186601087288c23 0x286a30dc02111cd 0x84328461f8042) (w 0x188e0108a208c43 0x2092312c0211471 0x84313462d8042 0x18d601086e68c4f))) (q (q (w 0x24a04ec0210139 0x8450440938042 0x6a601081a88c77 0x131231ec0211469) (w 0x842f544c58042 0x17ae3c685ba8043 0x77200cc01902cd 0x191e0b3896900ea)) (q (w 0x76a327c3b1080d 0x279a328c1d913c6 0x14c0884657828a 0xf941f485ae8d23) (w 0x12240d1893687cb 0xfa62dc844c8347 0x7842dcc5990cc5 0xb6c4a182d904da)))) (q (q (q (w 0xa144b1852a8d2b 0x1a8e19386e48d37 0x26aa352c06706d5 0x3443a3421b8436) (w 0x14ac24988aa8d4f 0x103422544938a5e 0xa1c0c246b386e2 0x1f0a0adc15b091a)) (q (w 0x1d420c2c7fd036e 0x5cc24243e987d2 0x16843058868890b 0x1ade15c854906be) (w 0x165a35ec0671439 0x1b1616b86c186be 0x2642364c72f0ab1 0x7842a246cb800e))) (q (q (w 0xa860c682a08d9b 0x216a367c2c11285 0x16541b646d19406 0x1b4e37088be8b2b) (w 0x217a36ac9670a4d 0x186433c46d786be 0x197236cc6f70d1a 0x1d72373c68b0bc6)) (q (w 0x49c31d46f786be 0x1bfe2fa85aa8df7 0x1772380c0cf0bb1 0x1bd42ac47058e96) (w 0x1c261ca84da8deb 0x1c460348023011d 0x99a38cc7a70bb9 0xe6c04842678e26))))) (q (q (q (q (w 0x177c2ee472180ba 0x18761af861c8e4f 0x640ec4729895e 0x2ac114401983b6) (w 0x76e0fa83828157 0x99a1c1c1711059 0x16dc2e94267825e 0x78423c859a8e73)) (q (w 0xdaa26ac4db09aa 0xc7438c459b83a6 0x1cfe18e83f88e33 0xd923a2c6c90a8d) (w 0xae43a2433d867a 0x17ee27e85fa8e8b 0xa7a3a3c5eb08a5 0x194102429f87ee))) (q (q (w 0x8160cc896903be 0x13a23a4c2490a55 0x1c9c25546ff8dfe 0x1c9e13a86928957) (w 0x7223a8c1870bdd 0x251a3acc72b0cee 0x3d4087475d825a 0x96c10c89a08ecb)) (q (w 0x1da644d822300de 0x194c33483290c55 0x4e429a80bf0e9a 0x8140d986710e02) (w 0xf402285990e1a 0x287a102c06500de 0xca6297849b05c6 0x24ec0ec470184b6)))) (q (q (q (w 0x1da410287010eeb 0x97c12d82190442 0x105c3ba42058332 0x25844da47018432) (w 0x96c380852b0c72 0x1bc102825f0332 0xdd4306420580ca 0x1dd6519866c8ed3)) (q (w 0x19c23bcc45d0d55 0x1e2a2d6c6690b5a 0x10743f7478183d2 0x19ac3388653082a) (w 0x19c420e84c88f4f 0x1ebe06989f08f53 0x119c28083af028d 0x1cf433584e909da))) (q (q (w 0x1d8c37086730a6a 0x1c0433185590bba 0x19bc0a181a1032e 0x14bc3868479092a) (w 0xcc12f8219040e 0x51e111825b0f5e 0x14ac31c85171369 0x1e94194405980b2)) (q (w 0x96c12f873703ae 0x8140a387af0332 0xf2c1df41a18f5e 0x6860d08662840b) (w 0xbf4295899f07b1 0x1ebc00184910932 0x88c10c825b0a5e 0x19b41b187a68653))))))) (q (q (q (q (q (q (w 0x11e4295853509f6 0x3e402c44918a5e 0x86419481430922 0x16612d81470f5e) (w 0xb040f4841d0bcd 0x51c0d086710ca6 0x14ac4da87b904b6 0x16602c814704b6)) (q (w 0x1620a3c2050a55 0x188433840598546 0xca608d84548343 0x1a42248c9590cd9) (w 0x46c282897501f2 0x18cc31b86ac8a2f 0x19c33b85448bcf 0x18de23086128c67))) (q (q (w 0x19cc337873d0dfd 0x81c29584fb0c73 0x97c31b822304b6 0x1b5a02cc22300b2) (w 0x180c2d5422383d2 0xc2618484848dff 0x131a242c2851455 0x1a72263c301060a)) (q (w 0x54c2fc469d8a66 0xcec1b545f98286 0x15dc0e5433b86da 0x1cde07781108aef) (w 0x9a23d2c9ab0011 0xc6c2bd47a780b2 0x1f741d987af8ee2 0x1e9c13147b185ee)))) (q (q (q (w 0x125624a84dc8f4f 0x32c0ac828704c1 0x56414487a684c3 0x91e352824682b3) (w 0x56a143c1e9145d 0x4cc4ef415b8406 0x107e171841e8f67 0x91a3dcc2e311c9)) (q (w 0xb8c01642478006 0x24e28a8092805b 0x1f1204ec5150139 0xe8401640a38146) (w 0x346068811c805b 0xe0a08ec2750cc9 0x13c41ec438383c6 0x96e12d83dc8743))) (q (q (w 0x462278c2730ded 0xfe0838103007e 0x1a4a081c1b90225 0x159a0dcc64304fe) (w 0x244a0b1c16302ea 0x199a0bac90902fe 0x14ba0bfc66b0b8e 0x114083456788da)) (q (w 0x1400380748b8f 0x17de2fb867c80eb 0x1412321c491084d 0x140a3e0c11b022a) (w 0x140e35686af0d86 0x19e208ec11d0ce9 0x9d435c46ad8e4e 0x270c30d46c38d06))))) (q (q (q (q (w 0x1f1613a88888e4f 0x18aa3e9c26d0ded 0x5fc3eac67103ea 0x28cc014851a82ff) (w 0x190c33647d78236 0x2b606480ac8fb7 0x44a3f0c28d0a55 0x1b440ef403f807e)) (q (w 0x22c09687be8da3 0x7f424a47bf811a 0x11341b989ce892b 0x9fc33a44498892) (w 0x9b44cd844d8c7e 0x1dc418d88c48fd3 0x7ec0a1431b85e2 0x1f5c00447eb83ee))) (q (q (w 0x1414336806900ca 0x2c40bb80ec8faf 0x1fac014815503ba 0x1f5e08d85050fae) (w 0xa3c49483d101d9 0x10243c686010cea 0xa433989f909ce 0x261c32982c10a66)) (q (w 0x19aa3ebc11b0fae 0x1fb620e86690e32 0x1fbe3ba811b13c1 0x14c157823d021d) (w 0x15323f9c0f90332 0x1b243c247ef8fde 0x102430086748d93 0x1b223ffc6730f0b)))) (q (q (q (w 0xb0429a866b082a 0x194c22b83a30ce2 0x1f5a401c11b0a0a 0x27e23ebc7ef027e) (w 0x8c4bd48058812 0x46c10f82390012 0x1d960588764900f 0x1fac0a1815500b6)) (q (w 0x20044e44155944e 0x2ec29a898701ea 0x8c49c80e4901f 0x1fcc05d880f0012) (w 0x92c27d862c901f 0x201c2fd8675051a 0x203c0ff8671083a 0x12440aa80bb0fe6))) (q (q (w 0x14cc29a89870ce6 0x200c513811b0fde 0x1b4c2ee41558fae 0xa7e15d829e851b) (w 0x23ec20486531386 0x182c2c785bd08a6 0xd7c2ac86670cd6 0x1b4e33985330a62)) (q (w 0x194c08d81e10b99 0x114c47d87ab0682 0x232436947ab85c2 0xa3440446d38ce6) (w 0x1e3423c866f0e7a 0x1b4c27088870e2e 0x114a146c7ab08a6 0x1ff40c286d38f76)))))) (q (q (q (q (q (w 0x1cf602f8536830b 0x18023d5c7d50a89 0x16f41fb47d78582 0xd7c2ac87270c16) (w 0x14cc33382bb1386 0x194c3c6866b0812 0x138c24043f78862 0x138e335866908d2)) (q (w 0x1f741e488d1077d 0x18b42ac85db09c6 0xfdc339878d0812 0x22143ff44e38ce2) (w 0x194c16084e307ee 0x10243eb44e38862 0x19cc33a84310ca6 0x19c41ed862c8e4f))) (q (q (w 0x1c9c27184090c5b 0x17ac1c8828c8faf 0x1f5c393828d89c6 0x1c9c3c6805e8e4f) (w 0xa3409d470f8e1e 0x4ee387845109c6 0xd62146c3f70e4d 0x90c07243f7863a)) (q (w 0x1241a6445181d6 0x1c3e1bc880c89c7 0x128637584a10e45 0x221a298c53100bd) (w 0xcd425246eb89c2 0x5ac233432f865e 0xd0c3e1416b82e6 0x1174346417389ae)))) (q (q (q (w 0x135e0c686f0866b 0x152a3ebc4e70f19 0xeb44cb803905d6 0xd741978301075e) (w 0xfdc2fe845d0876 0x17742ef85b5063a 0x22fa180c5d30fee 0x1c14266432f88f2)) (q (w 0xb06160865e8877 0x9a413581831339 0x197e29984608a97 0x2782382c00512fd) (w 0xa0c50a41318262 0x1e663b887988fe7 0xa42038c00300e1 0x762148c00300de))) (q (q (w 0x1ff60ae819303f2 0x48408d820d08ad 0x1534067820d8a0a 0x15c35d80508fff) (w 0x15e03387cb0646 0x1d1216ac4e705a9 0x130e1db84270986 0x1f2e3ca816112dd)) (q (w 0x60e2388183093d 0x19c2401c0cb0e09 0x155c33848078bda 0xdbc22985e6901b) (w 0xc341d08844901f 0x204c3f8880b05ce 0x166a1d0c48902e6 0xbdc452861309a6))))) (q (q (q (q (w 0xcee19d82e68b37 0xcea18bc3170fbd 0x1c741f9433b85ee 0x1f741d9833a8e3b) (w 0xbdc0ea85949017 0x103c21342f78c26 0x8fc3d3822a902b 0x1f9429581650146)) (q (w 0x9ec36b41658e1a 0xce403d427b83ca 0x109c2f480d907ca 0xfa203dc5d30abe) (w 0x366094827f07d6 0x2462094c3eb0989 0x8e43964339839e 0xdb4027859487d3))) (q (q (w 0x1ca411b86f6809f 0x276a11bc8b91022 0x9d437b43eb8912 0x57c44a455f9022) (w 0x5740af80928fcb 0x7744c2836a902f 0x1ce41ab481989ba 0x24063829486af)) (q (w 0x87449e40c7833e 0x180214ac9b70b32 0x13f439445998576 0x14ce29986728e73) (w 0x114c4a583b3062d 0x1f9c2e0481d8f06 0xc6e171831a8b83 0x1f9e15c88351111)))) (q (q (q (w 0x1174240481f8812 0xcce199805e8903 0x102e205840d0e61 0x19b2206c20f0bdd) (w 0xdac47447318bd2 0x138429b482380c2 0x20961c883688a6f 0x1274171830f0f31)) (q (w 0x15bc46783568f33 0x6442a8857105d6 0x16ac2e7831d0956 0x154646386728323) (w 0x15be08e87d50dad 0x277c16a805f13f1 0x14142a681210236 0x1c4c14689f88ae3))) (q (q (w 0x199c093880c8e27 0x18aa093c63f0c56 0x1942c244bb8976 0xc9c43b891e8b0b) (w 0xee61dc8672901b 0x19ca115c4e10455 0x142c339421d843a 0x13e627c86728a17)) (q (w 0x144a288c4e10a21 0x1384230451389c2 0x13de27b867288c3 0x8a2277c4ef0ce5) (w 0x13841df422989c2 0xece1d98672877f 0x19ca116c4e10459 0x89433945098a12)))))))))) (q (q (q (q (q (w 0x1e76270879c844b 0x19ca416c4e11081 0x138444248139026 0x20d627088429067) (w 0x21b241bc4e1111d 0x2304339483989c2 0x20fe44b8672907b 0x21ea420c4e11161)) (q (w 0x1384057484389c2 0x21162708898815f 0x1c5a3c7c4e10f1d 0x13844be471789c2) (w 0x1fd627087f49093 0x19ca428c4e11375 0x138437148579432 0x208627088208dc7))) (q (q (w 0x19ca42cc4e113ed 0x1384220441f883e 0x1936270864c8883 0x1fa2bac4e10ae9) (w 0x17c339407f89c2 0x93e270824e80bf 0x267a42dc4e112a9 0x1214339485d89c2)) (q (w 0x51e2708146890b 0x18e23d8c7b10ce5 0x138431b463989c2 0x81627082048c6f) (w 0x1c9a298c5310ce5 0x1384382472789c2 0x200e27088028e0b 0x592405c80b0ce5)))) (q (q (q (w 0x53c339416589c2 0x2ae27080aa829f 0x19ca1d0c3a10ce5 0x20743394295852a) (w 0xcce199867289c3 0x19ca2b8c5710ce5 0x1f5c4fc46739446 0x101406784f28faf)) (q (w 0x1bda279c28b0a56 0xe9c1df481d856e 0xd1e20a8346874f 0xa7a42fc98f0a41) (w 0x112a078c0f1082a 0x83c2aa429f86de 0x219e02589fe90cb 0x274a33dc7190cf5))) (q (q (w 0x1a64434c5dd08ba 0x1c644df84a690d7 0x12b4436c5dd0bbe 0x13942a14879830e) (w 0x129c19a85ef0572 0xd7c2ee860b0bbe 0x61c25688790a6a 0x1396256818710d6)) (q (w 0x213a43cc85b0fbd 0x1a6c51f484f89fa 0x1fc0ee89e509a2 0x11c230815f0e16) (w 0x45a43dc1b10336 0x73c1f540b7816e 0x1034342487d90c6 0x1bfc290440d8d26))))) (q (q (q (w 0x1ab415c861c8dff 0xce619c84708c3b 0x103427e861d0dfd 0x21ec43e833908f2) (w 0x11840c384ad097a 0x10360d8819b09ca 0x18764c484d108e1 0x1bfe34387190d11)) (q (w 0x182c2fd8a0d0a8d 0x114c3a6c74d06be 0x189c229869690f7 0x45c05d87bf0236) (w 0x157429a887b022a 0x17742ef84a90ba6 0x11c424684d113ca 0x12b410081630bc2))) (w 0xc2728461030e 0xa9402380410096 0x12fc1a187bb0332 0x58e0d8840d097a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,8486322025807343861928),(15,1720455),(16,544997684231667760),(19,7416311777694326096007),(22,8892249488366194991249),(31,544759510679549847462585991314),(39,981898531509198990),(42,62870636653077122505597064),(43,936862535705043083),(44,1121499123834839191),(47,121510666289266),(53,113809252556943),(56,932347389729431687),(58,113259563843727),(61,1010188391459731742437887123473),(63,8523413677836462268531),(64,71334740848004539675189385),(66,1013430326843285711),(73,1035928528602734689),(78,8486326528304707739745),(81,1466515),(85,950359589014364275),(86,7748434236364347834515),(87,9187559539075991535731),(90,64383048328715367900954771),(91,66497856869814173953056908),(92,11437526324480443850790),(95,465519862336850895076083253388),(96,64078972100324597892792456),(99,614074481362280256629311094918),(104,126456119541907),(108,4464548958985185861649),(113,13355960679953819361322),(116,15101198369),(120,14021083914119762370589),(126,1558358726942613530),(129,66497783078335928956305556),(130,123709286916303),(132,115462211027079),(134,121508719665298),(142,16644489273),(144,10470162465),(145,13651113095330338922551),(146,10469777441),(147,1080966175352029264),(148,4464621025925676662809),(152,15100780689),(155,1085487920612253835),(157,132506252452040),(163,9187460449436949430387),(164,13208413748962376736809),(167,14295416946),(168,10847144907794660253719),(170,102816082436129),(172,1121499123834757255),(173,8892371075658583056529),(177,8744684532528600670323),(178,616566984133977231833250709619),(181,1612345298024603689),(185,1121528813870227632),(186,1040455770481967273),(191,72543592795042589885202464),(193,9150666051479267647654),(194,1121528813870391504),(199,1918673076490464280582),(200,140212620060282283904344466085960017395722),(208,131945422250016),(209,1121528813870080169),(210,18438258805648117498970122),(212,1117024664419754081),(214,98967926169768),(220,1116994972370288697),(222,1080994213435416718),(223,71333560143779537324466315),(227,172627285393455),(233,100067437764751),(237,202317723607057),(245,111225640025575111036100625),(248,1441218403963764753),(256,9187564043226314096814),(258,1103501769634365555),(260,17833685210871661313736710),(262,10470211617),(266,13893034119),(267,14352080331592878678034),(269,101167352160403),(270,100617462112370),(273,62126165450784),(274,100617327632498),(275,75264524642109967161540760),(276,819754100241612915),(277,837768498751094899),(278,837769598262722675),(281,1085497266527494176),(283,1842034373290164256),(291,936862535235518603),(295,9187559539076595515507),(301,115461137555635),(304,824256599686324359),(307,132506251927705),(317,25841274978329),(320,118479157797546218477649944),(323,1080966168439021611),(326,15101305032),(328,8486434621845811880075),(329,136351858450599),(330,8892371076209278574706),(334,12483526717),(335,1585381974309830688),(336,32438948847642),(352,126454307012669),(356,12685099164),(357,63228831383590),(362,1013430323420274833),(367,220457719136328),(375,886458764343973439813024407599),(379,69823804992964681522307210),(381,127008761045127),(384,4243215058298458464270),(387,6368958884011645846577117779017768),(388,36271648864106050285371436),(395,126457931768014),(397,132505044328587),(404,15101296673),(407,1612416773058781282),(409,1013431426220671090),(410,1035930176594927674),(412,72846340961487379489980587),(413,1040448076048302222),(414,995409880751382726),(416,132505983885488),(419,50033080901658),(420,68010231737543660301041803),(427,50033148420166),(428,1504246261309063182),(429,1504246261309030414),(430,1504245711217672206),(431,413),(433,131955220553809),(445,34155733450810477590773809),(449,33853797224871843798065199),(452,53332488683552),(454,132505044328590),(460,123709286916241),(462,3959881760),(464,1121528813869990002),(466,463901001343385614),(467,594279228978066643760893263987),(468,1080987070167130256),(473,14295916658),(475,3959816224),(476,14698569842),(478,136905372393641),(479,981901281160478835),(490,9003002016999626956948),(493,1121528264047263861),(496,10067009607),(498,1837521980254421017),(500,8523229028602338467990),(501,1121528813869990059),(503,4427619444241717592088),(505,1558296054712647754),(506,136351656149024),(507,1504252308690165774),(508,1558295504352788506),(509,121510733373638),(511,1171591),(514,136901480038553),(517,1747449987975569480),(518,8744684534727623925875),(523,1085468127255675049),(524,1837521980522823709),(526,1966189),(527,1121528264047370354),(531,53332488618016),(535,7674566194725924208775),(536,123709890822301),(537,131956428611680),(538,1049465170840576134),(539,63778184716348),(540,12987052816778052313120),(541,62129386946608),(543,616564261504849560192244039702),(544,569516195771272647961903939699),(547,1585320401323098192),(548,15054128484548048707616),(549,1585320401323032608),(550,16644243513),(551,13288923274),(552,815239503753166984),(560,1859699),(564,119860592607314),(569,8855419053355559501905),(576,13355960685452182904911),(578,9187564043223428407410),(583,116004651491407),(584,15034171485),(585,1121528812528042168),(586,1121528812326477993),(591,9150666051479267508390),(592,127007553347782),(597,6577274922),(603,56825306493165181198278796),(605,10201727009),(609,508960090381312032),(610,4464621025927824343072),(611,1657386792527667271),(618,72846488431799449416040480),(619,11142297323721472737327),(620,7859263322892843270280),(624,1085493969134780530),(625,71334740861516985543000203),(626,1067479569349828723),(627,123708548259985),(629,96768432914478),(631,16443531378),(632,32989040082969),(633,136901681406105),(634,13490135175),(635,124808731189362),(636,1099002567986659442),(641,931005871798895180185370263648),(642,15033663521),(643,36272091640024608841080881),(644,136905641074802),(645,136905640812658),(646,1085463728604979342),(648,136355885252723),(649,134704402956403),(651,8265132239754171080737),(653,720662262310920328),(658,123709286899872),(660,1121530463808970936),(664,14832746610),(665,1532018),(667,14631256179),(668,1441214007192518703),(670,648580474117513248),(672,11807033199947459985440),(674,4026925088),(676,432),(677,8597025012095827361942),(678,10470228001),(679,213308745809960),(680,10067533938),(681,224853617901608),(682,30790016974870),(683,508950742317662225),(684,416),(685,3547451),(686,3514721),(687,1842038771739328544),(689,34155991687194967395319822),(690,216057524879400),(691,1121523314164433063),(692,162181455118376),(693,72845418363038630533013646),(694,17531343052985563827470346),(695,1117024661198209056),(696,10469916705),(697,792729753094414482),(698,69521278336081311319507059),(699,26391433494542),(700,1040428282691068039),(701,1085484072322023622),(702,3186995),(704,1504252308622983182),(705,842269349062525062),(706,61057211016662830317445259),(707,98416425255046),(708,3547447),(709,6493974569610130817105),(710,3383611),(711,3416379),(712,4169401060405050572832),(713,8855473083357954695207),(714,981898531508961418),(716,544998783004925981),(717,8892371099300633428145),(720,3547457),(721,114363102478471),(722,132506252378321),(723,123709018448075),(724,9187559539076595622088),(725,420),(726,1657456618092953697),(727,224306009833544),(728,9150670554527931392200),(729,66524144861216),(730,3481935),(731,3514703),(732,1040432681274703918),(733,1035949424961503432),(734,3416411),(735,50033148420110),(736,74962293214230107460862152),(738,10403102867),(739,981886983751221391),(740,824256600089084042),(741,124523824041332732282142752),(742,3221487645),(743,3449191),(744,3984830019282997207066),(745,428),(748,1040432681274695830),(749,3416427),(750,424),(751,3481963),(753,1441184320109936669),(755,1080987069696835665),(756,53332220182560),(757,1035951624186085576),(758,7584153680),(759,3959832618),(760,63779392733266),(761,544999334170386520),(762,3449203),(763,100953349646079257618071566),(764,6863013053119621095596),(765,66528171884636),(766,50583642456143),(768,66528171753532),(769,3449209),(770,8486326530506415587462),(771,62127708962833),(772,6789226075725338370219),(774,7583957040),(775,62126366777376),(776,26391433527334),(777,127008761307302),(778,8523413689381267292294),(780,463901001410535438),(781,32989308600346),(782,72846525428928117323718822),(783,544997681010171936),(784,62126433886240),(785,517946946456313882),(786,544997684231733304),(788,123155772473377),(790,1121528264047263836),(793,72543186773015433035767840),(794,66527433523256),(795,127007485902963),(796,126451622764594),(797,30789479956497),(798,508960090113040416),(800,136351656902713),(801,1008926169808633888),(802,1116978477548707933),(803,569514684466392652439331405958),(806,7785363769252576936051),(807,990912328840593562),(808,8597218666330316988586),(810,1116992773615460380),(811,891425033308082321392344514600),(815,1859771),(825,136901345615986),(827,131951059410991),(829,7600878272880251945002),(831,1117015865104793657),(840,66496823744058005491163275),(842,11806956639300933353504),(845,136901480063142),(846,927844335696650318),(849,1040451924338524299),(850,936862535235281035),(851,14295687315),(854,1116994974383554617),(857,12986944727088460570656),(859,544997683493404731),(861,114363102224523),(862,62871780292669494613074056),(863,113813011112078),(864,321),(865,1117024661197946937),(866,4026990640),(867,1085463728873414795),(868,7584055356),(869,96768768565387),(870,11878760480),(871,1441214006319906845),(872,932341341542989970),(873,130307229089964),(874,1121530463070601422),(875,3758489632),(876,91282385720947998554710030),(877,1794162),(878,131951059804241),(879,3099395317540793450536),(880,3481959),(881,9150666051479267827827),(882,127007486197902),(883,96722330548270654896406560),(884,9150666051479267770566),(885,136905372541043),(886,1360149213027319846),(887,116562259992721),(888,11142297321521979711530),(889,13288808583),(890,63779392602162),(891,4026990624),(892,1360189353724608526),(893,30789479899153),(894,1396182408629731366),(895,8043708259922432442410),(896,72844680538322124993282214),(897,175925820325936),(898,6863013050369096867955),(899,11437499272096421175334),(900,1085497266461343889),(901,1044962122311065775),(902,136905372786872),(903,1657386792527716369),(904,62870636662092568835793031),(905,1085491215993086097),(906,3449143),(907,136904768725107),(908,59379735453738),(909,120407060603014),(910,1589821252104241226),(911,102814874558598),(912,72845344589573134576918664),(913,127007553347786),(914,3481903),(915,123709890822259),(916,7785553980),(917,3547439),(918,1040432131183337622),(919,3416445),(920,123151208546336),(921,14698340499),(922,16712106041),(923,8117288054694178029595),(924,66528171925564),(925,13208413754460270542886),(926,121510666289338),(927,1558295504352829466),(928,842269899086766219),(929,932347939015483531),(930,7248511035),(931,1035951623313670344),(932,136901882740917),(933,3481969),(934,9150593986733705945196),(935,15503843478),(936,11476099122),(937,6494024117452704669832),(938,936862535705018507),(939,11208310919),(940,15975961310911032279054),(941,7674750867052342616200),(942,7416298266895443984529),(943,1918659564040838266886),(944,16643956851),(945,3416435),(946,56826413324833400894414988),(947,2213825487468602064910),(948,62128917176368),(949,828762946816860199),(950,1666398390298755122),(951,7674777882052365959310),(952,132505379938511),(953,13208332681418425950255),(954,15033630753),(955,1085468127255666827),(956,1035951067315855456),(957,936859236700323945),(958,103915594293390),(959,96218677321870),(960,202317723467823),(961,132506252443855),(962,136354273845308),(963,13893181590),(964,1013423729303707798),(965,202317723467824),(966,123709890977992),(967,569508639874179046496250486899),(968,1035923583082487958),(969,9150670557827942711496),(970,127008760782983),(971,1693419988063158328),(972,74962293196215708481609896),(973,121510196502728),(974,136904768651379),(975,14698111123),(976,16710967353),(977,1121530463741853896),(978,828762948696621190),(979,1121499123901980838),(980,202326246490160),(981,131951059501088),(982,16712106153),(983,1085484072321990795),(984,1085494517681971314),(985,123708950913169),(986,53332421525578),(987,127007620407462),(988,126458669998286),(989,15906611372),(990,199019188731978),(992,8265132240304329556001),(993,1121528813870252208),(994,1441218405171912736),(995,132506722214096),(996,127007485812883),(997,9150666051479267565703),(998,13577312604388663763017),(999,1085494518957400233),(1000,12987016787981838319633),(1001,12415631392),(1002,16107307057),(1003,123709756219537),(1004,53332421574688),(1005,123159932698656),(1006,15503868111),(1007,126457931743432),(1008,136905573703833),(1009,13577312604388260962351),(1010,8523238035801190350995),(1011,14020966784795389943840),(1012,136351724224569),(1013,98967926202513),(1014,131956026753066),(1015,10201735201),(1016,136905574195431),(1017,55315034689386229911437448),(1018,75264487744095128156168307),(1019,3514715),(1020,1612416766616289350),(1021,4462635249165255837419295248351370),(1022,8892172917275381571719),(1023,12282200097),(1024,14295441555),(1025,6863013050369298194547),(1026,123705326968925),(1027,16106979408),(1028,981899081869263046),(1029,1040445326798995570),(1030,8080619774019407945867),(1031,1080984870673580113),(1032,27448025128),(1033,1121528813870293106),(1034,53332421509152),(1035,824254950284402785),(1036,72845455409661261185933454),(1037,127007687368839),(1038,32439351377949),(1039,14020966784804046987296),(1040,111834788980404120722473010),(1041,936857583808274447),(1042,1085491219147604110),(1043,1622039),(1044,56826413423925238221193362),(1045,1666466560019808338),(1046,119860996128883),(1047,15503851727),(1048,1035948325114331336),(1049,1121528813870358643),(1050,127008224387187),(1051,136903225057395),(1052,119860794826867),(1053,680007),(1054,12282126450),(1055,136901480063090),(1056,119860660609139),(1057,6863013045421294633075),(1058,134704403030131),(1059,132506990485703),(1060,134705007009907),(1061,13289054361),(1062,113808983597131),(1063,1711434386572673083),(1064,134702255104115),(1065,199018182058061),(1066,198465338834984),(1067,100617461899378),(1068,6863017558368448749683),(1069,69521278363136448215449715),(1070,134704335847539),(1071,113647919167146770964578360),(1072,10268893322),(1073,1121528813870399654),(1074,517946396499173398),(1075,8117414163180929843339),(1076,63229167198250),(1077,8486430078658799058986),(1078,8486484121854327513130),(1079,132506655137993),(1080,1666466566462398514),(1081,1657386792259280913),(1082,1013431426086076573),(1083,121510733349021),(1084,8486484175187219120243),(1085,74961518365398519480475756),(1086,9187564043226314039467),(1087,136905574121529),(1088,1121528814004502732),(1092,175925820325920),(1093,136904701304985),(1102,824251651280019601),(1103,136904030462136),(1104,53199119357155448965939336),(1105,1121528812595175628),(1106,127558852821199),(1107,1612351895497400390),(1108,136903493353653),(1110,9187564044322335940742),(1111,1666395090622799925),(1114,114363102019722),(1115,1711434386572542012),(1116,224857711607857),(1117,7261399777570449922909246547361830),(1118,114363101986891),(1121,132506722107595),(1122,132505044336841),(1125,1121528813870399695),(1126,1666395641519857714),(1129,1121530459916132503),(1131,1842005786189193256),(1134,123709823811791),(1136,14094557385),(1137,936862535504150543),(1140,113259361722383),(1142,13892763783),(1143,2914855805465093472273),(1144,1711427238203187229),(1146,175929981050912),(1147,1711543786435682336),(1148,213308745850927),(1150,1441184319908610073),(1151,1085463728873414798),(1152,1085463729074946190),(1153,932356186829086859),(1154,8486322025257252274310),(1158,8117414157133615882380),(1160,10067501191),(1161,1040428282691272873),(1163,93469629595694),(1164,132506721845420),(1165,102266997956777),(1168,1085495068646342832),(1169,1121528813467541680),(1171,100617260753031),(1173,56826413423925238221193367),(1174,1035927977571672118),(1175,842269348727054478),(1177,1040455770549117063),(1178,96217066512527),(1179,127558852501670),(1180,96768768532615),(1182,132503232192687),(1186,132503232192657),(1188,179773641162792),(1189,132506252443860),(1190,14630379595),(1191,1121528812594897041),(1192,132505379938449),(1195,1630362445313171503),(1196,14630527069),(1197,981896331680506002),(1198,15570763896),(1199,9150670554526656102568),(1202,824256600088961162),(1203,128108541395150),(1204,96768768655499),(1205,436900295977967656),(1206,1085491219280551951),(1207,74962256293718159898493070),(1208,136905372336297),(1210,15033565217),(1211,8855364996965891448886),(1212,123709756276893),(1213,6789217058629136621704),(1216,1269907),(1217,1612351895497400358),(1218,128106460790951),(1220,1067455378080784550),(1221,130305752514731),(1222,9150670554525783654568),(1225,113811198722191),(1226,12282159128),(1229,101167352135833),(1230,842273747646120104),(1235,13872496542763753201720),(1238,6899911046515666509959),(1241,10403111055),(1243,1040432681274720431),(1244,11437499272096421175318),(1251,1121498024188764299),(1255,224306882388040),(1258,932341891634380939),(1262,1085497267669303441),(1263,123708950970513),(1266,130304208887976),(1267,891425031574052344718489354278),(1268,132506251952273),(1269,1085495068646301872),(1270,3579087224650907131951),(1271,9187564032779745624237),(1272,842273747645841542),(1273,1414163272303001647),(1276,123709823328401),(1277,1117012562409168989),(1278,96768164479022),(1280,1121528813870096557),(1282,1121528812259319953),(1283,1116992772810154000),(1285,224858248552505),(1287,66498483964537087903039633),(1288,39216688545572550453213186462837874828),(1289,66196547657538609962229900),(1291,136905372401833),(1298,1121498023584923801),(1299,103916399558813),(1300,1117005969499996217),(1302,13208386727914703872047),(1304,127558852591655),(1305,10201341985),(1311,74962256293718160435437736),(1312,1040455771018895529),(1313,74962293182680717524852908),(1315,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c425f83430da5 0x14d4256874c8953 0x1f3c14281648bc3 0x189c25485e08c4f) (w 0x12f40b187cf13ca 0xc20681990362 0x208a254c46109ca 0x246404581cd08da)) (q (w 0x18442a481e10e56 0xc41318663028a 0x12a408b80bb0486 0xd0c0b187cf13ca) (w 0x1eec25f84bd05c2 0x103415282a90332 0xc0258041008e 0x139423081b1030e))) (q (q (w 0x14d4256887a8117 0x2405b887d0686 0x12344f284d11266 0x1394230819d0672) (w 0x1eec25f834b097a 0x22c0cf82ad054a 0x1c64354408b8362 0x105438c8658816f)) (q (w 0x16842b882d8822f 0xa7408b85470c2e 0x9043dd824310ce 0x67c0cd891b13ca) (w 0x61c04585330362 0x291c30d4117895a 0x45c344865b0576 0x2794120824310ce)))) (q (q (q (w 0x1eec0cd81871236 0x14cc36d81b1033e 0x87430441178116 0x1ddc14a89e5131a) (w 0x12f4299819b033e 0x78452141638362 0x95210ec6890e06 0x5144c28243904e)) (q (w 0x116c10e83390c3a 0x165c2c485df094e 0x19f41af85490bba 0x12f40cd8187095a) (w 0x58c29986db0362 0x19ea10ec08b022e 0x26142a485890486 0x12b42688969028a))) (q (q (w 0x67c25e819b030e 0x45c0b181b10a66 0x1bfa08bc21d0116 0x24640f0821d8e06) (w 0x61c2568597022e 0x6c425e85330db6 0x19ea08bc35f0116 0x58c0c384ad04ea)) (q (w 0x90e045811704da 0x58c12182750cf9 0x22c36d811704da 0x45c05b869e822f) (w 0x22c36d8187095a 0x9b4360821c816f 0x142c1f5852903c2 0xd0c0cd849513ca))))) (q (q (q (q (w 0x6c425e80b7097e 0x61c04585330db6 0x21fc10e4117895a 0x26242d081e109a2) (w 0x12b408b81670a92 0x142c0cf8003030e 0x66c24a89e5107e 0x2dc25f83430a66)) (q (w 0x22c36d81b1097a 0x1b84453866e8117 0xb942bd82e90bba 0x246423c819f0a66) (w 0x67419f836903a2 0x22c25f83870d76 0x14cc23082f70362 0x1aec0cf819d0a6a))) (q (q (w 0x22c0d884bf070e 0x2de165868c8117 0x22e0d8808b0979 0x45e337845d12ad) (w 0x41e48681070229 0x13220b1c47b1305 0x19e20cdc4cb0612 0xdea0cec68d145a)) (q (w 0x83c150419f86fe 0x87647e88b88363 0x15da121c1b3058d 0x21d422a4263828a) (w 0xaee214805e8543 0x20b2170c12f0541 0x20e443c42f7908e 0x1a4c26b86b48613)))) (q (q (q (w 0xcfe0ca89d48673 0x621a1c1e51175 0x1b9a09ec13d0326 0x1574225434b8cfe) (w 0xdee35782dd0b3e 0x546129815104a1 0x1c343f882450285 0x1aba129c1fd03f2)) (q (w 0x9d416c440d93f6 0x123630587e688db 0x24a254c4af10d1 0x34c38244bd80e2) (w 0x67e0cf842681a7 0x12fe4ba80670011 0x9dc03d88d70eb1 0x1524319827b0dba))) (q (q (w 0x1841d8857b0df6 0x18ac09581e70092 0x1bec136814680f7 0x1b740bf427b8c56) (w 0x14cc1d9857b0993 0xf5c4ca807b04f6 0x4ac33180090092 0x264c04e86750c56)) (q (w 0x158a03dc017014a 0x22940a2867108f2 0x19d423086131196 0x1c8c1b7899501b2) (w 0x1ec00b80090092 0x264c331862b03ce 0x5fa04ec061014a 0x2741dc85330f62)))))) (q (q (q (q (q (w 0x4ac03d872306de 0x5c00480490c56 0x165c246407b814a 0x115c08d835f013b) (w 0x1ada06cc4530812 0x18941f684530812 0x4ec4a5412b8ce2 0x1134095413b8636)) (q (w 0x14cc33380d90cea 0x20bc3378995019e 0x854004813b020a 0xc9c1b240d9814a) (w 0xf5c08280d9105a 0x36605282150012 0x1b5c136852b0899 0x114c1c984bb0faa))) (q (q (w 0x3641e583c90f06 0x234c31b40d9819e 0x1134094412b8f46 0x2654338812b0cea) (w 0xf2c06787750cda 0x4a606c82e30766 0x194c208871d0895 0x10c026836f0222)) (q (w 0x4e41b6836b0632 0x241eb83ab00f6 0x1dd433680a5042a 0xf241e680cf01b2) (w 0x1a92095c3b10cd6 0x241eb812b072a 0x4a609480a5042a 0x49a095c6ef0d49)))) (q (q (q (w 0xefc299812b0dba 0x33c06c866d064e 0x85400481290f5e 0xdb2093c3d7014a) (w 0x49c06c866d00f6 0x1bbc1b3407b87ae 0x49c03d80d980ce 0x8541eb80090252)) (q (w 0xdbc265407b814a 0x46c2928974824f 0x46c08881208253 0x18dc3db880a8257) (w 0x46c22b87748277 0x11401e812a82ff 0x10c0268110807b 0x1a42095c12f0087))) (q (q (w 0x5c004427b825a 0x11e421f431b814a 0xf5c18d836c86cb 0x5341b286748637) (w 0x19bc0f5843b08ba 0x19b433886dd0cee 0xd7c2f286650c56 0x36448186630c2a)) (q (w 0x30c2bd831b0006 0xec41eb807b0756 0x7ae20083b908c2 0x29400480170b29) (w 0xdb218dc1eb07ae 0xeac4ac83f30632 0x1fdc335866d07ae 0x18621b2c1eb0ba6))))) (q (q (q (q (w 0x1bc03586630cee 0x14b433a43b980c2 0xee41b243ed84da 0x199433780a50636) (w 0x14641f6431b80f6 0x534516825508f2 0xc641b689930cc6 0x81422e85f10f6a)) (q (w 0x15242c4866b0756 0x22d21b2c5ab0b9e 0xd941d987af0ee2 0x294061866f0636) (w 0x1ec33281eb07ae 0xa6410b431b8cda 0x95c04a840b0462 0x16241fc83f304aa))) (q (q (w 0x174c2a484ab0fee 0xbfc18988a508b6 0x1b9419d81450632 0x19ac33683ab0276) (w 0x98c33140958766 0x11d423c843a8277 0x264c33186770276 0x1bbc338809500c2)) (q (w 0x29406183b30ee2 0xdbc03d866503d6 0x25618d83d70942 0x275209dc36f100d) (w 0x264c027813b0b36 0x113c00e84790c2a 0x254230861308de 0x1ec052831b0942)))) (q (q (q (w 0x141200ec1eb07ae 0x264a021c11b0086 0x2141b5404f814a 0xf5c0278595010b) (w 0x169c195404f803a 0x8433a409586ce 0x1e8c33786710cee 0xe141e5832b0dca)) (q (w 0xe2c1c981050722 0x198c042809506de 0x3543d980728043 0x2940278021002e) (w 0x5e00e83d700f6 0x861c883930add 0x13e338811d0445 0xf2422a811b0041))) (q (q (w 0x5c1eb8247020a 0x91a010c01d00f6 0x1152039c01707ae 0xecc1e4814701ba) (w 0x8403981050762 0x5c00180d5003a 0xdb2010c0a500f6 0xf601e81210256)) (q (w 0x115406e852b0add 0x1e6c1e683cb007a 0xe2c1c981050722 0x84037890306d6) (w 0x7400b800301aa 0x5e052807b07ae 0x1db200ec9050cc5 0x5c4704021841e))))))) (q (q (q (q (q (q (w 0x1ce00b83d8807b 0x17a03dc45f09f1 0xb942168085877e 0x15141e38506812b) (w 0x29639486c90dee 0x48206ac7d505b5 0x26b43d3412b82aa 0x1d3a09dc141050a)) (q (w 0x17720f5c7dd002e 0x9741ef42178dc2 0x4ec0ac81428463 0x56617982e68277) (w 0x136a123c39908a5 0xf84276426392a2 0x4c425d429988ca 0xcee3ba831b8a9a))) (q (q (w 0x67a05ac3b50169 0x47c2f1419f85a6 0x1ae43e2868e823f 0xc0c28f42d38d06) (w 0xb72181c47f08ca 0xd5c1ae807700f2 0x16842ee85b5063a 0x60407340778a92)) (q (w 0x1e6058812f0a36 0xb6c16c816f060d 0x120a097c5a10ab6 0x3241ee41818bae) (w 0xd760648550860f 0x1e4017831508ad 0x79c37c402f8a36 0x152439586630c56)))) (q (q (q (w 0x1e609b806100de 0x78413686cb02c9 0x101c2a282d9077a 0x24c21384090c8a) (w 0x19b42a485a10006 0x2034314829d0762 0xda41b787710762 0x231409b86db104a)) (q (w 0x14d403c832703d6 0x59636686ca80f3 0x59433180790341 0x1ecc2a64165853a) (w 0x59418ac5050242 0x48416a854c82cb 0x68216ac11b0a0a 0x1e40378663053a))) (q (q (w 0xa1429741a185aa 0xb5403c87aa86cb 0x68435142d5853a 0xe160d4866c86db) (w 0x1bbc1d884070b52 0xdb435f83690726 0x5940d08079064e 0x2bc1c2416585aa)) (q (w 0x19340af83b111ba 0x1afc4068877002e 0x1e436d832700de 0x2384406407982ca) (w 0x68400b84408343 0x1e40f586db0006 0x48200bc53502ca 0x12c482407993be))))) (q (q (q (q (w 0x1bc19386e50006 0x18041bd4165802e 0xf4438b824b04da 0xa741648409079e) (w 0xec40a1880d080e 0x1dc40fe84d312ea 0xda41b786bf026e 0xa4436d8007045a)) (q (w 0x5c0b28905032a 0x1bc00183270dca 0xa742a241a183c2 0xc9c35f8877062a) (w 0x5c148806f03c2 0x4a43c582d2845b 0x101c1d886ef015e 0xd7c2d085e5045a))) (q (q (w 0xdbc35f81a10a92 0x1b9414886db06d2 0x1bc1938165002e 0x193c082412983c2) (w 0x1bc1b486bf0f1a 0x109c1a541a1864e 0x101c04384090236 0x1afc1d883a9101a)) (q (w 0x5e4020836906de 0x59c09f81770fea 0x261448c85490b42 0x24140ca890312d2) (w 0x1b6c0d081290006 0xc9c372829102ca 0x281a020c01700de 0x5e62a282d903ea)))) (q (q (q (w 0xb4c15c85490b42 0x25d42a485a1016e 0x24643fa80410dde 0x59c4c28177027e) (w 0x6840948969028a 0x59436d8905032a 0xda448182e90006 0x1bc19386e50522)) (q (w 0x155c3174041802e 0x14205bc6830cf2 0x193a094c195036a 0x194a0b2c327084a) (w 0x4141b441678d9e 0xce20b2c32702ca 0x14d405b85b3015e 0x1afc1b4836f0752))) (q (q (w 0x1b9436d85490e56 0x5944ba8017064e 0x2de02086630cee 0x25d420484270cd9) (w 0xc9c1b4836f02ca 0x2dc1b487710c9e 0x23c434540b7864e 0x109a0b2c4330cba)) (q (w 0xd7c30581650a0a 0x10243c6836906de 0xc9c29a8407101a 0x1bba09bc0b7026e) (w 0x2dc19383690762 0xbc406c4137826e 0x2dc193813705c6 0x173c08b819c816f)))))) (q (q (q (q (q (w 0x3662ac85db0b56 0x36209bc0670ced 0x136c26e84ad08f2 0x1b640f081370ee2) (w 0x118430a85490e56 0x5c00183b10a6a 0x2dc03080410cc6 0x45c33340d98db6)) (q (w 0xf641b084db095a 0x176c36c81e1026e 0x7ac2a485590e56 0x5c36d80d90a6a) (w 0x2dc03080410cc6 0x199c0d886da816f 0x10433180170cca 0x5e05b80ff01de))) (q (q (w 0x10622f84f71035 0x2de0f380630391 0x153a06cc2171305 0x151436b82bf04fa) (w 0x45e1af859711ea 0x12da034c0690a19 0x3b209bc7eb0176 0x14c00440ed851e)) (q (w 0x28cc08d808d0e22 0x10f44ba8935024a 0x49621e897512a2 0xfba0b2c0cf0899) (w 0x11e44ae41778616 0x1b5c21d85cb04da 0x9143f8419586be 0xfa42ec419d8e1a)))) (q (q (q (w 0xd6419884268343 0x6c62e985b706e2 0x7262c0847306b5 0x114210bc40f0bf5) (w 0x492116c0cd0046 0x20e415d412583fe 0x111c33642458862 0x30426c83dc8577)) (q (w 0x9e06680268183 0x600085610189 0x3160478345010d 0xb9c0a182f50eb5) (w 0x222164c05d00b6 0x46c21742d387fe 0x116427a843085ab 0xb5608d82d512ea))) (q (q (w 0x1164218802505a5 0x46c16a87750976 0x10c40858026804b 0x2f4164402788b2) (w 0x8c11680eb01ca 0x5fc066802712ea 0x302012c11b004a 0x153409080cd0046)) (q (w 0x96002811b004a 0x4e00a801307bd 0x7740ef817d0359 0x10c40428108802b) (w 0x2f408284550852 0x3340728025000a 0x304009811b0636 0x1408d831b019a))))) (q (q (q (q (w 0x14cc08340278026 0xc3e08403077e 0x6cc1a2801f000a 0x8b4075817d0286) (w 0xffc27a82e7018a 0x4c06680e5017a 0x25d401285050eea 0xb9c04a80270236)) (q (w 0x1bbc00284f5003e 0x46c06680e5017a 0x25d428287750026 0x1ce2009c025004e) (w 0x14c07d81150562 0x7e4ba85050236 0x961dd80f7080d 0x11e4070858b0bd9))) (q (q (w 0x7c33a879d0a56 0xb1c0dd82630ce2 0x45405d88450486 0x14c07d827b1426) (w 0x46c36d80250012 0x25d428287750026 0x122c1798474804b 0x7840e986190cde)) (q (w 0x224048866300c2 0x14c08d8951024a 0xac28280130012 0x9e12689750eea) (w 0xd6c26682e90ef5 0x224048806103c2 0x72c518866e812b 0x3062a4872b0c32)))) (q (q (q (w 0x304030875100a1 0x25d4282805303d2 0xa6c158813680a3 0x198c2c281870ea6) (w 0x254189830d00a2 0x156c013867106ea 0x174c2a485e50b6e 0x46c107866d06be)) (q (w 0x4c00480530cce 0x25d43ba802b0a0a 0xff41ee40278cd2 0x10ac0138665019e) (w 0x5c298877510ee 0x4c00480fb004a 0x1d7443b40278a0a 0x9401380c90162))) (q (q (w 0x964ba85050eea 0x9ec08a80bb0485 0xc341fd802780a6 0xb9c0158089010e) (w 0x14c02483251426 0x25d428287750236 0x21dc015851a8093 0x44c11d810280a3)) (q (w 0x2c41dd80ad00a2 0x4c08d80490012 0x1c6c4ba85050eea 0x960098505004a) (w 0x12601284290651 0x1242a687d70241 0x91422a4025804a 0x291c31140498542)))))))) (q (q (q (q (q (q (q (w 0xa743ff86650cce 0x14601281310ae2 0x30631182d110c9 0x484012811b0091) (w 0xdbc1ab405180a2 0xba433480250cd6 0x3361d983d8818b 0x30c1e487370181)) (q (w 0x33408d83df07b2 0x19944a880e1817a 0x141402987751096 0x75c33140f792ea) (w 0x12c362853903c2 0xfc08882b10b8e 0x822025c35f0b2e 0x198c0b682b50296))) (q (q (w 0x7843f5843b05ae 0x1841fb40fb8066 0x2ec06d80fb010e 0x1dd408d86710096) (w 0x1414029866b0cce 0x16dc1af859712ea 0x9540a285550ba6 0x1994061867504ea)) (q (w 0x19a41b785490b12 0x20c4e3897a8097 0x3bc39f40838fd6 0x20c04380db0222) (w 0x19a43ba811b00ca 0x20e4ba850500a6 0xaec25a83c502ed 0x1f8c21b81e90876)))) (q (q (q (w 0x198c33686710922 0x12c28a82b90106 0x174c2e185e50fee 0x19a4335836f06be) (w 0x3dc3ba884b01ae 0xf7c33380130012 0x1441ec80850756 0x14c0708025018a)) (q (w 0x25d428280130012 0x31442586650cce 0xf7a025c0510eea 0x1dd4062804b0192) (w 0xf9c35b404b80a2 0x47423d86350886 0x19bc33886750352 0xae41ed843680a3))) (q (q (w 0x1460f5866b00a2 0x1ee1d9850900f5 0xe541c780510cd9 0x12c01289750cce) (w 0x12ec170812080a3 0x12e02580510726 0x10c401ec03d0f0d 0x46c4ba812108b2)) (q (w 0x20e01e828c80a3 0x216025811b08b2 0x21e136899b0cfd 0x23fa062c06d0cc5) (w 0x38603687931316 0x12c028806d0edd 0x384338873b028a 0x1b41b4836b05d2))))) (q (q (q (q (w 0x12c02885ab0b9e 0x1812070c66f0cea 0xbbc33240f78146 0x127426e867101ee) (w 0x39c014807d04da 0x12fc06480b10a36 0x162428280130236 0x1442d585cf0a92)) (q (w 0x1f6331866f0cea 0x9b40a687070aa1 0x2c407b80e70cca 0x198c009811b0192) (w 0x1994049866c81ef 0x14c04681e109ae 0x198c03e80f70012 0x1524395858901c2))) (q (q (w 0x12c02880130236 0x19bc33a86670a0a 0x146c004407d810a 0x141403e802b0d7a) (w 0x144009811b010a 0x12c02887ef0096 0x1f602580e880a3 0x2163c982e305ed)) (q (w 0x14c04384450129 0x146c4bd80090456 0x12c009811b0056 0x21e13689750a0a) (w 0x212c1d580210cc9 0x269c04382fd0fbe 0x4c04286710be6 0x17fc2f2833b0096)))) (q (q (q (w 0x15643b185d30b6e 0x182c42784ad09fa 0x144334866f06be 0x1f433380250cea) (w 0x2242e380268043 0xbf418880858122 0x12c08d808787be 0x24029802500be)) (q (w 0x4c028833b06ba 0x2564ba80210ae2 0x1fac03086190cc5 0x36c048808903c2) (w 0x1cfa070c0530176 0x174c3fb866b0756 0x171c044802b0fbe 0x1994070811101de))) (q (q (w 0x240298095019e 0x46c4ba86690cde 0x17c2b8804b0026 0xcec010835d004a) (w 0x8402f845900a2 0x12c012811b00a2 0x50c2b5862c8043 0x19c35e80290056)) (q (w 0x25d428287750236 0xd7400440518812 0x4c02f867300a2 0x19e08d84570eea) (w 0x2004073894f1449 0x1f8204ac0c90162 0x14402b88a30a1e 0x93c50280950012)))))) (q (q (q (q (q (w 0x25d428280131082 0x19c08d84570eea 0x9b4432866480a3 0x15d429780c3019e) (w 0xac416851b086a 0x19c02885bb0f72 0x1dd44ba85050026 0x14ba028c11b08ae)) (q (w 0x2194136814712ce 0x15d406180cf0cca 0x1d7442d40678026 0x324058880107ba) (w 0x1dd44ba850500ce 0xb9c0548a0e80cf 0x324058880107ba 0xba43fc8526812b))) (q (q (w 0x3a61ee83df040a 0x14ac01f82490485 0x173c07480df01b6 0x1af4046845d0b56) (w 0x25400484bf00a6 0x141400980671082 0x1443ba866f12ea 0x8408d84570cce)) (q (w 0xb9a033c0250096 0x256c0db80bd0102 0x90c01381430232 0x1af404680290056) (w 0x46c00484bf00a6 0x9e4ba85050eea 0x9ec12185c70119 0x1992040c053007e)))) (q (q (q (w 0x21c08d80cf01c2 0x2401380530102 0x144033867306ba 0x25d428280250026) (w 0x115c3ba866f0cce 0x86010811b0096 0xf72013c0530109 0x9433580c9091e)) (q (w 0x102401081eb0cd2 0x32408d875d012a 0xbc4ba40518162 0x324009811b00a2) (w 0x198a017c0c9041a 0x102436440518d8e 0x19d441986710572 0x102433382b90c02))) (q (q (w 0x8401281eb00be 0xf7405e83be80cf 0x30415880c30232 0xf72042c11b0c46) (w 0x2f41df802701b6 0x199404280ef04f6 0x12c012811b1116 0xbc00480530cce)) (q (w 0x19c4ba85050026 0x2043c02100fa 0x1bf44dc80f3001e 0x19941078275010a) (w 0x14c019866701ae 0x1414009802f0012 0x15242c4806712ea 0x603e80250cd6))))) (q (q (q (q (w 0x39c01f82410101 0x33c1ee83bf017a 0x141402580250236 0xbc03e800912ea) (w 0x19d2007c0670026 0x600780870002 0x198a007c3d50199 0x6f42e8803383fe)) (q (w 0x3c173834d095a 0xc74124824101ce 0xa401581b30286 0x171c1588089011a) (w 0x444021803f01de 0x19ac333804b0236 0x840f58669004a 0x4c017800900a6))) (q (q (w 0x19c03e89750a0a 0x36c01340018002 0x24012804b0236 0x19c4ba8013005e) (w 0x3e03e85050002 0xa4048817d01d5 0x6ec271808c804f 0xb9c01381430486)) (q (w 0x46c00783df05e6 0x2402980210096 0x19c4ba8013005e 0x141400080bd0176) (w 0x6dc508400f80fa 0xa4015814305ce 0x1f042e38089011a 0x405d80bd001e)))) (q (q (q (w 0x25d4004805300ce 0x4c08d807d0a0a 0xcec017804b004a 0x43a007c5330003) (w 0xf72010c0bb0586 0x20a429a80cf077e 0x3e40cb810f017a 0x16c16287650012)) (q (w 0x4009811b0282 0x3c4ba85050eea 0x8444e8828804b 0x1c82015c11b0002) (w 0x1eb433a402f8406 0xbc338800f0e72 0x940a187750052 0x144c08d850512ea))) (q (q (w 0x145a017c00f05ca 0x1dd44248513017a 0x3b43c2403f8a0a 0x1dd4014811b0a2e) (w 0x384337404392ea 0x199418682f3004e 0x227402180bd05ce 0x50c01582b1005e)) (q (w 0x25d40078007004a 0x1dd428280f90042 0x140a013c11b0002 0x18043358835081e) (w 0x3c28a84fd003e 0x1264296401f8ce2 0x17fc00f8675051e 0xb9c013802d06be))))))) (q (q (q (q (q (q (w 0xfc02180bd021a 0xac158889d005e 0x50c003800f12ea 0x1dd428280f90042) (w 0x3e012811b0002 0x80c1b7860d0ce1 0x11c3a9808903c2 0x840a18029001e)) (q (w 0x1dd4000811b01f2 0x3e01289750a0a 0x840a1802901c9 0x2407a80c90162) (w 0x4009811b001e 0x944ba85050eea 0x50c10f80b4801f 0x2c43ae802905ce))) (q (q (w 0x2428d80f50192 0x94007805300ba 0x46c3ba850512ea 0x122000c0010026) (w 0xb8403c400f92f2 0x4e000811b0676 0xccc09084e70e4d 0x46c19d845708aa)) (q (w 0x115c00780130002 0xf62000c0010236 0x34165400f86c2 0x7e4331400b8016) (w 0x7e0c986628027 0x13c2010c7fd0cc5 0x1f2c33140258572 0xa64b584f0804f)))) (q (q (q (w 0x198a015c9010cc5 0x1fc51f402d892a 0xfe0fc813c805f 0x45a021c37f0bd1) (w 0x542ec404791f2 0x12e15c80a48093 0x1cb2029c4910985 0x1a0a02ec0c7044a)) (q (w 0x542033c6790096 0x78c09740798ad2 0x73414381ca80fb 0x57c0d0804880ff) (w 0x20613f811e8093 0x210a042c3e30b5d 0x174004408780ea 0xa544b4857903b2))) (q (q (w 0x202202ec1ff02be 0x2261c88783067a 0x1f62a4807d076d 0x122046c0490cc5) (w 0x112a024c15f010e 0x1122043c3710836 0x21c13b855307ca 0xacc0f980788123)) (q (w 0xf5c3264095856a 0x25604a846c814b 0x10e42d783e30891 0x17433140b1810e) (w 0x2ee13a867480bb 0x2f633180d30125 0x24a060c86d10d5 0x252417640c7842a))))) (q (q (q (q (w 0x9d430f80948193 0x1ac4340820f0b66 0x16ac38a835f0b2e 0x62c25984a6812b) (w 0x36e25e8662819b 0xc0a06fc7cd139d 0x70c43440e188ba 0x1c2423c84ad01b2)) (q (w 0x119206cc1e113d6 0x13fc2d7847d098e 0x1b24394823710a6 0x177c0b784af08ba) (w 0xedc37b874b0dc2 0x1a4c35c82b90bba 0x1dac3b640e58d6a 0xf7417483ab0e76))) (q (q (w 0x1ab40dc80cf1096 0x173c2fa852104da 0xd7c2d5847b0bfe 0x3a627e868d0d1e) (w 0x17c418183c10dbd 0x6ac25786b108ba 0x5bc13c8543066e 0x18042ff860b0b9e)) (q (w 0xd7c2d583b70dee 0x39407482b909fa 0x1c6038866281cb 0xe441c685b11049) (w 0x3ae15c872881d3 0x2542076c26d0a5d 0x7cc16e40f39026 0x3ee40a868881ef)))) (q (q (q (w 0x86a07bc27101ed 0x22c26d4103850a 0x1fc442e83dc820f 0xd94297825d0213) (w 0x42e244846110c6 0x2224086c26d0e19 0x29605284768223 0x442089c28910b1)) (q (w 0x17ba088c35f0b2e 0xa0208ac20f031a 0x20aa08bc56507ca 0x4663ef87a30756) (w 0xa61e1802907dd 0x56206fc23701bd 0x47e1ee83df0762 0x10a092c5090a55))) (q (q (w 0x1b440c404387ce 0x1f44347406d872a 0x19c2097c6890c62 0x4de335862b0fa2) (w 0xc1a09ec3630c85 0x13f4466414b8776 0x1b520a8c6990d3e 0x13a427684fb0756)) (q (w 0x19bc107845d02b3 0x5b62d585f50cce 0xa620b7c8150cf9 0x117410789b90186) (w 0x17d42e785490b12 0x1d8409141778b56 0x48e333866f08ba 0x198a0bec6db0cd5)))))) (q (q (q (q (q (w 0x574331415382a6 0x5860b0866282bb 0x198a0bfc1d90cc5 0x664331418b83fa) (w 0x57e0af86628327 0x198a0cbc1d50cc5 0x744331406f80de 0x19603286628333)) (q (w 0x198a0abc1570cc5 0x7dc33141a983f6 0x6b60e786628357 0x198a0dbc7430cc5) (w 0x1dfc33141b98efa 0x6f60e0878e8377 0x198a0e6c9130cc5 0x24f433141cf925e))) (q (q (w 0x74e2b9866283a3 0x198a0eac9270cc5 0x264c33141d792d2 0x7760e088ac83b3) (w 0x198a0efc9390cc5 0x259433141f38e16 0x7e651f866283ef 0x198a0fdc9030cc5)) (q (w 0x1ddc33141fd882e 0x8060e0820083ff 0x198a101c2fb0cc5 0x194433142098b92) (w 0x86e3238662841b 0x198a068c1c101a1 0x6433142258e5a 0x8b62fc86628033)))) (q (q (q (w 0x198a11bc9b70cc5 0x1d04331423b8e02 0x5560aa86628487 0x198a122c6d10cc5) (w 0x5d43314249926a 0x98e401866282eb 0x198a0e0c1c10f21 0x1f9433142778522)) (q (w 0xa0640b866284f7 0x198a143c5830cc5 0x94c331428d92de 0xa3e3f5866284a7) (w 0x198a01fc03f0cc5 0x21f43314291867e 0x4ae0958662852b 0x198a094c1290cc5))) (q (q (w 0x1a43314015802a 0x6860d0866280d3 0x198a036c06d0cc5 0x44c33140498092) (w 0xbe01786628227 0x1bda069c0d30cc5 0x199c08e82b90002 0x21c44b34299849a)) (q (w 0xa6e136852f0a56 0x93a150c60f0ce1 0xaee22b8455106e 0x14e33880530cd9) (w 0x1f9a150c2a10ccd 0xd7c3058597081e 0x2762c6809c8587 0xb1e09288810a5d))))) (q (q (q (q (w 0xb9a036c03300d9 0x19aa164c6eb1062 0x5a403c42d18586 0x1b5c38382b50566) (w 0x83c2a485890dee 0x5a6264866c80f3 0x3ec1b782530f85 0x19c423d81768567)) (q (w 0x19d43378667023a 0x5b60b68177849a 0x1ce47682f900e5 0x61c31880c50039) (w 0x1a3c34584a903b6 0xd7c2f2824d0d1a 0x37c32442d380e6 0x941db87450c96))) (q (q (w 0x17942cb80f7095e 0x24338814b06be 0x1ce00b807305a6 0x3dc043847d0051) (w 0x19a42d684c30c7a 0x165c337866d0ce2 0x14541af85e50b86 0xa6039866702ee)) (q (w 0x1ce3de80c51099 0x1a3c345812f01f6 0x176c1af85c3066a 0xa402980290ab2) (w 0x1ad2014c00102da 0xaf40d24053812a 0x9bc0f7856c812b 0xec04a86f70a8a)))) (q (q (q (w 0x1a3c07b84a90f7a 0xd7c2cb868d066a 0x1ac201dc5590bb6 0x9431f40fb88ba) (w 0x1bdc39a8178804b 0x93417087d7053a 0x13ec012835f0b2e 0x16ac2fa845d09d2)) (q (w 0xa43378671041e 0xa6c02940258076 0x83c126845d00f2 0x352014c5ab0bea) (w 0xa40ac40538572 0x1d8410785ab0bea 0x16ac2fa802909d2 0x9401d8029841e))) (q (q (w 0x13ec42087a2804b 0x1174274876109d2 0x83c2d585f50cde 0xec014803b004a) (w 0xd9c34340258002 0xc641aa836f00c2 0x1ef43c0807f05d2 0xcd4347814d0ee6)) (q (w 0x1cac1af85e50d1a 0x176c2d585cf0a92 0x9408a80250ab2 0x118c05d8078804b) (w 0x13ec07586708053 0xa403c826d0a56 0x401284630cce 0x199c10781c6804b))))))))) (q (q (q (q (q (q (q (q (w 0x9601285490ab6 0x9bc15f85e50335 0x7a4111862106be 0x128c1ac40298c3e) (w 0x2dc387806306f2 0x165c05d88888077 0x12c338406386be 0xa6428a8667004a)) (q (w 0x215424340258002 0x6240f186f08097 0x1b5c0f083a080f3 0x16ac2fa812280ff) (w 0x14fc14f84da816f 0x640c38869095a 0xb6436b81e112e2 0x3561af85c30b2e))) (q (q (w 0x7840c389710031 0x199c10783b70bde 0x3ae05b8025049a 0xb6436b82bd0685) (w 0x16ac2e7835f0b2e 0x4be13888ba8247 0x53403c812304de 0x9426083350d1a)) (q (w 0x16ac2e785490e56 0x2dc28a80eb022a 0x4c4f740b78002 0xb4083801881d7) (w 0x456161817c8033 0x199c05b80630cda 0x4941a0894a8297 0x22240f0826d058e)))) (q (q (q (w 0x2dc0a58063076e 0x94333835f0b2e 0x99c09040638002 0x4864088180816f) (w 0x49640985a50309 0x7840618173023d 0x15242c486d704aa 0x942308863028a)) (q (w 0xacc086829900c6 0x18c14c80250d16 0x47e1908368821b 0x18c01281110219) (w 0x92086c0010532 0x1fe14c806300fe 0x18c14c848901da 0x3b6000810d004a))) (q (q (w 0x1fc13684ef0a51 0x94076820108c2 0x414c824d00c6 0x89c06e810880ff) (w 0x12243868921033a 0x20cc100845504a6 0x1fc14c824d08c2 0xa64092802500c6)) (q (w 0x9603f802500c6 0x199433a80db0cd9 0x1fe0f58063804a 0xedc261816b01bd) (w 0x78409340db895e 0x18c406284eb06d2 0x1ef40ed81870632 0x1a2c19a84af0952))))) (q (q (q (q (w 0xd7c2f2868f0d1a 0x2206ec5590bb6 0xe7206fc0170e66 0x19bc336845d01b6) (w 0x17942e780dd0ce2 0x19a06dc35f0b56 0x9406d807f0a2a 0x376148822c80cf)) (q (w 0x2406e828f02d1 0x85436d883f107a 0x7ac033807f01b6 0x1a9c05740678002) (w 0x94332407f9082 0x1c406f853681b7 0x20143d540df81b6 0xe7415c86c9089a))) (q (q (w 0x3b603386670ce2 0x41417386bb0691 0x107c01e800911ba 0x36c06f8071107a) (w 0x2201ec06701da 0x1bc0388067907a 0xf606d80df007a 0x19c423d87d50f51)) (q (w 0x7ac000803c81bf 0x1bac45482e6807b 0x1bac35382e681db 0x18042048452820b) (w 0x18c33383910572 0x22086c03d0cea 0x43429b8017020a 0x1c606d8071007a)))) (q (q (q (w 0x14dc0388387023d 0x40c0a14071807a 0x414172838701d6 0x44c03881d901d7) (w 0x1c606d803d021a 0x18c074883d03b1 0x18e06d803d00e2 0x7fc0a1801301b9)) (q (w 0x85441f8067007a 0x7ac06d807100c6 0x18e00082a1007b 0x113431d81310c55) (w 0x1ecc315406784ce 0x20416d863f03ce 0xf40338653056e 0xd7c2cb86670cea))) (q (q (w 0x1c6063867480cf 0x19c33680250cca 0x19e0f5800100c6 0x85400483870209) (w 0x1ec1d9825a81bb 0x40e45185090a56 0x8ca082c8c306d1 0x12b4168801701ba)) (q (w 0x19c03180db10d2 0xf40c6866f0cda 0x1843b340178cce 0xc8c315836903ce) (w 0x40c3b8800900ae 0x27cc103807b107a 0x1b6c24882b9013a 0x36c10a818d002e)))))) (q (q (q (q (q (w 0x199c0338063007a 0x207c229401783d6 0x15e15c807c807b 0x19e1c8808308a5) (w 0x5e000801700c6 0x2f2031c1e90329 0x16ba017c675005e 0x46417f83ef043a)) (q (w 0x19c4337845d10a6 0xf0c1af85970a2a 0xf742c381f680f7 0x1ec0af80a503ae) (w 0x6542ed876303c2 0xdd42ac863d084e 0xbc33880170cd2 0x19b433380d308c2))) (q (q (w 0x19b41ba806301b6 0xbe00b86690ce2 0xae42c886db0921 0x199c33486710cda) (w 0x9a2017c02f002e 0xe7c01e40638382 0x15242d0845d0232 0x16ac2fa835f0c16)) (q (w 0x15242d0866700a6 0x19bc072802f002e 0x14e226839c807b 0x91a03dc03d0db5) (w 0x18fa03ec41f00be 0x4c44fc86530102 0x1684333801700be 0x1d2c439862b0a92)))) (q (q (q (w 0x19a433885dd08f6 0xf400b802f0cea 0x14f4333408180f6 0x5c02f807d101e) (w 0x20403d803d005e 0xa7201ec66f0ce2 0x181a017c02f0262 0x5c343863103ea)) (q (w 0x165c34a802f0572 0x19c401e80db06be 0xf63d086d6805f 0x17e065815d04d1) (w 0x1a2017c001005d 0x6f445040698502 0xbc4a282610286 0x32c3f980050456))) (q (q (w 0x1601286650046 0x23d415c89ed116d 0x14034407b876e 0x19b401286650126) (w 0x1633a802f04ce 0x1f6017814f12a1 0x1f4047801b0de5 0x32c3f98945000a)) (q (w 0x99c33680930046 0x943328675005e 0x29c04f810e800b 0x6bc104824900b6) (w 0x27f40eb82830286 0xa0401985b902fe 0x94332815b0cea 0x10e403d401b805e))))) (q (q (q (q (w 0xd7c2ae85970c16 0x199c33a801b0ba6 0x99c33680170cd2 0x15a00dc02f000a) (w 0x1740c68667004a 0x199400286670036 0x199a002c02f004a 0x16002801b80a6)) (q (w 0x199c002812d00a5 0x215c1ff8014800b 0xa04049805f04c6 0x19d401286650cda) (w 0x2222011c02f04ce 0xd7c2cb8023089a 0xf8c36f40238cce 0x9e413e82b507ce))) (q (q (w 0x6c42a2873100a7 0xddc0f386750c76 0x18ac47486690cda 0x18ea02bc667002e) (w 0x15c133805b889a 0x14315802f0046 0x2402082028047 0x1240e8807503ae)) (q (w 0x33c0d0808d044a 0x19940af802f002e 0x8c0028041804a 0x14c2a2401b8036) (w 0x19d439886d70362 0x99c33683770cda 0x23a43348667005e 0x18ac00d81e7002e)))) (q (q (q (w 0x18ac00d805b000a 0x1a40494005800a 0x8e09987128037 0x16ba00dc01b0cda) (w 0x1664211842101c2 0x1774370866f0ec2 0x7b42a985ab0c06 0x1994226801b0c56)) (q (w 0x9e42a2802f004a 0x199c15b86f704fa 0x3c4335401b8cea 0x16f4397801b0db6) (w 0x6e33385590b1e 0xbc01987d30b71 0xadc01286650082 0x14329801b0cce))) (q (q (w 0x6c226881c8037 0x6e00286530cce 0x109c1c483710109 0x8c33684390832) (w 0x79c0f1862b0aa6 0x15142ae827904fa 0x19d401785d30dee 0x5c3348667056e)) (q (w 0x194c15b86f7089a 0x400d8667000a 0xa2c50b8062800b 0x3340b580908037) (w 0x170c2cb845d1112 0x4542ee86e106be 0x19a433385590bb6 0x13cc31f866f002e))))))) (q (q (q (q (q (q (w 0x8e00280250cca 0x1f7c13683970925 0xbc37588890e8e 0x165c011866d0cce) (w 0x106002801706be 0x5c36d873d09c1 0x8c3368041005e 0x18fc4ca801a8047)) (q (w 0x8c085802e8037 0x1060128665000a 0x57c0e883eb02fd 0x3cc3e14049890a) (w 0xae4477862b128a 0x1042428049031a 0x8c33286670cd2 0x140178017004a))) (q (q (w 0x5e14b80058002 0x12011c5330009 0x86400240258a6a 0x10610f8004805f) (w 0x12024c2ab0009 0xa9c002405381fe 0x16e07c800480af 0x1202ec2ad0009)) (q (w 0xabc002406381ea 0x1ee00b821280d3 0x1203ec2a50009 0x64c002401f803e) (w 0x20e15480048103 0x12042c2210009 0xb14002408d8546 0x2460db8004811f)))) (q (q (q (w 0x1204ec1cf0009 0x24dc002409f9256 0x29e4ce8004814b 0x1205ec65f0009) (w 0x1c7c00240cb944e 0x34e0d18004819b 0x1206dc7a70009 0x8ec002405980b2)) (q (w 0x38634e800481bb 0x12072c2430009 0x152c00240f182aa 0x3d613b800481e7) (w 0x12010c0210009 0x5c0c840f984f6 0x40e143800481ff 0x1201fc03f0009))) (q (q (w 0x27c4002410d8256 0x1609d8004821f 0x50a00bc0170129 0x54c06d40958376) (w 0x1d5c4fe41118512 0x11b4341411387fe 0x1bf434041158e72 0xbe42ca411982c6)) (q (w 0x4964bb816e823f 0x22f2093c5b30cc9 0x11741b784a5018a 0x19bc3ed841d026e) (w 0x17742ef835f0b86 0x9409e8023004a 0x1e5a095c66d0002 0x16cc0f0891908f2))))) (q (q (q (q (w 0xfc1af85ff04ea 0x83448c412d8cea 0x4b4095413b807e 0x23d40f88552825b) (w 0xf9c1f185af0b42 0x20541be85490966 0x19f431782170fb2 0x4ac036812d0d0a)) (q (w 0xfba096c023004a 0x1ed4196814b875a 0x1a20a7c3190656 0x10432982b100c6) (w 0x242e685450332 0x50c0f085a306d2 0x9cc0168019029e 0x3541c4838106de))) (q (q (w 0x19bc4ac862b0fb6 0x9403680f50cd6 0x4ac01f812d0a2a 0xafc4088116805b) (w 0xdbc00c81e10a8a 0x20541be816b11ee 0x18bc06a87d9081e 0xb4340867d125a)) (q (w 0x17742d0860b0dc2 0x94036854906be 0x8c095812d0a2a 0x4ac03689750cda) (w 0x2c40a4855e8033 0x19bc33a866908ba 0x1b841af85c30cca 0x19b401180190bba)))) (q (q (q (w 0xdcc139814a805b 0x3542348389010e 0x19ac4ac86690fb6 0x170c28a86650cde) (w 0xb4336802306be 0x400c812b004a 0x104c25885fa8033 0xebc03d857f05be)) (q (w 0x17c42748303075a 0x168412684fd11ea 0x1b841af85ff0a92 0x1aac2d585f50bba) (w 0x1abc00087790d42 0xb600c802500e2 0x29a01fc0010279 0xc0ea81130316))) (q (q (w 0xfc33a80930042 0x19b40168019004a 0x1cc22540038046 0x19bc22e813712b2) (w 0xd7c2ee85c30bbe 0xe1c3aa40218ce2 0xac0a1828501da 0xae081806f0222)) (q (w 0x7c0cb869b0285 0xcbc1b5402d8222 0xac004403f820a 0xae08880eb042a) (w 0x8201fc45d007d 0x6400180010056 0x40a001c66d004a 0x3fa002c01f000a)))))) (q (q (q (q (q (w 0x69c04b8039075a 0x1acc25280fd0bfa 0x11744a6895901c6 0x170c337866b0cd2) (w 0x177c2e987f706be 0x19b400180250bba 0x19ba001c0230002 0x61c00cc6710952)) (q (w 0x3a40cc81068043 0xae00180210722 0x61c33884af0181 0x1b6012802b0073) (w 0x24644c6817b13f9 0x92c05a851080e3 0x2cc13682b10082 0xb742a2814310c2))) (q (q (w 0x7c0f0818b0a82 0x1ce1af85970102 0x1d41d185c113b9 0x24644c68071092e) (w 0x40c03680730006 0x19aa036c02b003e 0x21e337866901c6 0x99c049c5cd0ca9)) (q (w 0xd7c2cb854105ba 0x1c40ef8910812f 0x1b401c809703c2 0xc012801f0056) (w 0xb7417080928057 0x5140bf81e10a82 0x1a410388210232 0x19d400181150562)))) (q (q (q (w 0x15242c4835f0b2e 0x16ac2fa85dd0dc2 0x120433e40398056 0x5fc0f085b30d02) (w 0x20840a88119028a 0x4541588069040e 0x1b842ef85f50072 0x17742d585970b12)) (q (w 0x19d4012835f0a92 0x1f1c3c140398056 0x49a036c3910f32 0x19d401c813b03c2) (w 0x49c33a402b8056 0xae01580228073 0x2a4102407180ba 0x1a1439c86828127))) (q (q (w 0x3d408f801c812f 0x74062856e803b 0x4ec0c5806c8167 0x9403880030166) (w 0x1c61d383dc80db 0x2ce229836f0b7d 0xebc0d380ff006a 0x12942048337075a)) (q (w 0x21c07e845d07f2 0x19bc334866b129a 0x174c2ee87f70bbe 0x3bc001802500da) (w 0x12ea015c0230056 0xd608d89e9016e 0x19bc33a80f101bd 0xae000802a80db))))) (q (q (q (q (w 0x2b41c987fb0269 0xb941e584530206 0x93c28783d310a2 0x210415d87a3015e) (w 0x3d400f808300fa 0x2b6001802b004a 0x3dc00b831f0f79 0x6433887ab08ba)) (q (w 0x31433786650cd6 0x15642ed80ad003a 0x5e01285490b42 0xc5c18483cb0f45) (w 0xc3c41640199072 0x1d1c22982e30e2e 0xc00b80198032 0x7200bc0250056))) (q (q (w 0x1740498453001e 0x6442087a3049e 0x940158003002e 0x5e0338002801f) (w 0x204089401d801e 0x1eb4269820d0436 0x21e41d183cb0a4e 0x7437587470fbe)) (q (w 0xac0018025001e 0x8a007c0010046 0x266c31f401d8042 0xac437b826d04fe) (w 0xc8c3c4402180d2 0x1bc12f80950252 0x21408782450122 0x8540018021005e)))) (q (q (q (w 0xae00e8675001e 0xf6412e83610029 0x114c297850f07ba 0x93c24d80af040a) (w 0x8c03f88410f46 0x19e01280030222 0x5c000800f0056 0x17c06785748057)) (q (w 0x17e136827f0c7e 0x1be0ae825f0ae9 0x17c36b81e102fe 0x19d40008021010a) (w 0x6ac05340218046 0x574087405f8352 0x17e02f80e502fe 0xac012801d0041))) (q (q (w 0x9400c401d801e 0xc00e80230033 0x94043401d8056 0x17742ef81870043) (w 0x257a03fc02b0046 0x21e158854503c2 0x1a4042806f01b9 0x1fc0fe8025010e)) (q (w 0x7401180350056 0x1692037c00f0006 0x26c26d824b0a1e 0xa1406d8265035a) (w 0x50c045808300fa 0x444001801f000a 0x32c09a4005801e 0x17ac3a384550746)))))))) (q (q (q (q (q (q (w 0x8c01586eb080a 0x1a400780030222 0xae00e806f000a 0x133c173889f08a5) (w 0x14bc00481bf0972 0x57412c892309d6 0x3740e880a7011a 0x14015802f010a)) (q (w 0xc00e806f0222 0x7543d24005801e 0x40c12e85c4803b 0x3c0ea8209003a) (w 0x7600280570102 0x78427580c50f55 0x26cc04e402b8a8a 0x1cec160405784d6))) (q (q (w 0x13402d81fb05d2 0x3c10a86710012 0x15c4c081450cea 0x177437080050056) (w 0xae000801d001e 0x784067844d0dad 0x1400781d30aea 0x1360028981003a)) (q (w 0xac002805702ba 0x1794036800f004a 0x1d8431c402b86be 0x8c015820700db) (w 0xba4044804c8057 0x5140ae866f0596 0x8c0028057004a 0xc007802b006a)))) (q (q (q (w 0x2140e881d2809b 0x74015804d005e 0x19c00ec005001e 0xc00e8019001e) (w 0x5e00b80038046 0xbf40548231028d 0x15c0ae86eb0fbe 0x5c02480250046)) (q (w 0x3c002801d0006 0x1623086e30007 0x724070400f8046 0xa3423c80610a42) (w 0x5e0128003014a 0x50c117896b033d 0x1ba4174801702ae 0x10c26283e3106a))) (q (q (w 0x16dc230800301ee 0x17fc2a485a10ba6 0x16cc13a802506be 0x61c01287ec802f) (w 0x1bda007c00f0033 0x32c086401d8176 0xac40ba8097003a 0x3c03480bd0046)) (q (w 0x76041800f8006 0x49422580170819 0x19fc51486c306ea 0x174c2ae854505ba) (w 0x17da00bc5490b42 0x18433a85e70dfa 0x5c0f084eb01ca 0x15242c485d30b6e))))) (q (q (q (q (w 0x1184001849f028a 0x30c09980e6802f 0x199412882570c82 0x50411e80170ade) (w 0x162410380090452 0xa4c0a280270a92 0x28c2308003093e 0x1400e8025001e)) (q (w 0x245c0d48074802f 0x4fc0ab81cd0452 0x3c0018005002e 0x3e0118001003a) (w 0x217a00bc1eb0005 0x7c1af80730bfe 0x118400182030206 0x19d4007827509fa))) (q (q (w 0xfd200ec0010cca 0x9e00e80690562 0xae055809f07b9 0x18ac37a883b00ed) (w 0x47433587610cd2 0xac020800900a2 0x5c101808d040e 0x9c001801d004a)) (q (w 0x8c000800f08c2 0x194a00ec05d001f 0x19a41a38203019a 0x118401280050cd6) (w 0x1600780ef0006 0x7400187c903a5 0xc002859b001e 0x80c004400588c2)))) (q (q (q (w 0x3c3cf8053004f 0x74a017c4610006 0x7600e800f1302 0x1aa434f83470cc1) (w 0x9a020c6650b66 0x784020806300b6 0x1184002802f003a 0x400780ef0006)) (q (w 0x3e01a8974800b 0x16e2002c0050045 0x57c0fc81831482 0x760018005017a) (w 0x11843e780a70411 0x740af801f0102 0x135200fc003000a 0x11c43b084d309a2))) (q (q (w 0x8dc007826d017a 0x5fc06e86750066 0x1400e815f003e 0x62002c0230006) (w 0x9043a4400f802e 0x7601580688033 0x11840ba8143011e 0x1f5200fc00f0006)) (q (w 0x240dc854500ca 0x159a013c2b1059a 0x5fc16c844f04da 0x9c00381430366) (w 0xc23081750562 0x7400285490b42 0x14aa003c01f001e 0x64034823f0472)))))) (q (q (q (w 0x1e0078005000e 0x19ac329841501f9 0x3342e987f70033 0x1c012801701de) (w 0x245c05e8794800f 0x4003401782c2 0x8c001800f002e 0x27c05081d2800f)) (q (w 0x50c50080130212 0x8c230829501a6 0x94c48c400f8006 0x1c244800f0282) (w 0x4e2003c003000a 0x9140da80bf00e2 0x9ac079805f011a 0x7cc012828b01f2))) (q (w 0xb4011817f08c2 0x57c06d8285002a 0x3e0038003000a 0x3c02c80cb00d1) (w 0xa1400a802d0222 0xc002815f01b6 0xf800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,33),(1,1884206),(2,2031662),(3,1490990),(5,63228830932999),(7,131951932686382),(9,132503030833198),(10,833264898251276334),(12,1558365331663323162),(13,9187564042673671495704),(16,1630429522770681898),(17,114),(18,219),(20,4169450605496899067936),(22,1121496924005982254),(28,136351656050720),(29,111233499189736337228292113),(30,136896244482080),(31,108207753123015370617020519),(35,1747463179363278880),(37,36271907132028932963270696),(39,1117024661197414432),(42,62870636653077122505597064),(49,10537361555),(53,113809252556943),(54,136354877825074),(60,1360143716006092845),(61,1378131176279400466),(88,15054128497742792220704),(89,1013430868544970766),(92,11437526324480443850790),(99,1035941726030602337),(100,23576710133416046880948230),(104,126456119320623),(108,596755108650511747083009400879),(109,136901547188390),(124,1040432129304059950),(125,1080990362124550243),(133,1121528813870047347),(136,136901479964718),(144,4132543606551738818600),(145,2434166482140456045197816488050720),(151,59485386977857125768495071762244272166),(152,15100780689),(164,13208413748962376736809),(175,127005875298350),(178,136351724003385),(179,1441237650249211936),(181,1612345298024603689),(191,96768433111086),(199,1918673076490464280582),(238,9187564044321865908271),(245,1892559),(249,1044962122311065646),(256,9187564043226314096687),(266,13893034119),(273,62126165450784),(356,75264524637602518773891187),(357,63228831383590),(384,4243215058298458464270),(431,413),(449,33853797224871843798065199),(466,463901001343385614),(511,1171591),(526,1966189),(540,12987052816778052313120),(560,1859699),(566,1441218405239021600),(584,15034171485),(597,6577274922),(674,4026925088),(676,432),(678,10470228001),(684,416),(686,3514721),(690,216057524879400),(702,3186995),(713,8855473083357954695207),(720,3547457),(725,420),(731,3514703),(743,3449191),(745,428),(749,3416427),(750,424),(751,3481963),(760,63779392733266),(762,3449203),(768,66528171753532),(780,463901001410535438),(784,62126433886240),(797,30789479956497),(811,891425033308082321392344514600),(875,3758489632),(880,3481959),(885,136905372541043),(886,1360149213027319846),(891,4026990624),(906,3449143),(914,3481903),(915,123709890822259),(917,3547439),(920,123151208546336),(933,3481969),(943,1918659564040838266886),(944,16643956851),(948,62128917176368),(953,13208332681418425950255),(960,202317723467823),(980,202326246490160),(990,199019188731978),(1005,123159932698656),(1012,136351724224569),(1019,3514715),(1076,63229167198250),(1079,132506655137993),(1111,1666395090622799925),(1117,7261399777570449922909246547361830),(1137,936862535504150543),(1140,113259361722383),(1146,175929981050912),(1186,132503232192657),(1206,1085491219280551951),(1241,10403111055),(1267,891425031574052344718489354278),(1269,1085495068646301872),(1270,3579087224650907131951),(1285,224858248552505),(1302,13208386727914703872047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xb742ce874b0f51 0x7cc23c800f0a9a 0xa2c136802308c2 0x54016817f03c2) (w 0x57c00280db050a 0x22007c0070006 0x3c022806307fe 0x1406d8285002a)) (q (w 0x5e001800702be 0x26cc07c80250201 0x540078045002e 0x57c00280db050a) (w 0x50a007c003000e 0xb40bf800f0026 0x44406d8285002a 0xc002800702be))) (q (q (w 0x16000804f0007 0x72c18c88e30cd1 0x1ef4174836f06a2 0x1174165878103d2) (w 0x1c943378665029a 0xd7c2ee85db0bca 0x9bc12840078ab2 0x4bc091400f8416)) (q (w 0x1c5400780fb00f2 0x17742d587250dc2 0x1c34186b10b26 0x400285150006) (w 0x148c1858120800b 0x165c2ff846d0a42 0xdc3af400784ea 0x21a4255800b0966)))) (q (q (q (w 0xdbc398400f874a 0x7844f5851d09ba 0x4430c866904aa 0x3c0c7800d05d6) (w 0x13a405c84790422 0x53451681490ee6 0x19bc3b0867508ba 0x17d438a85dd0dc2)) (q (w 0x1994006c0030b56 0xb243ed400f800a 0x624025401192da 0x4e30c83a502e2) (w 0xdbc4b680250fb5 0xc2ee86e1007e 0x4200ac0610cde 0x129425684df0736))) (q (q (w 0x19a44a2835506a6 0x22bc009801511d2 0x28b43b98479060a 0x177c2fa866f08ba) (w 0xc2ee85ab0dc2 0x1400785150982 0x28b2007c0010cca 0x19bc2ee86e1007a)) (q (w 0x46002800d0006 0x11740f281e31175 0x8bc00685150022 0x1b8400284c1001e) (w 0xc337814d0bba 0x1a002c0010cca 0xd7c01c81e509fa 0x107401440078cea))))) (q (q (q (q (w 0xc00284630ce2 0x13041008006801b 0x11840028463001a 0x19b2002c6650006) (w 0x7a40b387690262 0x179401d862b0006 0xd7c2db85a10e56 0x19a433885d30a92)) (q (w 0x42c00240078006 0x175432b400d800e 0x9b40b5856501b6 0x151436b82bf057a) (w 0x3e2d585cf0a2a 0x148416789ed0c01 0x174c2ae84390706 0x168447a835f0bfe))) (q (q (w 0x1b5a008c4fd0a92 0x2c400885451416 0x114a008c5d30aba 0x1c9c33580b312da) (w 0x44336886f004a 0x1304231800d0cea 0x360018669000e 0x9433583f10601)) (q (w 0x4c424840118cd2 0x9433580190602 0x174c3fb85f10022 0x117400781e70c56) (w 0x1304334800d0cde 0x460028003000e 0x21a4136853b0ded 0x279c0a281c301b6)))) (q (q (q (w 0x145428085650baa 0x7940f185ab0b9e 0x7140104013801e 0x176c00780130022) (w 0x1c260845d0ab2 0x343378003000a 0x1ec2be8046800f 0x23d403685f10132)) (q (w 0x152422e85a109fa 0x3433780070cea 0x1e002824d0006 0x774297400d83d6) (w 0x2c064401181b6 0x1bb40e5847d0312 0x2e0f4846708d6 0x51406d816504d1))) (q (q (w 0x8d40b5826d0016 0xd3c33882230c42 0x173c2a4872b08ba 0xc006866f0b56) (w 0x152005c005000e 0xc40a1839500d6 0x35c14482850c56 0x4400481e103ce)) (q (w 0x85400786eb0036 0x2606884c10cde 0x18ec36b80d90c55 0x81c06387e90cda) (w 0x1174004867500da 0x1c006800b0cde 0x8c0008003000a 0x0)))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1224,(R u125 Z2319 125),Z3859⟩,⟨Z391,Z1418,Z2656,Z4044⟩,⟨(R Z666 u79 79),(R u34 Z1800 34),(R u62 Z2972 62),(R Z666 u79 79)⟩,⟨(R u82 Z1010 82),Z2029,Z3572,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1273,(R u62 Z2348 62),Z3884⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R u53 Z2706 53),Z4124⟩,⟨(R u32 Z791 32),Z1880,(R (R Z3093 u59 59) u64 64),(R u32 Z791 32)⟩,⟨Z1076,Z2056,Z3619,Z1076⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1325 82),Z2446,Z3923⟩,⟨(R Z510 u66 66),(R u62 (R u32 Z1516 32) 62),Z2859,(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u82 Z910 82)⟩,⟨Z1129,(R u34 Z2122 34),Z3756,Z1129⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3959⟩,⟨Z605,(R u98 Z1735 98),Z2912,Z605⟩,⟨Z962,Z1991,Z3427,Z962⟩,⟨Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3809,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1236,Z2329,Z3868⟩,⟨Z401,Z1429,Z2678,Z4055⟩,⟨Z694,(R u34 Z1811 34),Z2994,Z694⟩,⟨(R u53 Z1027 53),Z2041,Z3579,(R u53 Z1027 53)⟩⟩,⟨⟨Z184,(R Z1285 u81 81),Z2359,Z3896⟩,⟨(R u65 Z450 65),(R u125 Z1491 125),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4131⟩,⟨(R u32 Z796 32),(R (R Z1901 u97 97) u117 117),(R (R Z3119 u123 123) u128 128),(R u32 Z796 32)⟩,⟨(R u18 Z1087 18),Z2063,Z3635,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R Z2458 u64 64),Z3931⟩,⟨(R u107 Z542 107),(R (R Z1549 u96 96) u126 126),(R (R Z2881 u55 55) u64 64),(R u107 Z542 107)⟩,⟨Z926,(R u98 Z1949 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z926⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3763,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z615 u108 108),Z1746,(R (R Z2934 u59 59) u61 61),(R Z615 u108 108)⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3495,(R u18 Z971 18)⟩,⟨(R u32 Z1191 32),Z2241,Z3828,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2333,Z3876⟩,⟨Z405,(R Z1441 u96 96),Z2682,Z4062⟩,⟨Z719,(R u98 Z1829 98),(R (R Z3012 u114 114) u126 126),Z719⟩,⟨(R Z1044 u17 17),Z2045,Z3594,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),Z2370,Z3902⟩,⟨Z486,Z1500,(R u62 (R u53 Z2761 53) 62),Z4154⟩,⟨Z818,(R u34 Z1910 34),(R u127 (R u125 Z3162 125) 127),Z818⟩,⟨(R u82 Z1109 82),(R u107 Z2091 107),Z3642,(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R (R Z1363 u31 31) u59 59),Z2476,Z3938⟩,⟨(R u107 Z554 107),(R u32 Z1618 32),Z2898,(R u107 Z554 107)⟩,⟨(R Z940 u17 17),Z1959,Z3325,(R Z940 u17 17)⟩,⟨Z1158,(R u98 Z2161 98),Z3789,Z1158⟩⟩,⟨⟨Z345,(R u32 Z1399 32),(R (R Z2642 u119 119) u123 123),(R (R Z3977 u15 15) u79 79)⟩,⟨Z628,(R u107 Z1777 107),Z2946,Z628⟩,⟨(R u18 Z983 18),Z2013,Z3521,(R u18 Z983 18)⟩,⟨(R u32 Z1199 32),Z2283,Z3833,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1262,Z2342,Z3880⟩,⟨(R u1 Z426 1),Z1464,Z2693,Z4108⟩,⟨Z723,Z1852,Z3086,Z723⟩,⟨Z1063,Z2052,Z3615,Z1063⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R u63 Z2390 63),Z3914⟩,⟨Z492,(R u62 (R u32 Z1504 32) 62),Z2795,Z4163⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1923 34),(R u62 Z3194 62),(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1119 82),(R u107 Z2102 107),Z3726,(R u82 Z1119 82)⟩⟩,⟨⟨Z281,Z1369,(R (R Z2487 u108 108) u128 128),Z3949⟩,⟨Z585,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2908 u119 119),Z585⟩,⟨Z951,(R Z1982 u55 55),Z3337,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3801,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z363,(R u32 Z1407 32),Z2647,Z4034⟩,⟨Z652,(R u107 Z1790 107),(R Z2962 u123 123),Z652⟩,⟨(R u82 Z999 82),Z2021,Z3540,(R u82 Z999 82)⟩,⟨Z1212,(R Z2302 u61 61),Z3848,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,(R u125 Z2321 125),Z3860⟩,⟨Z398,Z1423,(R Z2670 u50 50),Z4046⟩,⟨(R Z667 u79 79),(R u34 Z1801 34),(R u62 Z2977 62),(R Z667 u79 79)⟩,⟨(R u82 Z1011 82),Z2031,Z3574,(R u82 Z1011 82)⟩⟩,⟨⟨Z172,Z1274,(R u62 Z2349 62),Z3885⟩,⟨(R u65 Z446 65),(R u125 Z1480 125),(R u53 Z2710 53),Z4127⟩,⟨Z792,Z1882,(R (R Z3094 u59 59) u64 64),Z792⟩,⟨(R u18 Z1077 18),Z2057,Z3620,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),Z2448,Z3924⟩,⟨Z512,Z1532,Z2875,Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1130,(R u34 Z2128 34),Z3758,Z1130⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),Z2594,(R (R Z3963 u15 15) u79 79)⟩,⟨Z612,(R u98 Z1736 98),Z2920,Z612⟩,⟨(R Z964 u81 81),Z1997,Z3456,(R Z964 u81 81)⟩,⟨(R u32 Z1184 32),Z2235,Z3823,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2330,Z3873⟩,⟨Z402,Z1430,Z2679,Z4056⟩,⟨Z715,(R u34 Z1813 34),Z2995,Z715⟩,⟨(R u53 Z1032 53),Z2042,Z3582,(R u53 Z1032 53)⟩⟩,⟨⟨Z185,(R Z1286 u81 81),Z2362,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z452 65),(R u125 Z1492 125),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4135⟩,⟨(R u32 Z797 32),(R (R Z1903 u97 97) u117 117),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u32 Z797 32)⟩,⟨(R u18 Z1089 18),Z2064,Z3637,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R Z2459 u64 64),Z3934⟩,⟨Z546,(R (R Z1550 u96 96) u126 126),(R (R Z2883 u55 55) u64 64),Z546⟩,⟨Z934,(R u98 Z1950 98),Z3317,Z934⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3784,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z616 u108 108),Z1765,(R (R Z2935 u59 59) u61 61),(R Z616 u108 108)⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3496,(R u18 Z972 18)⟩,⟨Z1192,Z2242,Z3829,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1256 u17 17),(R u62 Z2337 62),Z3877⟩,⟨Z406,(R Z1442 u96 96),Z2690,Z4063⟩,⟨Z720,(R u98 Z1837 98),(R (R Z3016 u114 114) u126 126),Z720⟩,⟨Z1051,Z2046,Z3595,Z1051⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R Z2376 u126 126),Z3906⟩,⟨Z488,(R u32 Z1501 32),(R u62 (R u53 Z2762 53) 62),Z4155⟩,⟨Z821,(R u34 Z1916 34),(R u127 (R u125 Z3163 125) 127),Z821⟩,⟨(R u82 Z1113 82),(R u107 Z2093 107),Z3680,(R u82 Z1113 82)⟩⟩,⟨⟨Z275,(R (R Z1364 u31 31) u59 59),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u107 Z558 107),(R u32 Z1620 32),Z2904,(R u107 Z558 107)⟩,⟨Z948,Z1965,Z3328,Z948⟩,⟨Z1161,(R u98 Z2163 98),Z3792,Z1161⟩⟩,⟨⟨(R Z347 u79 79),(R u32 Z1400 32),(R Z2644 u123 123),(R (R Z3978 u15 15) u79 79)⟩,⟨Z637,(R u107 Z1780 107),Z2948,Z637⟩,⟨(R u18 Z985 18),Z2016,Z3524,(R u18 Z985 18)⟩,⟨(R u32 Z1200 32),(R Z2297 u61 61),Z3835,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1264,(R u62 Z2343 62),Z3881⟩,⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),(R Z2696 u114 114),Z4110⟩,⟨Z777,(R u53 Z1860 53),Z3087,Z777⟩,⟨(R (R Z1071 u81 81) u117 117),Z2053,Z3616,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R u63 Z2396 63),Z3915⟩,⟨Z497,(R u62 Z1510 62),(R (R (R Z2800 u114 114) u117 117) u126 126),Z4165⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R u62 Z3195 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R u107 Z2103 107),Z3733,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1370,Z2488,Z3951⟩,⟨Z593,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2909 u119 119) u128 128),Z593⟩,⟨Z952,(R Z1983 u55 55),Z3339,Z952⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3803,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z379,(R u32 Z1411 32),Z2652,Z4038⟩,⟨Z653,(R u107 Z1792 107),Z2965,Z653⟩,⟨(R u82 Z1000 82),Z2025,Z3543,(R u82 Z1000 82)⟩,⟨Z1214,Z2307,Z3849,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1234 u96 96),(R u125 Z2322 125),Z3861⟩,⟨Z399,Z1424,(R Z2671 u50 50),Z4048⟩,⟨(R Z668 u79 79),(R u34 Z1802 34),(R u62 Z2978 62),(R Z668 u79 79)⟩,⟨Z1021,Z2039,Z3575,Z1021⟩⟩,⟨⟨Z174,Z1277,Z2356,Z3886⟩,⟨(R u65 Z447 65),(R u125 Z1482 125),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4129⟩,⟨(R u32 Z793 32),Z1887,(R (R Z3096 u59 59) u64 64),(R u32 Z793 32)⟩,⟨(R u18 Z1081 18),Z2059,Z3632,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2453,Z3928⟩,⟨(R (R Z534 u15 15) u43 43),Z1534,Z2878,(R (R Z534 u15 15) u43 43)⟩,⟨Z917,(R u98 Z1944 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z917⟩,⟨Z1132,(R u34 Z2131 34),Z3759,Z1132⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z613 u108 108),(R u98 Z1739 98),Z2921,(R Z613 u108 108)⟩,⟨(R Z966 u81 81),(R (R Z2005 u111 111) u119 119),Z3488,(R Z966 u81 81)⟩,⟨(R u32 Z1187 32),Z2236,Z3826,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,Z2331,Z3874⟩,⟨Z403,Z1436,Z2680,Z4059⟩,⟨Z716,(R u98 Z1826 98),Z3001,Z716⟩,⟨(R u53 Z1038 53),Z2043,Z3589,(R u53 Z1038 53)⟩⟩,⟨⟨Z186,(R Z1287 u81 81),Z2364,Z3900⟩,⟨Z455,(R u125 Z1493 125),Z2753,Z4137⟩,⟨Z814,Z1905,(R (R Z3121 u108 108) u123 123),Z814⟩,⟨(R u82 Z1103 82),Z2070,Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R Z2460 u64 64),Z3936⟩,⟨(R u107 Z547 107),(R (R Z1552 u96 96) u126 126),(R (R Z2884 u55 55) u64 64),(R u107 Z547 107)⟩,⟨Z935,Z1955,Z3320,Z935⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3786,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z336,Z1394,Z2630,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z617 u108 108),(R (R Z1768 u33 33) u43 43),(R (R Z2938 u59 59) u61 61),(R Z617 u108 108)⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),Z3498,(R u18 Z974 18)⟩,⟨(R u32 Z1196 32),Z2243,Z3830,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1259 u17 17),(R u62 Z2339 62),Z3878⟩,⟨(R u1 Z423 1),(R Z1446 u96 96),Z2691,Z4104⟩,⟨Z721,(R u98 Z1838 98),Z3071,Z721⟩,⟨Z1052,Z2047,Z3596,Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R Z2380 u126 126),Z3908⟩,⟨Z489,(R u32 Z1502 32),(R u62 Z2767 62),Z4156⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1917 34),(R u127 (R u125 Z3166 125) 127),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),(R u107 Z2094 107),Z3684,(R u82 Z1114 82)⟩⟩,⟨⟨Z276,(R (R Z1366 u31 31) u59 59),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3944⟩,⟨(R Z559 u79 79),(R u32 Z1623 32),(R (R Z2906 u119 119) u128 128),(R Z559 u79 79)⟩,⟨Z949,Z1971,Z3333,Z949⟩,⟨Z1167,(R Z2166 u108 108),Z3794,Z1167⟩⟩,⟨⟨(R Z348 u79 79),(R u32 Z1401 32),(R (R Z2645 u119 119) u123 123),(R (R Z3979 u15 15) u79 79)⟩,⟨Z650,(R u107 Z1781 107),(R u125 Z2957 125),Z650⟩,⟨(R u82 Z997 82),Z2019,Z3536,(R u82 Z997 82)⟩,⟨(R u32 Z1202 32),(R Z2299 u61 61),Z3837,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1265,Z2344,Z3882⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),(R Z2697 u114 114),Z4111⟩,⟨Z788,(R u53 Z1866 53),Z3091,Z788⟩,⟨(R (R Z1072 u81 81) u117 117),Z2054,Z3617,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),Z2435,Z3916⟩,⟨Z498,(R u62 (R u32 Z1513 32) 62),(R (R (R Z2801 u114 114) u117 117) u126 126),Z498⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u62 Z3196 62),(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R u107 Z2106 107),Z3735,(R u82 Z1121 82)⟩⟩,⟨⟨Z288,Z1375,(R u53 Z2499 53),Z3952⟩,⟨Z597,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2910 u119 119) u128 128),Z597⟩,⟨Z960,(R Z1984 u55 55),Z3341,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3805,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z385,(R u32 Z1412 32),Z2653,Z4040⟩,⟨Z663,(R Z1795 u97 97),(R u62 Z2966 62),Z663⟩,⟨(R u82 Z1007 82),Z2026,Z3553,(R u82 Z1007 82)⟩,⟨Z1215,(R u125 Z2308 125),Z3854,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1235,(R Z2324 u111 111),Z3866⟩,⟨Z400,Z1428,(R Z2673 u50 50),Z4053⟩,⟨(R Z670 u79 79),(R u34 Z1810 34),(R Z2989 u50 50),(R Z670 u79 79)⟩,⟨Z1023,Z2040,Z3577,Z1023⟩⟩,⟨⟨Z176,(R Z1282 u81 81),Z2357,Z3895⟩,⟨(R u65 Z449 65),Z1490,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4130⟩,⟨(R u32 Z794 32),Z1893,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u32 Z794 32)⟩,⟨(R u18 Z1083 18),Z2060,Z3633,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R Z2456 u64 64),Z3930⟩,⟨Z541,(R (R Z1548 u96 96) u126 126),(R (R Z2880 u55 55) u64 64),Z541⟩,⟨Z924,(R u98 Z1948 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3762,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R Z1391 u123 123),(R (R Z2616 u55 55) u59 59),(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z614 u108 108),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2933 u59 59) u61 61),(R Z614 u108 108)⟩,⟨(R Z967 u81 81),(R Z2006 u111 111),Z3489,(R Z967 u81 81)⟩,⟨(R u32 Z1190 32),Z2240,Z3827,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,(R u62 Z2332 62),Z3875⟩,⟨Z404,Z1440,Z2681,Z4061⟩,⟨Z718,(R u98 Z1828 98),Z3007,Z718⟩,⟨(R u53 Z1039 53),Z2044,Z3591,(R u53 Z1039 53)⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2368,Z3901⟩,⟨Z459,(R Z1494 u95 95),(R u62 (R u53 Z2755 53) 62),Z4139⟩,⟨Z816,(R u34 Z1906 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z816⟩,⟨(R u82 Z1107 82),Z2083,Z3641,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1343,(R Z2461 u64 64),Z3937⟩,⟨(R u107 Z548 107),(R u32 Z1617 32),Z2897,(R u107 Z548 107)⟩,⟨Z936,Z1958,Z3323,Z936⟩,⟨Z1156,(R u98 Z2160 98),Z3787,Z1156⟩⟩,⟨⟨Z342,(R u32 Z1395 32),(R (R Z2641 u119 119) u123 123),(R (R Z3975 u15 15) u79 79)⟩,⟨Z618,(R (R Z1770 u33 33) u43 43),(R u125 Z2943 125),Z618⟩,⟨(R u18 Z981 18),Z2011,Z3517,(R u18 Z981 18)⟩,⟨(R u32 Z1197 32),(R Z2247 u43 43),Z3832,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1260 u17 17),(R u62 Z2341 62),Z3879⟩,⟨(R u1 Z424 1),Z1447,Z2692,Z4105⟩,⟨Z722,(R Z1850 u108 108),Z3085,Z722⟩,⟨Z1057,Z2051,Z3614,Z1057⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R u63 Z2385 63),Z3909⟩,⟨Z491,(R u32 Z1503 32),(R u62 Z2768 62),Z4162⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1922 34),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1115 82),Z2100,Z3686,(R u82 Z1115 82)⟩⟩,⟨⟨Z277,(R (R Z1367 u31 31) u59 59),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3945⟩,⟨Z565,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2907 u119 119) u128 128),Z565⟩,⟨Z950,(R Z1979 u55 55),Z3335,Z950⟩,⟨(R Z1176 u95 95),(R u107 Z2211 107),Z3800,(R Z1176 u95 95)⟩⟩,⟨⟨Z362,(R u32 Z1406 32),(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z651,(R u107 Z1789 107),Z2958,Z651⟩,⟨(R u82 Z998 82),Z2020,Z3539,(R u82 Z998 82)⟩,⟨Z1211,(R Z2300 u61 61),Z3841,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1267,(R u62 Z2345 62),Z3883⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R Z2699 u114 114),Z4112⟩,⟨(R u32 Z789 32),(R u53 Z1872 53),(R (R Z3092 u59 59) u64 64),(R u32 Z789 32)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2055,Z3618,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),Z2440,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z509 u66 66),(R u62 (R u32 Z1515 32) 62),(R (R (R Z2804 u114 114) u117 117) u126 126),(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u62 Z3197 62),(R u82 Z907 82)⟩,⟨Z1126,(R Z2115 u97 97),Z3739,Z1126⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3955⟩,⟨Z599,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),Z599⟩,⟨Z961,Z1985,Z3397,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3806,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z387,(R u32 Z1413 32),Z2655,Z4041⟩,⟨Z664,Z1799,(R u62 Z2971 62),Z664⟩,⟨(R u82 Z1009 82),Z2028,Z3559,(R u82 Z1009 82)⟩,⟨Z1218,(R u125 Z2310 125),Z3858,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
