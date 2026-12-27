import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2484265 : Store4 := (node (node (node (node (node (lf 90119) (lf 101167352135830) (lf 136905372803273) (lf 3375473)) (node (lf 44533509398537) (lf 6107537483) (lf 1085498367919587504) (lf 10469687324)) (node (lf 102814874558603) (lf 133605361344659) (lf 1711436585663037532) (lf 16241279062)) (node (lf 129205167055019) (lf 14832853149) (lf 3440955) (lf 129205167055019))) (node (node (lf 13355835527) (lf 1414162721943142426) (lf 130307900137643) (lf 3375485)) (node (lf 82814444134824463330082835) (lf 6241755211) (lf 134156727894226) (lf 16241279011)) (node (lf 19193348118) (lf 9003002018649834406036) (lf 3326211) (lf 128658296356966)) (node (lf 1071953480082866318) (lf 14832836817) (lf 3359055) (lf 1071953480082866318))) (node (node (lf 80396297311661228071944203) (lf 581699) (lf 110016824868412175078228012) (lf 95667175669776)) (node (lf 5838675991) (lf 183623811153990) (lf 138554908754132) (lf 12214362166)) (node (lf 56628003266567) (lf 66526426767385) (lf 3424537) (lf 56628003266567)) (node (lf 32439284441139) (lf 16242229475) (lf 3539287) (lf 32439284441139))) (node (node (lf 1171471) (lf 6912794631) (lf 1080995317913796782) (lf 12482723864)) (node (lf 10330573028832560988168) (lf 14027399313) (lf 136905641238713) (lf 131953878499386)) (node (lf 1515657) (lf 999920078253867162) (lf 3326247) (lf 1515657)) (node (lf 133053390676114) (lf 1071984270166999206) (lf 3424615) (lf 133053390676114)))) (node (node (node (lf 1138823) (lf 1515577) (lf 1925227) (lf 3391859)) (node (lf 6493974569610265067656) (lf 7181262859) (lf 1990771) (lf 128653330300956)) (node (lf 837755303000948874) (lf 5973385299) (lf 16980484317) (lf 126458467762266)) (node (lf 128655344099466) (lf 14832803997) (lf 3350935) (lf 128655344099466))) (node (node (lf 1122313) (lf 102816351084699) (lf 1071986469458690218) (lf 3383707)) (node (lf 14161207443) (lf 7315529805) (lf 133605831098546) (lf 102266258800686)) (node (lf 10805813393) (lf 47834326425623) (lf 3514795) (lf 138553901154406)) (node (lf 26941189365777) (lf 122060556402896) (lf 3490127) (lf 26941189365777))) (node (node (lf 11476787339) (lf 11953940565911115726914) (lf 139104127639757) (lf 119856431841296)) (node (lf 5838659603) (lf 1712209) (lf 70926621122649) (lf 126456051843126)) (node (lf 11745419399) (lf 1794139) (lf 3359007) (lf 11745419399)) (node (lf 63225610002451) (lf 893029) (lf 3473755) (lf 63225610002451))) (node (node (lf 3154255887) (lf 5436416071) (lf 70926084153393) (lf 827416)) (node (lf 1946378251) (lf 50033618231379) (lf 136905574121656) (lf 704579)) (node (lf 1400875) (lf 68725718605909) (lf 3408175) (lf 1400875)) (node (lf 7852204085) (lf 1071983720075411622) (lf 3178857) (lf 7852204085)))) (node (node (node (lf 1105927) (lf 1515703) (lf 1630362445917470794) (lf 3539315)) (node (lf 3422724115) (lf 120410282221707) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 1279072873654468628) (lf 102762974726248130400632852) (lf 1949918) (lf 136354072559706)) (node (lf 26941189349415) (lf 9298154428528259072156) (lf 3227973) (lf 26941189349415))) (node (node (lf 13490069641) (lf 16980074653) (lf 1941613) (lf 3506559)) (node (lf 7748434236364146507923) (lf 15906480331) (lf 68727597867093) (lf 11677769774)) (node (lf 319523) (lf 1540278906820018198) (lf 3391755) (lf 138554169589866)) (node (lf 11879702673) (lf 120960776274080) (lf 3277139) (lf 11879702673))) (node (node (lf 13624500363) (lf 14228750536) (lf 138554371817676) (lf 131951059927056)) (node (lf 10134634630) (lf 5436416017) (lf 70926621024345) (lf 136351656640566)) (node (lf 15503515783) (lf 1558296054712647754) (lf 3490079) (lf 15503515783)) (node (lf 92487031319405306755432466) (lf 56631493189671) (lf 3318163) (lf 92487031319405306755432466))) (node (node (lf 122891) (lf 7047159881) (lf 13577380161132188794928) (lf 16241279000)) (node (lf 50031738724379) (lf 63228026216531) (lf 2072701) (lf 16241279043)) (node (lf 58826892337163) (lf 68725718605853) (lf 3522863) (lf 58826892337163)) (node (lf 30239992635415) (lf 66528037642313) (lf 3391851) (lf 30239992635415)))) (node (node (node (lf 79187223900077411688054791) (lf 1531963) (lf 131407546245347) (lf 3424633)) (node (lf 5570224147) (lf 128656552321162) (lf 134706483716307) (lf 14630469667)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 1729453183732744304) (lf 16107044965)) (node (lf 1360113478899384334) (lf 14967087265) (lf 3162439) (lf 1360113478899384334))) (node (node (lf 2885804043) (lf 1515681) (lf 68726792478797) (lf 3342721)) (node (lf 1237015) (lf 15906611405) (lf 136905641320661) (lf 133052584837166)) (node (lf 1315106070263595042) (lf 66526426882121) (lf 3490065) (lf 136355683172466)) (node (lf 1450129) (lf 106994141352965631956762658) (lf 3408215) (lf 1450129))) (node (node (lf 86321394720907) (lf 56630687899719) (lf 16175194287) (lf 10469212184)) (node (lf 31337759285257) (lf 12396716465226405969936) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 1515687) (lf 122610379350227) (lf 3260709) (lf 1515687)) (node (lf 133603213598867) (lf 1612345298024710182) (lf 3309923) (lf 133603213598867))) (node (node (lf 96216999387271) (lf 14564335817) (lf 132507057856721) (lf 95667980976156)) (node (lf 6107127819) (lf 102158438002440724053245970) (lf 14020102025498824900700) (lf 827478)) (node (lf 58827831861259) (lf 12839492372788570325020) (lf 3424567) (lf 58827831861259)) (node (lf 1396146124410372118) (lf 132506789404873) (lf 3539307) (lf 1396146124410372118))))) (node (node (node (node (lf 155655) (lf 828762948696850582) (lf 16712081641) (lf 3457393)) (node (lf 10035244958226898321416) (lf 7181279307) (lf 1085498367919390896) (lf 119857237147676)) (node (lf 120409073885339) (lf 119860996235410) (lf 139104664527069) (lf 16643981398)) (node (lf 129205167022219) (lf 139103053766869) (lf 3473723) (lf 129205167022219))) (node (node (lf 11208417415) (lf 12550824107) (lf 131407411962027) (lf 3391869)) (node (lf 12013707411) (lf 7315497035) (lf 134156727894194) (lf 16643981347)) (node (lf 19193348110) (lf 48934106587207) (lf 3350935) (lf 131956831289446)) (node (lf 1071953480082833550) (lf 14832836769) (lf 3408207) (lf 1071953480082833550))) (node (node (lf 9597722763) (lf 614467) (lf 110016824881924623227781164) (lf 100065222246416)) (node (lf 47830433718279) (lf 183623811153934) (lf 138555110105300) (lf 12214517814)) (node (lf 56628540137479) (lf 16711885013) (lf 3391773) (lf 56628540137479)) (node (lf 63225610018867) (lf 16242262243) (lf 3359067) (lf 63225610018867))) (node (node (lf 1140973579) (lf 98531217821732469624815622) (lf 1974385) (lf 548888)) (node (lf 10330573028832560971784) (lf 16174948497) (lf 136905641107641) (lf 133053390143546)) (node (lf 1908921) (lf 999920078253801626) (lf 3244331) (lf 1908921)) (node (lf 3825639475) (lf 8781695141208057757862) (lf 3457383) (lf 3825639475)))) (node (node (node (lf 1204359) (lf 31339772813337) (lf 59930565173291) (lf 3424627)) (node (lf 7674638256168252850312) (lf 58829979607051) (lf 64329148555347) (lf 131951865233436)) (node (lf 1286173) (lf 6241820755) (lf 139104597410012) (lf 128657491050586)) (node (lf 7315234859) (lf 16980353229) (lf 3547567) (lf 7315234859))) (node (node (lf 13745036271623) (lf 102816283967642) (lf 1071986469458493610) (lf 3408255)) (node (lf 12013756563) (lf 7315628109) (lf 2007157) (lf 11677491246)) (node (lf 10805813393) (lf 1540279456911474758) (lf 3547567) (lf 131957099724906)) (node (lf 62125695688721) (lf 122060556402848) (lf 3539279) (lf 62125695688721))) (node (node (lf 13624270987) (lf 1679561) (lf 139104396091597) (lf 9664503824)) (node (lf 3691175943) (lf 7583965261) (lf 66528306077785) (lf 128655075131446)) (node (lf 15503581351) (lf 51133398278219) (lf 3408159) (lf 15503581351)) (node (lf 63225878437907) (lf 958565) (lf 3490139) (lf 63225878437907))) (node (node (lf 139279) (lf 7047028807) (lf 13577380161132188991568) (lf 15435874328)) (node (lf 3959660571) (lf 63227757764691) (lf 136905573990584) (lf 14630469699)) (node (lf 32438747504683) (lf 51133398294557) (lf 3440943) (lf 32438747504683)) (node (lf 1499191) (lf 1908841) (lf 3211625) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 16711622839) (lf 1630362445917470762) (lf 3178869)) (node (lf 5570207763) (lf 129206375243915) (lf 1666395641519816754) (lf 11677319203)) (node (lf 1279072873654468620) (lf 14564368595) (lf 8658067577) (lf 138553095848026)) (node (lf 26941189316623) (lf 1827035) (lf 3260741) (lf 26941189316623))) (node (node (lf 109960827576454) (lf 2072733) (lf 68727060930667) (lf 3539327)) (node (lf 15944596496403) (lf 14832771277) (lf 68727597867061) (lf 126455514972206)) (node (lf 352291) (lf 1777753) (lf 3457291) (lf 133057014022256)) (node (lf 16174686383) (lf 1859683) (lf 3342675) (lf 16174686383))) (node (node (lf 15944059559947) (lf 1630279) (lf 138554573168844) (lf 133050571571216)) (node (lf 31337759301653) (lf 7583965201) (lf 70926621024313) (lf 138550679928886)) (node (lf 127005875364007) (lf 1558296054712647706) (lf 3522847) (lf 127005875364007)) (node (lf 102816619585683) (lf 1612345848116297798) (lf 3514795) (lf 102816619585683))) (node (node (lf 3154239495) (lf 14027399367) (lf 13577380161131920359472) (lf 16643981336)) (node (lf 3959644179) (lf 50033618214931) (lf 70926889558125) (lf 16643981379)) (node (lf 32438747488267) (lf 68725718556701) (lf 3277107) (lf 32438747488267)) (node (lf 1396146674501828646) (lf 13282196222757368004680) (lf 3441003) (lf 1396146674501828646)))) (node (node (node (lf 13355786375) (lf 172627285393450) (lf 131407546245323) (lf 3449251)) (node (lf 3422773267) (lf 128657491845258) (lf 134706483716275) (lf 15435874339)) (node (lf 1812127759) (lf 16443449557) (lf 3162371) (lf 16241279077)) (node (lf 1360112928808026126) (lf 14967054545) (lf 3244363) (lf 1360112928808026126))) (node (node (lf 5033287691) (lf 1450145) (lf 68726792478765) (lf 9663873040)) (node (lf 1677910035) (lf 8707854109071898132620) (lf 139104664576213) (lf 136351119769646)) (node (lf 1368103) (lf 48934106505241) (lf 3522833) (lf 138554706460786)) (node (lf 1974449) (lf 106994141370980030466244642) (lf 3424599) (lf 1974449))) (node (node (lf 85771571798154) (lf 47833655336967) (lf 16040943847) (lf 286744)) (node (lf 10330428896601853558792) (lf 16174948557) (lf 13872528070710125068344) (lf 12483076154)) (node (lf 1908903) (lf 121510733439179) (lf 3309861) (lf 1908903)) (node (lf 102266796662930) (lf 131407277777123) (lf 3342691) (lf 102266796662930))) (node (node (lf 79174434898054) (lf 15638077641) (lf 132507057856689) (lf 100066027552796)) (node (lf 6107389979) (lf 102158438020455122562727954) (lf 1711438235534524524) (lf 15435874390)) (node (lf 90067113590792198824411146) (lf 14832853205) (lf 3506487) (lf 90067113590792198824411146)) (node (lf 101717107957911) (lf 16175145191) (lf 3178861) (lf 101717107957911))))) (node (node (node (node (lf 155659) (lf 101167352037526) (lf 16175145161) (lf 3482023)) (node (lf 10035389090457605750792) (lf 7181393995) (lf 1085498367650955440) (lf 10469810204)) (node (lf 120409073868947) (lf 133055135768722) (lf 16980549869) (lf 16912449622)) (node (lf 102266259726474) (lf 139103053766861) (lf 3506491) (lf 102266259726474))) (node (node (lf 13355901063) (lf 12550824091) (lf 129207851638955) (lf 3416479)) (node (lf 10403111059) (lf 5167996941) (lf 134156727763122) (lf 16912449571)) (node (lf 19193315342) (lf 48934106587159) (lf 3449251) (lf 133056342933606)) (node (lf 1071952929991475342) (lf 14832771233) (lf 3440975) (lf 1071952929991475342))) (node (node (lf 11476770955) (lf 680003) (lf 139104396091627) (lf 102264245534736)) (node (lf 47832447000599) (lf 183623811121166) (lf 2039929) (lf 119858981978166)) (node (lf 10846928735012479320070) (lf 16711885001) (lf 3490077) (lf 10846928735012479320070)) (node (lf 32439284424723) (lf 827491) (lf 3391835) (lf 32439284424723))) (node (node (lf 1140973575) (lf 13423403142) (lf 62129722695761) (lf 704536)) (node (lf 1269787) (lf 1080978823225868432) (lf 136904835801273) (lf 136351925076026)) (node (lf 1908873) (lf 999919527894007962) (lf 3309867) (lf 1908873)) (node (lf 3557187605) (lf 1044962122311188646) (lf 3506535) (lf 3557187605)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 59930564976683) (lf 3473779)) (node (lf 7674638256168252833928) (lf 99740291233316286277107722) (lf 64329148555315) (lf 133051376877596)) (node (lf 1279038238836817932) (lf 5704933397) (lf 3129472) (lf 131956025983066)) (node (lf 7315267629) (lf 14832738461) (lf 3178821) (lf 7315267629))) (node (node (lf 40133852274697) (lf 1532061) (lf 1062978719843958954) (lf 3441023)) (node (lf 14161240211) (lf 14027432139) (lf 68727597867123) (lf 11677646894)) (node (lf 1319069) (lf 1540279456911474710) (lf 3383707) (lf 133056611369066)) (node (lf 62125695672337) (lf 122060556337312) (lf 3244369) (lf 62125695672337))) (node (node (lf 11476885643) (lf 1745097) (lf 138554573168874) (lf 126453501706256)) (node (lf 5838659591) (lf 5436448785) (lf 66528306077753) (lf 131953610063926)) (node (lf 12282290311) (lf 51133398278171) (lf 3440927) (lf 12282290311)) (node (lf 92484965266054652776169490) (lf 1892455) (lf 3539291) (lf 92484965266054652776169490))) (node (node (lf 3154255887) (lf 5973352521) (lf 13577380161132188991536) (lf 15704342552)) (node (lf 6107144219) (lf 47834460741651) (lf 136904768684216) (lf 15704342595)) (node (lf 58827026571307) (lf 68725718605901) (lf 3457327) (lf 58827026571307)) (node (lf 31339772796967) (lf 66528037642343) (lf 3309929) (lf 31339772796967)))) (node (node (node (lf 2617368583) (lf 16711622839) (lf 1630362445917274154) (lf 3252619)) (node (lf 1812127763) (lf 129207314768011) (lf 1666395641519685682) (lf 12214255651)) (node (lf 1279072873654419468) (lf 14832804051) (lf 8658067569) (lf 15435874405)) (node (lf 25841409253391) (lf 14967087321) (lf 3293509) (lf 25841409253391))) (node (node (lf 1138699) (lf 16912957596) (lf 62129722712141) (lf 3277185)) (node (lf 29139004497941) (lf 15906513101) (lf 112434676543674628493180980) (lf 128654538260526)) (node (lf 417827) (lf 66526426882133) (lf 3375377) (lf 136355548954736)) (node (lf 11879702673) (lf 63229100089443) (lf 3375445) (lf 11879702673))) (node (node (lf 24740957921293) (lf 5839069255) (lf 16175194347) (lf 136349106503696)) (node (lf 31337759301641) (lf 62127843418129) (lf 66527500640313) (lf 12482797626)) (node (lf 1035927981531652230) (lf 1558296054712582170) (lf 3178789) (lf 1035927981531652230)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 3162467) (lf 133603213631667))) (node (node (lf 122887) (lf 14564270279) (lf 132507192107217) (lf 16912449560)) (node (lf 6107127827) (lf 63227757748243) (lf 70926889492573) (lf 16912449603)) (node (lf 58827831894059) (lf 68725718491165) (lf 3309875) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 13282196226605860028488) (lf 3457387) (lf 1396146674501828630)))) (node (node (node (lf 10134610055) (lf 172627285393434) (lf 130307900334283) (lf 3187075)) (node (lf 5570256915) (lf 1679437) (lf 134706483585203) (lf 15704342563)) (node (lf 157231907782670) (lf 16443482325) (lf 3187075) (lf 16643981413)) (node (lf 792729753094504590) (lf 14967054497) (lf 3293515) (lf 792729753094504590))) (node (node (lf 5033385995) (lf 12416589985) (lf 68727060930637) (lf 85771570872336)) (node (lf 1677910023) (lf 5436432455) (lf 139104933028053) (lf 138550143057966)) (node (lf 30239724199943) (lf 66526426882073) (lf 3424531) (lf 138555109113976)) (node (lf 16174686353) (lf 133606435250403) (lf 3473751) (lf 16174686353))) (node (node (lf 112159850864778) (lf 6912925767) (lf 16040943791) (lf 11677319192)) (node (lf 10330573011789929414664) (lf 14027432081) (lf 13872528070709319761976) (lf 126456320278586)) (node (lf 1515697) (lf 122610245066955) (lf 3326245) (lf 1515697)) (node (lf 133053390700723) (lf 131407143526567) (lf 3359079) (lf 133053390700723))) (node (node (lf 44533509398543) (lf 15638143177) (lf 132506789224625) (lf 102265050841116)) (node (lf 50031738707987) (lf 133605361361107) (lf 1711438235534524508) (lf 15704342614)) (node (lf 90068884532266470469812234) (lf 14832853197) (lf 3522871) (lf 90068884532266470469812234)) (node (lf 100617327796375) (lf 136904835915977) (lf 3309933) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 100617260679318) (lf 16712016073) (lf 3539313)) (node (lf 114909770817679) (lf 6107521035) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 120409073868939) (lf 1744981) (lf 16980549853) (lf 14630559834)) (node (lf 128654538793098) (lf 16980353237) (lf 3522875) (lf 128654538793098))) (node (node (lf 13356032135) (lf 12550758555) (lf 1071986469458690250) (lf 3359103)) (node (lf 12013723795) (lf 6241787981) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 157231907782670) (lf 48934106488855) (lf 3482023) (lf 136354877866086)) (node (lf 1450033) (lf 14564335777) (lf 3457359) (lf 1450033))) (node (node (lf 10403045515) (lf 811075) (lf 132507057873101) (lf 9664380944)) (node (lf 3691175955) (lf 183623408467982) (lf 70926621122665) (lf 12214640694)) (node (lf 12282355879) (lf 136354006204616) (lf 3522845) (lf 12282355879)) (node (lf 63225878470707) (lf 860261) (lf 3440987) (lf 63225878470707))) (node (node (lf 1140973575) (lf 1646665) (lf 70926084186193) (lf 14630469656)) (node (lf 1946378259) (lf 1728595) (lf 136905574121688) (lf 138550948364346)) (node (lf 1044936280432230536) (lf 1810525) (lf 3359023) (lf 1044936280432230536)) (node (lf 7852171315) (lf 1071984270166769830) (lf 3539303) (lf 7852171315)))) (node (node (node (lf 9799024774) (lf 66524279119897) (lf 58830516477995) (lf 3506547)) (node (lf 1204243) (lf 129207314784459) (lf 64329148424243) (lf 136349911810076)) (node (lf 10478164980977407000588) (lf 7852499029) (lf 1958111) (lf 133055537627226)) (node (lf 1433647) (lf 16980353181) (lf 3195205) (lf 1433647))) (node (node (lf 9731907719) (lf 2072763) (lf 1071985919098699946) (lf 3473791)) (node (lf 14161436819) (lf 14832738507) (lf 68727329415253) (lf 119858445107246)) (node (lf 1319057) (lf 1540279456911376406) (lf 3424519) (lf 136355146301546)) (node (lf 1450159) (lf 122060287901856) (lf 3162451) (lf 1450159))) (node (node (lf 13624369291) (lf 1745101) (lf 131957302051020) (lf 128652524994576)) (node (lf 5838921751) (lf 7583965257) (lf 66528305946681) (lf 133053121708086)) (node (lf 15503646887) (lf 50033349713947) (lf 3473695) (lf 15503646887)) (node (lf 92487031301390908245950482) (lf 57731273252903) (lf 3244381) (lf 92487031301390908245950482))) (node (node (lf 3154239499) (lf 7047094345) (lf 13577312604388730732592) (lf 16107044888)) (node (lf 50029725442067) (lf 63228026200147) (lf 1121530463204868280) (lf 16107044931)) (node (lf 58827831877675) (lf 51133398229021) (lf 3506479) (lf 58827831877675)) (node (lf 31339772796951) (lf 62129454243913) (lf 3342697) (lf 31339772796951)))) (node (node (node (lf 2617434119) (lf 2039993) (lf 1630361895557480490) (lf 3375481)) (node (lf 3422740499) (lf 119860459298954) (lf 1666395090623021106) (lf 704547)) (node (lf 10805813403) (lf 16443416787) (lf 8658034801) (lf 15704342629)) (node (lf 1360113478899417102) (lf 14967087313) (lf 3342661) (lf 1360113478899417102))) (node (node (lf 1812062219) (lf 1515697) (lf 62129722712109) (lf 3309953)) (node (lf 46731190542357) (lf 14027432077) (lf 139104933028083) (lf 131953073193006)) (node (lf 811043) (lf 48934106603545) (lf 3457297) (lf 138554572243056)) (node (lf 16174686383) (lf 106993846205060452603936802) (lf 3359063) (lf 16174686383))) (node (node (lf 42333143965709) (lf 6912811079) (lf 16175194343) (lf 138548129792016)) (node (lf 48929945346057) (lf 62127843385361) (lf 13872528070710125199448) (lf 12482953274)) (node (lf 1450151) (lf 1558295504352788506) (lf 3227941) (lf 1450151)) (node (lf 133602945163411) (lf 1612345848116068390) (lf 3260771) (lf 133602945163411))) (node (node (lf 385039) (lf 15638012103) (lf 132507192074449) (lf 10469269532)) (node (lf 3959644171) (lf 63228026183699) (lf 68727329366109) (lf 14630469718)) (node (lf 58827026554891) (lf 12839492372788973043788) (lf 3408183) (lf 58827026554891)) (node (lf 1396146674501730326) (lf 136905372803303) (lf 3506539) (lf 1396146674501730326)))) (node (node (node (lf 11208351879) (lf 172627285327898) (lf 130307900334251) (lf 3219847)) (node (lf 5570453523) (lf 5436448843) (lf 133605898215603) (lf 16107044899)) (node (lf 157231907782670) (lf 16443416725) (lf 3293443) (lf 16912449637)) (node (lf 1071953480082866342) (lf 14966988961) (lf 3342667) (lf 1071953480082866342))) (node (node (lf 5033517067) (lf 12349472928) (lf 68727060930605) (lf 9663963152)) (node (lf 3691192343) (lf 5033746447) (lf 136355885498580) (lf 102266795671606)) (node (lf 56628540203047) (lf 66526426865689) (lf 3375385) (lf 56628540203047)) (node (lf 1466419) (lf 15705358563) (lf 3490135) (lf 1466419))) (node (node (lf 112160656171146) (lf 5839052807) (lf 16040911023) (lf 12214255640)) (node (lf 10330573028832560988180) (lf 16174948553) (lf 136905641238745) (lf 128655343566906)) (node (lf 1908913) (lf 999920078253867210) (lf 3309863) (lf 1908913)) (node (lf 133053122240658) (lf 1071984270166999238) (lf 3408231) (lf 133053122240658))) (node (node (lf 44531361882121) (lf 1663051) (lf 1085498367919587536) (lf 10469531676)) (node (lf 102814874558611) (lf 120410819158163) (lf 1711438235534458972) (lf 16107044950)) (node (lf 102816082649227) (lf 16980353243) (lf 3391803) (lf 102816082649227)) (node (lf 101167352135846) (lf 16712016103) (lf 3285391) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a220c3c90881 0xf5239fc241048e 0x9423a0c131026e 0x1a40cb474384f2) (w 0x177631485dc8e8b 0x15aa2a4c6290a91 0x3ec09047478c36 0x186630d86188e93)) (q (w 0x159a3a5c3bd07bd 0xfb426b45678c52 0x1c2407d86dc8e9b 0x14b4313850c8e9f) (w 0x1d4631486268a5b 0x1d341e985dd0c2d 0x149c2f145dd87da 0x185a3aac3d90ea7))) (q (q (w 0x1d5e28687518ea2 0xab43a147598e9a 0x189c31486008eb7 0x154a3aec50d08e6) (w 0x3ec091875f8a56 0x14e23b0c50d0c66 0x159c30045398ba6 0x1d8e318850c8acf)) (q (w 0x153a3b2c5510a52 0x199a3b3c56d0c0a 0x2e410047698182 0x1db607d81228ed7) (w 0x1dbe391814f0d99 0x3a3b8c175032d 0x12cc27d477383b2 0x1dde3b381228eeb)))) (q (q (q (w 0x1d6a3bcc44508fd 0xd841d583ad0626 0x169a3bdc39306c6 0xb14317877d8c0a) (w 0x6ec11f477f8a1a 0x1e0e16f83ae8f03 0x15bc2d4c5d30b51 0x149629285788f0b)) (q (w 0x18a42e1478783ee 0x1e2629485848b87 0x152c3c5c6250afd 0x1e263c485ca8f1b) (w 0x165a3c7c5c30c41 0x1e462ae82490a46 0x9423c9c62d0a19 0x67a3cac38b070e))) (q (q (w 0xdfc3bd479782a6 0x1e6e293856c8f33 0xf24208479d8332 0x14a42bd479f878a) (w 0x1e8e2a881f70f43 0xdfc1d6875b06bd 0x186c2dd47a58726 0xcbc3d4c54d0f4f)) (q (w 0x185c31485b68f57 0x14942a647ad865e 0x11cc29586068f5f 0x1ece29585c08f63) (w 0x14342b686050c5d 0x15c23dbc1990f6b 0x1e9c2d247b98a56 0x9423dec32f0f77))))) (q (q (q (q (w 0x189431147bf870a 0x1f0e29485508f83 0x47a3e2c1af0d59 0x14a42b747c78f56) (w 0x922294c5510332 0x148c2ae47c98b1a 0x12dc27545238272 0x1f2e0ad84ec8abb)) (q (w 0x10aa3e6c181033d 0x1e2c2bb47cf8302 0x1f460fc821d0aef 0x10a23e9c4b70945) (w 0x18a42d047d5877a 0x1f5e31285c48b43 0x1f6e1a987d98b72 0x153a3eec4b709cd))) (q (q (w 0x1f8616287df8efa 0x1f8e37f83f70df5 0x1ece2be87b3065d 0x4723f2c7530b79) (w 0x1d1c2bc411d8a52 0x19d428a866e8a53 0x1d1e3f081248af3 0x15b4293854f0249)) (q (w 0x1f9e3d581248adb 0x15b40cc47e98d5a 0x1fae0ad84848adb 0x51c3f6c1af0345) (w 0x1b7407586868fdf 0x1fce2e986308fe3 0x1d9409247f58aa2 0x9e413e84848fef)))) (q (q (q (w 0x149e29386028ff3 0x87a3fdc2b508a5 0x186c30547fd82ea 0x11402480888fff) (w 0xd941578298808b 0x4fc384480186c2 0x185c26e48038d8a 0x201e294819a900b)) (q (w 0x146a404c1870455 0x1c2aa880b8c3a 0x5b40bb880d8272 0x20461f584d8901f) (w 0x177a409c6250c11 0x1a2efc6090c4a 0x1e1a28dc51d0a36 0x18942b4451d841a))) (q (q (w 0x1aea3c3c57f0c13 0x66a40ac6e502ea 0x14ac2c34817827e 0x206625684fc8a57) (w 0xf6240dc3b3084d 0x13c217481d827e 0x10c4214481f809a 0x12c217482182d2)) (q (w 0xfb4402404b8092 0x208e1f684dc900b 0x1992412c4450a15 0xe0c3df4827841a) (w 0x1efe30285f48707 0x872414c1570341 0x5d420a482b838e 0x20be31285f0905b)))))) (q (q (q (q (q (w 0x17ca418c1b10345 0x1244208860b0c36 0x159e2b381968c17 0x17c21f1c13b07c5) (w 0x18742d745f18c12 0x41418245af8b1a 0x13fa304c36306be 0x10cc23848338866)) (q (w 0x20de30d85e0906b 0xd7a41cc37d04a1 0xabc1b0483b86fa 0x11fc0af8482907b) (w 0x21061a28250907f 0x210e11580af06c1 0x2116216845b0781 0x20e2423c4c109cd))) (q (q (w 0x58c275483986f6 0x57c276484989ce 0x21363df84149097 0x8022b8c7b10ae1) (w 0x213e10387b182b2 0x924003880b0b19 0x2cc016802b0b1b 0x202e06f80e1016e)) (q (w 0x214622f845d077d 0x7160e081c51019 0xe42429c5070985 0x94242ac22f045a) (w 0xecc251485785be 0xebc15983aa90b3 0x92c127834710b7 0x217e0ea822a90bb)))) (q (q (q (w 0xeaa3c8c7910271 0x142a430c3ad04f2 0x11d412888638636 0x12dc285486585b6) (w 0x21a6295821c90cf 0x21ae37b80f10d01 0x992018c03104a1 0x754103486d84ea)) (q (w 0x21c618e84a090df 0x21ce35380690c85 0xd923eac45b0fa9 0x894084483d907a) (w 0x30409048758156 0x21e60ea84a890ef 0x48a43dc6250a95 0x21fe10e887d8f1a))) (q (q (w 0x220609782dd0759 0x1d46286875109b5 0x1f5c3154883895a 0x1632442c50d06a2) (w 0xf9a443c281050e 0x87a444c27b04e6 0x3ac43b888b8f1a 0xd7c0278298911b)) (q (w 0x1ebc092488f86c2 0x127425f489183ea 0xeac09582e49127 0x2256127824d0752) (w 0x8aa44bc2b908a1 0x6ec2404425884a 0x226e21984109133 0x227628783f70909))))) (q (q (q (q (w 0x1d2443dc87b0b89 0x163244fc0fb06aa 0xcac06488a185d2 0xbcc45048a3865e) (w 0x22960a283d89143 0x1814453c62f0a19 0x2294455c5e31153 0x1c28f85d10abe)) (q (w 0x324143825d019a 0x541f788a10662 0x169c1ec83d3058a 0x186c30285bb0bc2) (w 0xa1c12e862d0c5e 0xfac24240158502 0x21061a1884087df 0xd5242bc2db10ad))) (q (q (w 0x11fa456c28501da 0x18142e448af912e 0x3ac09045f58bea 0x20a641481a49163) (w 0x1fd628687f50245 0x174c30748b380ee 0x114a45ac5cb0922 0x143c0ab84850a0a)) (q (w 0x9cc18183e10942 0x10a4132824d04ee 0xfa245bc3bd0a1e 0x22ee1ef88b982b6) (w 0xa4c45b83bd0a1e 0xef4287842f052a 0x60c0ed4293801a 0x341de82930952)))) (q (q (q (w 0x22de0df84a48527 0x22da3d0c7a10b7d 0x15ec26d81f50956 0x16fc31485d30c2e) (w 0x97419e832f0b6e 0xa4c35980bf0d5a 0x136e353865d041a 0x4842dbc7af03e9)) (q (w 0x22de22286bc8f5f 0xfac274820903e9 0x174c2bd85e507a6 0x6fc353832f0b7e) (w 0x15ec062865c8af7 0x212419986ad04ba 0x12e425084a50766 0x1ada2bdc6b30d4e))) (q (q (w 0x22de28b8513116e 0xa4c2bd86bb09b6 0xcb43d481248527 0x15ee3b2812089b7) (w 0x33c3d5c7ab0241 0xb041538354917b 0x217a45fc8a1110e 0xfec1f0485f8306)) (q (w 0x12ec229814f1183 0x143c12783bd0942 0x23160dc823e9187 0x12e4463c8411091) (w 0x2292465c24f1193 0x17442ec855f0776 0x33406480070a3e 0x186c2a985e10242))))))) (q (q (q (q (q (q (w 0x3ec319862d0b16 0x1aac1c986af0a1a 0x102424486b10d26 0x1ab412e86a9006a) (w 0x230c35981eb10be 0x344100485f8526 0x157a452c1d50422 0x1c0a2851f0ba2)) (q (w 0x33406483d90abf 0x154430d87490bc2 0x1d8c28685d30c5a 0xe4c35788a50d52) (w 0xd400686930d56 0x13421783b303d6 0x1acc356825d0a1e 0xa4e149885f1186))) (q (q (w 0x217e45b88c90d75 0x1432149c24f0526 0x230e31288a58c56 0x233627d88c98c46) (w 0x2332467c0fb0af5 0x12ec35d86bd116e 0x107425084ab0972 0x16fa149c4310526)) (q (w 0xcbc20ec50d0fe6 0x314468c25d0fe7 0x1acc199865d11a7 0x128435683bd1092) (w 0x107c11548d58972 0x22fa20fc7730952 0xcc403880750672 0x16ec2d38127065e)))) (q (q (q (w 0x186c30285530b8a 0x18b4317858b0c4a 0x33c07d86330c56 0x9741c986af0a1a) (w 0x1a4c355841f0d52 0x3c04783070d62 0x23e35686b30d76 0xce427c836d1141)) (q (w 0xcc4310807100ea 0x16fc3148127065e 0x14342e986270aa2 0xe4c35780cf0ec6) (w 0x12ac25d86bd04ba 0x23c07280ab094a 0x1a4c35586b30d5a 0xa4c00784310d62))) (q (q (w 0x612047c8d50d76 0x143c254842f0ee6 0x1546127885e883f 0x174c19e85bf065d) (w 0x2c405c87630cba 0x213a058c00f03ae 0x1ab412e80b1014a 0x129425c831f0d76)) (q (w 0x154404786a703ae 0x3c20f83bd0d66 0xe4c14b408f8526 0x23e149824f011e) (w 0x1972058c2310cf1 0x189431542318182 0x232427c42938c46 0x107e2cb8248863f))))) (q (q (q (q (w 0x16ec2cbc231065d 0x188e286862d0c36 0x188c42fc33d0cb9 0x232c35d86ad04ba) (w 0x54446048bf8d66 0xef425084bb08a6 0x154445f4151849e 0x23e287808f02a2)) (q (w 0x5461f688ab07a5 0xb241d448c18d6e 0x235e23c84e691ab 0x1fca46cc5d30b7d) (w 0x1d409347f3819e 0xa4c27f48db819a 0x60c3b942938a1a 0x23761b886788307))) (q (q (w 0x237e0ed800d0309 0x1434110852b0c65 0x15f62c5857c91c3 0x238e28681f50c66) (w 0x16f2472c0c5041a 0x8fa473c32f0c0a 0x22a430148e98412 0x612475c46b0c07)) (q (w 0x153409048ed8452 0x1442477c5bb0c36 0x154445f845b011e 0x154610a84ec811f) (w 0x1ab4199825d0c45 0x1adc35e85150752 0x111c15c82b50d66 0x22fe04782510892)))) (q (q (q (w 0x13e4090834d0661 0x186c31085530b76 0x18cc31686290b16 0xd36067850d0c4e) (w 0x75435480fb11c1 0x12ac0b4834d0d4e 0x23860df84a1085e 0x188e42483330c45)) (q (w 0x126c31181510d75 0x1adc28a88e10766 0x239c2f141518d66 0x1f2c05c83d90666) (w 0x8540ff82010276 0xecc1a686a70986 0x54425284a90956 0x22fc28786ad04ba))) (q (q (w 0x1adc28a82b10862 0x111c35984490d7a 0x23b20a8c08f04a2 0xe4c1af45e3809a) (w 0xae415881510d5e 0xea20a8c08f04a2 0x60c46f4623868e 0xf7c1f08027029e)) (q (w 0x12a421784c307fe 0x5441de845b0942 0x23c12882b10892 0x54618b8848811f) (w 0x4820c1c4550a21 0xad41d448bf819e 0x145428648df8572 0xcac2df85d30c62)))))) (q (q (q (q (q (w 0xad435e83a90666 0x1ab417384490572 0x94442081508b7f 0x1ab412e85be82a3) (w 0x1acc04786b702a2 0xc5446b83a88b7f 0x111c1288841062e 0x13722dfc08f0b7e)) (q (w 0x220432046318eae 0x18a4300846b05a6 0x1aec1f6850d0c4e 0xae435d88b70862) (w 0x238635985bf0d6e 0x30407688ef0655 0x197433c825d067a 0x1ab444ac251112a))) (q (q (w 0xbf418983150d5e 0x23c17388e104a2 0x16fe35985bf0d76 0x16fa470c85f0655) (w 0xfb41e945bf8306 0x128c35d83b311cf 0xcac25583331092 0x18842dd85e109f6)) (q (w 0x189c31686290c36 0xc0c35e80af0a1a 0xb9c218824f0892 0x9741c986b7011e) (w 0x16fe35985bf0d5a 0x23b635d841d11c1 0x23c17385bf02a2 0x16fe35986ad04ba)))) (q (q (q (w 0x1aec35e844902a1 0x1adc2df88b70a2a 0x1e9c19645bf811e 0x23c610881fe91df) (w 0xd5a479c41d0655 0x32444382c70236 0x16ec2d38331019a 0x189430d86050b8a)) (q (w 0x23d6315862d0c5e 0xb9c12e884911d9 0x94435683170626 0x1acc04785bf088e) (w 0x22dc42486ba91db 0x944189831711da 0x16fe04785bf088e 0x13b2476c27f085d))) (q (q (w 0x23de1ff83e102b2 0x12dc12883131091 0x2413248f98892 0x178c1b148fb852e) (w 0x94415882b9085e 0x178e22d83bd05fa 0x16fc47ec45b0a21 0x16462c8824891ff)) (q (w 0x2c13283ff07bd 0x114a480c45b077a 0xd244808303049e 0x23e604788f90b7e) (w 0x23e4480c3930d5d 0x9c13248f991fe 0x23fe1ef802787c2 0x16f4195490387d6))))) (q (q (q (q (w 0x241e07d821e920b 0x87c2bfc8c30afd 0x10bc11181da9187 0x93c18b82970946) (w 0x2c01282050606 0x9940ad81630012 0x22ec047834911fe 0x24262df83bd08b6)) (q (w 0x178c22484c30945 0x1abc17e839304a2 0xef404788f91212 0xfdc273408f8b7e) (w 0xef41fd88fe8bc7 0x23e2df808f08b6 0x8122dfc31709cd 0x3ec11048f98426))) (q (q (w 0x1af43ca88669213 0x4bc1d7490b8a2a 0x9743f9890d8666 0xb4c32082c90d66) (w 0xd3c090490f8d6e 0x97416080cf0662 0x16ec319858b0aa6 0x18142d3862d0c36)) (q (w 0x243c359850d0c5e 0x242c35386ad121f 0x20ea488c08f0d6e 0x244e357883b851e) (w 0x219a488c2511222 0xd5248ac6bd0716 0x334451888701f2 0xcac19782f305d2)))) (q (q (q (w 0x16ec31586250b8a 0x1904486862d0c36 0x1aac16482d3059e 0x1adc14e86b10d26) (w 0x2422451c6b304ba 0x10b40df86a902d2 0x541d984a910f2 0x1aac45182c104fe)) (q (w 0x9740f586b10d26 0x169c319858b0b0e 0x1acc286862f0c0a 0x161e04786b71216) (w 0xeb4451c12b0c81 0x1902486c2c905a6 0xea416e891780d6 0xb041a5832b0666))) (q (q (w 0xdc433c890d058a 0x16ec2d3858706ce 0x18b4317861b0c0a 0x23c35b890b0a1a) (w 0x244412886b304ba 0x245412889130d5a 0xf4a1a5c08f04a2 0x109c13885878766)) (q (w 0xb0403a827f110e 0x11941a6490d858a 0x17442ec83bb07a6 0x243416782490b2a) (w 0x169c19882f305d2 0x181425585bb0bc2 0x18b431788490c36 0x33c3f9850d0666)))))))) (q (q (q (q (q (q (q (w 0x165a1a6c25d0812 0x3ec1aa490d8666 0x109c43c827f0d52 0x5416049118a1e) (w 0x24441d983d308ca 0x1ac434986ab09f2 0x18a431086a704ba 0x18ac31285c50c4e)) (q (w 0x169c316861b0bc2 0xec2488c62f0c0a 0x228e16482d31146 0xb0413f881b0029) (w 0xd9c1b886791146 0x243442484ab1222 0x186c30285bb0b4e 0xd34286862d0c5e))) (q (q (w 0x1ac434986ab04ba 0x1ab4128829d0912 0x1acc04786b71216 0xd2c480834b0a1e) (w 0x56128808f122a 0x12821a5c5950491 0xf4c255834d8766 0x186c30b85e10e9a)) (q (w 0x145c313862d0c52 0x130c250459587da 0x145c2ca850c8c4f 0x1d5c26b45958d76) (w 0x1aec42f85948c53 0x1acc356825d0d5a 0xf4a00ac6b7002a 0xb6c41f459587ea)))) (q (q (q (w 0x3b405886a88e9b 0x215c41f40b181f6 0x5600a8455011e 0x169c302854f0245) (w 0x244603582c51037 0x1154489c3930a21 0x16be2d78248922b 0x174c2e5491985f6)) (q (w 0x246e46580148b97 0x7d248ec10706c9 0x1d6435b491f819e 0x248e46086b29243) (w 0x135a490c9210d65 0xfb419e80c10f5a 0x115435b865d04ba 0x249642f89208f5b))) (q (q (w 0xea4127812f05c9 0x1eb428849278756 0x1acc48d86bb0d5a 0x97446047ad8956) (w 0xecc35d86b30d5a 0x1eb448d84550942 0x14414b47ad8a22 0x1772460c429084e)) (q (w 0x15fc10e45dd90be 0x1acc47386b68aff 0x24ae1c3850a9253 0x144c35e892d8976) (w 0x169c03582c4925f 0xb8c30282c90c82 0x1434491862f107e 0x18be28786bb125e))))) (q (q (q (q (w 0x18ba498c50b0d79 0xecc35686b304ba 0x1aec49787ad0942 0x18be04780151236) (w 0x1acc12e85dd0d6d 0x169e45485a68bbb 0x1904454c06b0efd 0x177441f82e30592)) (q (w 0xe4c460825d0766 0x12ac28786b30d76 0x24bc3d686ad0c5e 0x23c00a824f0d76) (w 0xc641d740159236 0x1e5428545dd875a 0x1eb612e89228c5f 0x61248dc25d0581))) (q (q (w 0x109c02889238446 0x1f541de84a908b6 0xd4a00ac08f002a 0x18ac31285c501da) (w 0x1ac3fb462b8a1a 0x24d610086a69267 0x1aea49bc3331241 0xc4c18a8151112a)) (q (w 0x143c00a82e7049e 0x243a44ac6b308aa 0x213c35384550a1e 0x225418180a9015e) (w 0x225635686af002a 0x1ac487c12f0c81 0x1714312854b0246 0x19e407683530b8b)))) (q (q (q (w 0x24ee03581229273 0x154c096867901da 0x143432086330b16 0x154e1d483ab05ba) (w 0xb24359825d1151 0xdf41d482dd0c82 0x22a419988f29153 0xbf4356825104ba)) (q (w 0x1acc00a82e7112a 0x145c35d48958a1e 0x1adc44a88a99216 0xb1244ac08f08aa) (w 0x23ce16482e3122e 0x2302485c21309d5 0x5444a808f093e 0xcac13883d2893f))) (q (q (w 0x18b430d85bb0bc2 0xecc12e850d11ea 0xc1c18b849f0946 0x1ac434986ab04a2) (w 0x1acc356801505ce 0xc74429449f8d5e 0x12d61e584b48b77 0xa32131c24104c5)) (q (w 0x4cc0be428d8486 0xfce1e383f282fb 0x7421fac3c707e9 0x4d40e741d1826a) (w 0x73609a81cc839f 0x110a0a2c1310289 0x91417d44438792 0xbe612282f885f7)))))) (q (q (q (q (q (w 0xee20bdc13302f5 0x4dc1db43b9826e 0xeee09b83ba876f 0x203a2f0c8270e05) (w 0x90c443462d8266 0x214e1d08864901f 0x1a432c2451141 0x1484003451f8a3e)) (q (w 0x662978018800f 0x102290c5330081 0x14f405040418a62 0x14be2aa81388143) (w 0x4e2298c5570271 0x156c09c45338ab2 0x14f62c782488273 0xc42124c5930491))) (q (q (w 0x18cc28643118b6a 0x155631a85188a1b 0x14622abc6370a31 0x18942a145198c72) (w 0x10631280408a87 0x622a0c61b0a81 0x186c05040198c36 0x14de30285368143)) (q (w 0x1512290c6050a41 0x162c29d45458ba6 0x151e2c585468a77 0x16622acc61d0ba9) (w 0x187c29e455b8c3a 0x14c630a85308a7b 0x175a2c5c6150b21 0x17fc299458f8bfe)))) (q (q (q (w 0x9262ff82488a67 0x147a2c8c5d10b39 0x17441a5451f8ba2 0x15862c485608697) (w 0xee2003c589000d 0x91c1db43b9848e 0xeee12383ba876f 0xeda1dcc3c50771)) (q (w 0xf141dd43b7878a 0x162618b88928777 0xf4a2c9c2df10a5 0xecc06283310fca) (w 0x230432e86a704ba 0x139c27583eb0426 0x225424f85130d76 0x1ab417e831305ce))) (q (q (w 0xc5c31786bd0d66 0x127e047801504a2 0x139c35d874d1251 0xcac1e9833307d6) (w 0xecc3c987a7106e 0x2254173808f0946 0x16663598015093e 0x167619c83350695)) (q (w 0x80c35345b58656 0xcc408d82c68407 0x1e9c3be85d186ae 0x22943c988a70fae) (w 0x1264213827f0ba7 0x2254173808f0b32 0x93c18180af0d5e 0x1ab412e8015093e))))) (q (q (q (q (w 0x1d3435b44998d66 0x127c04784991152 0x126644a8913112a 0x99445c449f91fa) (w 0xa5c12783030016 0x14424f839311fe 0xef43ea845b084e 0x23e04780150932)) (q (w 0x1df424cc2851235 0x1666356849f914e 0x1acc16486b50d5e 0xea435e86bb0a26) (w 0xc6c25d84b9063a 0x175604783bf0942 0x1ab4047849f0d69 0x11d435b45d78d66))) (q (q (w 0x1aea2ffc92f0a2e 0xb242eb85ff02a2 0x175418a83130752 0x168a0a8c6af04a2) (w 0x1e2c10e45d58fae 0x17fe10986a68baf 0x1442302c0f10439 0xdec447415182a2)) (q (w 0x23c128815105fa 0xc0c05784a282a3 0x3ec43b46158942 0xa141ab461b8cba) (w 0x3c433c461d81f6 0x187e1b3838d06a6 0x18963b187c30c35 0x2212319c7d71149)))) (q (q (q (w 0xefc30a4635850a 0x18de0478151049e 0x93c313838b0aa5 0x154e0478151077e) (w 0x248231cc2db08c1 0x8ec243474d85b6 0x14b430b84d707d6 0x1d341d689370896)) (q (w 0x93c1df86270716 0x1aec255808f02a2 0x1abc31b85530666 0x1d3646484fc8aa7) (w 0x1af4255885386ce 0x221631b8553096e 0x22141d482c90b31 0x23c35a86af0d66))) (q (q (w 0xa2c21d84108b33 0x9641a588650272 0xba4105814307a2 0xcb447181f9065e) (w 0x15f40ea86a7018a 0x1434354882f11b2 0x197431288a50ec6 0x6fc2cc83330d5a)) (q (w 0x1a4c35586b10952 0x54414e86b3077e 0x1af404786b50d5e 0x50e31b8553096e) (w 0x213a2a9c36709f9 0x3b433c45998152 0x3405688088c4b 0x1e5442986bc909f))))))) (q (q (q (q (q (q (w 0x18e428848858956 0x23c44286398752 0x11c2442c1510c6e 0x93c1a348878c06) (w 0x3142cc86a69127 0x19743b188d9065a 0x221419986ad0606 0x93c0a182e7093a)) (q (w 0x21fa0a1c63702a2 0x8bc35480fb00d6 0x22042548641037e 0x1aec28986bd0716) (w 0x21fe0478151077e 0x3b4456887b10ed 0x19e41b388858cba 0x1ac3f44895871a))) (q (q (w 0x1904199865d017e 0x97444a88810752 0x1ad443c86a70d5a 0xb6c04783bf0d66) (w 0x21dc356489582a2 0xd5420685009143 0x1e2c3eb87c1043e 0x152c450865c9173)) (q (w 0xe3433c80f11172 0x1af425586b506ce 0x22e42a548a18d52 0x19e407d887706e2) (w 0xeb4356812d0cba 0xb6c44a86a91142 0x12dc35e85150d6e 0x54404786b510fe)))) (q (q (q (w 0x21ec091487f8956 0xa140358357112b 0x190411786a901f6 0x144c35e838b1102) (w 0x213c18148a18d76 0x147c2ba48c9849e 0x2fc05e81cf11eb 0x197444f809103ca)) (q (w 0x3c434986ab0222 0x87c2808179081a 0x151c29586210c0a 0x19e42e685c301e2) (w 0x1abc1b3838d0c3e 0x1af417384ab0d6a 0x22e42dc832c8123 0x19e407d80c106e2))) (q (q (w 0x1ab409683330cba 0x1aa404883ad0752 0x145435b82db1192 0x127445084b70d7a) (w 0x12ac0a1887f05ce 0x23c35a84890c6e 0x422048c6af02a2 0x12a40558225022e)) (q (w 0x1d8c3e18876822f 0xeb20e7c65d0287 0xd7c14882ad022e 0x45e1be83bf107a) (w 0xcb20f2c37d0c71 0x197420e85478182 0x79430fc333083b 0x23c08b82e70d5a))))) (q (q (q (q (w 0x188a08bc1510122 0x1aec28b86b705b6 0x544048837d049e 0x22a435b41e5822e) (w 0x121a31bc2b505b6 0x22a435b86398376 0x12841af84df0562 0x2286035812490ff)) (q (w 0x220432088b98182 0xb9c2a385c10ebe 0xccc356865d10fe 0x45c0f286370752) (w 0x2441be808f077e 0xa440c3409182a2 0x152a08bc3630456 0x1eec16341518bae))) (q (q (w 0x21fe07688be83cb 0x1adc464c44b107d 0x21c618a88709237 0x24a625183170951) (w 0xb24035890f0761 0x128424c82c70636 0x174c45382e70efa 0x24be12e828510e2)) (q (w 0xd9c1c688ad0cf1 0x165a49bc3930d5e 0x1c403a886504da 0x1df446c8499058e) (w 0xa742e988a70ec6 0x1a4c358892f04a2 0x1ab412e8285077e 0x2441c986af0d66)))) (q (q (q (w 0x1aea2cbc08f0d6a 0x12ec25c86bd0a26 0xd5c3c4821c925f 0x1af411780b10d52) (w 0x33c2ff47898a26 0x1e2446386ba8bff 0x6fc49784a105ce 0xa141df82511252)) (q (w 0x1ad404883930d5e 0x245a3c4c597011e 0x120c463c2c7037a 0x22a42e486b70efa) (w 0xa1428782b9126e 0x23c35a83930d5e 0x1acc04886ad04ba 0x24f62cb87890c6e))) (q (q (w 0x131428b891b0c4d 0x206c163491b849e 0x19e403580ed127f 0x2506097812d0c82) (w 0x16f4242877d118d 0x25041d8890d09be 0x12dc35e85150d6e 0xefc250891b0d76)) (q (w 0xe4c35782850a1e 0x1ab412e808f0d6a 0x1e2431b86b30122 0xd5a2cbc93d0b2e) (w 0x33c07d83310fb2 0x166442786a70d52 0x165c1738303015e 0xa1412e8789049e)))))) (q (q (q (q (q (w 0x2441c986ad0d5e 0x24604786b50d66 0x165e3b185cb1159 0x1adc3c4c4570a21) (w 0x1efc48dc89b118f 0xecc35e8285114e 0xe1c43886b50d5e 0x3f40bd493d86f6)) (q (w 0x24ac48d86bc81fb 0x229c3df84110862 0x249a48dc2850766 0x249e18d80910f12) (w 0x1ad444786af1236 0x23c0488251127a 0x250e228847e9237 0x1adc44d87bf114d))) (q (q (w 0x24f449349458d6a 0x944048891b0942 0x3f428d491b811e 0xaac1a587c90aca) (w 0xe412f82550316 0x104420b835106ae 0x1efc2e582c30582 0x1ac445387630efa)) (q (w 0xe614286930d56 0x24aa07ec87b06ad 0x3d428f42ab889e 0x176412f8037124f) (w 0xee416182c106ae 0x1d8c01c877d0b96 0xa1434986ab114e 0xc1c1e686b50912)))) (q (q (q (w 0x24f41d482c90d5a 0xb9c17e83130d5e 0x23c04882511236 0x33406480069237) (w 0x94c45d493d824a 0x25142d483b30582 0x12e42f149478ec6 0x22b42fa889a8973)) (q (w 0xe2443886790766 0x22122f1c28506ce 0x251c451867906e2 0x94404886b70bc6) (w 0x1abc14286ad0a1e 0x23c35a891b0726 0xe242cb86788bc7 0x245c16145f586ce))) (q (q (w 0x245e16482e3110b 0x19e24a3c3711159 0xec44a4c947025a 0x1d8c3eb85a9122e) (w 0x9442f185f5114a 0x246c1c986af050a 0xd322f1c08f0d6a 0x20bc1ab841105ce)) (q (w 0x2c421888a50fae 0x178c35e84bb1256 0xe4c357828504a2 0xd3604786b51236) (w 0x1aa42f1c0fb0439 0x23943c586a703aa 0x197435d81bf114a 0xc4c420831b094a))))) (q (q (q (q (w 0xe4c35686af069a 0x22b21a6c2511236 0xd9c42d80ed0b8a 0x25222e2c38d0cf2) (w 0x1ac16185a30fae 0xea416482dd0c82 0xd34142885b0b8a 0x19e22e2c08f0d6a)) (q (w 0x18cc49b45f59146 0x246e1b885968c67 0x11ac481c3b31205 0x168441786011136) (w 0xec22d0c4330b46 0x1ac32082dd0256 0x19e445185a10586 0xd3404886331236))) (q (q (w 0x1ad42e282850a1e 0x18cc35a45a1811e 0x24ae06089328c67 0x252632e89378c82) (w 0xec448d86790256 0x168435b82db0c66 0x1ad41a685c50d5a 0x1c2ed45a1811e)) (q (w 0x18ce2d382c28b8b 0xb7448dc12b0759 0x249c2ec494b871a 0xee4038807510ee) (w 0x1d8c4a287f70f86 0x1ad414286930d56 0x1224356865d0182 0x249e0478091079a)))) (q (q (q (w 0x16ca43ec87d043d 0x1e24048494d800e 0xb9c252494f924e 0x17e43af812492a3) (w 0x1904060841100d6 0x6f432e84310766 0xfdc44e847f11fe 0x168414286ad068e)) (q (w 0x253c1a682db049e 0x1ad4048892708ae 0x95443245a1811e 0xcb4197807500e2) (w 0xffc274489d824a 0xb0a493c4b70472 0x253e035881b9036 0x8343a849538162))) (q (q (w 0x1904142895292ab 0x1ac169881a92a7 0xb2416e888492af 0x2566449834c910b) (w 0x19e44adc0ed10ed 0xec24aec12d0cba 0x1ab41c5895d12b2 0x1d8c2d488850f86)) (q (w 0x1ad414285a10d7a 0x2162442c34d011e 0x20bc10e8411037e 0x1aa443b854b0f16) (w 0x1ab442cc65d045e 0x10c404786b5050a 0x221443384b70162 0x168435e834d0716))))))))) (q (q (q (q (q (q (q (q (w 0x221611c84ea8b43 0x1adc149c4330525 0xfdc45749598d6a 0x153419e88ee915f) (w 0x257e417841091df 0xea2443c433110d 0x3940e748939126 0xe4c4408948839f)) (q (w 0xb9c1b0496186fa 0x20224b1c32d01ca 0x2584356496583aa 0xd361a685a10d5e) (w 0x1aec25cc3430971 0x168628a85130d6e 0xa1442cc0b110b1 0x18bc21886b50d5a))) (q (q (w 0x168435e892f011e 0x2586048834d04a2 0x115c4b089130d5d 0x24bc2d086bd0556) (w 0xd34048808f04a2 0x115c45786ba8b43 0x22a435e86b70a26 0x24404782b90f2a)) (q (w 0x22be1a685a10c6e 0x1af2497c517118d 0x24bc35d8515124e 0x18dc4578091075a) (w 0x244463834d0b42 0x112c1fd847e918f 0x144c28b86bd0d6e 0xd342d086370122)))) (q (q (q (w 0x2162493c8c70a1e 0x22a435e8431096e 0xa14356834d0a2a 0x1ad446383930d5e) (w 0x216649386bb011e 0xccc32e80c11139 0x1d7c3d3895d0762 0xecc20885f90be6)) (q (w 0xfdc23f88ff0862 0x249c35d88590d6e 0xe4c35686af050a 0x1a4c35888c70a1e) (w 0xa74048808f0d6a 0x22bc1a685a10c6e 0xd5417b880e811f 0x165c35a42f786a6))) (q (q (w 0x168621884f8869b 0xd4a2f9c0bf0af5 0x1f6419645f98f1e 0xbc419e80c106a6) (w 0xecc21888c08c6f 0x1ffc310849109f2 0x170e1a985c70b86 0x18ae35682f10c55)) (q (w 0x1264142895f0b45 0x230435a83b50866 0x3b40a145a38d5e 0x1f6633c865d0f1f) (w 0x1abc1c488598d5a 0x179244ec25106f6 0x9741e983510b96 0x21ec1a948a9850a))))) (q (q (q (q (w 0x22be32e80ed10ee 0x13f2463c1a711d1 0xd4a2fcc0f10bf2 0x181627e8605091e) (w 0x1ae4474c4ad0e99 0x114c4604927811e 0x94c2da492f8782 0xecc1db88bb0bb2)) (q (w 0x1d8c40988d90922 0x143c49783cd114a 0xdb433c812d0756 0x1af4256892706e2) (w 0x1aec44e86ab0d62 0x1ae417884090692 0x3b431b45b5811e 0x4b43ec46378cba))) (q (q (w 0x203c19c832a8fb3 0x48c06480cd057e 0x1d8c46c87c30af6 0x249e45287d706ae) (w 0xc1c34986b10162 0x1ea408f492f85e2 0x94449785b492bf 0x16d604786b90d76)) (q (w 0x1ab23d7c1c70f5d 0x22ec35945b58b6a 0x174c1da8253125f 0x1ab417882850072) (w 0xeac1d8850f0592 0x1ae444e8251060e 0x16d404783c30d6a 0x25863eb83568b6b)))) (q (q (q (w 0x16d43ecc7d90d59 0x23be06088ee8b6b 0x259e32e82f112ba 0x3a4b4c43108d5) (w 0x6fc3b5496b803e 0x1ab4178861e8ed7 0x25be04786b912db 0x95440745b58b6a)) (q (w 0x245c07a897184be 0x1d7c3be811f11e6 0x30419685c10b7a 0x1a4c358865d067a) (w 0xb8c320806b0d5a 0x25ce255849091e7 0x136a4bac34b0bd9 0x23ca4bbc33d0182))) (q (q (w 0xec41788251060e 0x23c35c889d0d5a 0x12422dac6bb0b6a 0x240c26b48f39026) (w 0x258445249038922 0x16d64b785b492c3 0x1fd24b7c4451181 0x1e24359497980d6)) (q (w 0x1ae44b386ac92f7 0x1efc2de497d811e 0x9741da832b0822 0x16d24bfc2f1050a) (w 0x2122dac6bb12fa 0x82406a823f034e 0x97403587c692fb 0xe4c0e783608f8f)))))) (q (q (q (q (q (w 0x73c173841c839f 0x107644e86ad10be 0x24be129825d125d 0x16d4357841d0d75) (w 0x3043e3897a883b 0x25da2dac65d067a 0x245a4c0c65d00d6 0x26024c1c7630b52)) (q (w 0x1f7c49d498585ce 0x245e1718641122e 0x261e25688fd1241 0xeb409785b50c81) (w 0xd8407283931306 0x16d61c9835f04fe 0x24ea0e7c1cf0d59 0x190433c898981d6))) (q (q (w 0x1d7c4c5c12f025a 0xdc42fc498d8a1a 0x263e1d9892e8bf3 0x10fe21f843d0f21) (w 0x133411f81a708e5 0x180430b84dd0412 0x2122266c61709ae 0x1ffc4c8c4910956)) (q (w 0x1fec46087930766 0x13b423e823e9327 0x1dfa4c9c993042e 0x143c4c9499584ba) (w 0xe4c35782f10762 0xeac04786b90d5a 0x94420e8343113a 0x10c4475499389e2)))) (q (q (q (w 0x139c28586b707d6 0x264c35e84bd104a 0xd0c44e83b10592 0x11aa4c9c251083a) (w 0x2c41f586bd0866 0x94c359835707be 0xed430085cb0d6e 0x14b43b189830ba6)) (q (w 0x1ad41e182850072 0x1ab435782f11326 0xec428783930592 0xc1c04786b90756) (w 0x94420e8343113a 0x144422a82e48073 0x11dc2df49838752 0xea44c182e5111e))) (q (q (w 0x16fe1c985110686 0xe24c1c0c10fed 0x142a4c9c6af0fb2 0x4bc2df4997889e) (w 0xe4128841d113a 0x12f428540399326 0xdc407886048b7f 0xe3431b86788c0b)) (q (w 0x23c35c803906ce 0x3b41b883528c6f 0x12ac2568930913b 0x12444c782c49263) (w 0x1e4c3b187ff0b52 0xad4320806b1262 0x18dc1d882c905ba 0x216c28786ad05e2))))) (q (q (q (q (w 0x23c35c86bb0072 0x166605785988c6f 0x4ac42dc9810c81 0x19e41b889389263) (w 0x1f5c1b583529273 0x19e407688a5124e 0x1f6431b49279262 0x22d41a846378d5e)) (q (w 0x22d61b388e88fb3 0x1ad44c7c43309f5 0x1adc45287c1130e 0x12b419983ad05b6) (w 0x23c35c8039116a 0x1ffc30c8902930f 0x18a2490c9210f26 0x12b4223847f07d6))) (q (q (w 0x97448186b28c53 0x1e4c2e987ff0c32 0x248431486b5050a 0x143c1cd86ad05e2) (w 0x12b41998039130e 0x240e35d808f0d72 0x143c3d3892f0655 0xad41e183ad0f26)) (q (w 0xe41c5808f0892 0x12fe25f850a9243 0x1ae435682f11241 0x23c12784bf011e) (w 0x240c35e80390716 0x240e31b83330d5e 0xd4217cc5af05f1 0xb9c2d7c42704fe)))) (q (q (q (w 0x248600a83bd08b6 0x12fc431c31910c5 0x261e12588c0925f 0x24823a5c45b0e95) (w 0xd2422d83bd130e 0x261e0de84849243 0xb1a4c9c3bd0c4d 0x266612f832f0026)) (q (w 0x116c4cdc3bd084d 0x13740f484b4933b 0xa8416041e989ae 0x4c00342a1854e) (w 0x4e16282c10076 0xcac197809905f5 0x184c1f581e8896b 0x1acc1dc855907be))) (q (q (w 0x4c2d941e98766 0xcac197809905f6 0x5413382488b67 0xcac25a82e70b62) (w 0x5635c86ab0d62 0x12540df81ef1269 0xcb225ac2090172 0x6f411f42318462)) (q (w 0xb0401d828c8b63 0x11543bc4613858a 0x12d625a832c8ef3 0xb0a49ac5230bdd) (w 0x9dc1f0499f84fe 0x1c42c649a187d2 0x266c15788c09347 0x77c11542af877a))))))) (q (q (q (q (q (q (w 0x9e413e8778934b 0xd8c0568304934f 0xdf4147883b1353 0x1aea4d5c393049e) (w 0x4bc42d48b5916a 0x216e35686bb0ef6 0x1ffc42f84b50ea1 0x73c17387930f4e)) (q (w 0x1ae425686ad116a 0x18a20e7c6bb0d7a 0x115416d86370666 0x240a314c0390d76) (w 0x215c1d6485f825a 0x24c4430885e916b 0x1aec35686af05e2 0x974066833090bf))) (q (q (w 0xd5c1db81cb101e 0x1ffc3eb8491092a 0x17643c988a50f4e 0x170c1b683690696) (w 0x240c125826701f6 0x1aac358885f0a1e 0x19e449884090d26 0xbc435e84ad0bf2)) (q (w 0x214c35d86ad0d5e 0x1af435c84ad039e 0x263445a41cb8d76 0x216a0e7c393049e) (w 0x170e1738305015a 0x73c20e888f049a 0x263c35b41cf8726 0x1aec35c84ad039e)))) (q (q (q (w 0x154c35a88a50f82 0x1f0435d86b9095a 0xbc430e41cf914a 0x22943eb81cf0d5e) (w 0x1ae435681cb0d6a 0x21820e5c6a90d7a 0x23c286875f1316 0x262c1d741cf8726)) (q (w 0x13fc218847f04fa 0x1434452875f0f82 0x93442b839308aa 0x12c43c8441d811e) (w 0x13f421d84390966 0x1ad445287c109fe 0x1a4c35586b1083a 0xd9c04782670d76))) (q (q (w 0x1aa435e81cb039e 0x17e63d686b2883b 0xd2c2ec83bb11fa 0x13fc27e843d0962) (w 0x256420488a50f82 0x73c1b3841d0d6e 0x1aec35586b10726 0x122435486ad0d7a)) (q (w 0x72e0e5808f04ce 0xfe44d081570909 0x1ab20e7c455077a 0x236c432441d8c36) (w 0xd541a98281050e 0x14343af841c8c37 0x72e0e586af0d52 0xe435c89ab0c51))))) (q (q (q (q (w 0xe416d8892883b 0x1abc17886348c3b 0x1ad430e836706fa 0x1ae43568039083a) (w 0x1aec2e185b4883b 0x22d22dac24d0d5a 0x170e12686bb12ce 0x1ae425685530b69)) (q (w 0x1f0435e841d0d76 0xd9c2e145b5914a 0x16d435782f10c6a 0x1af420e81830d6a) (w 0x18da20ec6b90d5a 0x16d61c98903073a 0xbc435d89311271 0x33440745c38d5a))) (q (q (w 0x170c42983b08c3b 0xbc42da82df0c3e 0x12b420e83930d5e 0x1ab435e86bb0d72) (w 0x187e12e832a883b 0x2382314c2e70655 0xefc12e862705ce 0x1e4c3d387890d66)) (q (w 0x93435686bb0306 0x12923d6c41d011e 0x1a9c17381d50986 0x214e35687f30656) (w 0xcc41a880f50c39 0x168423f461d86a6 0xecc1e983eb0996 0xcd430e82e70c4e)))) (q (q (q (w 0x25741d8836710a6 0x20dc3eb87c1121a 0x1e4c452875f0f4e 0x1ac4359825d0a1a) (w 0x1ab435e86bb0d26 0xb7c133824d0396 0x1abc287841d011e 0x250a265c7ad0726)) (q (w 0x143c26583f9039e 0x23c12582df0f5a 0xab430441cf883a 0xe4127837d0c46) (w 0x10741a38636883b 0x10760e58039049e 0xc14265c0af109d 0x2494288845b111e))) (q (q (w 0x92c35c84ad0d5a 0x22943e08553049a 0x168635e86b9095a 0x1e9c19984b51105) (w 0x12d625687930ffe 0x1abc2e1855310c1 0x1f040e5841d0b42 0x1ae425681cf114a)) (q (w 0x24da20ec6bb0d7a 0x1ab42a9c65d025e 0xea417089488b43 0x23c2d088608b87) (w 0xb2c2d94609883a 0x116c359825d002a 0x1d34258851112b2 0x1a4c35583af0666)))))) (q (q (q (q (q (w 0x1e9c35686bd0d76 0x1adc3b185a90f26 0xd9c20e8489039e 0x167200ac6090692) (w 0x11ac26685d90546 0x9741f683bb0582 0x10243a586b30bf2 0xb2413d827312b2)) (q (w 0x1aec35586b1002a 0x16a429686ad0d7a 0x1adc45385270ec6 0x10740478489039e) (w 0x1ab42a9860906ce 0x16763a586b2802b 0x18241c8822d0395 0x1074047824b049a))) (q (q (w 0x168c3594015802a 0x9ec13987fb07be 0x12d41d983b10592 0x1af425682f10922) (w 0x1abc3c987ff0d6e 0x203c44d441d8496 0xba417986b50766 0x1acc196874b07be)) (q (w 0x197412e825f0182 0xccc13a827d121a 0x12d613386930d62 0xa1412e859d0d69) (w 0x190403582c3058a 0xb24170827b04e6 0x1ae425a83b10b3b 0x1ab435e86bb083a)))) (q (q (q (w 0x229441787930f4e 0x73c35b87630b52 0xe4c35785b50a1e 0xe4c0e58855002a) (w 0x542da824d0496 0x541c986af12ba 0x56356850d0ebe 0x11aa0e5c453084d)) (q (w 0xe20e7c2cb087a 0xb2e1d482df05b6 0x227220ec27f06c5 0x12fa25ac54b0fae) (w 0xeb401c82b5049e 0x269c3c145a390c2 0x19e431586ae8b67 0x168c1b3838f06fe))) (q (q (w 0x12fa2d1c6b9002a 0xa641b146098896 0xc1400680ad0c3b 0x154c2d14623911e) (w 0xfe41e045538d5a 0x111422a87791182 0x1acc13e83de8b47 0xd9c129825d0762)) (q (w 0xf0c14286350ba6 0x143c16f85a30d6a 0xbc400a85b50496 0x154c1c986af0d5a) (w 0x56444445a38d72 0xfb40d386b3047e 0x18ae164846b08e2 0x18aa118c3330461))))) (q (q (q (q (w 0x1aec25f83b10862 0x18941a9462b849a 0x8c43158367071e 0x229c46c85cb0a4e) (w 0x143c2d186b70ec6 0x1ab417880150b6a 0x1ae42a983930d5e 0x1ab435782f1124e)) (q (w 0x1ac435c85530726 0xd322a9c6bb0d26 0xe3c33c83670b66 0x23c430837f0d5e) (w 0x11022d1c0150aa6 0xb042ac82810bf6 0x1aec2fc825d0776 0x154c244801509e2))) (q (q (w 0x11cc0c686ad0d66 0x1d2c35983ed08d6 0x9ec13985970d6a 0xd9c35d83af0592) (w 0xdfc357838f0cf2 0x542a9808f10c2 0x1adc45385270efa 0x15840a2418d8b46)) (q (w 0xcbc2ed820d0186 0x9741dd84dd07ae 0x1d2c35985f907da 0x154c24486bb0812) (w 0x1e4c30c88370f4e 0x19741a680c38d6e 0xccc13a827d0d5a 0xe3c33c8367031a)))) (q (q (q (w 0x23c430837f0d5e 0x5162d180150aa6 0x161a0c6c1d503fd 0x109c1f586b304be) (w 0x11143bc8921101e 0x1ad417482f304fe 0x3b4456835306aa 0x1ac41b3838f0cf2)) (q (w 0x1ab428782670d26 0x23c16f83930d5e 0xa140f48410869b 0x1ad4174825d0862) (w 0x269c118890d08fe 0xec4199827504fa 0x18643eb882f069a 0x1e4c45287a7106e))) (q (q (w 0x143c24484f10d76 0x5141c986af0d5a 0x542a9808f05be 0x11062ce808e869b) (w 0x219407c8071024d 0x203c35a8411086a 0x97412f80c303d2 0x197417482f30652)) (q (w 0x9d413e8231121a 0x1aec34986b10666 0x99c244801509e2 0x1ab42878553011e) (w 0x18643d383930d5e 0x1f0c452882f0f26 0x5141a686b70ec6 0x19e4076861a8187)))))))) (q (q (q (q (q (q (q (w 0x30c1d88367071e 0x1f5c3be87c30882 0x1ac445288a70ec6 0x23c13380150d26) (w 0xe4c35786ad0aa6 0xb0a00ac5a1028a 0x78410340c38fbe 0xbd40648330828b)) (q (w 0xf7c13a88fe83d3 0xc641598742840f 0x93420088468463 0x154e223847e869b) (w 0xd7a2b0c3fd108d 0x35c09245879352 0x17b42ca40d7810a 0x11ac35b45978696))) (q (q (w 0x1aca2cec3eb0802 0x9ec42345a191fa 0xe4c47e45a3849a 0x9fc2c345b38d5e) (w 0x97401c82c1049a 0x16d61c986ad1356 0x16cc35987630b52 0x1abc1c983a90592)) (q (w 0x181c3af893a8b67 0xd8c1f580e508d6 0xb7415688470c82 0xb242d18039049e) (w 0x1ad421980150752 0xb2c35b86bd0b66 0x243a165c6af0726 0x1c2cf45b385a6)))) (q (q (q (w 0xb14309807100ea 0x16cc356825d03d2 0xebc1f586b7039e 0x1aac2d18847069a) (w 0x180435e83930d26 0x1d8c46c85a90a5a 0xe42b086b30d72 0x1abc165837b06fa)) (q (w 0x16720f4c409002a 0xebc35b85b30866 0x1ad42d18847069a 0x14b430086bd0726) (w 0xb2c1bd837d0072 0x7a60f480150d5e 0x1d8c2d485b50b41 0x7a41bf83a90592))) (q (q (w 0x161a165c6af0726 0x1686127859d855a 0xe4c0f4837f0752 0x1ffc24845a38d5e) (w 0x93431145b58f26 0xdfc16585a30072 0x7a6357839303d2 0xcb407282e71079)) (q (w 0xccc1c980c10242 0x1d8c46c87c30cba 0x7a435686af1082 0xecc47b41e9802a) (w 0x1542165c4ab0922 0x57427645a387fe 0x111422a84030902 0xd9c4ae83b08bdb))))) (q (q (q (q (w 0x1d8c3e185cb0b5e 0xb6c42383f70782 0xd3401c824f088e 0x1ae4178801508aa) (w 0x93c01c434d83d2 0x25c00945af849a 0x176c1a582550662 0xa1c2af40138bb2)) (q (w 0xb0404b801703e2 0xedc12e833107ae 0x13dc24884950026 0xdc433c88a308d6) (w 0x1aac358836706d2 0x4e0e782f10d26 0xad423585b30761 0x14b430084310572))) (q (q (w 0x109c1d9899089ef 0x116c178835104fe 0x172c2b0803909ee 0x1e4c41b87ff0026) (w 0x18043b185a911b2 0x16bc42383eb0a5a 0x5435e834d0d6e 0x13de35c81e90812)) (q (w 0xb3c20f83370cb9 0xb12167c6ab0d62 0x5c00382cf0236 0xcac19883d7012a) (w 0xf427b86b304ba 0x73c009835306a2 0x23642e588370ffe 0x1d8c3c986010b52)))) (q (q (q (w 0x211c35b83eb0a5a 0x102434986ab069a 0xbc435e85af002a 0x4e35681e90d72) (w 0x1e5422482cb0a15 0x139a00bc45b0072 0x1ffc00b83fd0596 0x4c00a845b0f26)) (q (w 0x4e0f486b905e2 0x12540df81f10405 0x4ec05c84ab09c2 0xfac1eb82f11092) (w 0x5c2ff84ec802f 0x236441b87ff0662 0x1acc12e87630f26 0x1ae40f482f10026))) (q (q (w 0x1de2009c6ad002a 0xdc42fa401790ae 0x122c27c403986ce 0x188423580390c6a) (w 0x1ae429689450c02 0x1adc21981e9050a 0xfac1fb80130d6a 0x1af42d78015108e)) (q (w 0x25612e86ac8073 0x2541e983eb108d 0x1acc1da8793106e 0x4c35a86b90072) (w 0xd5a01cc5af002a 0xa1435c82f10162 0xe40f480130d6a 0x4e3b185cb0d5a)))))) (q (q (q (q (q (w 0x187a01cc02510d9 0x215c2a941cf85e2 0x1ae44b680128407 0xc04254401383d2) (w 0xb2e05f812083d3 0xb3e15c82b106bd 0x12821a6c2b304a1 0x574242448b8c52)) (q (w 0x944225886689ef 0xf4c1d986148aa7 0x1e4c41b86ad04ba 0x23c1a288488abf) (w 0x1d322b0c0150026 0x158635e85610956 0x4b41d885a70881 0xd9c00a83450d5a))) (q (q (w 0x4c04783710cf2 0x11062b086bd0d5e 0x110435683930b85 0x23c1a2856106ce) (w 0x2162220c0150026 0xea41bf86af071e 0xd1425b84e704f6 0x110400a8013011e)) (q (w 0x16bc1c9855e8ac3 0x139c1fe86b307d6 0x23c1a28441096e 0x4e2b080150026) (w 0xf4a00ac0e50245 0x9ec2734441876a 0xe0c2df82508abf 0x48c074893c8707)))) (q (q (q (w 0x16be4b984ee8ac3 0x18522d9c0cf0249 0x218c12845bf89be 0x1d222e1c445134e) (w 0xfec44c45f5819e 0x7660ec822a8bf3 0x183a2fdc87b024d 0x93c30445ff91b2)) (q (w 0x183e1dc84168c13 0xcaa30dc2f10659 0xbc426d462585e2 0x14b440244db8182) (w 0x18ae17888ae8c53 0x161a31bc0c10249 0x13a2355c84106fa 0x1ad23a1c2170a0a))) (q (q (w 0x210422386ad12fe 0x1aec28a86b70666 0xbda223c4310a26 0x152c13082570fae) (w 0xdc4076893b1222 0x1a4c358812d0cf2 0xbde076895684af 0x4b409786790c82)) (q (w 0xeb41a287948d27 0x25435946b1875e 0x1eb603584da8e9b 0x142a402c0bf1121) (w 0x215c25e838708f2 0x17de2d485f6909f 0x215c25e884f09cd 0x13cc27a87d8909f))))) (q (q (q (q (w 0x1ae4178897f076a 0xccc1a2808f0d5a 0x13ce14285130d76 0x3b4429c895128d) (w 0x190433c806b10b3 0x13cc1d7812f025a 0x115c22a86b30d6a 0x13ce00985150d6e)) (q (w 0x1eb609787ad0c81 0x1ae242dc8f30b71 0x23c356865d0f5a 0x13cc35e86b1068a) (w 0x2544a047ad8666 0x131c3ec485f875a 0xa141da82f11152 0x222628186388fb3))) (q (q (w 0x1ab43ec86b90c2a 0xd9c1c3879504fa 0x1ad41df828510be 0x1adc22b84550d66) (w 0x1af43d686bb0a2e 0x1abc009851109e6 0x1acc04a89108f5b 0x190422d82d301da)) (q (w 0x1a4c142812f0d6a 0xea41c78679075e 0x144427986bd0f5a 0x222427340958d5e) (w 0x1e5404a86b70802 0x13cc35e87ad0752 0x22b204ac6af0a22 0x1ac3ecc0ed112a)))) (q (q (q (w 0x115442fc6410d6a 0x1aec28b86b7025e 0xd9c1c78679012a 0x1af43d683af0752) (w 0x144400986af09e6 0xc7412b83aa812b 0x190404784e70d72 0x11dc35983070686)) (q (w 0x115c42b82e305be 0x145428986b70d76 0x87a12bc2c90026 0x10b42e081690a56) (w 0x116c35983c1039e 0xa144ab44f38d72 0x19e407884f30d6a 0x190411782330d52))) (q (q (w 0xad415682dd0d5a 0x1adc28b86bb1082 0xccc13c8593011e 0x13ce12b86bd0026) (w 0x157e04784b70abd 0x244435a845b0e99 0x19e4142864101da 0xeac0968693025e)) (q (w 0x13cc42786b70592 0x25435782570d7a 0x141c27345938a22 0x1af42c9879504f6) (w 0x144404a84f304ae 0x254c35a44f38d5e 0x145c35b845505c6 0x95c35e84f30d76))))))) (w 0x4c28880950592 0x958d5e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(9,11677990958),(10,19194404878),(11,1139543212648366292),(12,127242025229758921382625287),(19,8781695141208057774279),(24,116561923940489),(28,14564253847),(32,126033247002113479417102347),(34,6494024117452704669832),(37,1071985919098216587),(71,133604085973038),(72,1094501166711423022),(74,122060421840942),(80,127242468005662085500534803),(88,1139506369343635483),(97,157785287901198),(107,708183912710852071506625830926),(126,1292583126337929242),(139,4746633559130934264095341299482778),(142,1771099121151069306894),(156,1819509228529090594),(161,70374582861849),(162,8929061901822569136274),(168,157783878418458),(189,10994520702001000833034),(190,10994736881380184383498),(193,16175161566),(198,1094477526137757862),(226,2028404386284037923462672724082694),(229,76171182144862937689981130),(230,11289668611578937106450),(231,12618090917005437370455),(232,11289920815357093109778),(236,1094477525197996179),(242,188571210792974),(244,1094498968963268755),(257,8892402629447505313997),(259,1071984270166999257),(280,14832836817),(292,14794739153262386675778),(305,12027736550504451858438),(326,12175328519691929477130),(329,576529479364337756),(336,183624683593798),(341,9335151511563212071116),(343,73451025254746528289628378),(357,157233853972505),(359,1067475172176052429),(379,508956790638223377),(380,2312442308819152052944432278290450),(381,12470512453668838203410),(392,124523639479311455545344020),(399,576529479565672540),(421,14942313105852063088706),(422,121510263660744),(449,9335174027361318961352),(475,194620672491619),(476,194621209362531),(477,194621209395299),(497,8781695141208057757735),(503,1085498366040080489),(505,1621361843598311496),(506,1621361844068098120),(526,999920078253408331),(527,15052993570294320398402),(530,8670992143371883397274),(543,2535581007852255610590876081225762),(544,13208386729564038815814),(545,13429788193594314162220),(547,4807468394635528721735373191602222),(581,103372160682657724869828678),(588,12322906983029065572432),(591,4722848424660730306640),(602,1292601818639646749),(604,1121529914053157077),(607,9335169527061367455956),(613,1053958323832209555),(614,1020110954126849412237810663504),(621,4243161012903637884942),(635,1085498367650955449),(646,3539072),(652,1837539574789636208),(653,14351864145614343323654),(654,15532703475857474396182),(655,14942159955973048975366),(656,128451098641342737766514699),(657,1842027226665943074),(658,3449143),(659,3481969),(660,2548015),(661,3547451),(662,3383424),(663,1747451634491162658),(664,1787984031137497122),(665,1805998429646979106),(667,3481873),(668,3514641),(669,3547409),(670,14499591248083033849922),(672,3449113),(673,3416349),(674,3514653),(675,1540279456911474713),(676,3383583),(680,136904768684215),(681,76473745663681218024734920),(682,1801510777770672240),(683,1819525176280154224),(684,3187043),(685,3187015),(686,1139547611231617208),(687,76473745663667473390878766),(688,123623216985055448724119566),(691,1661854653933240334),(694,216198623187353614),(696,11179303431549678649392),(699,2580791),(700,138554572283928),(701,8590147606),(702,3547447),(703,70372704010266),(707,8929224051753676865738),(708,136355885244595),(709,14647165200672710262850),(710,2028448957264014187361744988487686),(711,3285347),(712,3318091),(714,7302553858654636807934968194465862),(715,487304290122605574901487301315249060757570),(716,14161469587),(718,73148203431966120884183245),(720,8929224051753676841165),(721,136904701575351),(723,2744448),(724,3514703),(727,916150893263714542975009439826),(728,132503500488849),(729,157236001693710),(730,576524531696156754),(731,1292563883072307222),(733,16645005533),(735,75264598438093461590319316),(737,1139543212648243404),(738,13097485548602093813766),(741,3514715),(744,856757882665895117662961877062),(745,4722776358269995270214),(746,2842959),(747,229252134223898),(750,122060086575264),(751,3039591),(752,136345213673527),(753,172629432950834),(758,1139547611097555160),(760,2973999),(761,70372435378201),(762,1288079527045980215),(763,2974031),(764,132507124990183),(765,190767012429838),(767,3039575),(769,3022976),(770,7708172398800220013494626989596701),(772,9335169527061703000269),(773,35063092006408789468790858),(775,109420847483397314911485994),(777,100957481266341228285886534),(778,1099011914909565140),(780,3449209),(781,12618090910408166268950),(782,70730351792736861997449354),(783,1540287703315832914),(785,73148646162831639393763532),(786,12618090910408166268998),(787,9298276039463033012434),(788,4722911480553876947000),(789,52592516318754521632587805),(790,264949393987766175309473398790),(791,139104597409992),(792,576527279736946744),(793,70374113493006),(794,576519582350270546),(795,157236001447950),(796,132506990739664),(853,75264561495061869912293578),(856,1139547609822265504),(927,196819561537603),(928,196819561537571),(929,139104932962536),(930,1360113478899417105),(931,43985162911758),(932,157236270161942),(933,1094503917638443206),(935,1035947773545725979),(936,576527280542253112),(937,3481959),(938,1914086473058533414),(939,3088512),(940,4722911482203815600216),(941,119311240405195),(942,576522881690370096),(943,3547423),(944,70374851567630),(945,3506304),(946,2351232),(947,2482463),(948,119852807938071),(949,101167351095319),(950,157236270161934),(951,1080955727306866742),(952,11142315338119512449038),(953,1094477525801844870),(954,14020102025499160444981),(955,20334198798),(956,1139543212648366288),(957,120960977207450),(958,3481935),(959,70374113460238),(960,16174743712),(961,1085489570484134048),(962,2744623),(963,2580783),(964,16175128798),(965,3416379),(966,2580767),(967,576510785921196057),(968,247613398103517356856889933858),(969,3440768),(970,16980353224),(971,8781690611216795689130),(972,139102919065754),(973,3481903),(974,1914056233065955342),(975,199018786103370),(976,2810167),(977,1292563883072208918),(978,9335038908926667669664),(979,3449175),(980,2810143),(981,396364600662245398),(983,4243016880121228509206),(984,100617260687510),(985,1400667868462891030),(986,2482304),(987,576487143736918030),(988,3547439),(989,2810191),(990,1508754259519782934),(991,3481963),(992,3416445),(993,3514655),(994,11878973486),(995,3800425643781877055505),(996,14315123807345938333762),(997,136903694680231),(998,8781708627814328426662),(999,8781713157803979792559),(1000,2176963526167573512214),(1001,1139547611231699122),(1002,1094504467595583658),(1003,3416411),(1004,481935743770664974),(1005,1544785255830536218),(1006,1139547611231748312),(1007,2744607),(1008,157785287868430),(1009,1121524407836917846),(1010,2941271),(1011,396364600662212622),(1012,6419863292904126726158),(1013,1085498366040080551),(1014,130853629116558),(1015,130854166061198),(1016,1035930179346415643),(1017,576509136654090295),(1018,8590147598),(1019,8590114830),(1020,1085498366644265136),(1021,138554573168849),(1022,1414189110826229786),(1023,3449203),(1024,8634076146023963771018),(1025,8486484158686758821927),(1026,252231819058159630),(1027,1400645325454360590),(1028,8633918497494601515146),(1029,3122240455364105195389349438561857214248787978),(1030,247607957051759257103510880262),(1031,247615514018863101733507317766),(1032,13873000952519625441336),(1033,3416435),(1034,9150422825756194070571),(1035,11142297321521912561678),(1036,14020102025499160502364),(1037,43985431379982),(1038,13208332681418425950255),(1039,1071985919098314891),(1040,1071985919097937963),(1041,113643749955255696299327544),(1042,1139544862318485724),(1043,66526225309751),(1044,130853629149326),(1045,1414193508872806426),(1046,13355929156954310008879),(1047,3416427),(1048,1071952929722867854),(1049,14020102025498623565916),(1050,111225898334040836727767088),(1051,3449191),(1052,14832853192),(1053,1058467972921311437),(1054,999919527894032538),(1055,132507124990160),(1056,16711885004),(1057,67103500542395485540008083),(1058,8929300621744508846250),(1059,9298280542513307254996),(1060,16712106200),(1061,136903694680241),(1062,1914089222441615402),(1064,16040878255),(1065,4612167953617241980942),(1066,995415378645057723),(1067,16174973137),(1068,563008783400542222),(1069,1544798451580813394),(1070,136354341691552),(1071,70728580562962387627786269),(1072,122060556279968),(1073,139104060383445),(1074,2028466291749516060052333485178886),(1075,1139547611231781084),(1076,238048227246106),(1077,981870486445580315),(1078,14564253830),(1079,1094477526070509718),(1080,133605831188693),(1081,819750799357165583),(1082,98416760938634),(1083,157236001456153),(1084,1094498968359362743),(1085,2842911),(1086,32438411804686),(1087,1288079527045947421),(1088,122060556312721),(1089,4722929499351238246456),(1090,136905573990561),(1091,4722929494952654798896),(1093,157783878352922),(1094,391845605993062425),(1095,8634076146574324023500),(1096,252231819058135054),(1099,138554371817693),(1100,132507124990184),(1101,13356005721448725102666),(1102,1558314196654506013),(1103,414381198463688726),(1104,19193315345),(1106,3408000),(1107,3473536),(1109,2941056),(1110,1558304301117038621),(1112,157234122432534),(1113,8590319642),(1114,1085489570752659616),(1115,8744815132516929183790),(1116,157236001447953),(1117,130857387704518),(1118,396364600662482970),(1119,157236001693722),(1120,8781713157805590659276),(1121,70372703944730),(1122,12349341841),(1123,10737885233),(1124,1139543212849496269),(1125,16712098005),(1126,70377133736044),(1127,70374851567638),(1128,576517383058546710),(1129,4722830402015614918681),(1130,122060556402769),(1131,9187577559523492823249),(1132,3514711),(1134,6420169567918512365614),(1135,130307027828941),(1137,576491542320398358),(1138,4722911466257004249113),(1139,13208413754460270772294),(1140,576529479901274204),(1141,576522881959002192),(1142,1071985919098437707),(1143,1292599619347955737),(1144,12282380454),(1146,11326598117525976858630),(1147,1121527164602958040),(1148,136901479940246),(1149,981896882577539271),(1150,15772475614),(1151,1071984270166999240),(1152,122607224176686),(1154,1909574626355855430),(1155,172629432950826),(1156,1414180314733232170),(1157,136905573990583),(1160,43985162944529),(1161,1949915),(1162,16175161563),(1163,8892271991512602361882),(1164,2312442310028077872559061452996626),(1165,999920077515235473),(1166,8191340772507713495179),(1167,1396163716999209010),(1169,98417969029258),(1172,133605831123122),(1173,70374582853649),(1174,139104530301141),(1175,9335169527061367455961),(1177,8590114833),(1178,1625854444552159266),(1181,19193348113),(1182,123623216985055448723996682),(1183,40686628061198),(1187,1558314197728321565),(1189,122059549286545),(1190,12507189738243388162054),(1191,43985431379985),(1192,134156727500883),(1194,4722911482202137485337),(1195,62127373238289),(1197,1288079527045734425),(1199,188567989174286),(1200,576510785586020378),(1201,846818090371742449085144326166),(1202,73450877460088965743984778),(1203,52594213549826886513385518),(1204,13577871061738245128272),(1205,91819019985034),(1207,76473450493254742402875596),(1208,247615514129584100224161562642),(1210,13318999627365622546498),(1211,544983389170769934),(1212,8590147601),(1213,1085489567664750638),(1214,673487741355767225429839192078),(1216,6420011921040094904337),(1217,70374582853646),(1218,7785309691966885576721),(1219,1085498367650955409),(1220,157234122432529),(1223,14020102025498824941675),(1225,76171477315286115515269330),(1226,576517382991380494),(1227,9335151511563212128460),(1228,12619077197077225750535),(1229,8966189606292300816586),(1230,1094504467595583690),(1231,183632065593358),(1232,1071983720075436198),(1233,2028448957264014187361744988528646),(1234,8929066404872709161106),(1235,1139543212648243401),(1237,133056679338189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2484265,get4 s2484265 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2484265 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95e096862b0cf1 0x112c23f84df0a15 0x6ec3a1848689e7 0xc4c44745938806) (w 0x18ae225844504a2 0x184630881c710d1 0x1acc22b83f707bd 0x3043f4825304ba)) (q (w 0x19741e1864100d6 0xdf444086ad1356 0x1aec1a28841011e 0xccc28a85130d6e) (w 0x1aa407589568d27 0x8bc33c86410d6e 0x9fc096812f0b26 0xd141a1808f0b0e))) (q (q (w 0x1a4c35e837f075a 0x24ba2c9c013012a 0x18ae1bf808f0c56 0x269c44789850d59) (w 0x4bc320862b0496 0x164c35d85170d6e 0x1a4c35e837f075a 0x16722c9c0950026)) (q (w 0x1ada2cec8410686 0x167435d862b0a2e 0xdfc2c98279011e 0x25400986930d7a) (w 0x152c3e085008b27 0x121c05f8431024a 0x12ac109823d0d4e 0x197403584e709da)))) (q (q (q (w 0x1aec200812f0c82 0x94428a85130d6e 0xdfc1bd837d0d7a 0x4c1d483af06ce) (w 0x1d1a2cec593012a 0x1a4e060862b84ba 0x197403586ad12f6 0x145435b82e30c82)) (q (w 0x167416480130d7a 0x1aa610b84ec8d4f 0x4bc13d85a105c9 0x157e2af837f0756) (w 0x16742af823909d9 0x254353837f0756 0x235c1c1455f8b26 0x215c16d82df097a))) (q (q (w 0x164c04a86a70abe 0x1df44cf43838b3a 0x18dc173854f06be 0x1ac32e82c91302) (w 0x25428986bd06fe 0x145c35b82e30c82 0x4c1c186bb0b3a 0x2c443b40958d5a)) (q (w 0x1aca1c1c5150d7a 0x80c22383c3040e 0x21041cd840308fe 0x1d7c1c186b70686) (w 0x1ae4178832d0b82 0x3041998345011e 0x25428786ad0cba 0x13cc35e44478026))))) (q (q (q (q (w 0x1d7c1c186b7088e 0x304178832d0b82 0x2104047865d0d72 0xe6c1ca8333068a) (w 0x254009850f0d5a 0x111e0b1823e8707 0x9f4047892f08f6 0x11fe0dd848488f7)) (q (w 0x145c35e86b708f6 0xe6c1c186bb0a26 0x143c0098395073a 0xe0e04a8901012a) (w 0x1ac34983ff0d65 0x4bc32e864105a6 0x57c11f447b8d5a 0xe0c354847b042e))) (q (q (w 0x13ce035869288f7 0xb2417186410cba 0x157e1fb86b30762 0x157c09688dd04ad) (w 0xfdc20080910d72 0x1ab423d86b70706 0x95e04a83930d5e 0x85c275831d0981)) (q (w 0xfdc20082570122 0x1adc1c186bd0d52 0x172c2e8425788f6 0xf4c2f285a911b2) (w 0xbc435a8285076a 0x24412e86b90bda 0xfac1fb84010d66 0x95c1c986af0d5a)))) (q (q (q (w 0x2541c1847b0d6e 0x12f442b84f68123 0x95c04884e709da 0x254287847b0d6e) (w 0x11f422340918706 0xfe435942578762 0xcf4076808f0f8e 0x190433c86b90182)) (q (w 0x4bc09689670cba 0x1abc35685170d6e 0x4c04886bb0726 0x10143ca43f7812a) (w 0x1af41c183f704ae 0x1aec28b86b70a26 0x245a12bc0130122 0xa141c183b10162))) (q (q (w 0x95c44c88b70d6a 0x1adc28986bd0a1e 0x1aec1c986af0a2e 0x2c604a80130122) (w 0x143c058839f08fd 0x24435d85170d6e 0x2c612b80950026 0x1de44c3885f0cf1)) (q (w 0x2c41b38397071e 0x1adc1c986af04ae 0x1aec28985170d7a 0x4c04a850f0122) (w 0x24618d84c08027 0xeec1e9409589d2 0x12cc258843e8163 0xe0e078835284af)))))) (q (q (q (q (q (w 0x197a1fbc3bd1175 0x8aa1fcc6d1067a 0xef4217447b8302 0x11fe1f8843e88fb) (w 0x13de07a80f90a3d 0x157e1c6838904a1 0x12822c9c2a90885 0x197a2cec31b0626)) (q (w 0xef42ce45a18182 0x189417887da8ba3 0xd8c056835e8bcb 0x17b606087e6815b) (w 0x80e1a182031081 0x79612e81e5039d 0x10bc21482b1052d 0x18de229899a8c4b))) (q (q (w 0x46232ec14b033d 0x3b4091405d80ba 0x19e609d81988233 0x1242349c4c11091) (w 0x1ee433c45df8bbe 0x1a9e18c83608cf3 0x159a2b8c5710331 0x9422b3c83502ea)) (q (w 0x3a353c83d0d4e 0xc541a646af814e 0x26921a6c36506c6 0x116428846b382fe) (w 0x1aee0a982048d6b 0x7e235ec787043d 0x14a609f88170a52 0x5140ac81e10401)))) (q (q (q (w 0x1d0e0d58644828b 0x12523a6c1c70929 0x141c26047879026 0xd8c15c842c8f5b) (w 0x841f447db851e 0xb241f747e7803e 0x1fa60e0821a87df 0x205e02980551019)) (q (w 0x3bc427c0b30221 0xd6c111842c81df 0x143c1b1435b8a16 0xd74288485f885e) (w 0x89442f435d8836 0xd6c1ae82230a12 0x1284057861503b6 0x21242ce84b70946))) (q (q (w 0xac4217435b896e 0xb4c488435d8852 0x1852434c64510bf 0x1852444c59d051e) (w 0x224e2ce85110726 0xd8a44ac25d0589 0x9f4128861506fa 0xb4c23948998b3a)) (q (w 0x1ed63da819a9147 0x2224449850f1131 0x76c2ce82510452 0x128c25080af04fa) (w 0x222603b87f68453 0x4fc3db4893817e 0x143c3ed86148f6f 0x167413e825106ba))))) (q (q (q (q (w 0x2266067832c8fb7 0x128c057822503b5 0x8a625082290fb6 0x8a43edc21709d1) (w 0x1b84075868a8453 0x8a611488489153 0x22be391825d058d 0x5ee0bd851f0ac9)) (q (w 0x25aa2b2c5d50585 0x11e0d0819f008e 0x175625189290985 0x114245bc459033d) (w 0x235e2408485056a 0xf8246dc9a104c9 0x5640cf48dd877a 0x5640ce48e182ba))) (q (q (w 0x214425148f382ba 0x1212481c5111203 0x117c288490d90ae 0x245e2228480921f) (w 0xb0a490c2850581 0x11743124925850a 0x24c622d83e6924f 0x24de32b84ad0ca5)) (q (w 0x24e622a8457077d 0x17a4a0c3b50d91 0xade044808b056e 0x250e143828110c9) (w 0x2542493c181124d 0x9341c849458956 0x85c11f43918496 0x11640c088d69293)))) (q (q (q (w 0xb841284951916e 0x8c0d142dd85ba 0x1abc2878953803a 0x13a24acc20503fe) (w 0xc6c3e5495d82b6 0x6224b3c95d0982 0x23844b5c1a30092 0x11b24b6c15d02b2)) (q (w 0xa14319497387da 0x25ee1c9888e8c67 0xea2027c04f0211 0x143c486497f90ae) (w 0x9643c8498192fe 0x2616142835484b3 0xd823cbc1690f2d 0x177c1e941038206))) (q (q (w 0x145421988ea8bbf 0x9f413a874a91d7 0xf840af81a284eb 0x9940058302930f) (w 0x26363c281989317 0x7fa4c8c02d0f21 0x1d54453499b8426 0xcf43304755876a)) (q (w 0x84411f499f8dca 0x7824d4c1af134f 0x14424d5c49d015e 0x93c17249ad88ba) (w 0xa1439849af849a 0x126024819e9363 0x8140ff80a703c1 0x12602481a283c3))))))) (q (q (q (q (q (q (w 0x26ce0af815b0345 0x6624dac40311ad 0x52c1df49b7879e 0x26ee075867a9373) (w 0x1b0a4dec3810ef5 0xc743d645a18b42 0x1f3e22e87ce8f5b 0x20d22fcc4570bf1)) (q (w 0x144c40c48358a2a 0x20ce28a88329033 0x245a32ec45f0cb9 0x91417c491788aa) (w 0x80e22a820285f3 0x1d620bdc13302f5 0x144c44147598a2e 0x10fe1e4843e9107))) (q (q (w 0x95a23fc3c708fd 0xd0c35542578792 0x133628b84cc8793 0x18da355c3931075) (w 0x34359463788b6 0xabe22d82ae8d67 0xf221fbc45b07ed 0x14542b343c98726)) (q (w 0x2400581088acf 0x26fe176834a9077 0x9e3a583bd004d 0x67a3a5c3b507a9) (w 0x210448549c192d6 0x270e12e83d69217 0x1ca20f2c28503c9 0x7410249c584ba)))) (q (q (q (w 0x27260268046938f 0x272e39483ed0e79 0x93c18a82e50751 0x1440c249cd849a) (w 0x616214842700a3 0x1463ea80511339 0xfca4cec0670109 0xd7422943f3926a)) (q (w 0xfb439749358852 0x236c1f449cf8e42 0x1c04256870491b7 0x274e142841693a3) (w 0x30a4eac393121d 0xd8a4ebc11f050a 0x7542ea49d98726 0x27761d3848693b7))) (q (q (w 0x10fa4efc2f10921 0xc5c26049e185ae 0x2796169865293c7 0x1c4221ac4350b19) (w 0x1b424f3c68f06e2 0x30430d49e9895a 0xfe61fc86c293d7 0x205a4f6c3b511cd)) (q (w 0x44c08880b3016a 0x3a4073800693df 0xf4029811293e3 0x27d6293883493e7) (w 0x8aa422c8450855 0x8c10049f7814a 0x186a4fcc1d5031a 0x7c4e349fb867a))))) (q (q (q (q (w 0x13060ea84c0938f 0x13f2474c51311d1 0x172c3108353128a 0x15424a2c7630a5a) (w 0x27fe20189fd812a 0x1ea500c1af0cb9 0x414023404b8096 0x13a404884ec808f)) (q (w 0x41610b83ff0123 0x135a500c1811401 0x144c21f847f0672 0x1eb41d184ee887f) (w 0x280e0e381f488ff 0x67a502c06b0ec1 0x281e0dd84590292 0x1db4504c0eb0d05))) (q (q (w 0x12dc2744a0b8246 0x1b640f286d6941b 0x79636f86e30dba 0x1c224bac97507e9) (w 0x3ec5044a0f876a 0x13b428289dc9413 0x6ec201894909d2 0x139c1d0850a93bb)) (q (w 0x284425e88569423 0x10043174a11890e 0x277411b8a1109c2 0x260411e83b089c3) (w 0x139c25e850310ae 0x2774270844b1082 0x1e5411c83b0847b 0x210411e840108f2)))) (q (q (q (w 0x8f64ee84e10896 0x100609d8169033d 0x1992270c4590025 0x8824c0c0cf017e) (w 0x1b2a2bbc1f50aee 0x19f24eec6bf02ea 0x30436b4a1181da 0x26042d04a138cc2)) (q (w 0x285649286ca8b43 0x1a450bc13f0ad9 0x198432286dd017e 0x65c3c282c29433) (w 0x1b4409f87268f0b 0x287628a88a69437 0x97450fc077058d 0x288e06781f69443))) (q (q (w 0x1aa2512c0eb0595 0x1dc2b64a2787fe 0x28ae03b81249453 0x1d32037c06f0a3d) (w 0xa14390474d85e2 0x28b616282c304ba 0x61a517c1d50949 0x221a518c8510846)) (q (w 0x1eba519c51505a6 0x48a3d7c6c30b42 0x1d5c26c4a3580d2 0x3fe07f800e946f) (w 0x128251cc7bf0825 0x1f9c46d4a3b815e 0x3de07b851a8fcf 0x28f607d85a10af5)))))) (q (q (q (q (q (w 0x1a0251fc0b90fed 0x28e450e4a4181d6 0xe2416e4a398866 0x4821c4c3af0756) (w 0x12ac4c74a438b42 0x12a44948302948b 0x292609d81f8948f 0x4ec525c5a103ed)) (q (w 0x293e2d08748949b 0x2582528c5850f86 0x1bf428a82e7050a 0x214422e86ff0952) (w 0x258607d851108b2 0x1bfc0db8a4d033d 0x87c0b48a3d0a2a 0x152c2a6878b0a4a))) (q (q (w 0x143c07d86c3149e 0x1bf2526c6f712c2 0x117448086ff148a 0x4b43bd4a4588b2) (w 0x3ac3408a4f8702 0x29142884a5381ca 0x1bfa522c8a50f82 0x291652285150d6a)) (q (w 0x1ac52ac5a10fed 0x25ac32e4a578c8e 0x291252cc14b12d7 0x1b5c5268a458726) (w 0x87c20081f6949b 0x152c2a6878b0a4a 0xe7420184ec8803 0x1c0c37f81b7047e)))) (q (q (q (w 0x258451e85130a2a 0x82436b8a450dee 0x4b44a44961949a 0x2916528821c947b) (w 0x8742c287c31485 0x1bdc07d8a449487 0x672522c6c3038e 0x294c5214a4d8276)) (q (w 0x1c043618a45038e 0x25864b086d71487 0x87c522c78d024d 0x3ec52986f694a3) (w 0x296e065851a94a7 0x168452981510241 0x5464b081bf0dae 0x1b0c4b0c5a103e9))) (q (q (w 0x2046255881094bb 0x22b252fc3330761 0x215c2414a6190f6 0xbe2531c4bb0a0a) (w 0x3bc1c182a5016e 0x150c3eb81130222 0xa9617183b081df 0x240a1c1c39306c1)) (q (w 0x245c4b64903896e 0x62248bc16308b2 0x22dc0248a63104a 0xb244b4482588b2) (w 0xccc25583a90a16 0x145c1f684dd09b2 0x7dc09d88250dfe 0x186429285270df6))))) (q (q (q (q (w 0x1c042a6854f121e 0x1b5c07587af0596 0x83411986810b42 0x6bc0a887050cca) (w 0x3ba26ec6c30e06 0x16842a5889f0f5e 0xd9c36186f90596 0x1b0c332820d0cca)) (q (w 0x1e5413386810e06 0x1b5c1bf886b0dee 0x13740a88705071e 0x1376075897881df) (w 0x168410684011449 0x1b0c11986810cca 0x1ebe28b89788803 0x1b5c0d78a530801))) (q (q (w 0x143c38181510e0a 0x214451d40ef81de 0x12dc481851103b6 0x1b0c36b882b0e02) (w 0x10060a8870501de 0x10042c287c31449 0x28f434080eb0d86 0x1b5c07781af0cca)) (q (w 0x20963c5882a8803 0x28942ae854b0e02 0x85c3328401073a 0x1a0407586c31292) (w 0x1c1407781af147a 0x492077c6d702a2 0xe4c37b40cb8196 0x12e422b890c82a3)))) (q (q (q (w 0x100637d86ff0fc6 0xf541ec826b07e9 0x1fe415c825084d7 0x6f432344b98906) (w 0x66c0f881268fc7 0x3ce07980f690d7 0x144c36b8a531185 0x1fd207bc7050e06)) (q (w 0x1cc0e247f58a26 0x1be4374857f0fea 0x5cc52986c30d2e 0x296a3fac51302d6) (w 0x1fd407b40c7818e 0x3bc38286ad0e06 0x4fc20040f78dae 0x1fd60cb819b034e))) (q (q (w 0x1e6c452851500ee 0x21aa44fc5830f16 0x1d8c28687c30f72 0x1f0c2d0812690d7) (w 0x1fd44b4c56f1207 0x1dc361886b0a2a 0x294c361889f0442 0x1fd61be88408443)) (q (w 0x9aa435c9030ec5 0x148c2ed85ef0776 0x1be40cc81a70802 0x100626284890d2e) (w 0x5ac0b9813d0389 0x1d7c0638126913f 0x1ba420085e70a5e 0x145444f86970df2)))))))) (q (q (q (q (q (q (q (w 0x1be437481c110d6 0x5cc52986c30d2e 0x1612200c17502d6 0x21ae529821d1206) (w 0x294c43589690801 0x1b5c38280f70442 0x1ab403b80ef0d5a 0x71c43540f781de)) (q (w 0x1ab436180770e02 0x3de07786d701ee 0x8860cc88c703ed 0x2102200c841075d) (w 0xe361d683af071a 0xf82435c3bd06b5 0x116c1de84a31022 0x87c1198a409023))) (q (q (w 0x1a5c37c86e9113e 0x1f6e1ff87da918f 0x76a037c07300dd 0x11542414903815e) (w 0x15f42864969888a 0x246e171891a9477 0x15a43c58a53043d 0x87c08d81f6947b)) (q (w 0x2294286878b0afa 0x25a449688568237 0x1d5c4084a5b888a 0x1c0409d813f0df6) (w 0x20462be8a4a8eaf 0x1d5e36187570a1a 0x1bf2525c1bb14b5 0x1b0c0e381bf0eae)))) (q (q (q (w 0x28f408d819a8eaf 0x1e2c463411b82ea 0x1b0c3ab811b114a 0x28f403b819a8237) (w 0xc6425c475782ea 0x294c03b8a508633 0x1bf40ba875703e2 0x46c28b86ff1496)) (q (w 0x46e36181c70e02 0x7c628688110d85 0x49a08dc11b0e05 0x209c08d41278eca) (w 0x3bc35686c30dae 0x258208dc70301ee 0x16062c084b98a4a 0x15da3abca3b14b9))) (q (q (w 0x5d43618a530b42 0x145c37f8a4b0dfa 0x1b0c36b88270eae 0x1c0c07b80ef0d5a) (w 0x160441540ef8236 0x209c361870114a6 0x1b5c381811b01de 0x1e541d540ef8d86)) (q (w 0x128418081da8237 0xffc1df87d30c2a 0xd141a1862f0892 0x85c2ae8a0d1082) (w 0x3be07780f7096e 0x3de49883c307c9 0x3be36b80ef1485 0x236a2bbc767032d))))) (q (q (q (q (w 0x254c3574581877a 0x54c35d81ff0092 0x20461da8a388eaf 0x245a3b5c76b0439) (w 0x1244ac48c78366 0x245e0af8a0c8093 0x105a4a9c3ed0eb9 0x25661da88a5105e)) (q (w 0x2124b0c0770ed9 0x10141284a39805a 0x20b6142882c9477 0xeaa51ec14703c1) (w 0xb843ca4a439082 0x5d435e877094a7 0x23d647a81d08d7b 0xf9a52dc06b0b65))) (q (q (w 0x1d9c0cd4a5d84a6 0x9141984767824a 0x68c0094a638482 0x18409d819314cb) (w 0x26c47a4193834e 0x16dc45f409b826a 0x97440e48f5819e 0x299e20384ec903b)) (q (w 0x152a534c49b07c1 0x1e1e08c82f10f0e 0x13aa535c3ff07cd 0x30451547ad8f5a) (w 0x29be4f8841e94db 0x1cba538c0690ca9 0x1c32539c735088a 0x81253ac68b01da)))) (q (q (q (w 0x1d7c08c46798cf2 0x13b253cc50d14ef 0x263444a4a7b8412 0x2e433c498d827e) (w 0x15fa33cc7f70a1a 0x53c0f04a7d837e 0x1bdc06786c494ff 0x163607a858c9503)) (q (w 0x3fa541c14f0319 0x3ec35f40ff8202 0x2a1625e84ea8203 0x24fa40ac8150e5d) (w 0x7e2543c2410486 0x16b416c4807900e 0x4ec46d42d98b16 0x1f9e28787e68b5b))) (q (q (w 0x270a312c50f0c49 0x97434348db827e 0x1a6437587909513 0x1bbc3c84a8b8e0e) (w 0x128a3c8c69f0e32 0x13a2546c4a11206 0x5d44844a8f8936 0x3e414583569213)) (q (w 0x2a4609f874a8517 0x1732549c0eb0245 0xa1417b4a7794ee 0x2a5607587fc85ef) (w 0x2a5e37081750e55 0x152a3a1c7430dc1 0x1b43234825904a 0x1914075863c9533)))))) (q (q (q (q (q (w 0x2a7645481ab1537 0x1fda520ca410dad 0x2a863238a9f80d2 0x1c8a551c0eb0af5) (w 0x3ec3724aa584ba 0x1dc33c4aa78e22 0x1d7c29d80d68cf3 0x14ee536867481af)) (q (w 0x482554c0690249 0x2aa2555c5cd0ebe 0x1a431d4aa98182 0x191a556c12310ee) (w 0x6344fe4aaf946a 0x636108815702be 0x1e0229dc53b0e09 0x274427e47818422))) (q (q (w 0x2612558c7050e06 0x258a559c12310f6 0x258e3c9857b0f4e 0x76443c842312c9) (w 0x3440068599014a 0x7544fc85110402 0x195c03484da8847 0x11140c249658e26)) (q (w 0x2a3a55ac3c108aa 0x3ec3894a8f87b6 0xf741df4ab78dce 0x804437821313b6) (w 0x2e444443dd83aa 0x2ae610989fc93b7 0x2aee37381750e61 0x8124ffc21113fd)))) (q (q (q (w 0x12dc4ae49db93b6 0x6ec1fd88d6957b 0x2b065208aae957f 0x19f4561c0ed0db1) (w 0x2b1e2188844958b 0x180e0d586031145 0x2b2645887490d05 0x65a1f0c15f07c1)) (q (w 0x20b434447778eee 0x1b43294acb8d06 0x11f622d847c959b 0x1d5a013c45b004d) (w 0x145c4b9475788be 0x126287804892e7 0xfca4ffc23d13fd 0xc4c4e643f3878e))) (q (q (w 0x227e09a889e939b 0xaaa0e2c1350389 0x145444342ab8976 0xc54127861c910f) (w 0x269a30ec801060a 0x12c44f04acf8372 0x135c23684730966 0x15d4037812488db)) (q (w 0x78c10081cd0172 0x16d424982f5037e 0x1ffc286875f03d6 0x19d2037c2090f26) (w 0x24dc25680691306 0x19bc5548650839b 0x15d6034898288e7 0x19b249bc63d0cb2))))) (q (q (q (q (w 0x14ea4c1c64f0aea 0x7342398983131e 0x14b428686210ebe 0x19342ba866a8a77) (w 0x11cc3ac88fd131f 0x14ec28681cd0ebe 0x194c2ba867088e7 0x20a239c4730a77)) (q (w 0x2f405d820f102e 0x2a84441853501aa 0x1bfc03481ab0a5a 0x1ba434087010c8e) (w 0x199438286970df2 0x15d4381447388e6 0x11cc2bac6550ce6 0x6fc115899e88e7))) (q (q (w 0x12540b480e501d6 0x1ffc1928197155a 0x1e4c3fb879b0ebe 0x1a40d588a70a1a) (w 0x19d4337863b095a 0xc9619e86590ce2 0x2f416a8a6f155d 0x143455080d70ebe)) (q (w 0xcfc1a080690356 0x1ba434086470dfe 0xc9433286970df2 0x1ba06bc57508e6) (w 0x16d42498245026a 0x263a037c7930ffe 0x60c4c183b50f12 0x24dc55680eb00de)))) (q (q (q (w 0x14340e6875f0ea2 0x23a2037c53b01ae 0x1f0c2b0841f06ea 0x198c19c83350ec6) (w 0x18ec034865b0cd2 0x19643388675067a 0x2032037c06f067a 0x20c55781a901d2)) (q (w 0x35429c87c3102e 0x1d8c10780bd0176 0x1be434b88830fee 0x20e32380690dd2) (w 0x27c420f83751561 0x188419f8341155e 0x14b404180bd0f86 0x191c03487f70ec6))) (q (q (w 0x1be437486810e02 0x1bc33287050d2e 0x1be096812f0aea 0x258a041c2110845) (w 0x19243228a2f0b76 0x494196806905ce 0x3563b188d90f86 0x284c0ea82390401)) (q (w 0xcf431d40d78172 0x49406a80690caa 0x2ab407680eb01ae 0x4bc3b189370f86) (w 0x2b0206ac06f025a 0x63c3b187c30106 0x4bc096806f01aa 0x2a7c322406f845e))))))) (q (q (q (q (q (q (w 0x2ab449b80eb1426 0x20e3b187c31582 0x1be096812f00de 0x22c206ac2130845) (w 0xd9c46a40d78182 0x27f40ad89da839b 0x812192c06f0426 0x8bc192434192ce)) (q (w 0xc96097812d0106 0x20a1bac77d1129 0xc9406a812f025a 0x193a037c18f00de) (w 0x20e0ba8a970356 0xb941d785dd068d 0x267c36b40d590ba 0x108e1bd8856864b))) (q (q (w 0x462239c8770ce1 0x194c387868d00d2 0x8fc0ab81e0892b 0xeb43ad85868a73) (w 0x1586536866e8a77 0x19d437380d70d21 0x84453f45758e0a 0x24de0af8ab8901b)) (q (w 0x282a4b1c25d0e11 0x22524c1c7630f86 0xb4c2b3498f85a6 0x276e53186e88acf) (w 0x269c0d382370cf1 0x1dc162406f80de 0x1bf419e866c8cf3 0x27860c78460934f)))) (q (q (q (w 0x4a4fec37f0759 0x271c0684a2f835e 0x8140e98223033a 0x4c0a381e103fe) (w 0x298e108806f145e 0x3a4afc0ed12bd 0xcf43354a6f83a6 0x22a443b4a7f8df6)) (q (w 0x2a8a54fc6ff0cde 0x19cc372868f0182 0xc9c4734aa18e06 0x196433888b1076a) (w 0x137432c4327867a 0x50a551c33d0c76 0x2ab637f866f1152 0x4a558c7570025))) (q (q (w 0x17b2560c06f0d6a 0x195c33a89c500d6 0x19d419e8ad18e0a 0x11742144ad38e0a) (w 0x2b5603780128853 0x175256bc90f0025 0x14440ea801310a2 0x23ac0e6883295b3)) (q (w 0x35c34341cd8666 0x2b6e37d86dd0cd6 0x19cc37280d70d1d 0xb5c1a54add8e06) (w 0x2b7e03e88ea85af 0x23ac236807d0249 0x2b8636f86451426 0x18f43448adf08d9))))) (q (q (q (q (w 0x180406080d70fee 0x1d8c3e1852d0c2e 0x11b403e812295bf 0x1bf43238a4111d6) (w 0x14b430b860115be 0x25ca236c7630f86 0x10cc475812300fa 0x18ec32c866d01d6)) (q (w 0x185c3008ae108da 0x1cfc3b187c30a5a 0x1e4c41b83ed0e82 0x1f40e689a680fb) (w 0x2a7c2ba8add07da 0x1f0c096812f15b6 0x26b429687630c42 0x298c0378ad90026))) (q (q (w 0x1f60378013121e 0x4c03e81af047d 0x4a037c21100de 0x2b04037407d9352) (w 0x1c8c0d5864c80df 0x11b607689d6839b 0x1d7c45880eb0ed5 0x22c22bac50d0a56)) (q (w 0x4b4345473f8ed6 0x1a2c454873e8e83 0x1b84286852b0ebe 0x12c41b984f88e7f) (w 0xb5616a82d68963 0x1ac32b42d78272 0x22a449d865089f3 0x6ac2b3476b825e)))) (q (q (q (w 0x275e075821c8acf 0x1c4a531c0690eed 0x1a42b34ad985ee 0x1b8c54a872c8acf) (w 0xdc440c4a958d1a 0x2b860df85d495bf 0x3ec2a5878b0ff9 0x2b960a381fe95c7)) (q (w 0x1ba573c2111479 0x28f456a406f845e 0x18a456d4a3d80de 0x25e2574ca9f15ba) (w 0xc9c575c6471482 0x2b6c5748325134e 0x4b40978a9f15ba 0x1f0c41b8a3d0412))) (q (q (w 0x26b403787630f26 0x257c4fd432795aa 0x974255848a92bf 0x23645508adb0eb2) (w 0x2ab457587630f86 0x26b4097812d077e 0xc9e0378ad5064e 0x2bac1928aa31541)) (q (w 0x1bc096812f064e 0x1952037cad51352 0x4b43b5432780d6 0x1be560806e8917) (w 0x2b523accae312c1 0x19ba037c06f121e 0x1ec4437476b8182 0x75c0f447b183aa)))))) (q (q (q (q (q (w 0xcbc12e872483d3 0x2324128486f8c36 0x75c2cc84a89193 0x28f62cc814492c3) (w 0x202a550c3b513a5 0x11243174aa3853a 0x2584068462f8496 0x235619988d492c3)) (q (w 0x2ab612782b10b0d 0x41e148810706c5 0x223a3cec1ab0f39 0x2642560c24f05fa) (w 0x2d606f80e1016a 0x264636587fd0d7d 0x2b0256ac4b71109 0x144c39b4add9072))) (q (q (w 0x145439a4ae38a2e 0x1ac3244ae98a26 0xd4a575c8cf0fee 0x21ee3a4887b01f6) (w 0x233a576c0bf1265 0x1e345054aef817e 0x2bc650480770ffa 0x1ed2579c1bb1291)) (q (w 0xb841d747b5827e 0x2bde05f867a95eb 0x212e10b884b1291 0x1cf257cc45d0025) (w 0x6bc4a44ae395c6 0x2bf6219882c95f7 0x48257fc2851135 0x11544644b018f46)))) (q (q (q (w 0x1cbc28b872a9193 0x1c4428b870c9607 0x2c1e05f8766960b 0x1c8a57ac12f15e9) (w 0x202a584c7270a2e 0x1952269c4d309a2 0xefa585c51705a6 0x2bdc32c4b0d8fb6)) (q (w 0x29de53b889c95ef 0xb2a571cae915c5 0x1a3c3688b0f81da 0x2aac1a94b118ce6) (w 0x1cac53a88529557 0xc7a589c06b10a7 0x61a58ac4330a2a 0x52c535405980b2))) (q (q (w 0x5641f3418788be 0x2c5e05f8a2a94d7 0x3a58cc6cd0cde 0x1ac3224b1b82fe) (w 0x2c7e3d18a2a963b 0x2c86366885f0c85 0xd4248bc15d122d 0x28aa2b2c2850aca)) (q (w 0x19c4324b238a92 0x126416382cd00c6 0x1eaa031c25d050a 0x68400940678182) (w 0x1aa620186a88933 0x8f42018217012a 0x85c20184e8812b 0x2c9e3af8a6c964b))))) (q (q (q (q (w 0x235a50cca190d7d 0x137c1a285530376 0x2432594c457164a 0x25843d84b2b8376) (w 0xce019816702aa 0x18e20aac0770bd9 0x1a1c4a38709059e 0x152c3eb825d0e42)) (q (w 0x21643364639824a 0x18e40aa86590cce 0xcc4fc82cf0b42 0x12740dd8235090e) (w 0x5565688077077e 0xcb405c83dd0b41 0x394091854d0f4e 0x8d42658a4706c6))) (q (q (w 0x116428784870562 0x55425481bb05ce 0x1dc22c850f077e 0xd2c01680dc82ab) (w 0x4e431683730166 0x150410581a90a02 0x2c7c51487670f82 0x49409f854b0a9a)) (q (w 0x27e421885a10d86 0x8d401984870022 0x199432386810376 0x1ba437c86fd0df6) (w 0x1dc56881550d2e 0xefc2558881025a 0xa7422c808f0a1e 0x143c42b8841116a)))) (q (q (q (w 0x154c1998b291656 0x2c9427184df068a 0x1aa459284df0406 0x4ec53240339196) (w 0x22541eb806100ee 0x974164877d0ea6 0xce0198094811f 0x121a04ac7a90661)) (q (w 0xcc20aac15d112e 0x1f6433e42cf84ba 0x2bca1eec6d90dbe 0xce01986a90746) (w 0xea2061c0c30249 0x2234343449d9072 0x11e446044cb8dba 0x132c335447985b6))) (q (q (w 0x138e1ce84ea8997 0x8d2101c20309dd 0x56c45b44ef825a 0xa1451686fc8a03) (w 0x1c2444a86f68aa7 0x1aa63d683a88c73 0x1ea609087491421 0x28923d6c88b0241)) (q (w 0xbc425a47d9904a 0xbc453b44b590fe 0x1454386868b0dfe 0xccc40985ae90b3) (w 0x46426d83b50a96 0x1c14394873105e2 0x24d438986910cea 0x85c0ad81050782))))))))) (q (q (q (q (q (q (q (q (w 0x6840308859033e 0x11c42189a48b5f 0x16bc1c9815b08fe 0x67c019812d042e) (w 0x12d437f447f845e 0x1454386868b0d9a 0x10dc0f38258896b 0x125c198836f061e)) (q (w 0xed41a984130922 0x1f5c41788130f4e 0x4142a5854d0e52 0x1cc417880ed12b6) (w 0x1a4433a87050e6e 0x1a9437a871f0e26 0x8bc48985a1096a 0x4b423f81690302))) (q (q (w 0x8bc39d41e78066 0xcc0f387330a2a 0x2794035862a83cf 0x194c38087330e4a) (w 0xc3e117870484b3 0x195a21bc06b131d 0x14540978437045e 0x1ca223fc54f0efa)) (q (w 0x228432b4497845e 0x1454187849708fe 0x8bc09785a108be 0x20dc2cb447f83ce) (w 0x153416682d1066e 0x97409287470bda 0x1bfc391806b076a 0x1c64395866f0ca2)))) (q (q (q (w 0x117412c847f0dde 0x4bc26281e708be 0xd920f3c5a10066 0x12a4386891d10ea) (w 0x22bc173806304fe 0xb443d3877d0662 0x4943a3854d0a9e 0x1bfc391806b04ba)) (q (w 0x1a7c38c872b0ca2 0x10dc32b40638b42 0xcc417384a1096e 0x15342a787a70efa) (w 0x2284394825d0a2a 0x145411786570e0a 0x214422f845d00c6 0xcc097812d0a1e))) (q (q (w 0x11f2031c1e70b42 0x1cc413f89c50302 0x3b417b89571222 0x195c382871305a6) (w 0x67a23fc7370d22 0x125e0c082390f96 0x1a2c3288b130e19 0x125c23f84b58a2a)) (q (w 0x14441c9839d15aa 0x4bc09681e700c6 0x2ac2031c23b0066 0x22820f3c1a70356) (w 0x94132447f8172 0x8540c383450d76 0x8bc0c641878b46 0x1d7c23f8204892f))))) (q (q (q (q (w 0x228c2b886070276 0xc641d7447f80ee 0x15de2bb81248ae3 0x34068459780d2) (w 0x227c0fb45a38012 0x181e28484868b5f 0x2112315c89f0331 0x344e44843856a)) (q (w 0x11740c0882890eb 0x1d160d587449053 0x263a451c0bf0ce1 0x74c4fb48b78fbe) (w 0x3b42fd89469197 0x1eec0e745fb80d6 0x25408f41cf912a 0x23d607588f4923b))) (q (q (w 0xb6c4644947838e 0x5a464c24b049e 0x94c33c40179476 0x1c8c1ff88fe92c3) (w 0x92c142860b076a 0x10c4227872b0786 0x113e37f873305e2 0x94c24885ff0661)) (q (w 0x143c47b83e70766 0x1d322ffc4ed02b2 0xe2c00b46118c22 0x277c39c49c9870e) (w 0x12ac46084bb0766 0x1c4438189c90a16 0x20fc42b82db0726 0x1ac32849c98a1e)))) (q (q (q (w 0xecc250873293bf 0xd5c208861b05ce 0xa143eb882f0f4e 0x256c395854b0a9a) (w 0x210433784490182 0xe4c38688490666 0x113a4f2c4310dfe 0x1e9c167444f8892)) (q (w 0x22fc2ff854d0e46 0x101c2a886cd019e 0xbc422782511082 0x12ac25e84b70e66) (w 0xe4c386850f13ca 0x256c33742cf8dfe 0xecc213872a889f 0xd5c248827f050a))) (q (q (w 0x113a25ec7d71026 0x1ccc17884bd0a96 0x2282227c4ab096e 0x21fa25ec06b0fc2) (w 0x4922ffc0ed01fa 0xdfc31147e18b42 0x27de1c5860893cb 0xcaa4fcc2dd0759)) (q (w 0xf6c1df485b90b6 0xcb44a182c287b7 0x97c12a87a70efa 0x49425e854d0a9e) (w 0x1e0c08d4a1180d6 0x112c222888e8237 0x1d4c2f585948897 0x90c141860d0a7a)))))) (q (q (q (q (q (w 0x12441e384d104e2 0x9742ef885b0c16 0x3f43b64243876a 0xb2416140fd81f6) (w 0x153c1b3877d0752 0xf1e14281231566 0x1346504888b1591 0x177e56487a90db1)) (q (w 0x109e21382ad1181 0xf7e47f827307bd 0x151a305c12f047d 0x1f9c4c34547867a) (w 0x143c3f6460d8a1e 0x1e0e0dc860a8edb 0x16fa3d4c8d90661 0xb0a2dfc3930686))) (q (q (w 0xa2c2c645538aa6 0x1f5c1b6836906ae 0x229431a825f04aa 0x16d2145c2850ba6) (w 0x105a1b4c3cb078a 0xa2a1e2c133026e 0xbc42e983690482 0xa14452882f078a)) (q (w 0x18f445c86588517 0xafc1984369825e 0x13b21e2c357023e 0x8fa1e5c2050072) (w 0x11540c081b711c2 0x8fc0b184808b1b 0x60c44b81bb0ba7 0x1c0c47487008c6b)))) (q (q (q (w 0x24e423b84e70942 0x1c1411883670c6a 0xc743ca8397074a 0xace1598251062a) (w 0xc560c081b30cb9 0x121218ec84d114d 0x23da23bc3fb08ae 0x23f428783ff040e)) (q (w 0x14544664207877a 0x1c1425584e78866 0xffc10b822f09d2 0x81e07782070dfa) (w 0xd9c1b881510759 0x4bc11688330d02 0x221c1648a330c8e 0x1bf428b852d0c42))) (q (q (w 0x191c09789f88c6b 0x2b0448786ad0356 0x1a041b886f70726 0x18844198367045a) (w 0x18d437e85170a5a 0x1c1407782070e06 0x1f9e11780ee8c6b 0x201433246358c6a)) (q (w 0x8bc1de85d5037e 0x81c36186ad00ee 0x1b0c41380ef0c6a 0x1972103c2070e06) (w 0x81c0c0814b07c2 0x3bc31a83bd08b6 0x6041178934840f 0xf86287846301de))))) (q (q (q (q (w 0x20cc340837102a1 0x3bc2968621045a 0xf8437e87050a2a 0xdc44a243e18fce) (w 0x11ec07280470dee 0xf52023c1810a1e 0x1a0231ac5151156 0x126c23d804701fe)) (q (w 0x18d41f6870312ba 0x4ec1d986fb0a2a 0x143c1df8181033e 0x67c0a48159061e) (w 0xf841df8181035e 0x11e103850f01de 0x3fe35687831531 0x1ab454c851514a9))) (q (q (w 0xf862d085768293 0x1e0c0778149061d 0x77e05781de8293 0x7c231ac5a1163d) (w 0x1c1428a81490412 0x18d436147ed8fce 0xccc0a883aa8c6b 0x23a4441836706e2)) (q (w 0x4fc37d82070e02 0x252434087030fda 0x3bc11b8239045a 0x52410486ad0d86) (w 0x10720a4c7e70e0a 0x12ac246889b09c6 0x10cc41984fb06ce 0x1c0c37b80e5061e)))) (q (q (q (w 0x83458782cb03f2 0x4b433285a10d02 0x7c410481af047e 0x14943df87c30c42) (w 0x1e4c45387630a5a 0x1bf407781490d86 0x7c628a830e82a3 0x9420a8c15101de)) (q (w 0x4bc4408ac110c2 0x194105809a883b 0x1fdc0fb81f901d2 0x107432385a10596) (w 0x20cc1b383710dee 0x14b429287c30c42 0x145433287930ec6 0x8bc11687050d02))) (q (q (w 0x1bf410c86c30dd2 0x3bc0a48701008e 0x11c4d6406582a2 0xf0204dc14900ca) (w 0x60411789351402 0x524032809b08ba 0x67a032c0ef08c6 0x63c0c0845d0f8a)) (q (w 0x19409d80ef0292 0x26e28b857a80cb 0x1c1428a878314ad 0x5460778217045e) (w 0x25cc47581ad05ad 0x107437d864707da 0x12cc37b8047040e 0x12c41b3837113a2))))))) (q (q (q (q (q (q (w 0x149c310883309f6 0x54438188a70a5a 0x1c1434085150866 0x19437e822f045a) (w 0x52437486970df2 0x116446b404781de 0x235c1f58a3680cb 0x1c1428984590302)) (q (w 0x21c0254149836e 0x121446b823f0097 0x14040d08a0711c2 0x522043c1b708b2) (w 0x3bc3618087104e 0x21e3f380470dfe 0x6dc22c81811369 0x252402584848293))) (q (q (w 0x14040d089b5140e 0x21c38181b70292 0x11c37f845901de 0x85c101404b8fce) (w 0x6dc0a48501136a 0x11c37f845901de 0x12c25584ad0e06 0x12e38087e70e0a)) (q (w 0x11c37f83150781 0x12e077804b0786 0x2332043c0e5155d 0x10c438189d10a26) (w 0x11c37f85f9020a 0x5263f387050782 0x54602382e30dfd 0x1bea0cfc08713b1)))) (q (q (q (w 0x5a43da819b07c6 0xa1437e842f08f2 0xb7c159819f0dee 0x94c13f864700da) (w 0x191c03682c3058a 0x1ee43af85a902a2 0x1bfc361850d0ec6 0x52402586ad008e)) (q (w 0x1b43f141498592 0x1c0c4e884fa833f 0x10c424287050806 0x6ec37f41ad8906) (w 0x1bfc0d68203808e 0x14b43108149008e 0x2a420a4c0ef045e 0x6b638086fd1156))) (q (q (w 0x1bdc22888971559 0x143c2188411050a 0x115c37d86fd076a 0x115445387bf0e02) (w 0x81e0a480470dfe 0xfac1038203090d 0x1ab422b86fb035a 0x11c37f84550d86)) (q (w 0x1eda103c1490096 0x115c37d81a7033e 0xdfc00a8362833f 0x9fc15f82850dee) (w 0x67c24384310822 0x1d541da850f040e 0xfac380813f0dfa 0x1ab422b86fb035a))))) (q (q (q (q (w 0x1efc286875f0d86 0x11c37f8455114e 0xd3200ac1490096 0xa1437b808705be) (w 0x191c03682c304fe 0x16a400a82c902a2 0x1bf428687630ebe 0x1bfc0a4850f08aa)) (q (w 0x5602586ad008e 0x12e28980330e05 0x1bfc0778015061e 0xa1418e4015808e) (w 0xeec2c78572810f 0x7dc1ea809703a2 0x178204bc13f03e6 0x1b0c02386ff0806))) (q (q (w 0x54654c87e08293 0x20dc26c84b3012d 0x54204bc6190a4a 0x52404b854d0f06) (w 0x5424482190d86 0xfac3f387050096 0x3bc0b184030e06 0x11c37f83fb0df6)) (q (w 0x102c3ba852e812f 0x66c09280c70352 0x191c54c80e90332 0x1d4c3c183d5155e) (w 0x229c31087b90ebe 0x4fc04b852d0a1a 0x58c34087030df6 0x1be4116840307f6)))) (q (q (q (w 0x12c36186e90d2e 0x11c37f87e70e0a 0x1bea04bc3eb01de 0x31e02386ff07f6) (w 0x88c1df84030ba9 0x4c0d985010302 0x1bfc3f38015012e 0x31c1e680ef008e)) (q (w 0x31e0db8012812f 0x52636185a103f1 0x1f9c382804b0a19 0x28aa0a8c0470dfe) (w 0x4fc0a4863503de 0x5443af857d0d86 0x235c1de83de8293 0x52437d8457090a))) (q (q (w 0x543f380970406 0x1ea00ac0470dfe 0x29520a4c1a110ea 0x68403087050096) (w 0x25c032818108b2 0x1ab410180470dfe 0x563f380ef002a 0x226450184cf0e99)) (q (w 0x1e9c2e6857d019e 0x11e17885c70ffe 0x4b432189890cf5 0x20c3a1404b825e) (w 0x1b22032c1990336 0x25e36885171046 0x277a077c61b0d89 0x5840454151825e)))))) (q (q (q (q (q (w 0x194435b81b5047e 0x544030806b00ee 0xf620cfc2c902c3 0x1c8c35b83bb0282) (w 0x1f2422d845d0ab2 0xa7c17489431606 0x1f5c1638353130a 0x16f42dc877d0ea6)) (q (w 0x1a7c377832f0bca 0x5dc4e941ad8e32 0x6ce2ac851b0772 0x10541dc81770b89) (w 0x6cc3e482a90822 0xcb430d82e905e6 0x1cac35b87bf0f4e 0x116c22f85c90b8e))) (q (q (w 0x97415e872306aa 0xdfc58281ad04be 0x99c1a286ff15c6 0x67c38c869f0dde) (w 0x1f220d6c33306ce 0x186c17482f30366 0x1adc3df87a7065a 0x117c2e485c70e56)) (q (w 0xaf4391835508b6 0x1bbc12f826904ba 0x2c20f7c7190d3e 0x250c28f826f0bb2) (w 0x2c61798285050e 0xeb41c7838d15c5 0x6b63b581ac83e7 0x80e19980670cdd)))) (q (q (q (w 0xdfc41c834515c5 0xa743b581ee840f 0xd9c0d6820304a2 0x81c53a870d0666) (w 0xebc2ee81f30dfe 0x6b6164850f075a 0xdfc3868a7506a9 0x5c42c941ef86ce)) (q (w 0x1cac2fe89d30822 0xa9c1de88650696 0x257c17483550e66 0x22ec3868a750766) (w 0xcb40f783ad0726 0x1c8c3eb882f0f4e 0x97415e854b0a9a 0x494129825f04d2))) (q (q (w 0x1a7c377868b0bda 0x2b8c164819f0e32 0x1cd419e80c115d2 0x7ce3378ae30466) (w 0x113c28583951095 0xe4c3868a75059e 0x212a101c68b0d62 0xd5415e80670666)) (q (w 0x19bc4ad854b0fae 0x1a2c386837114ea 0x7cc10187370726 0xabc391426f8592) (w 0x214c2f6873304ba 0x1c3433782b910b2 0xebc10383331082 0x80c39b826f075a))))) (q (q (q (q (w 0x7cc164819f0d16 0x9c1de85be8407 0xee427a84110e56 0x1f2407c855906aa) (w 0x1c8c19682e910ca 0x1ccc3eb882f0f4e 0x97c134825d057a 0x17b426d854b0a9a)) (q (w 0x1c6434f86ef024a 0x3041c9870d033e 0x210414e83450666 0x8cc1c687371096) (w 0x19bc0f982030592 0x18920d6c1ad0dfe 0x5c422141f3877a 0x5a40f9872b0822))) (q (q (w 0xee401a80530a42 0x1c8c2ac851b0bfa 0x1f241a5825f057a 0x17b43e3882f0e66) (w 0x153c4af82e905e6 0x3044bb833d0a96 0x1bfc168893b059a 0x1bbc1c9870d14ea)) (q (w 0xd634587190d3e 0xea41bf880f0e19 0x1a7c199826d067e 0xd457182c90e32) (w 0x1944337873515d2 0x67c0d6812d025e 0xaf403386fe82e3 0x48c2a5804102e2)))) (q (q (q (w 0x1400080e900a6 0x4bc328866f0d16 0x60d6819f025a 0x39453a837f06c5) (w 0x8bc10f86e0800b 0x14091854b0f16 0x1b82002c12d04fe 0x4320b8ca51045e)) (q (w 0x2ec06e81f380fe 0x14fc2a585430166 0x5c205dc1230a92 0x5041eb40bd817a) (w 0xd40028ae28283 0x1944337873515d2 0x6b40cf812d025e 0x34c40b810c800b))) (q (q (w 0xb443e440d3841e 0x1bbc04080e3016e 0x15408640818e32 0x10543e48443016e) (w 0x1bbc22e872b05a2 0x2043bb40e38e32 0x5c406980e30d6e 0x147c28d85fd059a)) (q (w 0xea419980bb017a 0x1f5c417854103de 0x48c2a5854d0a86 0xb2438c869f0dde) (w 0xd42888ae30d16 0x1944337873515d2 0x2060cf812d025e 0x20205dc22f1151)))))))) (q (q (q (q (q (q (q (w 0x2b8c05d8001000a 0xd82000c1ad025a 0x1bfa002c35f009e 0x1b32027c45b115e) (w 0x5bc13081c515ca 0x1174391872b127e 0x6fc38c86ef08be 0x1adc0278a968103)) (q (w 0x8bc370821d0102 0x1df42a5878b0472 0x4b405d81230a9e 0x4ec26983d6809f) (w 0x20610081ff0172 0x83405f813f1601 0x1c8c15e80810d9a 0x1a7c3778a9708b6))) (q (q (w 0x134a05ec29f0e32 0x2041e986cd017e 0x1c8c39582bd081e 0x2f435b845f08ba) (w 0x8bc370821d037e 0x1c6434f86ef0472 0x1e2c345804f053e 0x153441b85410a96)) (q (w 0xd428880bb0246 0x1944337873515d2 0x67c0968ae3025e 0x2c0a027c001035a) (w 0x5cc0bc86b708ba 0x4027822f0dc2 0x2b8c57480350a22 0x1944096819f0e6a)))) (q (q (q (w 0x60d6866f025e 0xd605b830b021d 0x17b414e82690696 0xccc42080c1065a) (w 0x7bc2ab83a90dfe 0xb2438c86ef09e2 0x14c00084c50cde 0x1f5c2a1812f0ca2)) (q (w 0x48c2a687a70a96 0x67c096868b01d2 0x117c35b404f835a 0x1aac39588af02ee) (w 0xb9c08983710e1a 0xccc42080c1065a 0x150c16483a90dfe 0x1e9c029854b0082))) (q (q (w 0x48c2a7877d0a9a 0x44a020c50f01d2 0x13c39b804106ce 0x150c000866f0a1e) (w 0x194402981230a96 0x1a2c074819f025e 0x1c32020c1ad025a 0x2ee1aa80819226)) (q (w 0x3a405d83710101 0x142a040c12d0d16 0xb3c37f870d089e 0x1cdc0f7804f0726) (w 0x152c3eb80410102 0x1a2c0cf80e90246 0x10600081ad025a 0x13e13682690bd9))))) (q (q (q (q (w 0x374196807f0069 0xb341a580b7066e 0x155c37f80c1009e 0x4bc32887190dde) (w 0x1314337812d0d16 0x15042a585430002 0x67c091854d0f4e 0x30406e4081835a)) (q (w 0x2ee1d486ff0666 0x2f6060833701b9 0x34e1b980b70221 0x150c337812d0d16) (w 0x38e0cf81230a96 0xff41c988390175 0x82444e84ed0e1a 0x37406d83330646))) (q (q (w 0x146c05981f30182 0x24fc37f825f115e 0x1c6434f86ef0f92 0x1a2c09786510592) (w 0x150c020866f025a 0x15342a0854b0fae 0x67c091854f0efa 0x6b4000808101c6)) (q (w 0x20602786fe8083 0x67c04082cd0081 0x6b4337812f0ca2 0x20611c8a668083) (w 0x2ee09782cd0ca1 0x2dc05e807f0229 0x27c428c841f06e6 0x15043be82c704be)))) (q (q (q (w 0x152c2a6854f0a86 0x1bbc060804f024a 0x4bc32887190d3e 0x2ec34584c50cde) (w 0x4b4020819f0002 0x20441c4041835a 0x10602086fe809f 0xe4c1b183a3009d)) (q (w 0x6b409680e514ea 0x13e020827f0002 0x19c48e83371231 0xd2415e86ff0182) (w 0xa7c33787190dde 0xe42040c48904ce 0x2ee1a2812d15aa 0x1a2c05d884f0101))) (q (q (w 0x152c2a1866f025a 0xea41b3819f0246 0x1c8a040c3450592 0xaf41f583fd0882) (w 0xd241bf828d108e 0x1ccc1a2824d053e 0xbbc12485548177 0x1c341c8835309e2)) (q (w 0x1bbc04087330176 0xa7c262812d0e32 0x20dc2a587d70082 0x67c02781230a9a) (w 0xea41b38267035a 0x20600083450592 0xeec31b85950e45 0x15542f585d909e2)))))) (q (q (q (q (q (w 0x92429e834b0e66 0x2474395833705e2 0xaf414280c100ce 0x2041c9870d0dfe) (w 0x1c64377824b04ce 0x9fc00084c50cde 0x153441b8041053e 0x2060cf804f0246)) (q (w 0x12d405dc3930939 0x17642ca83bb0812 0x14f41a585550bd6 0x19c19983370492) (w 0x122437f87190dde 0x165205ec723098a 0x14f414685eb076a 0x19c48e833705e2))) (q (q (w 0x2f439986ff0182 0x1c6437782d1057a 0x4bc328812d0592 0xa7c00084c50cde) (w 0x48c2a688370082 0x2040d6819f009e 0x1fc06e40bd8e46 0x1fe05b80350612)) (q (w 0x1ccc22d83bd0b59 0x214c008802b0032 0x1a7c1a4886505e2 0x1bfc060868b0e32) (w 0x6405d870c8033 0xccc19b82490aaa 0x1bfc0608067123a 0x48c2a687190dde)))) (q (q (q (w 0x20405e82d1057a 0x4b409786510592 0xa7c00084c50cde 0x6b40cf804f0082) (w 0xb44069858a8033 0x150c34587190dde 0x155c0cf81230a96 0x4bc328859b0b22)) (q (w 0x4262866f025a 0x6b40278041053e 0xea41b389f28103 0x152c2a180670666) (w 0x1bfc38683930246 0x19bc1648287057a 0x64020819f009e 0x1944096868b0102))) (q (q (w 0x12200cc1ad025e 0x8bc57140418422 0x6bc020806f0093 0x13e0a388f9028e) (w 0x2b92040c28b0e19 0x2de108804f0d5e 0x2ee0d782230339 0x2dc011801d03fe)) (q (w 0x13a00ec211009e 0x1b3a00ec01d0b46 0x3ec370404f917a 0x142444b40b78e1a) (w 0x84c0c6823e817b 0x36e3c689d681a7 0x31419787a11405 0x291410e40dd867a))))) (q (q (q (q (w 0x1ccc019873881c7 0x17a074c5150a26 0x10e045808d0086 0x211422289cd0b0d) (w 0xa544ec835f009a 0xb24061404d801e 0x25dc39c405f8752 0x30402f83450117)) (q (w 0xbfc12887010ce2 0x9fc035836105ce 0x1cca046c37f015a 0x3944ab80c38306) (w 0x2b413f828f011a 0x194c1bf804d06fe 0x22e11e808a809b 0x27342c3827f00bd))) (q (q (w 0x194c060806b0116 0xdfc1d5812f0ce2 0x13202fc2e70e02 0x279429d800b025e) (w 0xdfc02f8313060a 0x57c3bc404d911e 0x1a42b6405f92d2 0x33c04a85b28117)) (q (w 0x2561188318811b 0x29bc4e381fd0ed9 0x1fec21340ad83f6 0xf040e541138a1e) (w 0x1304127829707fe 0x143c4ff80d309c6 0x75411780910726 0x734519411583f6)))) (q (q (q (w 0x1c8439487230c9a 0x19d4279870482df 0x5c616986030a2a 0x192432387870c79) (w 0x636429870c82f3 0x5e40b887370d16 0x1dc12c84ab02de 0x4b409784e30026)) (q (w 0xfa41c989ff01a6 0x2441f581150786 0x2e40ea81bf045e 0x143c537802503fa) (w 0x13aa012c0ad03f6 0x2464f183050626 0x3fc24a861b0c91 0x1fdc3af87a700d2))) (q (q (w 0x2b6009850d0f26 0x3a428a816110b1 0x1c144b2867481ff 0x4c05680ff0e76) (w 0x2b60978333074e 0x2b434989af0d51 0xd82056c12f045a 0x89420380ad1072)) (q (w 0x8bc11f8ab90122 0x271c05d89ff0172 0x29bc01281d303f6 0x9624b81d503fa) (w 0x157c4a5812b1485 0x2b615688428123 0x74c012800901a1 0x2ee1a18a84804b))))))) (q (q (q (q (w 0x3fe51587df143d 0x940ea82150681 0x12841ac8614822b 0x51c020416190e2) (w 0xa1440d4041835e 0x55c48b81e082e3 0x2e453e820082f3 0x1e2c0df85e2833f)) (q (w 0x1dc0c641cb83fe 0x2a0a0c6c7370d16 0xb4c16241cd842a 0x7be0da823e83ab) (w 0x8bc06941f3825e 0x7ee42084ec81a7 0x22c20fec1471381 0x165c32b40db81b6))) (q (q (w 0x284c04542039576 0x2aa434042078c8a 0x2b3a112c63d0cb2 0x55c11f4249825e) (w 0x81e3a1820684c3 0x99e10884ef04c1 0x8140df80b901b5 0x892134c2131336)) (q (w 0x15bc3e182259526 0x3a439d426d8332 0x4941128a1281d3 0x9be0758a62844b) (w 0x8120cfc19f0af5 0x84c012c99b004a 0xa3e1098966851b 0x232c0548a3110f1)))) (q (q (q (w 0x188a054c7b1001a 0xa56304888f062e 0x14ea14fca3b1219 0x223a153c3ab0636) (w 0x12dc25042a985ce 0xace22d88dc855f 0x2afa155c24f0555 0xe1430442cf88ae)) (q (w 0xbbe1c989fc85af 0x20a15cc2b91559 0x58c0aa40838432 0x37610680dc82ab) (w 0x254a182c0c112bd 0x11644e0430f8a2e 0x2c615e80b0862b 0x8141f280390aa1))) (q (q (w 0xe61ff814f042a 0xc5e0c0845d0341 0x18a218cc21715c5 0x11544b7431b8a2e) (w 0xcfe1c989e4863b 0x19d21a0c0fb0ff9 0x1ac046434d8a8e 0xffc1df408d84ba)) (q (w 0xd661c9897e86a7 0xd8e20a85f10335 0xdfc1c182e710b5 0x290434683b504ba) (w 0xe1607286890fe2 0xdfc12e82a910b5 0x1b7c36b86dd076a 0x2a98dc6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117024657641177169),(2,67103500542408130997485714),(3,15089733908562725388294),(9,1425454),(10,1491030),(11,1139543212648202444),(12,131950053294161),(14,131953946189999),(18,1121499123901980838),(19,1094503917638443208),(24,116561923940489),(25,2040049),(26,85836869512945915763302412),(28,136904701657271),(32,14966775983),(33,62871669684264296399380616),(34,6494024117452704669832),(35,104878779481598909382877239),(36,136355549503617),(37,1288129559791099958),(38,626470808524565250738350555250),(39,73146727214986637217415194),(40,8966180598543021457582),(44,8633859946850014077069),(46,544755278406032920444406988938),(47,139104396075216),(49,9187320821904978485377),(50,747788327911460538984306098190),(51,396364600662245401),(55,136354341511296),(62,12282232878),(63,47193273135528430833578664784008757265),(64,594277110037081025294103306327),(65,72544182901655031775617067),(67,576520133112717354),(69,216198623187353617),(70,463918595878346769),(71,128457149925582521682944087),(72,1121518366428995729),(74,1085498366912831664),(75,931005871429744064899861381174),(77,66528036995094),(80,127242468005662085500534803),(84,1094506113641406611),(86,1090000316467355818),(88,3991988576412136402296774249344133480021508102),(90,25577393810344079191474197003519500690074068238353),(91,1080983769819512859),(93,139104932765880),(94,15906717917),(97,1090000317339025520),(99,16174686254),(101,157233853874183),(105,136901748514976),(106,9150666046529720287376),(107,1288077326143430681),(109,32438948700182),(110,36574249186331140179812377),(113,265739867550564366),(116,138554706501746),(119,846816880043501910492797386774),(121,14351864159359312551942),(123,1089998668676251814),(126,409872651033993230),(127,40686628233238),(128,837769592356388891),(129,8191345281055680061597),(130,138555177189607),(131,8191345281055344517259),(137,76171182131347190804332753),(138,1135044007845879987),(139,4746633559130934264095341299482778),(140,157236269916174),(141,1139543211775819936),(142,1771099121151069306894),(147,70370489188366),(156,1819509228529090594),(160,13208337187766832324615),(161,70374582861849),(162,1089973376687194258),(164,71937580309207785338437766),(168,131952200777743),(170,9298244509317503516857),(176,1099011914909606109),(183,76171182126845784897667119),(184,481935193276629006),(188,9335173999871179284657),(189,163425616307353245215308726278),(190,10994736881380184383498),(193,16175161566),(194,8781713157805590397102),(195,136904701305007),(198,76171182126839188633288751),(201,130845172359183),(207,828762945340530714),(214,1080951880157102161),(217,529539512808249161407923290999999386763270),(226,247607957310063223078939344902),(229,15385413320421656977467),(230,1121529913381707959),(231,34760417753075723381899278),(232,11289920815357093109778),(234,1504264402646474766),(236,1094477525197996179),(239,133055068422323),(240,1089973376754573478),(242,599233709661055669743544385550),(243,8523224524998146662417),(244,1094498968963309715),(247,101166815117457),(248,102812995166294),(249,12349464721),(253,136904768585912),(254,8781704123665415012527),(257,623992508823116496295116005398),(259,8855274904080005586982),(272,767614104159522502347782799374),(274,10552375365464125464590),(276,9187577560622870315190),(280,14832836817),(286,16980582641),(289,21436154476305854987908401283939860562),(292,1499281),(299,309521584144435491191459954722),(300,8929305122039493705750),(304,12349399200),(305,12027736550504451858438),(307,138550948847783),(308,1121496923669749789),(309,108816532174566936611143718),(310,47153419893002535612760078),(311,2176931999321182937105),(314,1094503917571219657),(325,4722929496052166516823),(326,136901748514982),(327,1135044011536867495),(329,576529479364337756),(330,5132063722038993926898884871422171),(335,1085498366308745392),(336,183624683593798),(338,1085488470972170385),(339,9039994589288060379296),(340,344405969217515585506116178367423638601786),(341,1139544312495554773),(343,1139547611231699154),(345,1094503917638443174),(347,53198639723788536736989320),(348,1090001416851513549),(357,157233853972505),(359,138554640253159),(362,122407908650548009959440401),(363,9335169527061702992077),(364,277328795044833385046067396624),(366,14228791441),(375,139102919458976),(379,508965587872096273),(380,282280555275775397087943393298),(381,12470512453668838203410),(386,36574249204354882524618766),(391,544997684231667760),(392,124523639479311455545344020),(394,8892384588107202551974),(395,1058448728581857422),(396,138554572742785),(397,544997684231733304),(398,9335137998015014060236),(399,576529479565672540),(402,136351924822074),(403,136349106503695),(415,9335142501064415805644),(416,1414189112973811759),(421,14942313105852063088706),(422,12618707921701272477778),(425,136904903041251),(428,1085488471173955796),(429,9335174031210683580598),(430,1071985919098724522),(433,32644945066118975328665614),(436,1288118014583693340),(442,1914086472320417806),(449,120960977617050),(450,344405969217515584598204112336320026869787),(452,999917875270754449),(454,1121518366965891229),(475,194620672491619),(476,194621209362531),(477,194621209395299),(482,856757880895007686586844528662),(483,8191327205076532150286),(484,1121529362820833482),(485,9187523493234663153830),(493,131407344902371),(494,70730204065627242857185294),(495,1071984270166999249),(496,819681523614957582),(503,1085498363892015185),(505,36271648864101102147436578),(506,1621361844068098120),(507,133606435250374),(508,136351656386614),(512,1121518366966251680),(527,15052993570294320398402),(529,132505984000209),(530,8670992143371883397274),(531,8781713157805590659281),(532,1062978719843737770),(538,153825742750172195952898288657786420150278),(539,1504264404861640721),(543,511805451490984386646572047264784639754274),(547,15637807264),(549,76473450488743995547279570),(566,3948013103322346209294),(569,1288162541986045978),(571,132506654998704),(573,1058448728716075162),(574,1094503917571096746),(575,3732416491816081467434044198608913),(581,1288161447306862704),(588,1071953479747092526),(591,4722848424660730306640),(604,1896115502439653426),(606,43985162911761),(607,9335169527061367455956),(613,8486340029205837439018),(614,124525262923408076350095440),(616,981870484633501718),(621,4243161012903637884942),(622,70372703838225),(624,16175194158),(625,1121530462600626337),(627,68727262290027),(631,16912957601),(633,463918595743883281),(635,14942272563556993163270),(636,138548129792015),(640,1085495615113519274),(646,3539072),(653,14351864145614343323654),(654,15532703475857474396182),(655,14942159955973048975366),(656,128451098641342737766514699),(657,1842027226665943074),(658,3449143),(659,3481969),(660,31131869222130632009891854),(661,3547451),(662,3383424),(663,1747451634491162658),(664,1787984031137497122),(665,1805998429646979106),(667,3481873),(668,1089973376754573472),(672,3449113),(673,3416349),(674,3514653),(675,1540297598853333017),(676,3383583),(680,136904768684215),(681,12323479010000729931790),(682,1801510777770672240),(683,1819525176280154224),(684,3187043),(685,3187015),(686,1139547611231617208),(688,1288161442340200495),(690,3948017612972844777486),(691,4612194984013112664081),(694,216198623187353614),(696,72846562281881120793821344),(698,828762945340530717),(699,216198623455789070),(700,138554572283928),(701,8590147606),(702,3547447),(703,70372704010266),(704,8966189605742276034694),(707,8929224051753676865738),(708,136355885244595),(709,14647165200672710262850),(710,1085496715363344544),(713,13429788193594314203180),(715,216198623455789073),(716,14161469587),(718,133605831155925),(720,1490967),(721,1237131),(723,2744448),(724,3514703),(727,51509613241051774149857492653679403030),(728,132503500488849),(729,157236001693710),(730,576524531696156754),(731,1292563883072307222),(733,16645005533),(737,1139543212648243404),(741,3514715),(744,1094503917571219669),(745,1085498367919128736),(746,1135043461848514738),(747,229252134223898),(751,1288149352678916118),(753,172629432950834),(758,396364600662237198),(761,70372435378201),(762,1288079527045980215),(763,2974031),(764,16175169767),(765,4612167953617241948177),(767,3357699279667662872605),(770,7708172398800220013494626989596701),(771,9335137996365410992304),(772,9335169527061703000269),(773,12349472913),(774,1040455773703233702),(775,109420847483397314911485994),(776,35063091929836598069747738),(777,100957481266341228285886534),(778,1099011914909565140),(781,12618090910408166268950),(782,73148646162831085275332746),(783,1540287703315832914),(785,73148646162831639393763532),(786,8670987650769452613770),(787,9298276039463033012434),(789,50180385245266858240042181398203031566),(790,264949393987766175309473398790),(791,139104597401805),(792,576527279736946744),(793,576519582283071502),(795,76171292834334579537576138),(796,12323460989005083574286),(814,127005405601962),(828,183623811121199),(851,8191340776356541169818),(853,129207314825421),(856,1139547609822265504),(857,8929066404873044705419),(858,16175055023),(861,1040432681274695830),(862,3947868970543292301326),(927,72542412194436117655715952),(928,131952200777756),(929,8855274904080005603375),(930,1360149213027319825),(931,43985162911758),(932,157236270161942),(933,13208386729564038815782),(935,1035947773545725979),(936,576527280542253112),(937,3481959),(939,1040432681274704047),(940,58829979476015),(941,119311240405195),(942,576522881690370096),(943,3547423),(944,70374851567630),(945,3506304),(946,2351232),(947,211692274780913678),(948,119852807938071),(951,1080955727306866742),(952,11142315338119512449038),(953,1094477525801844870),(955,216198623455821838),(957,120960977207450),(958,3481935),(959,70374113460238),(960,16174735520),(961,1507473),(962,2951812344557387202574),(964,16175128798),(965,3416379),(966,2580767),(967,576510785921196057),(968,72539681625894416395173932),(969,3440768),(970,16980353224),(971,8781690611216795689003),(972,139102919065754),(973,3481903),(974,15680241395252085268494),(975,199018786103370),(976,2810167),(977,1292563883072208918),(978,9335038908926667669664),(979,3449175),(980,1932092074401251350),(981,396364600662245398),(982,32438411804694),(983,66528036995089),(984,133603213631638),(985,1400667868462891030),(988,3547439),(989,2810191),(990,1508754259519782934),(991,3481963),(992,3416445),(993,3514655),(995,3800425643781877055505),(996,14315123807345938333762),(997,136903694680231),(998,8781708627814328426662),(999,1062978718233223343),(1000,2176963526167573512214),(1001,1139547611231699122),(1002,1094504467595583658),(1003,3416411),(1004,4243016879569727864857),(1005,16712106215),(1006,1139547611231748312),(1010,2941271),(1012,1414162722278776874),(1013,1085498366040080551),(1015,130854166061198),(1016,1035930179346415643),(1017,576509136654090295),(1018,136904030511321),(1019,8590114830),(1020,1085498366644265136),(1021,138554573168849),(1022,1414189110826229786),(1023,3449203),(1024,8634076146023963771018),(1025,8486484158686758821927),(1026,252231819058159630),(1027,16624574905800796888285198),(1028,8633918497494601515146),(1029,3122240455364105195389349438561857214248787978),(1030,133056410632375),(1031,247615514018863101733507317766),(1032,4612203994514123972650),(1033,3416435),(1034,9150639005139001606187),(1035,2028404384167642876792489273040902),(1036,1711436585998639196),(1038,13208332681419566800943),(1039,1071985919098314891),(1040,1071985919097937963),(1042,1292596318933803034),(1044,129205167054990),(1045,1414193508872806426),(1046,13355929156955450859567),(1047,3416427),(1048,1071952929722867854),(1049,1711436585461702748),(1050,13577366650333239574576),(1051,3449191),(1052,14832853192),(1053,102265051635847),(1054,999919527894032538),(1055,132507124990160),(1056,16711885004),(1060,16712106200),(1061,16711876768),(1064,16040878255),(1066,995415378645057723),(1067,16174973137),(1070,136354341691552),(1071,62127104802833),(1072,122060556279968),(1073,139104060383445),(1074,2028466291749516060052333485178886),(1075,1139547611231781084),(1076,6862837375893399617562),(1077,9335174031210683621558),(1078,14564253830),(1079,103372086837060417840930838),(1080,133605831188693),(1081,819750799357165583),(1083,157236001456153),(1084,1094498968359362743),(1085,414381199000559638),(1086,32438411804686),(1087,1288079527045947421),(1088,122060556312721),(1089,563016481593032760),(1090,136905573990561),(1091,563012083009585200),(1092,8590319638),(1093,157783878352922),(1094,391845605993062425),(1095,8634076146574324023500),(1096,252231819058135054),(1097,70372435550233),(1098,1504258906229702670),(1099,138554371817693),(1100,1540279456911474743),(1102,1558314196654506013),(1103,247607957310063223079140941863),(1104,19193315345),(1105,133048557821975),(1106,3408000),(1107,3473536),(1108,1080966175620202523),(1110,1558304301117038621),(1112,157234122432534),(1113,8590319642),(1114,1085489570752659616),(1115,10588940061697862934542),(1117,130857387704518),(1118,396364600662482970),(1119,157236001693722),(1120,8781713157805590659276),(1121,70372703944730),(1122,12349341841),(1123,1139543209359646895),(1124,139104396075213),(1127,70374851567638),(1128,576517383058546710),(1129,4722830402015614918681),(1130,122060555362385),(1131,9298244511517399384240),(1132,3514711),(1133,13208337187767973240879),(1135,130307027828941),(1136,130854300278954),(1137,576491542320398358),(1138,4722911466257004249113),(1139,13208413754460270772294),(1140,68727597850716),(1141,563012083009781840),(1142,1071985919098437707),(1143,1292599619347955737),(1144,12282380454),(1145,101716571013262),(1146,3209999211993493815325),(1147,1121527164602958040),(1149,981896882577539271),(1150,15772475614),(1152,1099011915781652655),(1153,116010960470195),(1154,1909574626355855430),(1155,172629432950826),(1156,11585037213481465954351),(1157,136905573892279),(1158,1085498367650988208),(1159,15503966383),(1160,43985162944529),(1162,16175161563),(1165,1085489570752209041),(1166,3210102802479558344718),(1167,1396163716999209010),(1168,1504261105521393734),(1169,98417969029258),(1170,1504261105521393678),(1171,8670987648018593210506),(1172,133605831123122),(1173,70374582853649),(1174,139104530301141),(1175,9335169527061367455961),(1176,1058473471284658342),(1177,8590114833),(1179,1135044011536867505),(1180,16175194339),(1181,19193348113),(1182,123623216985055448723996682),(1183,40686628061198),(1184,8486321992267675230262),(1185,247615514129579596624601300998),(1187,4243142982560129671197),(1188,16711549088),(1189,122059549286545),(1190,12507189738243388162054),(1191,43985431379985),(1192,76171219011303095710113958),(1194,4722911482202137485337),(1195,62127373238289),(1196,4722884455657577725994),(1197,1288079527045734425),(1200,183631797157935),(1201,1035947767103152199),(1203,1135044011536875687),(1204,1139543212648169648),(1205,71939720383730712281735334),(1206,1071985366658392239),(1208,247615514129584100224161562642),(1210,297139463225707137219013705794),(1211,544983389170769934),(1212,8590147601),(1213,1053963273782313164),(1214,673487741355767225429839192078),(1216,450583),(1217,981870489264152590),(1221,981901281160921287),(1222,31133049948863736691679246),(1223,12322934004626560786446),(1224,94909310753744476157894682),(1225,76171477315286115515269330),(1226,576517382991380494),(1227,9335151511563212128460),(1228,12619077197077225750535),(1229,136901480038566),(1230,10035389090457605701639),(1231,1116994968142667834),(1232,1071983720075436198),(1233,2028448957264014187361744988528646),(1234,8929066404872709161106),(1235,128650981490777),(1236,12282355872),(1237,134704335896755),(1238,15772401839),(1239,131955691233424),(1240,1135035757280059467),(1241,130857521504398),(1242,9298280541963954241712),(1243,91277773661069779199713294),(1244,128658095595687),(1245,819740898048262171),(1246,120407261946010),(1247,1002761658176755697778466242579),(1248,8781704123664945242278),(1249,1612345848116207654),(1250,1135033558256771143),(1251,101167351849095),(1252,916152102779942586548930470008),(1253,9298276032309361516649),(1255,9150639029324163661929),(1257,1630361895557619754),(1258,15503941807),(1260,120960977551514),(1261,22951780374),(1262,8633913996085943459883),(1264,1080995317913796655),(1267,9150566931049000927325),(1268,9150404784419448447030),(1269,12618090910408166268953),(1270,108203325485551235583762502),(1271,47189622319125794414170373024674619398),(1274,15680295474736128458800),(1275,1139547061408899277),(1277,103367622207080622914215958),(1280,129208119943343),(1281,11437499272096421175318),(1282,70374851567633),(1284,119857236893723),(1285,1288149350664855566),(1286,1139547611231748280),(1287,8486484121854260568154),(1288,247615514166491101916758720529),(1289,12482723863),(1290,100953939833753197487767566),(1291,3800277003555106373646),(1292,69520097636370898410143791),(1293,9150620988537844391975),(1294,28455182449),(1296,1504258906229653551),(1297,1396163716999208998),(1298,1288061932712206361),(1299,16711999704),(1301,19193520150),(1302,100953940049925980071526414),(1303,1450030),(1306,157233317101585),(1308,82209907541635740163252238),(1310,1089987120784138390),(1311,10134487054),(1312,102265051070491),(1315,1094498968896159890),(1316,1396207697397170198),(1317,139104530342123),(1318,792729753094307879),(1319,14698127514),(1320,265735469504053262),(1321,139103053684881),(1324,8781704148404627964079),(1325,157236001693713),(1326,1071984270166507591),(1327,120960239009881),(1328,1292591923102179357),(1330,1071953479478657070),(1332,74055672641000129959452838),(1333,1071984270166769849),(1334,157236001628185),(1336,1116971880478531599),(1337,9335169524304802873450),(1338,1080983767806246939),(1340,70374851321870),(1341,136904768684089),(1343,126451958202457),(1344,119858981978135),(1347,4496506894),(1348,1035913682041233436),(1349,65889777961274712714018860),(1350,1099011914909302966),(1351,75264598465117808737321139),(1353,157234122432526),(1354,94909606117824643493412911),(1355,8855491099955487432747),(1357,837755302261776400),(1358,72542412068313880431288347),(1359,1288161447306821744),(1360,13355960682153648021546),(1361,3122383375952297372136621685297776514333548554),(1362,1080990361923018823),(1363,1117012566838542363),(1365,414381199000289302),(1369,481935743770640398),(1370,76473487400253688972263598),(1371,1135026965348057115),(1373,9298212957725321977899),(1374,1139547611231355047),(1376,8966171584196203208917),(1377,981886977240703003),(1378,981886983817609243),(1379,1090000315997306989),(1381,896339318646545811890508259356),(1382,1089950282311655439),(1383,12282232977),(1385,1135033559599251577),(1387,15503966254),(1388,76170369974646258752790545),(1389,1288155949748682854),(1390,8966171584196136050888),(1391,14020088512500852285469),(1392,1135043461848514611),(1393,138555110064257),(1395,133053390708911),(1396,136355549028477),(1397,981863892194385942),(1398,70372435370001),(1399,576510784042360857),(1400,981870487854866479),(1401,16712081568),(1402,122060287844497),(1403,100066027339799),(1404,16040943662),(1405,16711540896),(1406,109412398870107955571154991),(1407,13356005721448725102683),(1408,252231818252861462),(1409,1117024664687747178),(1410,1117024663614005338),(1411,2029353540382831616014),(1412,1117024664419311718),(1413,1116971881083052113),(1414,136905574138083),(1415,1288079524898250777),(1416,10552654602935479500891),(1418,563013732679901276),(1419,157233854144537),(1420,1288161447038025775),(1421,842269349062525062),(1422,102264245534735),(1424,8855256889682301468698),(1425,27716345878),(1427,238050106269721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2484265 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe12026c37f0099 0x5d403b887d01d6 0x8ec23a81fd0026 0x142c3c4811b0752) (w 0x223c14a86230626 0x1e2416b82a90466 0x35c336438586fe 0xcac2e0875f0723)) (q (w 0xdfc12e888f05ce 0xe1437e87210d12 0x8cc16b87890552 0xe16075887c8553) (w 0x90c1d3c1750d02 0xaa44d3832514fe 0xb9c119878908c6 0x10c4183806f009a))) (q (q (w 0x11d40fe801300ee 0xea414a823b0a16 0xb5c447833f0626 0x1b5a026c37f098a) (w 0x23c4824243874e 0x25dc335408f84ba 0x90c37e408f811e 0x13426384c9011e)) (q (w 0x11d40fe801300ee 0xc4c28583a90476 0x1e24037833f052a 0xdfc44782e70466) (w 0x8bc08d84c505ae 0xdfc447833f0626 0x2b4a026c4c505ae 0x1014243408f8a26)))) (q (q (q (w 0x108c05e81bb0487 0x2b8c1be837b04a2 0xa561c9806f06fe 0xa52047c12f011d) (w 0x1bc1bf8ae30306 0x23542f642958726 0x1c0c035825d09e6 0xa543c482a98e4e)) (q (w 0xe4c037867315c6 0x1c9a16bc12f0caa 0x1954164870309e6 0xb5c33983ad05c6) (w 0xe4c14a806f15c6 0xe4c0378ae30f12 0x1bc3c48ae285af 0x13cc33a43a78726))) (q (q (w 0xf0e1d687050592 0xeb41e182e30cad 0xe9c2898729011e 0x1bc14a8ae305ae) (w 0xe9e11782d78726 0x9b42a58a9d0bad 0x4c03b8225040e 0x8140df813b028e)) (q (w 0xe9c09682110402 0x106c4cb43c3825e 0x27642c4850b0562 0x344011883b03fe) (w 0xe4c00285110786 0xe9c09682d7052a 0xac62cc80238422 0xd8405280ab0401))))) (q (q (q (q (w 0xe4c10880230562 0x2c2c0004023852a 0x1a3c07586e4814b 0x1942158c8a90a2e) (w 0x18221e1c6550a2e 0x16002888f03d2 0x7a633982a90ca9 0x8c48a8789009a)) (q (w 0xe4c14a82d7025e 0xcac12e866a809b 0x1ff436b42a98a8e 0x7a415486fd1482) (w 0x152c2a6878b0f4e 0x4c1998077044a 0x13456086b506b2 0x24541df800505ce))) (q (q (w 0x4bc1d380230f12 0xa541c982d7025a 0xc4c2e1897a800b 0xbbc1c988b505b6) (w 0x9842c481fe8047 0xad43d282110a16 0x8c12482e5135e 0xb5c17783ab10c2)) (q (w 0x1600282950726 0x1360db845903f9 0x7a609683690d01 0x18ec323878f0c79) (w 0x199c495864883fb 0x4640f441ff8dee 0x1ac14ac76503d3 0x4b400281ff03fa)))) (q (q (q (w 0x54c18a41fd825e 0x1c4406085fa8553 0x1a3c32a872f0e06 0x2b8a16bc73d0ce6) (w 0xb6e0fe839f08ee 0x7f418ac1bb15c5 0xbc40a080b08657 0x153448e893f106e)) (q (w 0x29b407684f304ba 0x1c9c38187110182 0x1c74339868f0caa 0xfac04786f30d46) (w 0x14195848505b6 0x143c571812f025a 0x1040098077073e 0x144c389404183fa))) (q (q (w 0xdac1a540b18e22 0x144c32a414186de 0x60c16b42db8cae 0x104571812d0a26) (w 0xb5e09781fd000a 0xb5c39e8789011d 0x1060fe8ae30082 0x1e2c39083410db9)) (q (w 0x269c03342d78a96 0x288412e82850cda 0x1b5c48486fc80cf 0x4c0df82d700ce) (w 0x116422b84a910f2 0x1e2c07685111272 0x4642a7877d0a96 0x3043c4886e80cf)))))) (q (q (q (q (q (w 0x19c3808671067a 0x4642a687a705ce 0x1bf44bb866c80cf 0x1f5c0338357050a) (w 0x19e07681190a96 0x14442f684571511 0xb5e3408659067a 0x14442f6845712c5)) (q (w 0x19c37b8667067a 0x62c2c9406785ae 0x17f41dc84170822 0xb3403f834b0bb2) (w 0x24c087407f929e 0x173c28d805506ee 0x1a642c587c91516 0x205a02ac7070dd6))) (q (q (w 0x83c02a803505da 0x1fc14482831016 0x1c1c37586990a2e 0x1b6201ac33d0182) (w 0x150401a8a09045e 0x152c2a68543105e 0x49412a825d04be 0xcf406089770bda)) (q (w 0x199c34186490e16 0x4bc09680050dee 0xb6201ac04109e2 0x11b41b7879f00fe) (w 0x1f5c2a18285115a 0x15342a0854b105e 0xaa202ac0ed150e 0x1b7c0b98013018e)))) (q (q (q (w 0x21940298521045e 0x1c844a18a11059a 0x15434e87170c9e 0xba412a825d04be) (w 0xcf406085470bda 0x1e9c2a7851709e2 0x1e5a02ac0ed0a9a 0x6cc2908013018e)) (q (w 0x21943e4866b00a6 0xb4412e825f05e6 0x24fc1ab836f06d6 0x18ec14288ad129e) (w 0x15432d866d0cd2 0x152c41787d70a9e 0x4a029c0ed150e 0x21e436b804d1212))) (q (q (w 0x27c13183cd077e 0x1f2417c855b0006 0xdbc1b582d105ce 0x22b44a7893f06ae) (w 0x1be438086fd050a 0x3b454380530c8e 0x152c3eb878b0a1e 0x104033803503d2)) (q (w 0xe002812d025e 0x3e42e783791565 0x95416688650b16 0xba42f68a111332) (w 0x25dc19e80c1050a 0x1a0431e86590d12 0xc33f86770d0a 0x15342a787a70efa))))) (q (q (q (q (w 0x13c4097812d03d2 0x11b2001c0350082 0x1bfc000872b0182 0xd4001866f0d16) (w 0x2842001c517025a 0x1c6434f833d0182 0xd628b83c30cde 0x1360c1839f00bd)) (q (w 0x14e020812f006a 0xb24052823b12d1 0x14e0298041025e 0x1c3202ac04d0dfd) (w 0xc02a8053009a 0xe28b8041000a 0x29d400081710e55 0x2c1402986fe8003))) (q (q (w 0xf02026c517000a 0x11144fb831d0bf2 0x12240208005009a 0x1fac0f0404d8006) (w 0xe7c10881bb045e 0xc24480410a1e 0x1562a9863880a7 0x1bf433683050e15)) (q (w 0x2824565821f02ea 0xccc49781e50862 0x78202fc4890752 0x17c284848702b6) (w 0x20bc3be80550592 0x8942a5854f0f16 0x1e24097812d000a 0x4c0dd821100a6)))) (q (q (q (w 0x1224020822f15ce 0x2c12001c04d0006 0x145c02680030002 0x15b2000c12d000a) (w 0x51c05c80130356 0x6fc47882010276 0x8bc11c86e50bc6 0x1e2c09786550082)) (q (w 0x4b434781190a96 0x439a80050e22 0x253c16881408007 0x13607682851566) (w 0x1cbc22a89c90a21 0x118c2ab804d14e6 0x4642a588130006 0x1c7434786550e22))) (q (q (w 0x4b400280010de6 0x602084f1025e 0x4bc00281ff052a 0x7a43b440018002) (w 0x11643f74003824a 0x1ac32081fd0786 0x4bc000806100ee 0x403b807c8003)) (q (w 0x1b9428986e68083 0x14e0008780809b 0x8bc5718a3f0409 0x104000821104c2) (w 0x429c405f80a6 0x1fda033c21100be 0x208203fc0c115d2 0x19ac2388745077a))))))) (q (q (q (q (q (q (w 0xc3c293879b0cda 0xb4c0d58a1d0ace 0x18ec339866f0cc2 0x1b5a03fcae900fe) (w 0x24e37b8647140a 0x2ba4287804100fe 0x19c002805f00a6 0x18f44c7868680ff)) (q (w 0x1fc03e410f8d16 0x1fe0008acf0002 0x3b408f832906ad 0xa141a086d70cfa) (w 0x199a0a0c285058e 0x1bdc36c868301ae 0x17c02080050282 0x1df445287d70f16))) (q (q (w 0x5063b187c3114e 0x1b7c34483910df9 0x17c3b187c30282 0x1a3c28b868a8283) (w 0xa14158894e82e3 0x2c141e180a51606 0x14c00281410492 0xf3c584414180be)) (q (w 0x664218847108de 0x149c3cd842b08fa 0x1ddc2a7827f02d2 0xb4c09189571222) (w 0x282456141b38356 0x1d8c052803483cb 0x1f0c39a870d0dfe 0x1040f281230366)))) (q (q (q (w 0x504033805f00a6 0x23b201ac50f000a 0x1d1416183bd02d2 0xc3c3cd877d0d0e) (w 0x145c16981ab114e 0x10401a868f0d16 0x504033850f00a6 0x19e55b8978806b)) (q (w 0xd41e189830c89 0x17c0298041000a 0xd40008ace806b 0x2b8c0338656806b) (w 0x401a807c80cf 0x141198066806b 0xd403f805f00a6 0x2b8a01ac001159e))) (q (q (w 0x14c01a806f0466 0x1b8428b86e480cf 0x4640e5854a80fb 0x1f4130806702e2) (w 0x17c00080410422 0x1bc0298005160a 0xb4c2794001806a 0x145409786750cae)) (q (w 0x56c11781e0800b 0x17b419984ed0aba 0x410982d30c76 0x2a4c3304035825e) (w 0x22542d5875f09e6 0x410981788083 0x1574199832e80a7 0x84c10281e10172))))) (q (q (q (q (w 0x11a40cc405f8002 0x4ec0a383d70026 0x1e9c41b822f00be 0x22542d585a50f72) (w 0x8fa01ac25d006a 0x19e069805f80a6 0xd60008213006a 0x14037c0d30469)) (q (w 0x160858001006a 0x1be085806f0001 0x73415982030025 0x4140c383ff029e) (w 0x4bc32b80c103ce 0x84c394867500de 0x1be00285150002 0xffc50889d90e11))) (q (q (w 0x283408483330746 0x7840eb85a30aba 0x4109899b040a 0x4660a3801280ff) (w 0x1c220a0c13b0332 0xb0c13f89d9145a 0xffc317864d05a6 0x2834084890b0746)) (q (w 0x75c2d184b70aba 0x5044cd820503c2 0x8bc2a7879b0efa 0x4260008213024a) (w 0x84c1ff8a0d1019 0x6ac08c41418002 0x30413f810900fe 0x1a6c33582d312ae)))) (q (q (q (w 0x50432687150fe2 0x19c03fc12f045e 0x42c000821300de 0x6742304005800a) (w 0x271c288862f0312 0x344271890b0012 0x8140f080a7096e 0x40a082131336)) (q (w 0x1b5c0d5826c80cf 0x4ec0a380130c8e 0x140f8823b00ce 0x1454382812f0216) (w 0x14c382406f800a 0x1403780d3047e 0x1628a80010426 0x14c03380770231))) (q (q (w 0x29e09784f880df 0x84c02f410980de 0x46611a805f8002 0x29a084c5150212) (w 0x1408480d3045e 0x1608580010a2a 0x1c8c053c8950dfd 0x642a7877d0282)) (q (w 0x8bc00281510916 0x2e43d8828e8213 0x84c2458125004a 0x4bc328806b0002) (w 0x94053876e8283 0x29e000821303d6 0x29c370826704d1 0x1ac0a0854f0efa)))))) (q (q (q (q (q (w 0x42409780190ca2 0x462002c0050002 0x4085800501a6 0x1a4428a868a800b) (w 0x41098260814f 0x1a1c01a86808213 0x1a4431e806b029e 0x4bc28a8005025a)) (q (w 0x1408487410212 0x1a0412e807e806b 0x17c03782d3097a 0x8cc124868b0c7a) (w 0x81405c828d000a 0x17e0008213006a 0x2714037c7bd131d 0x195c382872900da))) (q (q (w 0x9743de407f8a2a 0x1bfc391806d112a 0xe403f8651035a 0x13a400983330936) (w 0x266c0af89a91096 0x2b3c11f82050172 0x17c05381e1025a 0x84c01a828d000a)) (q (w 0x234439140058002 0xd3c19640358dfe 0x15fc3be88d90586 0x1aac3848a1d0ec6) (w 0x159c16988410e42 0x2344394864d00da 0x24a02fc0010666 0x159c42086fd0d56)))) (q (q (q (w 0x2b3c02f87050c8e 0x26ac0df89a90026 0x13a424d8039006a 0x2e449b899b02be) (w 0x84c11f8157040a 0x4069884b0666 0x974037405f800a 0x191436e86d700da)) (q (w 0x126c01c803500be 0x266c10284e90172 0x24dc0af80130666 0x2b3c4d4884b02ae) (w 0x410980d3047e 0x3ac1b44035800a 0x84c3b1819f0f86 0xd4002812d0002))) (q (q (w 0x25e40968a408073 0x17c2ba863c80bf 0x4bc09680390426 0xe60008005006a) (w 0x284c36b88b71141 0xe432286dd00d6 0x84c39f8035025e 0xd409680050002)) (q (w 0x14109873e8073 0x17e01a812d0002 0x54c2a7879d0025 0x41348a930276) (w 0x69c3ab406f80d6 0x159c2938013106a 0x1a041b486890a9e 0x4b4000821300de))))) (q (q (q (q (w 0x1374348406f85a6 0x1aea037c12d00de 0x41098093947e 0xacc1e580f681a7) (w 0x11fc13683eb0276 0x1bc06980130356 0x4002821300d6 0xe401a812d025e)) (q (w 0x1b7a037c05f05a6 0x89447e854f13ea 0x11fc1f58551073a 0x4b409780050026) (w 0x17c0f386e705a6 0x1ac01c80010426 0x1bc0358093006a 0xe400280010426))) (q (q (w 0x18f42ba86448073 0x400282130072 0xe601a812d025e 0xe7406880a90a21) (w 0x259c0ad85510402 0xe4012814d022a 0x960008213006a 0x4c03b8005147d)) (q (w 0x8bc11f8067028e 0xd60008213004a 0x28f405586a71305 0x81c01a8201028a) (w 0x4c1a2839d00ee 0x2af40ad81470aa2 0x8bc09780670276 0x8cc0028213047e)))) (q (q (q (w 0x14a002c001004a 0x160128005045e 0x472012c5a700a9 0x16c201ac07701d6) (w 0xcc0004039825e 0x97407f4001800a 0x28244458a0a800b 0x282c562812280a7)) (q (w 0x19e14280fc80bf 0x1be005800d00f5 0x1c4a049c0ed0cf5 0x17cc36640a99362) (w 0x17dc16140d18cde 0x3f63b2805e81a7 0x1afa07fc50f107d 0x42636286cb0eb2))) (q (q (w 0x143c1df89b912d5 0x3f603b80fc8217 0xcc2085c1af0215 0x19aa08ac1f90f42) (w 0x5208cc6c9018a 0x1f94198411d8002 0x187c08c832c8283 0x51e4c68722828b)) (q (w 0x5361c682e10121 0x54603b89b70589 0x54e0d580771319 0x19ec32182f70d95) (w 0x251c36241798d9a 0x67e12e89ec830f 0x6ce07680fb0cf9 0x2aaa0e5ca091589)))))))) (q (q (q (q (q (q (q (w 0x73600085a106ce 0x97c1aa82551285 0xcf42a588bd0fae 0x1a843678671117e) (w 0xd9c0e682f10e36 0x1b920e6c001002a 0x23bc2ef41d790f6 0x54252822f05ce)) (q (w 0x1c3c0df81e18002 0x83436c818711ea 0x212c388850710aa 0x5434186c50cce) (w 0x247a0c3c0010b42 0x14942f186bf041a 0x152c2a681bf0f16 0x400a85df03c2))) (q (q (w 0x6e4018804283c3 0x18ec3d7866e8063 0x6cc00085a103c2 0x27bc12f81d48087) (w 0x1a3c339873500d6 0x19544ed86a30e3a 0x150c3d3877d0086 0x177c2a5854d0a9e)) (q (w 0x215407f81b30062 0xd9c42585070a12 0x61c00085a1002a 0xe2c1cc8395072e) (w 0x10e1c9838f070e 0x73439c82f103ad 0xd9c42588550366 0x61c00085a1002a)))) (q (q (q (w 0xe1c1c58399072a 0x10e0218393071e 0x4720c3c4b71091 0x97447341438286) (w 0x12620d9c7090e22 0x736287806100ee 0x33c3e1893b0c85 0x3fa0eac57b0ec6)) (q (w 0x20b458140ff90ae 0x2c220ebcb0500fa 0x43c1e180a50082 0x10603b811d01fa) (w 0x14454b809b1029 0x15dc2a7877d0082 0x69c0e585a1044a 0x6bc0dc801300ee))) (q (q (w 0x29406840418002 0x146035898f112a 0x192204dcb090ec5 0xf0c31d864515de) (w 0x26c12e80511642 0x6140a5860c80a3 0x1eaa068c50f077a 0x97409782dd14be)) (q (w 0x1f0c3be809b00a2 0x72c00085df0a9e 0x5d432e801281fb 0x1f4581821f02d2) (w 0x1f0c068878b0ec6 0x16842ef80fd0a96 0x12ec28280ff0082 0xe4c0e5811d096e))))) (q (q (q (q (w 0x29aa020c0430002 0xe7c33c823f04a6 0x6ec23b83fb0592 0x1f6c0eb40d18a1e) (w 0x153c417877d01a2 0x17c06781270a96 0x42c00980770212 0xe4c0e5811d077a)) (q (w 0x61a07fc001151a 0x97404d41099082 0x16842ef87ab0f86 0x42e08e81cb0666) (w 0x76c051832101f9 0x97419882e7094a 0x15343e187a70136 0x2c8204dc0010bbe))) (q (q (w 0x168404d40fd84ba 0x292c22481090216 0x2a3408e80ff077e 0x10428584310002) (w 0x11da020c0430726 0x27ec36840438376 0x1e9c00088250d8a 0x4ec07b409b8a9a)) (q (w 0x21bc511825307f6 0x1ce419e820d009e 0x1e9c04d870f0d9e 0x4458854d0a4a) (w 0xd5c15f811e809f 0xbc404d804701ba 0x1a0c346868f0cf6 0x177a023c001009e)))) (q (q (q (w 0x197c338804f904a 0x1040e5811d008e 0x8f400085a10726 0x22f415f85fe808f) (w 0x267c35f82f109b6 0x198436c86e30cfa 0x408e823d008e 0x11e1c980410396)) (q (w 0xccc12e8a270db9 0x1e9c03e861b0662 0x256c178854d0286 0x198436c86e30cfa) (w 0x47402083930396 0x37602380010b42 0x289c41280fd0d91 0x2524097839d0bbe))) (q (q (w 0x16841c981cb023a 0x71c47240fd8002 0x35c0b8868f0cf6 0x72c08e80fd0136) (w 0x26e00085a10726 0x4bc1ce8a2704b1 0x15ec28b87391292 0x35e00085a10e66)) (q (w 0x35c04d804f0cbd 0x42d0804701ba 0x11e02083930396 0x2c0c05289611261) (w 0x20ac362404f80a2 0x3dc12c40518c36 0xccc3d5805104a6 0xe4c0ba804f09da)))))) (q (q (q (q (q (w 0x152c3c587c3023a 0x153c3be854d0f4e 0x1dc00085a1023e 0x286452e8868809f) (w 0x22242bb804f0dc2 0x72c000850f0b42 0x57c00980770726 0x6e40dd815702ba)) (q (w 0x10402381a7035e 0x11e1db85b48083 0x5e222892d002d 0x1b12020c2330081) (w 0x26cc009404f8202 0x1fdc515806100a3 0x26e3b187c30a1e 0x1bfa052c22f0081))) (q (q (w 0x283c38540d78ac2 0x37637b870f0366 0x29a07ec16307cd 0x433d40ff8066) (w 0x1b2a080c659041a 0x227c461410b9282 0x12ac58a410f8afe 0x174413a82508287)) (q (w 0x25642198728830b 0x27ac33941d7882a 0x78638187390e22 0x107a0f2c8d90659) (w 0xcf434041e786da 0x1a3c08088830cb2 0x176425780468203 0xa1c142851f101e)))) (q (q (q (w 0xae015899c808f 0x4cc09b89d30d39 0x2d418680de83d3 0x24940d381cc816b) (w 0x2fc2cb40df910e 0x1b3c451888883d7 0x23f439241f18002 0x153429281f9027e)) (q (w 0x436780bf0596 0xb2c10685b683fb 0x220442041ff817e 0x6ac2cb42018756) (w 0x7c60f886b88407 0x7c60f8822f01d1 0x2bc2103c07700a5 0x83e37180e90466))) (q (q (w 0x1ae410781830e59 0x83e0f880e90082 0xd2045c0bf0115 0x4bc32981ab017e) (w 0x1c0201ac0010d9e 0x6e4164865302a6 0x1b8c01a89490d62 0x10447e8725027e)) (q (w 0x436786b903e2 0x10633882330d1a 0x87c2c287c3161d 0x1b3c119868d01e2) (w 0x10439681750002 0x19c435c86e30e1e 0x83c39985170e72 0x7da020c0e903e2))))) (q (q (q (q (w 0x15f411f8209021e 0x2bbc338410f8a1a 0x1b8c02080010d9e 0x43a020c70f03e2) (w 0x3140dc87390a2e 0x1ccc38082e51082 0x142c07280230572 0xbbc430877b0756)) (q (w 0x1c6c378837f054e 0x43e1c980010d9e 0x1b3c08780e91125 0x10433886e30002) (w 0x1cb2087c6b903e2 0x1d143b8889f03fa 0x1c6c37880350356 0x3ac32980010d9e))) (q (q (w 0xe4c549854f0f36 0x4bc566812d0d1a 0x1e6c315826e806b 0x2a520feca930a9e) (w 0x152c3c580350186 0x4b4566868d1526 0xe4c338810f025e 0x1040f886e30d72)) (q (w 0x1062b883ac806b 0x3d42bd809906ad 0x25d204cc7630b96 0xd2061c27109aa) (w 0x56c4e0410f935a 0x83e05289ac83e3 0xf12108c0a50a21 0x1b8a109c2f30192)))) (q (q (q (w 0x3b407d868d045a 0x1f0c23983930e1e 0x29407487010ec6 0x352087c10f0477) (w 0x8ec48740d590c2 0x6bc01a4249806a 0x1c94279870084c3 0x4bc32986710492)) (q (w 0xc6c39942638592 0x252446383330e72 0x8ec3ca822f0756 0x8fc10482490e4a) (w 0x234c3804267806a 0x92439283330ce2 0x11642e9426981d2 0xd9c05e88330e66))) (q (q (w 0x14b431082690756 0x98c133873b01d2 0x984396823b006a 0x3a411781f084c3) (w 0x19c432980bf1266 0x8ec04a83ad025e 0xd40db8459090a 0x1e5444b409584c2)) (q (w 0x6dc24180950752 0x98411d803508b2 0x1cec0748292812b 0x1ccc39683670f2a) (w 0x2fc12c4263812a 0x924097867104b3 0x98413183ad012a 0x6dc14f40958476))))))) (q (q (q (q (q (q (w 0x986126824b08b2 0x98e57a8aed0ca5 0x8ec106831b0666 0x99e04a82490e4a) (w 0x8ec04a82630ce1 0x1ccc133873884c7 0x254338803504c2 0x984420826284c3)) (q (w 0x2c3a130c0950496 0x6dc3fc426394c2 0x1ce428b873308b2 0x8ec01a83af0d62) (w 0x21bc380403581d2 0x15341d487a70666 0x9241318b0f06ce 0x2fc096868d0e5a))) (q (q (w 0x1c3a11dc23b0ce2 0x92c01a823b067e 0x96201ac0e9049a 0xb7c33882e10492) (w 0x43c1308095006a 0x2560df847a806b 0xf22074c20d0635 0x4367410f84fe)) (q (w 0x116c2c04035806a 0x92619989548477 0xb9c1c183671031 0x2364090854701ca) (w 0x14343b186210ebe 0x412486c50a5a 0x96625684e68493 0x98622c81b711ad)))) (q (q (q (w 0x2bfa131c5a71241 0x1ac3214267876a 0x9b605286b484d3 0x9c638682030c91) (w 0x9d633780c50d99 0x1c42146c0010b41 0xcc41788667067a 0x16bc0ff428f865e)) (q (w 0x38a0ffc0eb041a 0x5ac099852f01e6 0x1c5c44f813d032a 0x8644ee81750dda) (w 0x1caa071c0010026 0x8c08d40f38066 0x7fa011c37f014a 0x289405f854d0a4a))) (q (q (w 0x4365812d0d12 0x7da0cac6ed0e2e 0x4fc12e81ff8f66 0x5406287890e42) (w 0x8340ca811b0666 0x19b405280010d96 0x3cc40a85131576 0x3ce395818f0dbe)) (q (w 0x1cc428980330e5d 0x3ce39580f3045e 0x2014071c20b01c5 0x1dc05f81fd0ada) (w 0x19b4344864f0106 0x1b2c0c7812d025e 0x1b7c37687170002 0x118c28a8731045e))))) (q (q (q (q (w 0xaac16e408381e6 0x71c44f803500ca 0x1bb438b80010d96 0x20c358822f0dbe) (w 0x1cc405284631606 0x7d2032c0f30a2a 0x1e6c03281f901c6 0x4942a6854f0a4a)) (q (w 0x1b2c0c78077017e 0x1cc411786df0002 0x19633680f30a2a 0xd9c1bf838f07b9) (w 0x4fc3c486dc8107 0x16ac2be80e383ee 0x1b410680c5124a 0xb2417186450cc2))) (q (q (w 0x400a80a5075a 0x181a079c0230db2 0x1b40414195837a 0xe8413e81950c8a) (w 0x1f408d80f30f2a 0x2774052818f102a 0x20e03281750002 0xd400a82f10ac9)) (q (w 0x9ec32287dd00da 0x1e541d086d905ba 0xb241b3837f070e 0x24943dd861a81e7) (w 0x31401a85870db2 0xad400a866110ce 0xb94199875b00da 0x21841d58645135e)))) (q (q (q (w 0x1ac416480f30402 0x44ee8083047a 0x8bc052806502ea 0x6ec0aa823e8107) (w 0x632079c3a115c6 0x3cc1a285151072 0x2b6208dc22d0106 0x46c39b86571072)) (q (w 0x8b401980a70372 0x3cc1a28065047e 0x65611b811b8106 0x65405e84870631) (w 0x3cc1d0811b09ca 0x1b40e740f38106 0x1c9a08dc2c90e52 0x46c2898a71039e))) (q (q (w 0xb6c4bd80350162 0xb2417183130b3a 0x143c1d688b510ba 0x6ec0b183bf11ae) (w 0x541998ae3059e 0x1b40a3411b8002 0x19d20a3c6cd0ca2 0x145403f86d3018a)) (q (w 0x51a03fc001002a 0x400a807f035a 0x3cc10b811a80ff 0x1eec19640f38106) (w 0xd2c20682ed0586 0xfcc09c862d08de 0x214405802d0416 0x14d429f86010056)))))) (q (q (q (q (q (w 0x1b4169829d1646 0x19d432b81fb018a 0x145438f86f50da6 0x5dc0b681330002) (w 0xbb41884147898a 0x364016879106e6 0x14d401580850c5a 0x1b4377871902da)) (q (w 0x42a48b188057 0x202c105802a81b3 0x9d414e80d90a7e 0x1b3433781ad0ca2) (w 0x1cdc12887190dde 0xf3427484ab028e 0x29c0af81b900fe 0x5419981770266))) (q (q (w 0xd0c1a281a70002 0x8fc041806515e6 0x8fc18a80f3045a 0x1592015c08301e6) (w 0x21c401a82f100da 0x215c1b382db0162 0xeac16482e30846 0x58c46b850f075e)) (q (w 0xb3c0dd83bf047e 0xac041806515e6 0x2b8a06cc001002a 0x145432840f39096) (w 0x70c31641958cae 0x7dc0fa813d0392 0x1b4c28a86cc8387 0x36407941c98002)))) (q (q (q (w 0x1b82015c0830056 0x2aec02685150066 0x1940ba80830056 0x1c6428a871e8057) (w 0x18b401689be8107 0x6410580850272 0xb60b681330cde 0x1cdc39481ab142d)) (q (w 0x13cc391408580d2 0x21428a866f0032 0x168400a8195144e 0xac117812f0392) (w 0xbac3c840d98002 0x27c31681d104b6 0x5b4299857302ea 0x644016409f8266))) (q (q (w 0x82c04f81f9027a 0x5b4099866f016a 0xf341ff8146805b 0xb428a81ab010a) (w 0x21041978899053a 0x544ed80d90666 0x150429287a70a6e 0x1684092854d0a9e)) (q (w 0x65404180690472 0x411781c901fe 0xac097812d00ca 0x1b3428b86d0805b) (w 0xb4024409f8002 0xb5451c834a805b 0x43408880570616 0x18b405980e70142))))) (q (q (q (q (w 0x4cc402820b0272 0x15b409e854d02da 0x153c29b854b0a86 0x12603480bf024a) (w 0x61c1998aa31081 0x1240f681c3006a 0x15b42a685410a4a 0x2aec05f8069024a)) (q (w 0x198433e86450e86 0x1f4096812f0a2a 0x277436d86d5152e 0x5d40998001005a) (w 0xb6015806502ee 0x4942a6852501c5 0x134034820d014a 0xcc3308645102a))) (q (q (w 0x1940ba818f025e 0x1ca2024c02d0056 0xcc1678a1b0a26 0x40fb813f045e) (w 0x15342928049005a 0x7e202bc069024a 0xb3c1df8a1b15c2 0x4942a685250002)) (q (w 0x9aa050c02d00d2 0x450d8727076a 0x118c0508035059e 0x1a4092854d106e) (w 0x148c2f7802d041a 0x15c032816d0416 0x13c42aa40a18266 0xb410684630142)))) (q (q (q (w 0x1940b6820b0a66 0xb401980570266 0x144c117871e80af 0x284019871c8143) (w 0x15e024802d00ae 0x19ca050c0330059 0x8bc059c6750a26 0x15e02480570142)) (q (w 0x8bc097803305b5 0xb4015804900ae 0x144c11786d28057 0x12600080330da2) (w 0xaa02bc0010d7e 0x5d401680570b42 0x1b42015c00100ca 0x19d2016c6d30a26))) (q (q (w 0x12e42b540658a2a 0x2860008069032e 0x19ba05ac26f0785 0x28403481ab100a) (w 0x1a4402802c8143 0x4bc00082db0166 0x724050819481b3 0x28609780d90066)) (q (w 0xb741d6838b0061 0x1ca428a87228063 0x59c00d826481b3 0xffc1a283e50037) (w 0x2b8c18c8a8f144e 0x5406788070276 0x1dc0e481bf0002 0x652071cae3020a))))))))) (q (q (q (q (q (q (q (q (w 0x38c23040e780d2 0x38e288802b031e 0x3ce5068353055d 0xf0c10d878d1469) (w 0x3cc07fc07d0562 0x6fc015812f0472 0x76c05781dd0466 0x3fa086c001045e)) (q (w 0xaac08689490062 0x38c117823303ba 0x38e0df802b0002 0x3cc0b880b500f9) (w 0x76c0ee80af0372 0xac000822f0466 0x2d60718237034e 0x3fe000806907c1))) (q (q (w 0x69c05a81b9032a 0x13a205ac02b01c6 0x8dc0af810514d2 0x25241ce8a2681c7) (w 0x14a409d80d901c6 0x7240678077100e 0x143c052801515c6 0x6fc0158001016a)) (q (w 0x172071c033016b 0x21c4127859d054a 0x2bc051812d0c4e 0x76c11a800d0156) (w 0x17616783bf0002 0x8340348a1b0ecd 0x2cc02482db017e 0x126000812f0142)))) (q (q (q (w 0x2242016c0010059 0x8fc10480770b42 0x12601680010092 0xb3c0df802b00ba) (w 0x77202ec0e3016a 0x38c167805d0092 0x2d40df802b0002 0xe0a024c0b50376)) (q (w 0x1df4492405d86fe 0x14c2a786df0db2 0xb8c164802b044a 0x28e29484ca8143) (w 0xea42438405068d 0x128428385050976 0x2940508477077e 0x2ac0dd805d047a))) (q (q (w 0x7740ed80af0466 0x12405a8001045e 0x175401a404980ee 0x4fc0348b068143) (w 0xcc059802d05b6 0x144c39340ab8056 0xcc16780b38e52 0x38e0348384816b)) (q (w 0xec2055c0ab0169 0x8fc57981550236 0x6ec05582e3025e 0x1cc4289872e8157) (w 0x4362548034816b 0x1052088c8250241 0x1f0c02f40d381a6 0x215c121411b8ade))))) (q (q (q (q (w 0x6ec1c380bd0f2a 0x10c36e40bd8156 0x34c1b182c9027e 0x1afc36c8077050a) (w 0x81c01580010dbe 0x10c4119822f0056 0x10e05580bd0a16 0x200c365806700ad)) (q (w 0x1b72033c001027e 0x66c033872115e2 0x12fc25482e70236 0xefc11e80490056) (w 0x10c28280770bf2 0x2ac05e822f0466 0x14c1e386de80cf 0x46c0cd88030396))) (q (q (w 0x17e403b806710c6 0xac00080430a0a 0x2ac119822f014a 0x42d087668087) (w 0x29443c487f080a7 0x83401480e080cf 0x1b94330832502ce 0x1684265806707f6)) (q (w 0x8942a68541002a 0x29411e8001027e 0x19ea014c13b0376 0xa402b864301c6) (w 0x4bc11c807700a6 0x8bc11980430046 0xa6055802b0002 0x1caa021cadd0069)))) (q (q (q (w 0x6b202bc7310a2a 0x19e161841508ce 0x27ba029c02b00a5 0x9d43a340ab89ea) (w 0xffc1f2801504a6 0xac00084130766 0x36409d805715c6 0x6441781c9027e)) (q (w 0x20e408b40bd8052 0xd1442080e5031a 0x8b40538a270156 0x2b8c2878049031e) (w 0x36409e81310106 0x1bbc0ca81c9027e 0x29e01487370cde 0x71c2ac803d0c1d))) (q (q (w 0x87c10d852f038a 0x10ec05386e10fd2 0xac3778737017a 0x4f409880570106) (w 0x150c01481c9027e 0x72201ec82f0f16 0x65c2b787c3162e 0xf428a81ab0cea)) (q (w 0xf601481950056 0x152c0cb81ab1631 0x40ca803d0ad2 0x231201ec0290056) (w 0x1c3202bc12f0632 0x6e44a440a78a2a 0xa4571803d025e 0x314032403d80a6)))))) (q (q (q (q (q (w 0x14e0e4800104ea 0x1963e983db1419 0x4ec0d3801b01ed 0x26ea00dc19b032e) (w 0x410f821b038e 0x43c3c240ab806a 0x19143a186d905a6 0x210406288810c36)) (q (w 0x2ac37086bf0cc2 0x15a42b5878b0f4e 0xd428380150036 0x1942748333068a) (w 0xac0008217144e 0x8bc28780290092 0x63c230803d0466 0xa44f0401b8052))) (q (q (w 0xf0a00dc01b07fe 0xa4015812f01c6 0x3c43cc8b048093 0xd9c06a406581ca) (w 0x1c64377866f13de 0x143c1e181ab0d3e 0x2c0c35e85850a8a 0x160c3cd819b027a)) (q (w 0x5c40248065043e 0xf4117807d0466 0xa400d809f0056 0xeac18980308157) (w 0xa14582837f06be 0x1efc055806704fe 0x19410f85830efa 0x2c0c03e81710092)))) (q (q (q (w 0xf411782330036 0x1dc28780290056 0x80201ec2110037 0x29409786b114a6) (w 0x1f4c25b8b0c8093 0xe4c0d5818c80cf 0x6c015851101fe 0xf4097812d032a)) (q (w 0x2524571401b8052 0x6c014803d0157 0x6540f586748037 0xf40e4802b00ae) (w 0x2f600d81a70052 0x15c0ca81eb0cdd 0x72401580bd0a2a 0x6c0d38029007a))) (q (q (w 0xa605387128037 0x57c19982b300fd 0x69c0ab884b0372 0x236a015c319047e) (w 0x7241f5825d0282 0x15f453d81f6807b 0xf412e83310b82 0x72409f8001002a)) (q (w 0x69c02b807e807b 0x15f40fb8209047e 0xf4199861b0b82 0x14c0e480d9027e) (w 0x400a803505e2 0x6a014c029020a 0x61a014c0290056 0x106428586b10742))))) (q (q (q (q (w 0x41ad84b70422 0x136c138402b814a 0x2b40b485a100ee 0x41998841002a) (w 0x12400d802b006a 0x212c01480a50d62 0x26bc3ad83c88053 0xdfc17780490756)) (q (w 0x16f2015c3930056 0x654197806d06ea 0x80419982c904ba 0x1d1a01ec3ab075a) (w 0x654164825d00da 0xdf41a28af50802 0x54029803d1072 0xe4c47e802b01b2))) (q (q (w 0xcc00d80010052 0xb240a9863a8053 0x23f435880490cd6 0xcc3378579014a) (w 0x4014865f002a 0x7f410e40298036 0x152c330878b01d6 0x1a40d585b3045e)) (q (w 0x19643378579002a 0x197c33186690c76 0xcc096812f0002 0x23f400d402b8052) (w 0x5f401f82c2807b 0x17bc13583bb038e 0x14c429185630bb6 0x1df40fc81f703c6)))) (q (q (q (w 0x640d48525106e 0x1d9c2a6854f0d3e 0x4fc09285150ada 0x39c06c80bf010a) (w 0x6c2048083032a 0x43a18a188033 0xe8c2838884807f 0x19343f8895680a7)) (q (w 0x10b413f80050e46 0x1600d84890782 0x71c00281690145 0x131400c8867006a) (w 0x168400a8077007e 0x210444240058002 0x4b400284490a0a 0x64029801b045e))) (q (q (w 0x4bc019802b007a 0x11ba002c029098a 0xaf40a8827f158e 0x3ac00d895710be) (w 0x190c0d5826f02d2 0xf600086c90d7e 0xfe25b862f0211 0x1b2201ec3cd0079)) (q (w 0x1df401f803d11fa 0x2a4c2a785270f36 0x19ec439822f0d7e 0x400286cd0392) (w 0x4b4097801b031e 0x62002c0290066 0x2941ce81c9144e 0x4bc019802b000a))))))) (q (q (q (q (q (q (w 0x2b8a002c4c50052 0xc2a7877d01a2 0x1dc00080150726 0x30c5804019814a) (w 0xba41408a1b0f8e 0x279c076889d06aa 0x439e871d0d1e 0x2b8c23180b1005a)) (q (w 0x2cc46d808f0166 0x1e9c41b89db0032 0xb6c2a5854d0fae 0x54097812d0006) (w 0xe4c01680010b42 0xe00280a500ee 0x19d4106833d03fd 0x69c1f740198a26))) (q (q (w 0x1d4c0cc889511b6 0x17042de87b90efa 0x17a41fa4029827e 0x236c24483bb0ab2) (w 0xcec59385e7103a 0x643398029065e 0x6c204813f04ba 0x1dc5718463005a)) (q (w 0x2b8c2d580d08033 0x15f41104029814a 0xb4014802b8f72 0x291a014c0a500ee) (w 0x2400586251246 0xef4014813b0476 0x540c780190166 0x143c1c980010b42)))) (q (q (q (w 0x1405280030036 0x94c3d3828e8033 0xfec06880f70b4a 0x42d080150726) (w 0x4ec00c803515c6 0x14016813f0166 0x3440594029814a 0x16ac2e0833104ba)) (q (w 0xd417880290056 0x2c403b80030032 0x542d08ae3005a 0x1400080a50726) (w 0x6628b866e8007 0x23f2014c2e703c9 0x60a015c01b0006 0xb8c02040038006))) (q (q (w 0xc571403d837a 0x19ca001c0050036 0x11a41ea40198032 0x1cc2ac856d0776) (w 0x5cc0b581c50a5e 0x71c09f801b0812 0x87c39a86f30e3a 0x2c043c58837041a)) (q (w 0x4d4512854b0a9a 0x27c09f87d10382 0x1f4032802b1612 0x141198171045e) (w 0x1404f80bf0006 0x153428e8734807f 0x22c05f81250356 0xfc09783c300d2))))) (q (q (q (q (w 0x1404f8b09027e 0x8bc55a403f8056 0x6200bc8c9002e 0xc0158017007e) (w 0xe00d818f000a 0x16001826d0025 0x1b6433381cb0fb1 0x5e00086c50d06)) (q (w 0x66001820f0025 0x5a00dc003145d 0x8bc1198a090c22 0xb9c5268114802f) (w 0x187441e825d00de 0x62408880e50fe2 0x16842c386230522 0x8bc1198001002a))) (q (q (w 0x14c22f812f0032 0x4c00d8949014a 0x85c10880bb0006 0xae25b8035038e) (w 0xd401580170029 0x5e00084ab096e 0xd415c8a090221 0x8f400c89970466)) (q (w 0x5c2d080530a16 0x294000801b1292 0x3cc4818066802f 0x8bc0008217002e) (w 0x2341e140178032 0x68422c802b9612 0x54001801300de 0x15201fc00d0312)))) (q (q (q (w 0x5445f854f0efa 0xe945608a090002 0x121448680610592 0x6411985010342) (w 0x400a802b08b2 0xb9c0f9801b047e 0x4c00b80a5121e 0x2b0426840418006)) (q (w 0x5a4242890d074a 0xac22c804103e2 0x8cc00080150b42 0x243c00b8019045e) (w 0x8fc0f982e7014a 0xae00d80030026 0x2404020c5bb01a9 0x294117800103b6))) (q (q (w 0xfc00180130472 0x231c4b682ab0062 0x4173802b0472 0x5c00c822f0466) (w 0xc009890f0036 0xc4020402b814a 0x8e446382ab0942 0x243c1df822f0466)) (q (w 0x6405280030026 0x8740df84a88063 0x3ac090854b0f16 0xefc11981711302) (w 0xac00c80a5121e 0xfe0018013002e 0x4ec50481bf0fa1 0x14144e0844b094e)))))) (q (q (q (q (q (w 0x121424085a1074a 0x8fc01f845903e2 0x243c1df802b0062 0x6411782330002) (w 0xc0098017014a 0x3ac088401b8036 0x8cc00281711302 0x5e00d8035002e)) (q (w 0x19743be84370d91 0x223443b81690a9e 0x190c075811d0cbe 0x14366809f0092) (w 0x400b867b035e 0x1611980030026 0x191437084370db9 0x4c0d78949025e))) (q (q (w 0x8bc002823d0006 0x296200bc54f0efa 0x8bc0d7801908be 0x228200dc0030026) (w 0x4bc322801b002e 0x4c0d789491302 0x400286bf0006 0x5e0008015045e)) (q (w 0x4ec4c087a30249 0x198410689c100d6 0x116446380390c8a 0x6bc00b807d0dca) (w 0x8bc00c80050d7e 0x1600180130002 0x26f4058401789de 0x5a410f80e501f6)))) (q (q (q (w 0x116411f823511c2 0xc0098ae3036e 0x1e2c00b8005009a 0x111c46b40178a96) (w 0x6e0db858d0033 0x4c0028ae308b2 0x2540fc402b8006 0x60409d801f0292)) (q (w 0x11641308951062e 0x6dc4c0854d0a4a 0xb4001801315c6 0x1400b802b025e) (w 0x20dc3a580a0803f 0x88c05983eb0a9a 0x14040c083bf016a 0x5c0018013036e))) (q (q (w 0x14571801f07f6 0x2c441c89d88063 0x1420b89d304fe 0x2c444b89d88073) (w 0xb2413f82850906 0xe41e884bd058e 0x1df42a5882f0062 0xb6c01689810a9e)) (q (w 0x2cc202802b025e 0x5a422c89b300c2 0x14040c080b5044e 0x7c57181b707f6) (w 0x1400b80030026 0xb6c4c088a0802f 0x4c01681f3003f 0xae00280170006))))) (q (q (q (q (w 0x58c24282e3003d 0x6dc01680170056 0x4c0028ae308b2 0x128c01a40178006) (w 0x2ac0198016803f 0x18c11a402b800a 0x5c00180130002 0x6bc002802b025a)) (q (w 0x1434001c0030026 0x1cbc3198710800b 0xe4c40040178006 0xb600189788057) (w 0x1fda018c1d90069 0x50c0b040338006 0x37c16483b106ce 0x2bfc04383b302d2))) (q (q (w 0x229c3df877d0866 0xc45940398006 0x106001875c807f 0x4c026c0031111) (w 0x15657d801280a7 0x42d0839f009a 0x18e001876280af 0xc39580810e6d)) (q (w 0x2a041348a1480cb 0x16cc0274067819e 0xc3b187c303aa 0x41c9811d00d6) (w 0x19142fa8642809f 0x1d8c3e1804f0c92 0xc1c9811d0002 0x6e287801a809f)))) (q (q (q (w 0xe6c14580390069 0x1a60018015073e 0x194403488290c9d 0x18403b80130036) (w 0x29432b804f073e 0xcb200dc3930c92 0x13e07a880f066a 0x49c12a825f069e)) (q (w 0x16a400d82c50586 0xb243c987630f4e 0x18fc32580570caa 0x190c06783930c92) (w 0x265200dc003002a 0xc3bf406d8006 0xc499801a80df 0x1f61fb803480e7))) (q (q (w 0x94c12a8329008e 0x1d8c2d482c50586 0x1a5436386c10da6 0x32406780cd0232) (w 0x6c035806d00e6 0xc05282c9002a 0x1c5c432804e808f 0x97c1438281023e)) (q (w 0x19c49281e904aa 0x16a43df82c50586 0x1d8c45387a70f86 0xe4c02380170f26) (w 0x1ac02b80150592 0xca00bc0030036 0xe4c03580171502 0x84a00bc0010036)))))))) (q (q (q (q (w 0xeec2ec851f09ee 0x1d40e68169010e 0xc123813700e2 0xe4c08980248037) (w 0x5c17182c9014a 0x127c39540478006 0x69c23881130e46 0x180416483930036)) (q (w 0x1f0c3c987a70a5a 0xb8c3b180470b96 0x6e00180a5002e 0x127c39480390e45) (w 0xe7c1cd82c9014a 0xe6001801705c6 0x6a027c9cf0e55 0x13c00dc4270862))) (q (q (w 0x143c1f583df0072 0x5c17180570726 0x143c00d40678912 0xf5a00dc4890726) (w 0x10412e88370326 0x9439587210f26 0xe4c28780390036 0x19c00b82e30592)) (q (w 0x1dc037401b8006 0x56c129860d0026 0x143c00d83df1176 0x44c385401b8592) (w 0xb241f5802591d6 0xb8c38680a50e26 0x9201cc393002e 0xe41ef870907da)))) (q (q (q (w 0x6c38887130e1a 0xb2405283930a1e 0x6e00b82e300ae 0xb8c05283930225) (w 0x270c3904025802e 0xa140eb4067809e 0x64c020406d8006 0x374036804f00ce)) (q (w 0x15c164850f008e 0x229c3df8793106e 0xb8c01a802500ca 0xc1c980a5002e) (w 0xadc3068058809f 0x840af8089008a 0x22ec0b2815b04ca 0x143c0b4804f07be))) (w 0x9400b82e1073e 0x43 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,129),(2,432),(3,15089733908562725388294),(9,1425454),(10,1491030),(11,14966988944),(12,9298244511517398925472),(13,8966135555948200878167),(14,131953946189999),(15,134155586650226),(16,8929242067800782364759),(17,139104395944096),(18,129207784693969),(19,1094503917638443208),(20,1932160244524965910),(21,1053962723422060682),(22,213009),(24,842266599142613106),(25,180238),(26,1982578),(28,1049462972958253146),(30,1085498366979473553),(31,385050),(32,62129386946608),(33,8634076146024165474418),(35,1035952174076141582),(36,16980582545),(37,1288129559791099958),(38,385046),(39,73148498606895096822161450),(40,130857521233966),(41,1425430),(42,16711417902),(43,16711934161),(46,139102919475354),(47,1288149352678916110),(49,428),(50,76171182126839185881825367),(52,67405326002262246324789339),(62,129208120033394),(67,576520133112717354),(72,1121518366428995729),(73,819740900195745819),(75,931005871429744064899861381174),(76,70374851690515),(77,128108070961174),(80,1135043460707270770),(82,2072799),(84,1135035763588563019),(91,1080983769819512859),(99,16174686254),(101,157233853874183),(107,157246269816879),(109,32438948700182),(116,4464621029226359218201),(119,846816880043501910492797386774),(126,1071983718196256934),(128,1116978477884399644),(129,8191345281055680061597),(131,8191345281055344517259),(133,8634112154473641828406),(134,124258908258418),(142,86),(162,12618608874393092939858),(166,1121518363744641169),(170,9298244509317503516857),(183,76171182126845784897667119),(188,72544183072845150305345590),(189,163425616307353245215308726278),(194,1094503917571219660),(207,108203325485551235583762519),(217,886440030015632504590749614167),(229,119859250954267),(230,122607359049743),(239,133055068422323),(240,12618689972180458864728),(242,1932092624492707862),(243,1010196854678500961020067512386),(247,101166815117457),(249,12349464721),(253,136904768585912),(256,1121518367771197585),(257,508932599234871313),(264,2072814),(265,104584702257691367991099411),(276,9187577560622870315190),(280,14832836817),(286,16980582641),(292,36057905843616694573881031557210382358),(299,309521584144435491191459954722),(300,563016481593237611),(305,576519582283071558),(307,109412398879118454434881627),(308,100065222246415),(326,23),(336,183624683593798),(347,53198639723788536736989320),(357,157233853972505),(366,14228791441),(381,12470512453668838203410),(399,576529479565672540),(402,136351924822074),(403,136349106503695),(415,9335142501064415805644),(422,12618707921701272477778),(430,1071985919098724522),(449,120960977617050),(452,999917875270754449),(485,9187523493234663153830),(495,1071984270166999249),(508,136351656386614),(527,15052993570294320398402),(530,8670992143371883397274),(532,1062978719843737770),(538,153825742750172195952898288657786420150278),(539,1504264404861640721),(543,511805451490984386646572047264784639754274),(573,1058448728716075162),(574,1094503917571096746),(607,9335169527061367455956),(614,124525262923408076350095440),(624,16175194158),(627,68727262290027),(636,138548129792015),(646,3539072),(653,14351864145614343323654),(658,3449143),(661,3547451),(662,3383424),(675,1540297598853333017),(701,8590147606),(702,3547447),(708,136355885244595),(720,1490967),(723,2744448),(724,3514703),(729,157236001693710),(730,576524531696156754),(741,3514715),(751,1288149352678916118),(770,7708172398800220013494626989596701),(773,12349472913),(777,100957481266341228285886534),(778,1099011914909565140),(781,12618090910408166268950),(782,73148646162831085275332746),(792,576527279736946744),(795,76171292834334579537576138),(828,183623811121199),(857,8929066404873044705419),(858,16175055023),(932,157236270161942),(935,1035947773545725979),(936,576527280542253112),(937,3481959),(940,58829979476015),(943,3547423),(944,70374851567630),(945,3506304),(953,1094477525801844870),(961,1507473),(965,3416379),(969,3440768),(970,16980353224),(972,139102919065754),(979,3449175),(980,1932092074401251350),(982,32438411804694),(991,3481963),(992,3416445),(993,3514655),(996,14315123807345938333762),(997,136903694680231),(998,8781708627814328426662),(999,1062978718233223343),(1002,1094504467595583658),(1017,576509136654090295),(1018,136904030511321),(1021,138554573168849),(1023,3449203),(1024,8634076146023963771018),(1028,8633918497494601515146),(1031,247615514018863101733507317766),(1032,4612203994514123972650),(1039,1071985919098314891),(1044,129205167054990),(1048,1071952929722867854),(1051,3449191),(1052,14832853192),(1054,999919527894032538),(1056,16711885004),(1064,16040878255),(1077,9335174031210683621558),(1078,14564253830),(1081,819750799357165583),(1087,1288079527045947421),(1089,563016481593032760),(1091,563012083009585200),(1104,19193315345),(1107,3473536),(1112,157234122432534),(1117,130857387704518),(1120,8781713157805590659276),(1127,70374851567638),(1128,576517383058546710),(1131,9298244511517399384240),(1132,3514711),(1135,130307027828941),(1137,576491542320398358),(1138,4722911466257004249113),(1139,13208413754460270772294),(1140,68727597850716),(1141,563012083009781840),(1145,101716571013262),(1147,1121527164602958040),(1149,981896882577539271),(1150,15772475614),(1152,1099011915781652655),(1155,172629432950826),(1158,1085498367650988208),(1159,15503966383),(1165,1085489570752209041),(1170,1504261105521393678),(1171,8670987648018593210506),(1172,133605831123122),(1182,123623216985055448723996682),(1189,122059549286545),(1190,12507189738243388162054),(1194,4722911482202137485337),(1208,247615514129584100224161562642),(1214,673487741355767225429839192078),(1216,450583),(1217,981870489264152590),(1221,981901281160921287),(1224,94909310753744476157894682),(1225,76171477315286115515269330),(1227,9335151511563212128460),(1232,1071983720075436198),(1233,2028448957264014187361744988528646),(1234,8929066404872709161106),(1238,15772401839),(1242,9298280541963954241712),(1250,1135033558256771143),(1253,9298276032309361516649),(1255,9150639029324163661929),(1257,1630361895557619754),(1258,15503941807),(1260,120960977551514),(1262,8633913996085943459883),(1268,9150404784419448447030),(1280,129208119943343),(1281,11437499272096421175318),(1289,12482723863),(1294,28455182449),(1297,1396163716999208998),(1298,1288061932712206361),(1301,19193520150),(1303,1450030),(1316,1396207697397170198),(1318,792729753094307879),(1319,14698127514),(1325,157236001693713),(1330,1071953479478657070),(1334,157236001628185),(1338,1080983767806246939),(1340,70374851321870),(1344,119858981978135),(1353,157234122432526),(1357,837755302261776400),(1359,1288161447306821744),(1360,13355960682153648021546),(1362,1080990361923018823),(1363,1117012566838542363),(1387,15503966254),(1389,1288155949748682854),(1391,14020088512500852285469),(1397,981863892194385942),(1399,576510784042360857),(1401,16712081568),(1402,122060287844497),(1403,100066027339799),(1404,16040943662),(1405,16711540896),(1406,109412398870107955571154991),(1407,13356005721448725102683),(1416,10552654602935479500891),(1420,1288161447038025775),(1421,842269349062525062),(1422,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2484265 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x94c0af81cd0589 0xb2428783df1176 0x10420589ce808b 0x13c0e681a708e2) (w 0x1940108045008e 0x1d8c30085a9004a 0xe4c00d80350a5a 0xb8c02b82c9014a)) (q (w 0x6e08e8003002e 0xc17884ad0b69 0x1b2c472866c8043 0xd449481bf0002) (w 0x1cbc39882dd0042 0x6c00b80570e16 0xc0528393023a 0x1160d881cc8083))) (q (q (w 0x274c03b81690026 0x6c00b82c9124a 0x9402088a70f7e 0xf7c0d940258006) (w 0x20dc012870d0072 0x15c1c9850f0f26 0x47400d801705c6 0x6e00185a70006)) (q (w 0xc7a012c1b30ded 0x167c30982a10546 0xb1401d8075000e 0xc3b185a90582) (w 0x11c40d3860a8073 0x220c10481e3087e 0x124c17a80390646 0xef401a84ad0b6a)))) (q (q (q (w 0x185c41b87ff004a 0x1c3429687930c02 0x1c4437586990e26 0xb7418383b30dee) (w 0x15c00b82e30036 0x10241c980a50592 0xa1c1ab40258006 0x3d4109403981f2)) (q (w 0xdb421e84fe8077 0xb0c0388007083e 0x1a6c38a803b101e 0x172c01a83bd0e46) (w 0x18843d387c30b52 0x14b43c987630042 0x95412e82410766 0xd42020c00304be))) (q (q (w 0xe4407800703ce 0x1e9c3e185cb0076 0xd417887930ec6 0x1c743518727077a) (w 0x97412a825f0082 0x1b92003c0030482 0x1b7201cc057120e 0xef448386e111ce)) (q (w 0x14ac01c8021006a 0xecc3c9850d106e 0x1fec21581690f9e 0xb0413f86790026) (w 0xb741838025000e 0x15c00b82e30036 0xc28780a50592 0x19e44b882c2800f))))) (q (q (q (q (w 0xbc41a6402180ee 0x1c39e83bd006a 0x1d8c2d487930f4e 0x29400d802500ae) (w 0x27141e940258006 0x1cdc01289cb0e52 0x1e4c41b83b3000e 0xb8c00d87630b52)) (q (w 0xc0528057002e 0x8240f94007823a 0x4419c880e804b 0x94c13282c10fe6) (w 0xce412b40118006 0xfac23584d90c62 0x288c09d801107ce 0xec0108013004a))) (q (q (w 0x1e9c3e185a90b96 0x1bb430086170a4a 0x1d8c397869d0e2e 0x1a4365852d0f26) (w 0x5c16e830705c2 0xefc28782c900ae 0xc08e801b000e 0x73449e40118002)) (q (w 0xa241418169083e 0xfc42088413034e 0x10cc44387c30f7e 0x1c2c3b188a711d6) (w 0x1c4438386eb0d32 0xb7418383b30022 0xb2402b80170036 0xc08e80070726)))) (q (q (q (w 0xec21c89a28023 0x95412f84110586 0x1f0c2d485cb0f7e 0x229c13182850f4e) (w 0x1c6439587930ec6 0x4438686ef0d3e 0xb7418383b3023a 0xb2400b82e30036)) (q (w 0x4600180070726 0xec20880710869 0x1efc12a825f124a 0x1e9c3e185a90b96) (w 0x1e4c3b188a704c6 0x1c4c39b87310152 0x1c1438f86a50dea 0xc1c1d980070022))) (q (q (w 0x5c171801b05ba 0xc1c980a50592 0x463ea8034800f 0xd200bc4a10069) (w 0xef401a401b894a 0xe63b980348043 0xd201dc00309ad 0xc0401a404185fa)) (q (w 0x13e00184fa808f 0xf0202bc00309f9 0xc47140598912 0x19e00187f280cb) (w 0x12fa034c9930069 0xc296406d8912 0x1ce001875080df 0x229a03fc0030f25)))))) (q (q (q (q (q (w 0xc2bd40818006 0x21600186048107 0xd2044c6150069 0x18dc01a408b8452) (w 0x23e24486b2811b 0xd204ac9010069 0x21ac01a4027804e 0x28e23e8034813f)) (q (w 0x233a053c0031305 0xc57540ab8006 0x2c6244861c815b 0x2bba059c489067d) (w 0xc46840b58006 0x2f60018a788177 0x2692043c003010d 0xc04d40c38912))) (q (q (w 0x32600189548137 0xd2066c0030ec1 0x12240f04035830a 0x34e24481de81a3) (w 0x92204cc0030131 0xc13140d58006 0x11640db80188007 0x15e25580568033)) (q (w 0x1afa06cc5a10105 0x18c3e1822f1162 0x20a06ec5a10cf6 0xb9c1c180df81ca) (w 0x1b14420837d065a 0xccc03188d90c36 0x197a070c5a1002a 0x38436889e901aa)))) (q (q (q (w 0x18c46c85a10c36 0x5419980dd0da6 0x11944be812481ab 0x6bc366864310e6) (w 0x13c11f81bb0372 0x1f0c01d865f025a 0x82429a86170c42 0x12b4441806f00c6)) (q (w 0x190a01dc0d50666 0x1b141c980911142 0x18c3e188d90c36 0x1b441a280150b42) (w 0xee06a83330076 0xb9c36280df06c1 0x18c46c85470c36 0xe3c19980150b42))) (q (q (w 0x384368865f014a 0xee06a803b0da6 0x24630d87a700fd 0x1afa06ac1bf0035) (w 0x3760608749045a 0x5403187c30cbe 0x3861c980df8d8a 0xe22071c5a10065)) (q (w 0x1f0c06e40e78256 0x197c08186c500c6 0xb741898231002a 0x133206ec0e101ce) (w 0x1bc36886c907da 0xecc22f88ba81e3 0xc57f801304a6 0x10c362400395fa))))) (q (q (q (q (w 0x3c401a86cb0006 0xec3698a1d0f7e 0x37411986bf0d9a 0xb2413c82e305ba) (w 0x4ac0a683f91296 0x37a001c0e101ce 0x4ac00183ad0702 0x1ac071400381c2)) (q (w 0x352001c0030c86 0x1ea403140438956 0x66117801881ab 0xc2404e894d05f5) (w 0x1d412e80bb01aa 0xde0198083006e 0x904374898101a9 0x4360409d848a))) (q (q (w 0x29447e409d813a 0x29428183a881bb 0x37c47b806881bf 0xa5c044800d0606) (w 0x28c008825104e6 0x8422d835d006a 0x23ec051403580fa 0x93403e845b06ba)) (q (w 0x9a01ac021006a 0x262c00b806909be 0x22606e807d0042 0x224010845b11ed) (w 0x2244c580688113 0x116c460824b00d3 0x22606e807d0042 0x116c044824f1181)))) (q (q (q (w 0xfec01340898042 0x374127808d049a 0x9e01a80890842 0x9c06e806900f9) (w 0x2340ab890c80d3 0x116c12589a104ee 0x108406e807d0042 0x1a401380350112)) (q (w 0x1c407c8122804f 0x1a628787cc806b 0x1c605c82050b41 0x1f63378a6d0d6d) (w 0x8540a783cb07cd 0x13b2044c3ff0a1e 0x8fc2d0839d0136 0x4a046c001042e))) (q (q (w 0x6e457d80bb02de 0x55c03880a5023a 0x57c276839d0666 0xa038c08d02ba) (w 0xccc0dc805b00ce 0xaec0ae815f09da 0x94c43680090536 0x2241f381fb002a)) (q (w 0x1c052844d00e2 0x13b41ca81570a1e 0x2bcc046815d02be 0x5740af84ed073a) (w 0x1f2c0344007811a 0x2bec096839d046a 0x14c10b80a5035e 0x1e00380010b42))))))) (q (q (q (q (q (q (w 0x14e2d980611051 0x18c3e182cb0cdd 0x16e00086cd01ca 0x2022034c0010d99) (w 0x15c00d401d803a 0x36c2a581bf0f82 0x1a2c39b80cf1162 0xd841b3838100ba)) (q (w 0x1bfc370804700b6 0x43200dc0010d9a 0x6c0058039084a 0x3402d804706ca) (w 0xefc487880880af 0x2c01c8057021a 0x3402d80470036 0xe0454f401b8726))) (q (q (w 0x16c03187c306c2 0x16ca02bc393015e 0x1c603187c300ee 0x1b340c080898026) (w 0x2bc006880103a6 0x280402c408d80b6 0x114c04680890852 0x74c366883d0036)) (q (w 0x16c057800d1002 0x1741c980570dfe 0x7202bc05b015e 0x35a00ec00d03a6) (w 0xaa044c0630f86 0x34044801308f6 0x11ec03e400d80b6 0x16c03187c30dfe)))) (q (q (q (w 0x117c0a5883080fb 0x228400980610ca2 0x18c3e180710066 0x33c1988aa5019e) (w 0xb9c03e801d0d9a 0x18c46c800d0dfe 0x4a006c05700b6 0x8240948b1903de)) (q (w 0x2284032868b0ca2 0x1f0c33780bf144a 0x436681c700c6 0x3600d800d0dc2) (w 0x1c3411680b50dc1 0x24200dc66f001a 0x6c366401d8666 0x29d4041401b8002))) (q (q (w 0x1a44c0800d0036 0x15e4c080828037 0x146a02dc09d0f91 0x2740bd4069813a) (w 0xde04e803680fb 0x10e039804300c9 0x1f2025c0010095 0xa144e984110316)) (q (w 0x18c24781e480e7 0x83406280c900ca 0x1f6055871080cb 0x6d40f981590345) (w 0x23601f80128113 0x131447483710201 0x26e08086908123 0x20a04ec19d0025))))) (q (q (q (q (w 0x30403e40a381ea 0xa34055407d867a 0xc9408e807d0cce 0x10e404340af8726) (w 0x1a4397816900b6 0xc9c03a8053008a 0xcc3e180f90026 0x18c04180a3009a)) (q (w 0x304057800107f2 0x1c4439e871d0d46 0x47419e833b066e 0x1a022c0a50726) (w 0x11602280538726 0x21fc02dc22d0cb1 0x18c3e1800107f2 0xe4c3338665015e))) (q (q (w 0x1e1c98007008a 0x3442d0806501dd 0x2ea022c06311b2 0xa402140658182) (w 0x112014c20d00c6 0x1c1c9811d0002 0x11603287268087 0x824511813b01f9)) (q (w 0x94c45086550f06 0x1403387c30afa 0x30400086d100c6 0x1c08e850f008a) (w 0x1b140498082808b 0xe4c01480658006 0x1c08e80450086 0x199a003c0010b42)))) (q (q (q (w 0x3b402d40298726 0x1c05580830cc2 0x1c01480010b42 0x2284322400780a6) (w 0x1b2452d864c8053 0x116001867a8087 0x1ad2029c0071359 0x2604001405b800e)) (q (w 0x16e02d801280cf 0x4a008c4310021 0x1c288405380a6 0x4c003890e80d3) (w 0x24e5268012810f 0x4a051c0071235 0x1d4065407980f2 0x2b40128a02814b))) (q (q (w 0x39a012c07f0a4a 0x9436c8645003a 0x28ac2ef80131142 0x18c3e1811d019e) (w 0x2bd43ca401d800e 0x2b7c13483ab0da6 0x1afc33d805f0096 0x1b44001803b0d8a)) (q (w 0x18c31087c3003a 0x76003800100de 0x18c3e18a2b15ad 0x17e003811d019e) (w 0x1afc365875915ad 0x9e013805f0d8a 0x760038001003a 0x2be1d58af51071)))))) (q (q (q (q (q (w 0x2ba05ac0e5149d 0x472057c007025e 0x744ea801300e2 0x19ec075803e8173) (w 0x4c05c86bf0006 0x76000801d13aa 0x2284012814d0c89 0x177c515812d0026)) (q (w 0x18c3e1811d019e 0x1b4a012c007003a 0x14ac13480850092 0x1405386210b96) (w 0x19ec362806f00c6 0x9435f80010006 0x4013801d0002 0x440274025800e))) (q (q (w 0x22c3d684ab02d2 0x3ac4c880210b42 0x2a4c2a587c10f16 0x4635f867b00ee) (w 0x1b344ee85a10405 0x12411e809f0c86 0x1c400180110da6 0x44ea8013023a)) (q (w 0x190a008c025003a 0x19ec05780eb005a 0x17c001803b0d7e 0x4600080250022) (w 0x1c05787f50401 0x8607280d8803b 0x4c322845d0111 0xcc02688a100c2)))) (q (q (q (w 0x9603187c31426 0x2a9c333807d01d1 0x20c05580b70e9e 0x6940b4821a804f) (w 0x14940e381f90276 0x184002852b00fe 0x3ac22e80450066 0x402680830026)) (q (w 0x2b6c33b8036805b 0x394075811d149e 0x4403180830f86 0xb201dc02d0692) (w 0x472016c025051a 0x2ac3a78699006e 0xec01680110106 0xf2012c025051a))) (q (q (w 0x2d4041402d800e 0xde00080031302 0x2a6c09787990469 0x20c01980e500d6) (w 0x82404b403b806e 0x2bc00e81f30666 0x19ec0258a9304d2 0xec4c086bf0d9a)) (q (w 0x185c03187c3006e 0x1a4230800100de 0x8d200ec011004a 0x7601b801d0046) (w 0x1f0c04188a11535 0x12c35f402380c6 0x7409780231302 0xdc00080630f86))))) (q (q (q (q (w 0x198407486e4803b 0xccc01386dd0dc2 0x534073811d0b42 0x4001812d003a) (w 0x19a008c0070022 0x2b401440238002 0x1f0c00e80110046 0x72c02b401180c6)) (q (w 0x4600e80110047 0x4008828d00c9 0xe3c0aa4011803a 0xb8c0de80a3047e) (w 0x2b458e4027825a 0xc4c080270066 0x4400e8001004a 0xb422c808c804b))) (q (q (w 0x7401281cb0022 0x7401280228023 0x1b1413480cc8047 0x4401180278d7e) (w 0x9a008c01d0002 0x72c008812f00ae 0x46000801d004a 0x237a00ec0070751)) (q (w 0x1c0834023800e 0x1e00380b0804b 0x4a013c1b50025 0x5fc00940298302) (w 0xde4288012805b 0x4a01dc08f0025 0x249c009403d91e6 0x11604a8012807f)))) (q (q (q (w 0x4a024c1f30025 0x64009404b9636 0x6601782b68027 0x193a017c98103f1) (w 0x864008404d9142 0x15e1178010809f 0x8ac01d80d30055 0xa4008405f8022)) (q (w 0xe601c80108053 0x42032c22d0021 0xb400840678456 0x1ae1118010805b) (w 0x42018c0310021 0xfc008403b8076 0x960128010807f 0x42037c0c30021))) (q (q (w 0x4c008404b8096 0x4e02780728023 0x12c01c80470219 0x7e403080928073) (w 0x15f43af80cf0b66 0x1b4c4f48490808f 0x2044369404f8216 0x130c02240718d92)) (q (w 0x2a84386404580d6 0x207c01f40738e46 0xec01f407d95f2 0x264009403f80fa) (w 0xfe02c803e8027 0x16627080c71369 0x1cc405483b50025 0xd404087bf0e52)))))))) (q (q (q (q (q (w 0x1b2009c0050ebe 0x8e1bf80b30046 0x10dc193819f0c9d 0x1f0c05785b30086) (w 0x2043a980630b52 0x8c027805b001a 0x23643ff81450666 0x18c03f82e705fe)) (q (w 0xec014804b0056 0x14c02f400d802a 0x96432b400d801a 0x8e02686550ca2) (w 0x2284011812f0031 0xa400340199302 0xec006800b00de 0xdec0208382800f))) (q (q (w 0x3601680388017 0x942c484e1132d 0x8e1bf805d0422 0x236402383f90289) (w 0x28bc00a8063000a 0x19c1738025837e 0x1c02983bf001a 0x3c01184c3002e)) (q (w 0x2c006803100ce 0x360038053077e 0x18c19988d90289 0x276414c82ad003a) (w 0x3e01582e706fe 0x2c007804500d1 0x14c0068009002a 0x940334007800e)))) (q (q (q (w 0x2401582e7000e 0x2a02003c053001a 0x18c3e18125017a 0x1c4c408870a8013) (w 0x244009400b8e12 0x26c05e80751622 0x2c03187c300ca 0x6c006c03f02d2)) (q (w 0x3e00380570096 0x228400982670c99 0x1f0c4c080a5009a 0x4e04087bf00c6) (w 0x142001c00302f1 0x31c09788d700f6 0x299200bc4e10022 0x6e27088d702b6))) (q (q (w 0x15c0168017001d 0x1c32007c007007e 0x64366400b8016 0xb401f8065001a) (w 0x1ca006c0630f86 0xc4c0804d0026 0x18c3e1800d004e 0x5a400580810f7e)) (q (w 0x2604001400d807e 0x340308079024a 0x5a400580630f86 0x2457b4003807e) (w 0x2603187c3024a 0x31c096801b00c2 0x15c00780030022 0x9a2001c007007e))))) (q (q (q (q (w 0x19c00481bf005e 0x12411f813b025a 0x142be803d013a 0x194004400d945e) (w 0xc004c00d00c2 0x1ac0504003800e 0xa41df800300ae 0xc00380088007)) (q (w 0x1b2c03886cc8007 0x193c408864c800f 0xa006c4f90ca2 0x228400640038042) (w 0x15409789810066 0x1f0c02b8059000e 0x14c001816900c6 0x1a22006c05300be))) (q (q (w 0x3b434886871022 0x1c4c0808314ea 0x15c09680590016 0x24001816900aa) (w 0x132003c053001a 0x1f0c55289c509ce 0x54146806301aa 0x7c25582e7025e)) (q (w 0x16c02a806b021a 0x26034803700a6 0x1841348a490139 0x6fc002857d0066) (w 0x85c024828d00ce 0x1c02b8009145e 0x21c00080210006 0x80e300ee)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h84 h94 h95 h96 h97 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2484265 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1390 u95 95) u123 123),Z2690,Z3826⟩,⟨Z372,(R u39 Z1854 39),(R Z2907 u128 128),(R Z3950 u107 107)⟩,⟨Z652,Z2109,(R (R Z3202 u30 30) u61 61),(R Z4121 u107 107)⟩,⟨Z1064,(R u112 Z2359 112),Z3593,Z1064⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1473 u31 31) u61 61),Z2736,Z3873⟩,⟨Z429,(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2166,Z3327,Z4153⟩,⟨(R Z1179 u95 95),(R u112 Z2472 112),Z3680,(R Z1179 u95 95)⟩⟩,⟨⟨Z218,(R u34 (R u1 Z1663 1) 34),Z2778,Z3900⟩,⟨(R u15 Z519 15),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3016 u90 90) u114 114),Z4036⟩,⟨Z936,Z2243,Z3434,Z936⟩,⟨Z1236,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724,Z1236⟩⟩,⟨⟨Z300,(R u39 Z1765 39),(R Z2855 u103 103),(R Z3924 u76 76)⟩,⟨(R Z590 u16 16),(R u112 Z2055 112),Z3112,Z4061⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2325 u125 125),Z3506,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2642 u123 123),Z3787,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1394,Z2700,Z3835⟩,⟨Z400,(R u39 Z1868 39),Z2912,Z3956⟩,⟨(R Z665 u79 79),(R u34 Z2119 34),(R u94 Z3223 94),Z4127⟩,⟨(R (R Z1074 u81 81) u86 86),(R u112 Z2368 112),Z3613,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z141,Z1490,(R Z2748 u125 125),Z3881⟩,⟨(R u65 Z447 65),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u96 Z817 96),Z2185,Z3337,Z4157⟩,⟨Z1185,(R (R u112 Z2482 112) u128 128),Z3686,Z1185⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R Z1729 u2 2) 34),Z2787,Z3908⟩,⟨(R u15 Z525 15),Z2011,Z3083,Z4044⟩,⟨(R u84 Z949 84),Z2276,Z3460,(R u84 Z949 84)⟩,⟨Z1251,(R u34 (R u18 Z2560 18) 34),Z3738,Z1251⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1800 34),Z2877,(R Z3932 u76 76)⟩,⟨(R u15 Z620 15),Z2065,(R (R Z3119 u123 123) u128 128),(R Z4081 u107 107)⟩,⟨Z1023,Z2335,Z3538,Z1023⟩,⟨(R u18 Z1303 18),(R Z2646 u123 123),Z3793,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u84 Z1425 84) 96),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨(R u1 Z414 1),Z1887,(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R (R Z694 u16 16) u30 30),Z2140,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4131⟩,⟨Z1130,Z2380,Z3635,Z1130⟩⟩,⟨⟨(R u84 Z186 84),(R u94 Z1536 94),Z2753,Z3885⟩,⟨Z455,(R u98 Z1937 98),Z2977,Z4026⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2196 u47 47) u59 59),Z3363,Z4161⟩,⟨(R u84 Z1214 84),(R (R u112 Z2487 112) u128 128),Z3703,(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u86 86) u114 114),Z3914⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u39 Z2018 39),Z3088,Z4048⟩,⟨(R u84 Z953 84),(R (R Z2297 u47 47) u61 61),Z3465,(R u84 Z953 84)⟩,⟨Z1260,Z2610,Z3756,Z1260⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u34 Z1813 34),(R Z2883 u55 55),(R Z3937 u76 76)⟩,⟨Z628,Z2076,Z3177,Z4097⟩,⟨Z1033,Z2339,Z3543,Z1033⟩,⟨Z1355,Z2664,Z3803,Z1355⟩⟩⟩,⟨⟨⟨Z113,Z1447,Z2727,Z3860⟩,⟨(R u1 Z421 1),(R (R Z1901 u97 97) u103 103),Z2946,Z3997⟩,⟨Z719,(R u98 Z2154 98),(R (R Z3290 u32 32) u48 48),Z4145⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2465 112),Z3642,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u94 Z1644 94) 96),Z2761,Z3892⟩,⟨Z512,(R u98 Z1948 98),Z2994,Z4031⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2231,Z3397,Z4165⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2512,Z3718,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨Z275,Z1754,(R u127 Z2841 127),(R Z3918 u76 76)⟩,⟨Z579,(R Z2037 u48 48),(R Z3093 u59 59),Z4055⟩,⟨(R u84 (R u82 Z998 82) 84),Z2303,Z3493,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1280,(R (R Z2620 u55 55) u59 59),Z3773,Z1280⟩⟩,⟨⟨Z332,(R u98 Z1836 98),Z2897,Z3943⟩,⟨(R u15 Z633 15),Z2088,(R Z3198 u61 61),(R Z4116 u107 107)⟩,⟨Z1043,(R Z2355 u48 48),Z3575,Z1043⟩,⟨(R (R Z1367 u31 31) u59 59),Z2679,Z3809,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1391 u123 123),(R u84 Z2691 84),Z3829⟩,⟨(R Z374 u16 16),(R u39 Z1855 39),(R Z2909 u128 128),Z3951⟩,⟨Z654,(R (R Z2112 u97 97) u107 107),Z3220,(R Z4122 u107 107)⟩,⟨Z1069,Z2361,Z3594,Z1069⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1478 94),Z2739,Z3874⟩,⟨(R u65 Z440 65),(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2172,Z3328,Z4154⟩,⟨(R Z1180 u95 95),(R u112 Z2474 112),Z3682,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1666 1) 34),Z2779,Z3901⟩,⟨Z521,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3017 u90 90) u114 114),(R Z4039 u107 107)⟩,⟨Z937,(R u112 Z2261 112),Z3452,Z937⟩,⟨Z1239,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733,Z1239⟩⟩,⟨⟨(R u39 Z304 39),Z1770,Z2859,(R Z3926 u76 76)⟩,⟨(R Z591 u16 16),(R u112 Z2057 112),Z3113,Z4062⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2326 u125 125),Z3521,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1290 18),Z2643,Z3789,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1397,Z2707,Z3837⟩,⟨Z404,Z1872,Z2920,Z3957⟩,⟨Z671,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),Z4128⟩,⟨(R u18 Z1083 18),(R u112 Z2369 112),Z3620,(R u18 Z1083 18)⟩⟩,⟨⟨Z146,(R (R Z1499 u95 95) u125 125),(R Z2750 u125 125),Z3882⟩,⟨(R u65 Z449 65),(R u34 Z1922 34),Z2965,Z4020⟩,⟨(R u112 Z818 112),(R (R Z2191 u47 47) u59 59),Z3339,Z4158⟩,⟨Z1192,(R (R u112 Z2484 112) u128 128),Z3688,Z1192⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z2793,Z3910⟩,⟨(R u15 Z529 15),(R u39 Z2014 39),Z3085,Z4045⟩,⟨(R u84 Z950 84),Z2281,Z3462,(R u84 Z950 84)⟩,⟨Z1254,(R u34 (R u18 Z2561 18) 34),Z3739,Z1254⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u34 Z1802 34),(R Z2880 u55 55),(R Z3934 u76 76)⟩,⟨(R u15 Z621 15),Z2067,(R (R Z3120 u123 123) u128 128),Z4083⟩,⟨Z1025,Z2336,Z3539,Z1025⟩,⟨Z1341,Z2647,Z3794,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1427 96),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R u1 Z415 1),Z1888,(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z2145 98),(R u63 Z3265 63),Z4132⟩,⟨Z1135,(R u127 (R u112 Z2411 112) 127),Z3637,Z1135⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u96 (R u94 Z1542 94) 96),Z2755,Z3886⟩,⟨Z460,(R u98 Z1942 98),Z2978,Z4028⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3366,Z4162⟩,⟨(R u84 Z1215 84),Z2488,Z3706,(R u84 Z1215 84)⟩⟩,⟨⟨Z249,Z1746,(R (R Z2805 u86 86) u114 114),Z3915⟩,⟨Z568,(R u39 Z2021 39),Z3089,Z4049⟩,⟨Z961,(R (R Z2299 u47 47) u61 61),Z3467,Z961⟩,⟨Z1273,(R (R Z2615 u55 55) u59 59),Z3763,Z1273⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1826 98),(R Z2884 u55 55),(R Z3938 u76 76)⟩,⟨(R u15 Z630 15),Z2077,Z3188,Z4099⟩,⟨Z1037,Z2348,Z3559,Z1037⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2671 u20 20),Z3805,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2729,Z3861⟩,⟨(R u1 Z423 1),(R (R Z1904 u97 97) u103 103),Z2947,Z4005⟩,⟨(R u15 Z735 15),(R u98 Z2157 98),Z3317,Z4147⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2466 112),Z3665,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u94 Z1646 94) 96),Z2762,(R Z3895 u76 76)⟩,⟨(R u15 Z513 15),Z1955,Z2997,Z4032⟩,⟨Z917,Z2232,Z3399,Z4166⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2513,Z3719,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1755,(R u127 Z2843 127),(R Z3920 u76 76)⟩,⟨(R Z586 u16 16),(R u112 Z2051 112),(R Z3094 u59 59),Z4057⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2307,Z3495,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2621,Z3774,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1837 98),Z2898,Z3944⟩,⟨(R u15 Z634 15),Z2089,(R (R Z3199 u30 30) u61 61),(R Z4118 u107 107)⟩,⟨Z1044,(R u112 Z2356 112),Z3578,Z1044⟩,⟨Z1370,(R u84 Z2680 84),Z3810,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1392 u95 95) u123 123),(R u84 Z2692 84),Z3830⟩,⟨(R Z378 u16 16),(R u39 Z1866 39),(R Z2910 u128 128),Z3953⟩,⟨Z663,(R (R Z2114 u97 97) u107 107),(R u94 Z3221 94),(R Z4123 u107 107)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2363,Z3595,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R u94 Z1479 94),Z2745,Z3875⟩,⟨(R u65 Z443 65),(R u34 Z1912 34),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2174,Z3333,Z4155⟩,⟨(R Z1181 u95 95),(R u112 Z2476 112),Z3683,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1668 1) 34),Z2781,Z3902⟩,⟨Z522,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3071,Z4040⟩,⟨(R Z938 u20 20),(R u112 Z2266 112),Z3456,(R Z938 u20 20)⟩,⟨Z1247,(R u34 (R u18 Z2551 18) 34),Z3735,Z1247⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2871,(R (R Z3929 u76 76) u107 107)⟩,⟨Z618,(R Z2060 u103 103),Z3117,Z4063⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2328 u125 125),Z3524,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u18 Z1296 18),(R Z2644 u123 123),Z3791,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,Z2710,Z3839⟩,⟨Z405,Z1877,Z2921,Z3958⟩,⟨(R (R Z692 u16 16) u30 30),(R u34 Z2126 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4129⟩,⟨(R u18 Z1089 18),(R u112 Z2370 112),Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨Z159,(R u96 (R u94 Z1529 94) 96),(R Z2751 u125 125),Z3883⟩,⟨(R u65 Z450 65),(R u98 Z1932 98),Z2966,(R Z4023 u107 107)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2193 u47 47) u59 59),Z3341,Z4159⟩,⟨Z1198,(R (R u112 Z2485 112) u128 128),Z3691,Z1198⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R (R Z2801 u86 86) u114 114),Z3912⟩,⟨(R u15 Z530 15),(R u39 Z2015 39),Z3086,Z4046⟩,⟨(R u84 Z951 84),Z2283,Z3463,(R u84 Z951 84)⟩,⟨Z1256,Z2594,Z3741,Z1256⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z1810 34),(R Z2881 u55 55),(R Z3935 u76 76)⟩,⟨(R u15 Z622 15),Z2068,(R (R Z3122 u123 123) u128 128),Z4093⟩,⟨Z1027,Z2337,Z3540,Z1027⟩,⟨Z1343,Z2652,Z3799,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 Z1429 84),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R u1 Z417 1),Z1898,(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨(R (R Z697 u16 16) u30 30),(R u98 Z2148 98),(R u63 Z3266 63),Z4141⟩,⟨Z1141,(R u112 Z2462 112),Z3639,Z1141⟩⟩,⟨⟨Z194,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2756,Z3890⟩,⟨Z471,(R u98 Z1943 98),Z2990,Z4029⟩,⟨(R u18 (R u1 Z838 1) 18),Z2226,Z3392,Z4163⟩,⟨(R u96 Z1216 96),Z2499,Z3707,(R u96 Z1216 96)⟩⟩,⟨⟨Z261,(R u39 Z1751 39),(R u127 Z2834 127),Z3916⟩,⟨Z573,Z2027,Z3091,Z4051⟩,⟨(R Z969 u81 81),(R (R Z2300 u47 47) u61 61),Z3488,(R Z969 u81 81)⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z3765,Z1274⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u98 Z1827 98),Z2888,(R Z3939 u76 76)⟩,⟨(R u15 Z631 15),Z2080,Z3191,Z4101⟩,⟨Z1038,Z2349,Z3560,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2673 u20 20),Z3806,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2732,Z3866⟩,⟨(R u1 Z424 1),Z1905,Z2948,Z4007⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z2160 98),Z3318,Z4149⟩,⟨(R Z1176 u95 95),(R u112 Z2468 112),Z3668,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1649 96),Z2767,Z3896⟩,⟨(R u15 Z517 15),(R u39 Z1959 39),Z3003,Z4033⟩,⟨Z934,Z2233,Z3405,Z4167⟩,⟨(R u96 Z1228 96),Z2525,Z3721,(R u96 Z1228 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u39 Z1763 39),(R u127 Z2847 127),(R Z3922 u76 76)⟩,⟨(R Z587 u16 16),(R u112 Z2052 112),(R Z3096 u59 59),Z4059⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2313,Z3496,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2633,Z3784,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z363,(R u98 Z1839 98),Z2904,Z3945⟩,⟨Z637,Z2096,(R (R Z3200 u30 30) u61 61),(R Z4119 u107 107)⟩,⟨Z1048,(R u112 Z2357 112),Z3579,Z1048⟩,⟨Z1381,Z2681,Z3816,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1393 u95 95) u123 123),(R u84 Z2693 84),Z3832⟩,⟨Z388,(R u39 Z1867 39),(R Z2911 u128 128),Z3955⟩,⟨Z664,Z2117,(R u94 Z3222 94),Z4125⟩,⟨(R (R Z1072 u81 81) u86 86),(R u112 Z2367 112),Z3596,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),(R u94 Z1481 94),(R Z2747 u125 125),Z3880⟩,⟨(R u65 Z446 65),(R u34 Z1916 34),(R Z2963 u125 125),Z4017⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2179,Z3335,Z4156⟩,⟨Z1182,(R u112 Z2479 112),Z3684,Z1182⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1669 1) 34),Z2782,(R Z3907 u107 107)⟩,⟨(R u15 Z524 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3082,Z4042⟩,⟨(R u84 Z948 84),(R (R Z2273 u76 76) u107 107),Z3458,(R u84 Z948 84)⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3737,Z1248⟩⟩,⟨⟨(R u39 Z307 39),Z1799,Z2873,(R Z3930 u76 76)⟩,⟨(R u15 Z619 15),Z2064,(R (R Z3118 u123 123) u128 128),Z4064⟩,⟨(R u84 Z1021 84),Z2329,Z3536,(R u84 Z1021 84)⟩,⟨(R u18 Z1297 18),(R Z2645 u123 123),Z3792,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1410,Z2719,Z3840⟩,⟨Z406,Z1886,Z2922,Z3959⟩,⟨(R Z693 u16 16),(R u34 Z2134 34),(R u127 Z3260 127),Z4130⟩,⟨Z1129,(R u112 Z2371 112),Z3633,Z1129⟩⟩,⟨⟨(R u84 Z173 84),(R u96 (R u94 Z1530 94) 96),(R Z2752 u125 125),Z3884⟩,⟨(R u65 Z452 65),(R u98 Z1936 98),Z2971,Z4024⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z2195 u47 47) u59 59),Z3343,Z4160⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R u112 Z2486 112) u128 128),Z3697,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),(R (R Z2802 u86 86) u114 114),Z3913⟩,⟨(R u15 Z531 15),(R u39 Z2017 39),Z3087,Z4047⟩,⟨(R u84 Z952 84),Z2294,Z3464,(R u84 Z952 84)⟩,⟨Z1259,Z2604,Z3745,Z1259⟩⟩,⟨⟨(R u15 Z314 15),(R u34 Z1811 34),(R Z2882 u55 55),(R Z3936 u76 76)⟩,⟨Z625,Z2070,(R Z3123 u128 128),Z4095⟩,⟨Z1032,Z2338,Z3542,Z1032⟩,⟨Z1344,Z2653,Z3800,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u84 Z1438 84) 96),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R u1 Z420 1),(R (R Z1900 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨(R u94 Z700 94),(R u98 Z2151 98),(R u63 Z3269 63),Z4143⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2463 112),Z3641,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u94 Z1643 94) 96),Z2757,Z3891⟩,⟨Z472,(R u98 Z1944 98),Z2992,Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),Z2227,Z3395,Z4164⟩,⟨(R u96 Z1217 96),Z2511,Z3716,(R u96 Z1217 96)⟩⟩,⟨⟨Z262,(R u39 Z1752 39),(R u127 Z2837 127),Z3917⟩,⟨Z574,Z2030,(R Z3092 u59 59),(R Z4054 u107 107)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2302 u47 47) u61 61),Z3491,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1277,(R (R Z2619 u55 55) u59 59),Z3771,Z1277⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1828 98),Z2891,Z3941⟩,⟨(R u15 Z632 15),Z2083,Z3194,(R Z4114 u107 107)⟩,⟨Z1039,(R Z2350 u48 48),Z3574,Z1039⟩,⟨(R (R Z1366 u31 31) u59 59),Z2678,Z3808,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2733,Z3868⟩,⟨(R u1 Z426 1),(R u34 Z1906 34),Z2958,Z4009⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z2163 98),Z3325,Z4151⟩,⟨(R Z1177 u95 95),(R u112 Z2470 112),Z3670,(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2768,Z3898⟩,⟨(R u15 Z518 15),(R u39 Z1971 39),(R (R Z3015 u90 90) u114 114),Z4034⟩,⟨Z935,Z2239,Z3432,Z935⟩,⟨Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722,Z1235⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u39 Z1764 39),(R u127 Z2850 127),(R Z3923 u76 76)⟩,⟨(R Z588 u16 16),(R u112 Z2054 112),Z3111,Z4060⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2323 u125 125),Z3505,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2641 u123 123),Z3786,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z366,Z1852,(R Z2906 u128 128),Z3947⟩,⟨Z650,Z2097,(R (R Z3201 u30 30) u61 61),(R Z4120 u107 107)⟩,⟨Z1063,(R u112 Z2358 112),Z3591,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),(R u84 Z2682 84),Z3823,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
