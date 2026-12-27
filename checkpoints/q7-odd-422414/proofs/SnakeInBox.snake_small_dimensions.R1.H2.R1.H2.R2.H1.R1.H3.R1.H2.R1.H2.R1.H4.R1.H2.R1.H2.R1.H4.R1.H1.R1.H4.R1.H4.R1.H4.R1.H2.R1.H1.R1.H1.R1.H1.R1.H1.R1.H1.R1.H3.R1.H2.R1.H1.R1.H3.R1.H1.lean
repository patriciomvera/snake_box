import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288670217) (lf 794641) (lf 3326251)) (node (lf 3154255887) (lf 63225878437907) (lf 66526426865689) (lf 102264782405656)) (node (lf 118209782161559) (lf 66524816023577) (lf 1053968771877191842) (lf 117659421818926)) (node (lf 990879889489084556) (lf 614467) (lf 66528306159701) (lf 14362124374))) (node (node (lf 4764917767) (lf 102816082665643) (lf 8043744303020015894674) (lf 3260741)) (node (lf 79724190736521) (lf 8929043885775664726162) (lf 1117012018962432152) (lf 100066027552796)) (node (lf 101715094446217) (lf 136902151184537) (lf 1892553) (lf 12214640694)) (node (lf 1335331) (lf 5839069255) (lf 139104933028021) (lf 16241279072))) (node (node (lf 110511187435657) (lf 4094009387) (lf 14564368533) (lf 3342691)) (node (lf 12013707411) (lf 16443154581) (lf 53332555817045) (lf 12214255651)) (node (lf 50031738724379) (lf 12550815914) (lf 15772442795) (lf 136351925076026)) (node (lf 1482915) (lf 1646791) (lf 2072701) (lf 138554706460786))) (node (node (lf 11476885643) (lf 11745444006) (lf 14430134471) (lf 9664225296)) (node (lf 1237015) (lf 101167352135830) (lf 139103053717661) (lf 1335397)) (node (lf 837755303000948874) (lf 68723839311901) (lf 64329148555315) (lf 14631329882)) (node (lf 127005338443943) (lf 630859) (lf 3293449) (lf 127005338443943)))) (node (node (node (lf 1597575) (lf 12416524425) (lf 63228026216531) (lf 3309873)) (node (lf 3154239495) (lf 102816619602099) (lf 66526426767385) (lf 117657945423896)) (node (lf 963870385950048390) (lf 136901614297269) (lf 958565) (lf 126455514972206)) (node (lf 1745010702) (lf 1663171) (lf 68727597867093) (lf 136353804124246))) (node (node (lf 10134610055) (lf 129205167038635) (lf 5973385299) (lf 3342663)) (node (lf 79724123619464) (lf 3825639475) (lf 50583642456138) (lf 13087506460)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 2040009) (lf 136351656640566)) (node (lf 811043) (lf 6912794631) (lf 1135041812513849524) (lf 15704342629))) (node (node (lf 1812045835) (lf 1417387) (lf 1761367) (lf 3342709)) (node (lf 14161207443) (lf 31339772796951) (lf 68725718605853) (lf 12885426211)) (node (lf 6107127819) (lf 35738222026805) (lf 2072811) (lf 117660629778496)) (node (lf 98967590600866) (lf 1663051) (lf 68727262117948) (lf 98967590600866))) (node (node (lf 86321394720907) (lf 35737416622125) (lf 1777753) (lf 9664462864)) (node (lf 5838675991) (lf 35737953558581) (lf 1135028616763703452) (lf 15704809578)) (node (lf 981886983751221386) (lf 35738222010417) (lf 63779392602162) (lf 15435874371)) (node (lf 100617059360903) (lf 1679563) (lf 3326235) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 102157552558725185994768402) (lf 3326259)) (node (lf 96216999387275) (lf 133603213615283) (lf 136903762043081) (lf 126454038577176)) (node (lf 396347555212083220) (lf 101717107875993) (lf 6912786470) (lf 138550143057966)) (node (lf 1745010702) (lf 1646787) (lf 112434676557187076642734132) (lf 126458467762266))) (node (node (lf 13356032135) (lf 129204361715851) (lf 5973385237) (lf 3277139)) (node (lf 1204243) (lf 7852204085) (lf 14832853203) (lf 10469810204)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 136354878521512) (lf 13087752250)) (node (lf 1859747) (lf 127008023044231) (lf 8121122904) (lf 128658296356966))) (node (node (lf 2885902347) (lf 26941189316623) (lf 48384350765126) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 30790016974886) (lf 53332555702301) (lf 1597603)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 16980467885) (lf 126456722931776)) (node (lf 56628540153895) (lf 6107521035) (lf 3162371) (lf 56628540153895))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 53332287348809) (lf 133050571571216)) (node (lf 3691175943) (lf 66524816023607) (lf 6510321753) (lf 16644333688)) (node (lf 414364153013288972) (lf 12953518240) (lf 134706483585203) (lf 16241279043)) (node (lf 6715398561535624495238) (lf 1679501) (lf 3260709) (lf 6715398561535624495238)))) (node (node (node (lf 1006706695) (lf 58827831861259) (lf 118211795902611) (lf 3350935)) (node (lf 95667176464518) (lf 133602945163411) (lf 136903761928345) (lf 138548666662936)) (node (lf 101715631349911) (lf 136902151184565) (lf 15503777959) (lf 13087719478)) (node (lf 106113677861009) (lf 1745097) (lf 139104664576213) (lf 138553095848026))) (node (node (lf 84122371432583) (lf 8633913990596238000266) (lf 16443416787) (lf 3244381)) (node (lf 5570224147) (lf 12148170901) (lf 14698569883) (lf 136349911810076)) (node (lf 1946378251) (lf 32989308665882) (lf 7181451306) (lf 12483076154)) (node (lf 827445) (lf 598087) (lf 16712114393) (lf 133056611369066))) (node (node (lf 13624254603) (lf 26391433527310) (lf 14564384979) (lf 95667175669776)) (node (lf 117108525703317) (lf 101717107957927) (lf 121510733455517) (lf 14631067738)) (node (lf 120407060603019) (lf 35738221977629) (lf 16980222125) (lf 138551351017536)) (node (lf 56628540137479) (lf 129207314768011) (lf 3260675) (lf 56628540137479))) (node (node (lf 1171471) (lf 32439284441139) (lf 48934106505241) (lf 10200834072)) (node (lf 100615582834835) (lf 35737953542169) (lf 106993846205060452603936802) (lf 102266258800686)) (node (lf 121506572230805) (lf 12953518240) (lf 134156727763122) (lf 16912449603)) (node (lf 1384489) (lf 5033746447) (lf 3326247) (lf 1384489))))) (node (node (node (node (lf 1138823) (lf 12416524455) (lf 1728595) (lf 3178801)) (node (lf 3154239499) (lf 92484965266054652776169490) (lf 66526963769417) (lf 105563317338136)) (node (lf 118209782145171) (lf 94300641405253634983526424) (lf 1089997568896155810) (lf 119858445107246)) (node (lf 990878240020267148) (lf 680003) (lf 66528306159669) (lf 126458199326806))) (node (node (lf 9597689991) (lf 96218878664843) (lf 8929188018558074372242) (lf 3293509)) (node (lf 88520417992841) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 102265050841116)) (node (lf 119307280490633) (lf 136901614182553) (lf 1892521) (lf 126456051843126)) (node (lf 319523) (lf 6912811079) (lf 136905641074869) (lf 16643981408))) (node (node (lf 900812294115631238) (lf 4094042157) (lf 16443482325) (lf 3285391)) (node (lf 14161191059) (lf 1098979476296319124) (lf 53332555817037) (lf 12215148598)) (node (lf 3959644179) (lf 12550815898) (lf 15772246187) (lf 138550948364346)) (node (lf 1417385) (lf 13490512009) (lf 68727329235005) (lf 138555109113976))) (node (node (lf 13624369291) (lf 11745443982) (lf 14430134423) (lf 13087408144)) (node (lf 1677910035) (lf 101167352037526) (lf 139103053652125) (lf 15435874339)) (node (lf 981870491076804746) (lf 95509714816837451367415836) (lf 63228563054643) (lf 786499)) (node (lf 100616656707719) (lf 761933) (lf 3178773) (lf 100616656707719)))) (node (node (node (lf 1204363) (lf 1515689) (lf 50033618214931) (lf 3162419)) (node (lf 122887) (lf 100617462112403) (lf 103972048106303450790821912) (lf 119856968712216)) (node (lf 1253401) (lf 106115288719529) (lf 1892455) (lf 128654538260526)) (node (lf 213014) (lf 1728707) (lf 68727597867061) (lf 138552827412566))) (node (node (lf 11208351879) (lf 129204227498123) (lf 6241820755) (lf 3162443)) (node (lf 87970662170764) (lf 4094074931) (lf 50583642456090) (lf 117658213859356)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 2039977) (lf 138550679928886)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 1135043461982617780) (lf 16241279077))) (node (node (lf 1812062219) (lf 1417357) (lf 48934106587159) (lf 3252619)) (node (lf 12013756563) (lf 31339772698647) (lf 68725987057749) (lf 12886237248)) (node (lf 6107389979) (lf 35738222026797) (lf 1925325) (lf 119859653066816)) (node (lf 1368103) (lf 6107537483) (lf 8389361724) (lf 1368103))) (node (node (lf 95118293049483) (lf 35737416622121) (lf 53332287348821) (lf 9664503824)) (node (lf 47832447000599) (lf 66524279136309) (lf 1135028616763637916) (lf 16241279011)) (node (lf 1286173) (lf 4362567736) (lf 63228495937586) (lf 15436636262)) (node (lf 127005875364007) (lf 13758980237) (lf 3178789) (lf 127005875364007)))) (node (node (node (lf 1597587) (lf 58827831877675) (lf 102158438002440724053245970) (lf 3211577)) (node (lf 96216999387271) (lf 133602810945683) (lf 119311441666201) (lf 128653061865496)) (node (lf 396347555212083208) (lf 136901614297257) (lf 56631426072614) (lf 102266795671606)) (node (lf 88521223381137) (lf 1679555) (lf 139104933028083) (lf 128657491050586))) (node (node (lf 7305658333200028598407) (lf 129205167022219) (lf 7852499029) (lf 3293523)) (node (lf 1812111379) (lf 4094074901) (lf 14832853147) (lf 126454307012636)) (node (lf 7969822190145161560200) (lf 33539064422427) (lf 1925227) (lf 117660227125306)) (node (lf 827433) (lf 1035945575462789314) (lf 8121122872) (lf 133056342933606))) (node (node (lf 5033385995) (lf 25841409253391) (lf 48384350765078) (lf 85771570872336)) (node (lf 10182981059645553156114) (lf 30790016974870) (lf 68725987057693) (lf 14362001443)) (node (lf 102814874558611) (lf 33539064438813) (lf 2072781) (lf 128655746220096)) (node (lf 30239724199943) (lf 7181262859) (lf 3187075) (lf 30239724199943))) (node (node (lf 112711552966797) (lf 11215841098488869093392) (lf 66526963769431) (lf 136349106503696)) (node (lf 5838659591) (lf 31339772715033) (lf 6510313560) (lf 16912449571)) (node (lf 88521223397525) (lf 1581240) (lf 133605898215603) (lf 16241942642)) (node (lf 8486322024707362447522) (lf 614471) (lf 3309861) (lf 8486322024707362447522)))) (node (node (node (lf 1543626759) (lf 90067113590792198824411146) (lf 133605361361107) (lf 3178821)) (node (lf 95667109314694) (lf 133603213598867) (lf 1117012018962530504) (lf 10469269532)) (node (lf 119307817394327) (lf 136901614280857) (lf 127008828350631) (lf 117659958689846)) (node (lf 88521156264080) (lf 1745101) (lf 139104664576181) (lf 827488))) (node (node (lf 92919001325703) (lf 8633913991695749628042) (lf 14295916693) (lf 3318163)) (node (lf 3422773267) (lf 16443154611) (lf 14698504347) (lf 138548935098396)) (node (lf 3959660571) (lf 32989308600346) (lf 7181254698) (lf 126456320278586)) (node (lf 10773348927599370633250) (lf 729161) (lf 16712114361) (lf 136355146301546))) (node (node (lf 10403045515) (lf 26391433494542) (lf 119311441748119) (lf 100065222246416)) (node (lf 117110136316053) (lf 101717107957911) (lf 139103053766861) (lf 786467)) (node (lf 120409073885339) (lf 68723839311925) (lf 138554170245292) (lf 14362001475)) (node (lf 88859811120682653817520134) (lf 981896882577490058) (lf 3293443) (lf 88859811120682653817520134))) (node (node (lf 1140973575) (lf 32439284424723) (lf 66526426882073) (lf 10939990040)) (node (lf 118207768879251) (lf 66524816023605) (lf 106994141352965631956762658) (lf 105564793733166)) (node (lf 720662262378037388) (lf 12953518240) (lf 133605831098546) (lf 16913031292)) (node (lf 3288670247) (lf 4966629390) (lf 3162411) (lf 3288670247))))) (node (node (node (node (lf 1204359) (lf 11342766217) (lf 63227757764691) (lf 3211569)) (node (lf 122891) (lf 92487031301390908245950482) (lf 53332287234073) (lf 10201096216)) (node (lf 118209782145159) (lf 106115288719541) (lf 1089999767919411362) (lf 11677728814)) (node (lf 990879889489035404) (lf 811075) (lf 68727329415253) (lf 128657222615126))) (node (node (lf 11208302727) (lf 129204361732267) (lf 8929206032956583854226) (lf 3342661)) (node (lf 720655664502898824) (lf 8929061901273685835922) (lf 1794139) (lf 105563585773596)) (node (lf 119309428007061) (lf 7084382990303170461848) (lf 16711999689) (lf 128655075131446)) (node (lf 352291) (lf 6912925767) (lf 139104664330421) (lf 16912449632))) (node (node (lf 900812294652502150) (lf 3288702989) (lf 14832803989) (lf 3178869)) (node (lf 10403111059) (lf 1499191) (lf 68725987057755) (lf 12482723875)) (node (lf 6107127827) (lf 12550750362) (lf 129207851638955) (lf 12885450816)) (node (lf 1482921) (lf 1777865) (lf 8389558364) (lf 1482921))) (node (node (lf 13624500363) (lf 11745411214) (lf 14430036119) (lf 117657408552976)) (node (lf 1677910023) (lf 100617260679318) (lf 1135028616763703500) (lf 15436374118)) (node (lf 981886983818403986) (lf 95509714830349899516968988) (lf 63779392733266) (lf 1597536)) (node (lf 127005875314855) (lf 630797) (lf 3211543) (lf 127005875314855)))) (node (node (node (lf 1335435) (lf 1384585) (lf 63227757748243) (lf 3277107)) (node (lf 3154239495) (lf 133602945179827) (lf 136903762043093) (lf 10201333784)) (node (lf 48932092846103) (lf 106115288719513) (lf 6913015878) (lf 133052584837166)) (node (lf 213006) (lf 1859779) (lf 112434528969722038816768052) (lf 14630518874))) (node (node (lf 13355835527) (lf 102816082649227) (lf 7852433491) (lf 3342667)) (node (lf 87970662170760) (lf 4094107701) (lf 50583642390554) (lf 119857237147676)) (node (lf 7969822190145161576596) (lf 1531963) (lf 1646761) (lf 105565599039546)) (node (lf 1400995) (lf 127008023060679) (lf 2039929) (lf 16643981413))) (node (node (lf 2885804043) (lf 1433647) (lf 48934106488855) (lf 3187075)) (node (lf 14161240211) (lf 30239992635415) (lf 53332555767837) (lf 1597475)) (node (lf 50031738707987) (lf 35738222026781) (lf 1925293) (lf 12885688384)) (node (lf 30239724216359) (lf 7181279307) (lf 16980549853) (lf 30239724216359))) (node (node (lf 112710479093899) (lf 35737416622097) (lf 66526426882133) (lf 126453501706256)) (node (lf 3691175955) (lf 35737953558569) (lf 1794263) (lf 16241680498)) (node (lf 51131384569883) (lf 4362567728) (lf 134706483716307) (lf 15704342595)) (node (lf 127005338427527) (lf 1810637) (lf 3195173) (lf 127005338427527)))) (node (node (node (lf 873787397950750854) (lf 32438747488267) (lf 102158438020455122562727954) (lf 3326265)) (node (lf 79174434898054) (lf 102816619585683) (lf 136903762043033) (lf 133051108442136)) (node (lf 101715094462613) (lf 136901614297241) (lf 15504007367) (lf 105565330604086)) (node (lf 106113677893785) (lf 1745091) (lf 136905641320661) (lf 133055537627226))) (node (node (lf 1122313) (lf 6862972516324592599178) (lf 14564368595) (lf 3342675)) (node (lf 1812127763) (lf 7852236853) (lf 121510733439131) (lf 128653330300956)) (node (lf 1269787) (lf 32439015923739) (lf 58830516477995) (lf 119859250413626)) (node (lf 434221) (lf 963880284776317062) (lf 66528238829624) (lf 136354877866086))) (node (node (lf 10403029131) (lf 216198623455920142) (lf 48384350666774) (lf 9663963152)) (node (lf 86321931657363) (lf 30790016876566) (lf 105181121517887267174711324) (lf 14362632278)) (node (lf 120407060603027) (lf 68723570860077) (lf 2072749) (lf 133053792796736)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 3195139) (lf 56628540203047))) (node (node (lf 918828891648401546) (lf 11215908654132547092496) (lf 53332287348761) (lf 138548129792016)) (node (lf 5838921751) (lf 66524279136297) (lf 1859683) (lf 16912769148)) (node (lf 121506840682651) (lf 12953518240) (lf 134156727894226) (lf 16643981379)) (node (lf 8486285992611741450374) (lf 614415) (lf 3326245) (lf 8486285992611741450374)))) (node (node (node (lf 2617368583) (lf 90068884478223274941366282) (lf 133605092909203) (lf 3195205)) (node (lf 3288473615) (lf 6863008549520194945170) (lf 977398781112287384) (lf 10940022812)) (node (lf 101715631349909) (lf 106115288604825) (lf 127008761233574) (lf 119858981978166)) (node (lf 105563922071696) (lf 116561924391106) (lf 134706483601589) (lf 15435874400))) (node (node (lf 110512261111943) (lf 1417261) (lf 14832836821) (lf 3162467)) (node (lf 5570256915) (lf 12416622741) (lf 990912328639266970) (lf 11677319203)) (node (lf 6107144219) (lf 32438948806682) (lf 58830449360938) (lf 128655343566906)) (node (lf 1384611) (lf 598025) (lf 136905641107641) (lf 138554169589866))) (node (node (lf 11476787339) (lf 25841342136334) (lf 14564384967) (lf 102264245534736)) (node (lf 954862087250813074) (lf 100617327796375) (lf 121510733389981) (lf 1335392)) (node (lf 120409073868947) (lf 35738221912093) (lf 1990771) (lf 14362894422)) (node (lf 100617059377319) (lf 1053954476615417994) (lf 3326211) (lf 100617059377319))) (node (node (lf 3154255887) (lf 63225878470707) (lf 66526963769429) (lf 95667712540696)) (node (lf 100615582834823) (lf 35737953443865) (lf 106994141370980030466244642) (lf 11677491246)) (node (lf 8117288054694580748428) (lf 1597507) (lf 2007157) (lf 119861129461846)) (node (lf 3825541159) (lf 794701) (lf 3244331) (lf 3825541159))))) (node (node (node (node (lf 1335431) (lf 1384615) (lf 63228026200147) (lf 3244337)) (node (lf 3154239499) (lf 92487031319405306755432466) (lf 66526963769369) (lf 13087473688)) (node (lf 819738705199775878) (lf 101717107974297) (lf 827491) (lf 11677769774)) (node (lf 1812127759) (lf 1630403) (lf 68727329415221) (lf 133055269191766))) (node (node (lf 13355786375) (lf 102815948431499) (lf 1744981) (lf 3211591)) (node (lf 720655664502898824) (lf 1482805) (lf 51133398278171) (lf 10469531676)) (node (lf 119309428072601) (lf 9150449853405433594024) (lf 16711999657) (lf 133053121708086)) (node (lf 417827) (lf 5839052807) (lf 1117027414004367540) (lf 15435874405))) (node (node (lf 1138699) (lf 11611234445) (lf 16443416725) (lf 3309941)) (node (lf 12013723795) (lf 31339772796967) (lf 53332555816989) (lf 12483584058)) (node (lf 3959644171) (lf 102816283967642) (lf 129207784521898) (lf 13087801408)) (node (lf 1482925) (lf 1646729) (lf 8389558332) (lf 1482925))) (node (node (lf 7453250302387237781643) (lf 96218677297294) (lf 972895731106496662) (lf 119856431841296)) (node (lf 3691192343) (lf 1515577) (lf 995415378645057692) (lf 15704342563)) (node (lf 981886983818403978) (lf 1581121) (lf 63779392733234) (lf 1597541)) (node (lf 127004935774343) (lf 14832738507) (lf 3244315) (lf 127004935774343)))) (node (node (node (lf 1597579) (lf 1400875) (lf 63228026183699) (lf 3309875)) (node (lf 385039) (lf 102816485367955) (lf 119311441764505) (lf 10201374744)) (node (lf 252215324504653832) (lf 136902151184567) (lf 6913015846) (lf 136351119769646)) (node (lf 180238) (lf 11953940565911115726914) (lf 112434676543674628493180980) (lf 14630559834))) (node (node (lf 11208417415) (lf 129205167055019) (lf 7852466261) (lf 3162451)) (node (lf 87970662154376) (lf 3825639445) (lf 50033282596890) (lf 10469769244)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 16711753897) (lf 12482797626)) (node (lf 1466531) (lf 118210990497927) (lf 66528305946681) (lf 16912449637))) (node (node (lf 5033287691) (lf 26941189349415) (lf 47834326425623) (lf 3219847)) (node (lf 14161436819) (lf 252231819058266134) (lf 68725987057741) (lf 1335363)) (node (lf 50031738707979) (lf 68723839311931) (lf 16980467917) (lf 12885729344)) (node (lf 56628003282983) (lf 7181393995) (lf 16980541660) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 48934106603545) (lf 128652524994576)) (node (lf 5838659603) (lf 35737953558553) (lf 1786070) (lf 16643981347)) (node (lf 414364153013288980) (lf 4362534960) (lf 134706483716275) (lf 15705071722)) (node (lf 127005875298439) (lf 14832738445) (lf 3227941) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 58827831894059) (lf 133605092925651) (lf 3277117)) (node (lf 95667176464522) (lf 133603213631667) (lf 136903762026649) (lf 136349643374616)) (node (lf 119307280507029) (lf 106115288703129) (lf 15504007335) (lf 12214362166)) (node (lf 106113677893777) (lf 1679561) (lf 136905641320629) (lf 136354072559706))) (node (node (lf 9740205152083657170950) (lf 8633859947400709554314) (lf 14832804051) (lf 3211609)) (node (lf 3422740499) (lf 12416622771) (lf 14698569931) (lf 133051376877596)) (node (lf 1946378259) (lf 32989308665898) (lf 7181451338) (lf 12483035194)) (node (lf 827437) (lf 1035937878814244998) (lf 8120893496) (lf 138553901154406))) (node (node (lf 11476770955) (lf 26391433527334) (lf 47834259308566) (lf 10939924496)) (node (lf 99516339658901) (lf 30239925518358) (lf 139103053766869) (lf 14630469667)) (node (lf 102814874558603) (lf 68723570860061) (lf 1679533) (lf 136352327729216)) (node (lf 56628003266567) (lf 129206375243915) (lf 3227907) (lf 56628003266567))) (node (node (lf 918828892453707914) (lf 1466419) (lf 66526426882121) (lf 85772107743256)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 63229100089443) (lf 100067235512366)) (node (lf 86322065875085) (lf 1581216) (lf 134156727894194) (lf 16644595832)) (node (lf 8486322021408760414342) (lf 581647) (lf 3162407) (lf 8486322021408760414342)))) (node (node (node (lf 2617434119) (lf 90068884532266470469812234) (lf 133605361344659) (lf 3227973)) (node (lf 216182128902242312) (lf 8929061901273753084066) (lf 1117012018962530456) (lf 95667980976156)) (node (lf 119307817394325) (lf 136902151184553) (lf 2040039) (lf 12214599734)) (node (lf 105563922038928) (lf 1630279) (lf 139104933028053) (lf 15704342624))) (node (node (lf 92919001391241) (lf 3288703019) (lf 16443449557) (lf 3309923)) (node (lf 10403094675) (lf 16443187381) (lf 1810525) (lf 11678277678)) (node (lf 32437539397651) (lf 102816351084699) (lf 15772442827) (lf 133053390143546)) (node (lf 1417379) (lf 14564270279) (lf 136905573990584) (lf 136355683172466))) (node (node (lf 13624270987) (lf 96218677297294) (lf 14564384919) (lf 105562780467216)) (node (lf 954862087519248530) (lf 101167352135846) (lf 139103053766813) (lf 827427)) (node (lf 120409073868939) (lf 68723839311917) (lf 64329148555347) (lf 14630469699)) (node (lf 96218610196615) (lf 1679437) (lf 3350935) (lf 96218610196615))) (node (node (lf 139279) (lf 63225610002451) (lf 53332287332377) (lf 100065759117336)) (node (lf 118207768879239) (lf 66524816023593) (lf 133606435250403) (lf 13087653934)) (node (lf 990879889489084564) (lf 581699) (lf 68727597867123) (lf 14362083414)) (node (lf 3825606697) (lf 794697) (lf 3309867) (lf 3825606697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f161bf83850a19 0x62a3e3c4870d21 0x1f1c3ce47c98296 0x4d41a147c78f6a) (w 0x1f36249839c8f97 0x6ec311863b0be5 0xd023e8c38f0f9f 0x83c1a247d3845e)) (q (w 0x63412c87d5826a 0x3f40f482e28faf 0x1f6e14b83408fb3 0x9623eec14b0319) (w 0xa6c00a47df842e 0x193430547e1835e 0x182e0dd82850bd6 0x16aa3f1c2f105a1))) (q (q (w 0x39c0c747e5857e 0x1fa615b829c8fcf 0x15e23f5c34f06d5 0xc5c0e447ed8b26) (w 0x1d7436a80148fdf 0x1fce19a82d68fe3 0x1fd60aa81590029 0x1b663b086d90029)) (q (w 0x1fde37a877b0029 0x1b2e3a386cb0029 0x1b7636e87650029 0x1b1e39886c70029) (w 0x1f323f7c31d0fdd 0x7ac13047cd891e 0x59c00581648ff3 0x59e13b833882cb)))) (q (q (q (w 0x523fdc0c50211 0x1e22361c7190d86 0x1ff63a4871b05e2 0xe723ffc1eb05c9) (w 0x11cc39444db89b6 0x16fa400c71f0e36 0x81c0e44803892a 0x1d3417887a2900b)) (q (w 0x193c2f648078e3e 0xb82309c1bb0c26 0x1b540e44809862a 0x202e30d838e8dab) (w 0x1fbc0d681af0681 0x1bd637a81c88fdf 0x177e0dd85df0be9 0xabe1c782af0f9d))) (q (q (w 0x542fac05b04cd 0xd141a080cb05b2 0x164c2df47cf8442 0x16fc2cb8804901b) (w 0x1841a048058356 0x1b72408c343101f 0x982409c705045a 0x164c2bb4815845e)) (q (w 0x206627f857a902f 0x1e0a40dc51f0f6d 0x7ac133481d8a3e 0xd3c1a686ba903f) (w 0x208e1b0836c9043 0x209635b834d0e7d 0x209e1c3838d0a39 0x184e3d686130605))))) (q (q (q (q (w 0x17d611685f50689 0x20a635f86ff0029 0x37a415c4f70f3d 0x4f43c6482d8572) (w 0x8b4131482f8d5e 0x7d60d581f49063 0x1aca419c1dd04c9 0xb8241ac73b0276)) (q (w 0x1c3a41bc0f9052a 0x1e3241cc70108e6 0x20ee35787a50992 0x20f60e181c70651) (w 0x29241fc26d06dd 0xd0a420c05700ba 0x19342e84843856e 0x6ec00085eb108b))) (q (q (w 0x21262c085b4908f 0x972425c4870b69 0x1744000484d842e 0x15f42e345d18ba6) (w 0x213e2bf85688ba7 0x214617782f10d2d 0x1c3a0f9c1ab03e5 0x1bea429c741042e)) (q (w 0x97242ac6f705e2 0x15fc2e4485783aa 0x216e17b884a90b3 0x140a42ec1d50a25) (w 0x18c2a345038362 0x17c2a3485f80c2 0xbc41b7486180ba 0x2196107826690c7)))) (q (q (q (w 0x1dda433c57d0b9d 0x136a434c74705e2 0x10fc2d344d789ae 0x21ae15d85ce89b7) (w 0xce2436c4bf10cd 0x85c29d486f84fa 0x21ce21c842290e3 0xb4243ac30b06e5)) (q (w 0x1934317487783aa 0x18aa43cc61b0c5f 0xbdc3ab462b8c9a 0x21f61ab86a490f7) (w 0x7d243fc1c30655 0x220617282e10406 0x19ee343867b0029 0xe3c00088450c35))) (q (q (w 0x9e413d88468c37 0x6f60de8014908b 0xd1a441c29705c9 0x7543c14885852e) (w 0x13a41cd84ea910f 0x13ae14b834289d3 0x16fa444c4430ae9 0x1f432d488b8416)) (q (w 0x41400a488d8dee 0x3a40c5488f8206 0x224e14b857a9123 0x16d244ac28b05c1) (w 0x131425448978afe 0xf2c1e8861a9133 0x227627f85749137 0x169a44fc36106d5)))))) (q (q (q (q (q (w 0xdd2450c2bb0ae2 0x52c25648a3832a 0x229e18085b6914b 0x22a61e7813d0959) (w 0xd02455c5570739 0x4ec0c548ad8576 0x22c626284ac915f 0x632459c2e70b69)) (q (w 0xa5c2bb48b5811e 0x22e61a2829c916f 0x72245dc3c10769 0x22fe2ce88bd8a9a) (w 0x22fc2bb828d1179 0x7c42908207073a 0x1bfc35f851d040e 0x13142e248c189fe))) (q (q (w 0x15f42cc87111187 0xeb42ba8705073a 0x1c0c46088bb08c2 0x1bfc2a383d907ae) (w 0x167414e43d789fe 0xf5c2ba857b0466 0x22ee00586bf09fe 0x39c233848f0cf9)) (q (w 0xbdc08948c181c2 0x1bdc460867d090e 0x196401f8530918b 0x23140c785ad00fe) (w 0x22ec1db88c1006a 0x1c1427786f70dfe 0x15e413b82d2806b 0x39c233843f118b)))) (q (q (q (w 0x232623d8454918f 0x39c4638701074a 0x22ec384800b020e 0x231e37b867d05ee) (w 0x15d42bc85411171 0x36e35f80db088e 0x1a7c465c13d0315 0x36c0998193119b)) (q (w 0x5f422188c481b7 0x45408c88cd00d2 0x1bdc00580db05ce 0x36c200865881b7) (w 0x1c1423388c1006a 0x1c0c46386f7091e 0xd637f88bb076e 0x63a06dc5490e21))) (q (q (w 0xd4277411580fe 0x222c15b88bc806b 0x3ac33e48bd8b7e 0x23161d28455092e) (w 0x22f4234848d0e02 0x1bdc35f85950af2 0x3d422a48c78e12 0x233e1d28839119b)) (q (w 0xd427687010e0a 0x22ec38488c70e1e 0x22f42bc40358dee 0x62a463c595091a) (w 0x3d40c548d19182 0x1c0446ac13511a7 0xd409a86f711a2 0xd645d86ff076e))))) (q (q (q (q (w 0x1e434f806900cd 0x10040c684c70cb2 0x15d40a5854109e6 0x119c275843f0df2) (w 0x22ee38284ed0e06 0x22ea468c2331109 0x62c070846708d2 0x1c0c46886f90296)) (q (w 0xd437f83b709da 0x22ee29181c8806b 0xf5c2ba822b0b3a 0xe3a115c6bf09fe) (w 0x130c1ebc62507fe 0x42ee84f30c32 0x123c33e80e501c6 0x1bf4070846708d2))) (q (q (w 0x1c0c21387070d7a 0x4d40c5870509da 0x11c37f83b7006a 0x131406d40358456) (w 0x12f427740db89e6 0x15e445e843d091f 0x234601a86bf0b2a 0x13ca46bc4a509dd)) (q (w 0x1c0c25e88d9897e 0x1c1441c88d711b7 0x19f2468c03511a2 0x15e445e84971122) (w 0x237609a86bf0b2a 0x186431a841508a1 0x3cc07780010bba 0x12940c586bd0dfa)))) (q (q (q (w 0xe9409a804709de 0x157438288390e02 0x23741158709084e 0xd601a870111a2) (w 0x171426481830d3d 0x166422384430e22 0x14fc38185750afa 0xd41ec805900c6)) (q (w 0x18e03c818e806b 0x2312115c3a508a9 0x13fc45e870908d2 0x231c2ba85790e02) (w 0xd1a462c6bf0b2a 0x4d43f0857b0a82 0x23043e4818b0df2 0xd427683b70e06))) (q (q (w 0x36c46d48c18dfe 0x236e382883911a3 0x1a7c46ec4d309e5 0x20e446b87030fea) (w 0x1c4438286ff0d7e 0x236c06585790b32 0x1bfc01a80151182 0x8d23fac8c50d7e)) (q (w 0x15ec2a387e10492 0x223c1db8466918b 0x3e4464867c911f 0x5414c80d101c2) (w 0x2202068c6bf0dfe 0x1c041d280d1018a 0x1654223870f111e 0x1bdc14c8579087e))))))) (q (q (q (q (q (q (w 0x231427f87090fea 0x1afc37f8035002a 0x2304467870081a3 0x5414c86f70e12) (w 0x15ec2ca87050d7e 0x34437f853f0aea 0x81c45f47f5806a 0x1fd427683b50a3a)) (q (w 0x34429f857507b6 0xe6c37f86bf006a 0x12f409a8890806b 0x19f438088d70e06) (w 0x15e445e8497087a 0x34635f8595118e 0x1fd60f1831105c5 0x2a4056819300ed))) (q (q (w 0xb420086590a9a 0x19f407f8467004e 0x1c1406d8469090e 0xc1cd84ed0e06) (w 0x15041a040db806a 0xe3a447c893052e 0x23061fe86258c4a 0xb8c2a681e30391)) (q (w 0x16d422a82e701c2 0x231635f857d0b3a 0x64c0e4824b0309 0x196407e87f501b2) (w 0x12cc44884010cfa 0x1afc468813502c2 0x15e414680050006 0x1bdc277888f118a)))) (q (q (q (w 0x20e44668701074a 0x1c1438083a50e1e 0xd4068870f01b6 0x1bfc1ed40d18e12) (w 0x231438740db8736 0x20e445c85750b2a 0x12ec3808705074a 0x16742ca80db09da)) (q (w 0x14fc2a185750af6 0xc35f870901a2 0x22fa01ac035000a 0x15d42ce88bb0386) (w 0xd635f803509fe 0x19f2068c4f50a8d 0x229c37d40db8202 0x14fe18a85be82c3))) (q (q (w 0xde2447c20b06e5 0x152c1ce48b985ce 0xd637f80351177 0xb7c170802f03e9) (w 0x23160a5833c917f 0x15dc463c4f50a19 0x61c25748bd917a 0x3cc077889b07f6)) (q (w 0x1c3c228847708ae 0x1af437e83a5117a 0x109c20187070d7e 0x106c3818439086a) (w 0x152c1ce84170e02 0x22f638480350dfe 0x151a464c0c905c1 0xa342bb48cf846a))))) (q (q (q (q (w 0x187c1c748d18b2e 0x235e07a82d28c3f 0x1472467c3db119d 0x233c00183b503e2) (w 0x148c0e4828d0522 0x105c21c857709fe 0x15342a5839d0836 0x13fc01a86ff0d7e)) (q (w 0xe7c2334035917a 0x22f62be85c88d7f 0x233e2cb828d0af1 0x16aa311c623071d) (w 0x236e2ba857b0576 0xe3a46fc4c509e5 0x11a4279487990f2 0x238e1d2850c91c3))) (q (q (w 0x36a472c4ed0e02 0x36e37d88550602 0x16c242ac0e108cd 0x632473c70f1072) (w 0xbc16f48e980fe 0xc3c2df48eb85c2 0x140e1c6850291db 0x1402416c0c11059)) (q (w 0x6bc15145018362 0x7c60d581f08547 0x1412210c38b0841 0xe1c1d945058362) (w 0xed61c383b48767 0x1092150c1af0541 0x6b411a44258716 0x8e60d68238846b)))) (q (q (q (w 0xf6a11bc1ad046d 0xe2c21143db8712 0x7de0d581f68847 0xeda152c1af0549) (w 0x6bc14f43b7870e 0xa760d7829c853f 0xf7211dc1ad0475 0x6bc3f443dd8712)) (q (w 0x21ce1c588728fd3 0x163a10ec1a50439 0xdfc1d5458f8a12 0xf561c083d48757) (w 0x164210fc1a5043d 0x14242c645918a12 0xa1e0d382868b1b 0xa0a142c1a70509))) (q (q (w 0xe0c20a4283834e 0x10461c18410882b 0x86a209c3830825 0x68c0ed421b834a) (w 0x13ee0d484fa83b7 0x13f227cc1a909f1 0x3f43fa44fd8352 0x182e0d3860a8feb)) (q (w 0x226a309c6ef0c25 0x6fc3e7489b8702 0x176e2ed80008f9f 0x22eec5dd0001) (w 0x175c00045d58baa 0x62ec80008baf 0x6ea2ecc5eb0375 0x17bc0dd45eb8bda)))))) (q (q (q (q (q (w 0x17be2f881ba8bdb 0xe3a0ddc5f30375 0x18841c745f18c3a 0x17ce326863c871f) (w 0x17ea2fbc64d0bed 0x193c2ea45fb8c9a 0x17ae32785ea8bab 0x175a2f8c64f0be1)) (q (w 0x192c2f645d78c96 0x1876325861e8bdb 0x17ba000c6430001 0x190c1c745ef8c86) (w 0x178631d85e0871f 0x176a30fc63b0c65 0x18ec31145db8c76 0x17a630c85e88c43))) (q (q (w 0x18022fcc6190bf1 0x186430846018c32 0x185630c86148c23 0x522eec6190bb9) (w 0x70400a41ab8356 0x6c60d880148383 0x520d0c1a10029 0x6bc00a41ad835a)) (q (w 0x6fe0df8014835f 0x5230cc6cf0029 0x1b9400a46238dc2 0x18ee37680148c67) (w 0x5231ec69d0029 0x1ba400a46438de2 0x5632b80148c97 0x722003c0070391)))) (q (q (q (w 0x440e4400d801a 0x72636881c88023 0x13e227dc38509f5 0xe1427e44f9870a) (w 0x13ee28384fa89fb 0x13f227cc50709f1 0xe3428044fd8a0e 0x193e21c88a08c9b)) (q (w 0x6820d8c38d0361 0xdf430c41a18d9a 0x188e3b386228c33 0x18ea319c76b0c65) (w 0x1aa431e463b8ee6 0x190e3bb86428c7b 0x52325c76f0c95 0x11b431040158cc6))) (q (q (w 0x61c1fd447788ee 0x14c232bc4af08ae 0x1fa234ec55b0386 0x1c0d746a985b6) (w 0x39c16946cf801a 0x12ba370c2f70da3 0x12a2372c14b079e 0x33c2bb46e9879e)) (q (w 0x18411b46ed8842 0x1b9620186e48de3 0x1142450c5db0c1d 0x10dc44448ef874a) (w 0x15dc21c857a9113 0x3cc07785dc91e3 0xd7c2ef48f3831e 0xe9c1d0861a91eb))))) (q (q (q (q (w 0x23de26488a88743 0x108247cc4f50a6d 0x177432048fb8192 0x177431a48fd89f6) (w 0x44003882891ff 0x100c2bc4901801a 0x241617b85b49207 0xdca483c0790319)) (q (w 0x3d40c7490985ce 0x2436207889a9217 0x62a487c4ab095a 0xc7c480491181ce) (w 0x111c0bf49138632 0x4d409e85cf0d3e 0x245e01581aa922b 0x246609781e50085))) (q (q (w 0x16fa48dc13b11d1 0x12aa48ec2e70afa 0xd0a48fc13d0992 0x248e09a892184ee) (w 0xeaa492c30d1145 0x12fc2e746278c4e 0x24a62d8870e924f 0x12a420188f90ae9)) (q (w 0x15f438883cf10da 0x24ac01a870a9257 0x24a638687031252 0x24b61ce85990b9d) (w 0x24be37f84bf0aa6 0x14da498c8790825 0xfcc2544933879e 0x22c30d44a988a2)))) (q (q (q (w 0x12bc2af85b0926b 0x154c29b839d122a 0x152438586ff079e 0x1c1427984bf0e1e) (w 0x13dc29b49378e22 0x1c2c49dc3cf1273 0x12a249fc549127b 0x24dc49444a98812)) (q (w 0x138c1ce49298e06 0x138434f493789c2 0xf3c25688a9122a 0x154c2a4839d0e16) (w 0x100c37449158dfe 0x1c0c27889149283 0x245638289290e22 0x24a623484f30e09))) (q (q (w 0x17124a1c1fb0375 0x152438889458afe 0x243a4a3c70b0e1e 0x62c487c18d0036) (w 0x19640c9869f027a 0x252635e87070802 0x148449cc9390e11 0x22c2ee494b922a)) (q (w 0x12944a2894a929b 0x25244a3870f079e 0x120c23e84870cfa 0xd0a4a3c4f30e1e) (w 0x243c3e449498576 0x13c44a3490f8296 0x65c0b0867c9297 0x245420086590326)))))))) (q (q (q (q (q (q (q (w 0x129449f87090a42 0x131c34f870f0e22 0x5864a58947098a 0xe3c0a286310825) (w 0xf3c37483fd095a 0x104a48ac6fd0e0e 0xfcc44c88b1017a 0x18c431f84fd0a1a)) (q (w 0x1c1c1fe838f0c42 0x1c242a487110dfa 0x245438580350a42 0x1c34241847308fa) (w 0x104e279870f02c2 0xfea48ac4ff11b5 0xe9e1d384550036 0x15d249fc4f10825))) (q (q (w 0x14844974947882e 0x58438684c50e22 0x16644a3492f8826 0x252e43385b4928f) (w 0x104098494f8e22 0xc0433e84930326 0x36e17386fb01b6 0x36c1bdc19706f5)) (q (w 0x100432c894f05ce 0x154c2808947073a 0x12fc38686ff0a92 0x131438884c70d3e) (w 0x584209870f125e 0x24ac47340db927e 0x131438885490e16 0x58420980db0e1a)))) (q (q (q (w 0x5862cd857681b7 0xfea209c1e505c5 0x18942ee83d3010a 0x1c2c07983ff07fa) (w 0x1af437e87070a92 0x1c1c1ff838e91cf 0x15fc2d8492b8dfa 0x24ac3188415125f)) (q (w 0x10ac4738711099e 0xe9422884550172 0x20e438080db0e1e 0x24ae290839c91cf) (w 0x219c2d8493f884e 0x2e420a494f897e 0xfcc4a8c45108aa 0x148401a870b0a6e))) (q (q (w 0x24bc384870d09f6 0x1884405863f0c5e 0xff44a787110996 0x1c3c37e870707fe) (w 0x239c41c870101b6 0xf761f483dc8e1f 0x2542473c3ff0c41 0x65c1bb487990f2)) (q (w 0x187431c84d4929f 0x1876201857489ab 0x36c31cc4ed0e05 0xfd40c6470f8e1e) (w 0x1c3e38784f292a7 0x36c38184ed1071 0xf6425e40db8e1e 0xf0428e470f82be))))) (q (q (q (q (w 0x25561fb84549073 0x186a4abc15b0685 0x55c1a24959810a 0xdb24aec23312b7) (w 0x100c228495f869e 0x258e2d785c892c3 0x1c124b2c2290689 0xa5c16f40db81b6)) (q (w 0x137426c839c92cf 0x25ae29484d692d3 0xa8a4b6c30f06e5 0x25be17282e3056e) (w 0x16fa4b8c51f01b5 0x13cc173897388d2 0x3bc22b497586d6 0x14a41ce4977881a))) (q (q (w 0xffc1fe895892f3 0x25dc22883fb080a 0xe721d3c3a5074e 0xe72248c491091a) (w 0x16a24acc499092e 0xc841bc497b8576 0x11ac042893492fb 0xe944bb83a707f6)) (q (w 0xf521d3c3fd07fe 0x63402988f30c5a 0x1c1c1fe83a707ea 0x1c0429986bd0dfa) (w 0x25c4384870309da 0x23921d3c7050e1a 0x1c344b8870909ee 0xfcc29b462d8e16)))) (q (q (q (w 0x18b438148e58a1a 0x13dc47143a7874e 0x24d62d085ce8c5b 0x25fe1a280cb0541) (w 0xa5417249818682 0x226c00f85109307 0x1c241d28457016a 0x11ac44c84ab0a3e)) (q (w 0x1c1c20484a908e2 0x131438680db0d7a 0x12a638283a70e22 0xb8c21c851908cd) (w 0x261618a81010b7e 0x119a4c3c3090b7d 0xa241a149898806 0x263609a818a9317))) (q (q (w 0xadc37b834301ce 0x222c24589010612 0x15f431b86f90b7e 0x17142f8890f0a9a) (w 0x1af437e8707084e 0x1c341d380db0b5a 0x131437f88df1176 0x14a41d383fd07fe)) (q (w 0x1c1438880db0952 0x147c49c44a98a92 0x1c2c1e7870d01b6 0x2432254c4a9074e) (w 0x11a446f4407880e 0x24361d387050952 0x1c4437f854f0921 0x243606d84a9121a)))))) (q (q (q (q (q (w 0x24f2487c40911dd 0x1c244878701121a 0x1c341d3846912e2 0x237c38243a78952) (w 0x165c4c344a988d2 0xa5c1148340921b 0x24f620f857a9273 0x15d2254c4a90c71)) (q (w 0x1c2428083a512c2 0xf142dc80350a3e 0xe9c23480db0dfe 0x15e2254c4a90e02) (w 0x1c424b0c5970522 0x249c49444a98952 0x36c1d384a90b26 0x187630e86e88953))) (q (q (w 0xd4385c70b0a02 0x36c1d386ff0a52 0x1c444b88705098a 0x25c62be85c49253) (w 0x1c4438284c51252 0xd231cc6391253 0xd61d380db0a52 0x177c4c3c35b06d5)) (q (w 0xc5437d86f703a2 0x8f4312867d0642 0x11c4235847507be 0xadc228839d1202) (w 0x15dc17384030836 0x1c1c37f85bf0aea 0x1c1406d86bd0dfa 0x24a438187110952)))) (q (q (q (w 0x14444b883a5074e 0x14a43848501074a 0x1bfc01a851f0a56 0x18e4380871101b6) (w 0xffc2788878806b 0x1c1c28f8709074a 0x133c265855d0dfa 0x13b438087050e22)) (q (w 0x24a438180db006a 0x1bc0524035874e 0x147c37f870a87bf 0x36c01a83a70b26) (w 0x18e62a9839c8953 0x12a4381467d8836 0x152428085750cfa 0x164c37f851f0a52))) (q (q (w 0x249c06d83a7006a 0x36c1d380350b26 0x36e3768574806b 0x22fa1d3c0b50bb5) (w 0x4d40c644a9852e 0x1af612482348a03 0x1812376c5a30b7d 0x7d22f5c2730bd6)) (q (w 0xe72302c52b0a3e 0x4e447946f78b3e 0xe6427346ff831a 0x1c260e8850e8e0f) (w 0x1432305c2a90c15 0x191c2c6470b873e 0x100c44c47118c42 0xad42178710924f))))) (q (q (q (q (w 0x24a62ca85748e23 0x1c442e24971882e 0x106c2ba47118b96 0xa4e1498578931f) (w 0x62a306c60d0505 0x10d4212499181c2 0x26562be85689327 0x11424cbc40908a5)) (q (w 0x1f841a149998812 0x267613b82de9337 0x173a4cfc5a10b7d 0x244c1b949a18b72) (w 0x166c2e749138aaa 0xfae1f580749347 0xd124d2c1410955 0x10c415749a7845a))) (q (q (w 0x5bc0ff824507ca 0x100432d416f82e2 0x916180872882e3 0x237a157c22f068d) (w 0x13fc2a343e5890e 0x26a61ab85ca8863 0x1ca24d5c20f04c5 0xc041b549ad890e)) (q (w 0x50c0a385dc935f 0x26ce17d89869363 0xd6c1b582b10b91 0x9a413585d8936b) (w 0x5140a485da936f 0xd2417c836a9373 0x9a413581ba9377 0x4400686c2937b)))) (q (q (q (w 0x27060ad8344937f 0x15d24dfc007137d 0x9924e1c43f086a 0x8bc1a249c58126) (w 0x272621a8420938f 0x23ea4e5c0e9031d 0xa441a048fb886a 0xf6e1f483da939b)) (q (w 0xe6425049cf8a8e 0xc741bc449f893e 0x274618b83748943 0x7da4e9c29b0685) (w 0xf141ce49d5840e 0x1b0c3f0893c93af 0x165c2bb49d98e32 0x78413049db8522))) (q (q (w 0xd14065834093bb 0x278609e818c93bf 0x159a4f1c1cb04b5 0x31c0d749e584fa) (w 0x15d415d829c93cf 0x90442349e98af6 0x27b60f582e293d7 0x27be0d681ab04cd)) (q (w 0x7c24f8c2ef06dd 0x95a0f8c51d040e 0x1af42a349f3842e 0x27d60ea86328d7b) (w 0x27de0eb81cf108d 0x173c4fcc3ed09cd 0x27f613e82d093f7 0x27fe1c28507108d))))))) (q (q (q (q (q (q (w 0x147248ec91d0b91 0x171a500c02b005a 0x2672501c5390ac2 0x7543ce499d8396) (w 0x9e41a88336940b 0x282628c81f4940f 0x173a505c593116d 0xfa42a34a0d8962)) (q (w 0x283e047818e87d3 0x1d2a508c1d504b5 0x281438f4a1391be 0x285603880ae940b) (w 0xe2c4e1854b13ad 0x153436749d78aea 0x275c2df888b056e 0x15dc2ba80cf0716))) (q (q (w 0x285e1a7833693af 0x86e10d85db0bfd 0x286600680070c75 0x286e00680070d8d) (w 0x1c0d681ab04c1 0x245a50ec1c9001a 0x245e131826100b6 0x286a50fc4010cb9)) (q (w 0x277c48b4a1b8022 0x28760088a1c9443 0x884510ca210689 0x3400886ca9447) (w 0x3f41724a25800e 0x23c43f24a2783d2 0x10043a647e58aee 0x100432f4a298cbe)))) (q (q (q (w 0xadc16c83269457 0x20e41da4a2d8406 0x28be27f851c876b 0x28c63a883a50e91) (w 0x1082519c20304c1 0x100439b4a35886e 0x8841a24a378cba 0x28ee15b83409473)) (q (w 0x28f626284c70d75 0x19da51fc4010029 0x1a2a520c6b9090e 0xb92521c797090e) (w 0x131c3514a45856e 0xe7c1fd4a478e6e 0x292e0f482e49493 0x199a526c4010cdd))) (q (q (w 0x10043394a4f8802 0x1ab4269879894a3 0x15fc3384a3d947a 0x13dc3914a538cea) (w 0x295e2a4823694ab 0x2b252cc2910fa5 0x8bc4e74a5b807e 0x297e117854694bb)) (q (w 0x1992481c57d1205 0x10043c64a618802 0x28f441d4a638cce 0x274c06685789077) (w 0x28d625a8a34947b 0x299650081ed04c9 0x992533c1df1389 0x279c534c029005e))))) (q (q (q (q (w 0x29b617182df14d7 0xaec45680610685 0x29c6124826094df 0x29ce132805d0471) (w 0x29d610181c31466 0x210a53bc0410255 0x28f40b14a798de2 0x29ee1a0834300c2)) (q (w 0x14e253ec3cf0959 0x82c1714a7f842e 0x2a0e2a5892a9503 0x1a32542c4f70a25) (w 0x1e8a543c47308f6 0x2a26543869708ea 0x2a2e3bf84870d11 0xaec2b880cf0545))) (q (q (w 0x2a3e201857a951b 0x2a265448a8b0f11 0x1ef2548ca510f45 0xaec16f4a93879e) (w 0x1e7c23a8692952b 0x1a5423a87a0952f 0x2a6e02e82609533 0xb8c16f80c70545)) (q (w 0xbac13c82d2953b 0x2a6e54d8264953f 0x154550c3f100e9 0x992551c17f030a) (w 0x8b44f34aa5840e 0xe72553c343068a 0x35c0994aa98b46 0x189404185dc9557)))) (q (q (q (w 0x2abe2d2839c955b 0x2ac64ac831b1555 0x23ea282c38d0a09 0x1641f5445b88b6) (w 0x23ee0ca89d087d7 0x2a2a250c1990941 0x6544be49d1950e 0x1b3e00886ce950f)) (q (w 0x292a545c22504c5 0x6a44ff4a4b820a 0x24c61c1893093ff 0x86a33ec38b0cf9) (w 0x81c540421b834a 0x123624689849503 0x2624c2c1a313ed 0x1b3a04bc0970006))) (q (q (w 0xa6c51e40998392 0x27de1a6836c8d9f 0x28f647885ab0aed 0x25ba37cc8b50df1) (w 0x13dc2874ab383d2 0xc428c89d4956b 0x2ae61828372956f 0x194a55dc4010ce9)) (q (w 0x92411c4abd8802 0x287255fc2611536 0x156a560c30b060a 0x4c3654ac3872e) (w 0xe942884ac5801e 0x2b260e58264958f 0x190427e4acb80f2 0x2b3e200866c959b)))))) (q (q (q (q (q (w 0x2402568c24904c5 0x1eda480c30b060a 0xa41714ad3874a 0x2b0e561853095ab) (w 0xa645128223037d 0x245a562cac5051a 0x444f74ad780c2 0x34008864295b3)) (q (w 0xed428e4adb800e 0x1e1c2bf878a876b 0x2b7e1e7853c95bb 0xca2570c4c50eb1) (w 0xf1c0224ae38416 0x1de1f88076808b 0xd0a1f8c05b0689 0x1bc41a14ae5818a))) (q (q (w 0x2b9e08082e08de3 0xd02574c2970fc9 0x440d84aeb8492 0x262576c007001a) (w 0x440d54aef8512 0x2bce2f7861695e3 0x288257ac57f0e51 0x3342bd4af7845e)) (q (w 0x4e409b85dc95f3 0x2bf607285dc95f7 0x99a57fc19906e9 0xbc1704b018126) (w 0xb82581c29712ce 0x2c1601781e315de 0x2b52583c0fd025d 0xa242d44ad58056)))) (q (q (q (w 0x40c17045a9852e 0x2c2e0f582de9613 0xb8417181e515dd 0x12ac48185c8961b) (w 0x2c3e0ae89169207 0xb52588c47309e5 0xb4a589c2f701d6 0x28cc5764b1584fa)) (q (w 0xc4c5764b179476 0xc942df4b198612 0x34008867a9637 0x1c3254b1d800e) (w 0xb8a58fc011001a 0x6b2590c31103ba 0x28f2591c011000e 0x15540e44b2595da))) (q (q (w 0x2c9e2d0859f0c72 0xb7a594c1d50a1d 0x4ec3564b2b8516 0x2cbe0c687dd165b) (w 0x1e32598c4f70f21 0x52c5964b33879e 0x28745948912965b 0x18cc27b830f137e)) (q (w 0x44003863b0a3e 0x2bb404c8817001a 0xc642a48555163e 0x2292489c373063e) (w 0x7544fe4b29879e 0x2cde0fb8a9a966b 0x2ce607a80e70d11 0x1a0459dc48709e5))))) (q (q (q (q (w 0x2cec34a4b3d8e6e 0x1c36e4b3f8f42 0x98a5a0c00d0022 0x2d0e001802b0472) (w 0x1c6a5a2c13d0d45 0x2ce659c867f01d2 0x2d1e0ea80e70d21 0x18ca5a4c00d0029)) (q (w 0x2d2e0068011000e 0x1ed25a6c0111431 0x5a25a7c72903aa 0xfea5a8c00f0026) (w 0x2d561d28b53811e 0x24425abc0f505a9 0xa440b04b598276 0x2d76177836a96b7))) (q (q (w 0x2d7e05a827b05ad 0xcdc19c80510439 0x3ec07f81ac843b 0x29bc57281aa96c3) (w 0xafc16f82e1005e 0x3845074b638576 0x2d9e04185da96cb 0x2da627680f50efd)) (q (w 0x1cda5b5c89f0d5d 0x137c2e74b6d8fba 0x1e2c3be86ab16df 0x13cc2be897296e3) (w 0x17263bf84d30b92 0x9824b9c13b0671 0x236a5b9c34105b2 0x2dd61c6838b072a)))) (q (q (q (w 0x21fa5bbc2970af1 0x7ac538487f838e 0x2dee25f818096f3 0x6325bec1df04c9) (w 0x18825bfc14b00fa 0xd6c47a4b818996 0x2e0e56a87f091eb 0x18925c2c20f0a75)) (q (w 0x151a5c3c4cf0996 0x133c5c04b8987b2 0x2e2e2c486209703 0xb8a5c6c28d0da9) (w 0x2a725c7c1ef01fa 0x740ed4b918aba 0xd0a5c9c25704b2 0xbac2ef4b95851e))) (q (q (w 0xf643f84b9785ea 0x2e6e56e85b29733 0x1fc25cec22d0681 0x1a40bd4b9f82a6) (w 0x17642fb8b929743 0x1e1c56e89e48bef 0x2e4e07e812c93cb 0x98a5d1c14b0821)) (q (w 0x2e9e4308ba58462 0xed2418c0911061 0x17745c34ba99402 0x2eb626986aa9757) (w 0x2e1c4b1c96309e5 0x26cc1b583ff0bbe 0x258e4b1836a975f 0xdaa5d8c1470ba1))))))))) (q (q (q (q (q (q (q (q (w 0x1d241a78bb38ffa 0x2ede1a785c6976b 0x3840c74bb98afa 0x2ef609d86aa9777) (w 0x1b525dfc14b1161 0x152c4ac4bc18a9a 0x2f025e2c75d1787 0x2f142df85970a56)) (q (w 0x1fac17382ef0d12 0x1d2438d8bb50f0a 0x98c01589d4976b 0x1fac3a44bc584c2) (w 0x17b42fe821c978f 0x1e0450b895f047e 0xbb4174834f0da6 0x1e1c13e8749178e))) (q (q (w 0x17f61268bb50e36 0x1d243268bb90aed 0x147c3fe4bb58a66 0x17f43a48bb50fd6) (w 0x16143188410976b 0x52c2b3856b0bde 0x285c19c82130286 0x740c74bb9869e)) (q (w 0x50c4ff80f105ae 0xce45dc82190426 0xd3c3698781142e 0x2f1c17682e904fa) (w 0x1c6c2fe8bb50f0e 0x62a00ec7330e92 0xce2109c3390592 0x1e44d542198296)))) (q (q (q (w 0x1b52164c18d0676 0x6541bb45fd863a 0x2ed603c82649357 0x1fc5dcc94f0cc9) (w 0xddc0cb8a60978f 0x2ce45e3818e9793 0x1ccc09d86ab1356 0x2f1e39982c9003a)) (q (w 0x1aac00e8bc90efd 0x765e3873306ae 0x2f1e2cb83190b7d 0x17425e4c9b10c49) (w 0x1ec0c74bcb81e2 0xba42ec85d101e2 0x257c1b5827104de 0x29843bf4bcd869e))) (q (q (w 0x2f343038272979f 0xba40a181470bda 0xdac19c823f05da 0x1e043ad895f142e) (w 0xd3c126871b0da6 0x1ccc00e82770e92 0x181e1ab89728bdb 0xb5c10781cb04bd)) (q (w 0x1c6c0c78079066e 0x181c35589ab1672 0x1ccc00e82770bda 0xde417382d284bf) (w 0x211a5e6c71b032e 0xbcc025807b0286 0xd44169818f0316 0x2f34332825f06aa))))) (q (q (q (q (w 0x26ac59c86890e36 0x7413b86070d56 0x1d6c3c086d30e66 0xadc1b9401d8bda) (w 0x97e49884aa80f7 0x1b52179c57d0b65 0x166c2a9839d0a5a 0x1e2c3ae85cf0b32)) (q (w 0x137c27745ed803a 0x743c585550bda 0x2f3647486648bdb 0x1aac09d834d0591) (w 0x17b62f687490e66 0x2f4626f87c90ef9 0x62c5e9c33105a5 0x2d665ac86aa97ab))) (q (q (w 0x154c5ebc52d0739 0x64c02080ac97b3 0x10b42c84bdb8cca 0x3c402685d0885b) (w 0x1f243ee833d01da 0x1e41314bdd8296 0x2f863fe85b297bf 0x14ac36a4be38f12)) (q (w 0x16845f3c55517cb 0x1e2c2e7857d17c6 0x155436a4be3803a 0x2fae2c985ce97d3) (w 0x2a824b9c9730d55 0x71c0bf81830326 0xa7c00580cb0182 0x92c550429f854a)))) (q (q (q (w 0x3040bf81830326 0x2a344f4800b0196 0xa7e14f85cf0ade 0x1ccc13e85ed0f0d) (w 0xbbc16942a58e36 0x137c10c877c8bdb 0x2f742ec497392e6 0x1b4c3c0875b05da)) (q (w 0x2f6a550c7490e36 0x2f7403c85d904e2 0x1b4c3c0875b031a 0x1df4550836f0296) (w 0xd2435584df126e 0x1d744b9834b069a 0x2d624b9c7490e36 0x25cc3448b3917a2))) (q (q (w 0x1c6c39982a517c6 0xcf2152c01d0f16 0x10fc2e7414f829e 0x25ce19186d4887f) (w 0xdcc550c2bf0b9d 0x2f461058be896b3 0xdcc00e878b16b2 0x2a242794b59854a)) (q (w 0x2fa25edc77f097e 0xdcc5ed8317063a 0x2d64152801d0f16 0x743c582a51226) (w 0x224078818e803b 0x26dc0a181470ba2 0x84e1b5836d0426 0x84e10982e906d5)))))) (q (q (q (q (q (w 0xa9636987810eb6 0x1d241a787010e36 0x174c4eb4b598f16 0x745ac87328ba7) (w 0x9ec5af833896b3 0x18fc27e870896bf 0x2f6e2e885db0bb2 0x2f761e283ed0739)) (q (w 0xcea2e9c4ff0ba5 0x2f8e0ca86ab0276 0x211a165c2cb031d 0x1f941b84bed85ea) (w 0x9dc0ea878309fe 0xdc619b825d17c6 0xcd40c880f117b5 0xbac5f64bdb84f2))) (q (q (w 0x2f6c16b82d101e2 0x84410a81d516be 0x63400b89b097b7 0xee41cf8b8703e2) (w 0x10c41e483fb0b96 0x83c5ed878309fe 0x23c3f3868906e2 0x1c6c36987810eb6)) (q (w 0x1e2c3bf87890e02 0x2d621b8c5330aba 0x7341684bdb9356 0x2f6c3444be385ea) (w 0xd5c355808f0fce 0x74380871b06e2 0xdc6399878b16b2 0xb5445cc1971171)))) (q (q (q (w 0x97403e81870cca 0x29fa5edc78303aa 0x26c43208bed89f6 0x142c047825d03a6) (w 0xcec09d86ab17b6 0x85c2ae86d30eb6 0x9ec19e4bdb8f0a 0x26ac3444bef8286)) (q (w 0x2fc61ab86ab0fce 0x1aac5f8807d1771 0x1c6c1b88bdb06ae 0x1e2c5ac801d0e02) (w 0x61c16b43718e66 0x7344ff4bdb84ba 0x51c1aa8bdb03a6 0x281c5f7833d066e))) (q (q (w 0x3b407889fe97df 0x7542d982d705ea 0x7344fe42f584fa 0x13e43208b970bbe) (w 0x14cc2e3835105ea 0x84410a86d30f02 0x1e1217ac27d17de 0x9f45f782f5042e)) (q (w 0xdc43c38add13ca 0x74380871b0f12 0x207217ac78b0e66 0x1c04047825d03aa) (w 0x2ec21a8c71b003a 0xcd40c643718286 0x2ec627e850e93cb 0xb5c07885db0c7e))))) (q (q (q (q (w 0x85c369875b13ca 0x23c0ea8b5f042a 0x157438d85d30f06 0x22d22e9c2170f0a) (w 0xd443c585d30666 0xd4600e87010e66 0x7342e9c3710bb1 0x281c5ed835503a6)) (q (w 0x1aaa1aac33d066e 0x1a24437813b1356 0x27f24f2c08f0fce 0x1f412986651172) (w 0xd5c19986ab031a 0x1e1c13e835513ca 0x1e043ad82f506a2 0x74380871b0da6))) (q (q (w 0xbd65ac87330f16 0x21121a8c0ed1795 0x84410a81d3039a 0x279610b833686ab) (w 0x21142ee8acd0e11 0xa943a4470984f6 0x7438087330e36 0x159c216856a854b)) (q (w 0x17cc32484f9085b 0xbb417485d90bbe 0x9ac0418844940f 0xcbc12e82570036) (w 0x754566c7e305aa 0x1d6c5664b598696 0x2b361a586d30f02 0xbce27f82f30aed)))) (q (q (q (w 0xcbc17985390f09 0xa7c5444bcb84ee 0xbcc41c89370b6e 0xd34355875d09fe) (w 0x1e243a48733054a 0xe9a14fc2f50ffa 0x85c29e833d00a6 0x2f2c169829f0f0a)) (q (w 0x6ec2ec85f309f6 0x2b340e581d3039a 0x1e0c1a4834b0aba 0xa943c487fd16b2) (w 0x1c6c00e87010e92 0x1d6c3c086d30e66 0x176c10a814e853f 0x15ac2c080b90822))) (q (q (w 0xcf20a7c61f0ace 0x53c27c821706e2 0x74c0dd85d90be6 0x9f416989fd17c6) (w 0x1d6c5ac829f0f0e 0x1c0438d86d30f02 0xa941a4834b003a 0x1ff43c487490e66)) (q (w 0x36c2a4864c853f 0x164c5f584e109be 0x10cc25543a78a16 0x15a42be859116e2) (w 0xccc00d85db0172 0x95c12d8649042a 0xbb41b481bb0bbe 0x1e1c13e89fd05ae))))))) (q (q (q (q (q (q (w 0x1e043ad81d5074e 0xd241a585c10da6 0xe9e2d6834d0d56 0x13d427f8a7f0f09) (w 0x2fac27084df01b6 0x281a270c7830b26 0xd2c168836913e6 0x14c29d459184fa)) (q (w 0x2f44ca8b7093e7 0xcf44f985db029a 0x192421684f9042e 0x6ec2ec85df0be6) (w 0x9f42c881d3039a 0x1d6c1d384e10f0e 0xd2c2e086d30f02 0x16b41a686ab0692))) (q (q (w 0x1ccc3a482a5053e 0xbd400e87010e36 0x61c48482d4829b 0x75414fc33b04ba) (w 0xe9e0108510854b 0xb545cb86411761 0x8541088709074e 0x1b4c3c0875b054a)) (q (w 0x85c14f42a583aa 0xbac1d38846885b 0xb4416b82150422 0x1e043ad833717c6) (w 0xa921d3c1d50da6 0x2d7c21683a704fa 0x107c5cc42a583aa 0x12bc41c877d03ce)))) (q (q (q (w 0x15441e4839d0daa 0x83c19a843107d2 0x15ec4788403053e 0x13fc3ae827702c2) (w 0xa943c1842d0f0a 0xa7c48482d0853f 0x176c31f8bec853f 0xcec3c289f3066b)) (q (w 0x9ec163835505e6 0x1b4c3c0875b04ee 0xd560e987830aba 0x27941d3c5490f09) (w 0xa7e152829f06aa 0x159a1aac90913f9 0x18fc0dd84f90b06 0x10b40a185da885b))) (q (q (w 0x854108835503a6 0x21bc4f2833717c6 0xa9414f878704fa 0x1ccc36987810eb6) (w 0xbd400e87010e36 0x2b214fc789029a 0x152417a42a58332 0xbd4489814c86ab)) (q (w 0x2245b3429f853e 0x90c108825689c3 0x191c23e858e8b23 0x20c2ed85b30b6e) (w 0x97448482d50036 0x1d6c13c827b065e 0x1e242ae85c10da6 0x2ec2323c1d50efe))))) (q (q (q (q (w 0x972384c55d0a66 0x85c437c33d030e 0x2e5c32087090f0a 0x164432382d105ae) (w 0x75436987810f12 0x1c26067829c8c8f 0xbd439989130c8d 0x1c0438d829f029a)) (q (w 0x8541a84647803a 0x2f8c17585d910de 0x16444fe886f85ae 0x1b4c3c0875b0f12) (w 0x1e1c489890984fa 0x1c6c39981d50c8e 0x53417a801d0e02 0x138431f4647853e))) (q (q (w 0xd543c28a7f09f6 0x1d6c13d832f04ba 0xa7c32389090da6 0x1ccc38d801d0e02) (w 0xd5443782d086ab 0x1b4c3c0875b0b22 0xa7c00e87010e36 0x23f21aac7330f12)) (q (w 0x1f7c29d8a7f009e 0x17cc5f645918486 0xbcc3c285910bb2 0x9e413d832f058e) (w 0x1b4c3c0875b04ee 0x15740e681d30f06 0x153c26b892c84f3 0x13fc41c814b0efa)))) (q (q (q (w 0x2d419a42f38eba 0x27cc369875b05a6 0xd4c45186aa865f 0x185c09f8364866b) (w 0xcd42ec85ef0ba2 0xb9c17b82eb0d12 0x1e144f9832f05d7 0x1e043ad833d05e6)) (q (w 0x1e0c1b385c10da6 0x85c1d342f38aba 0x72c13c82f3065f 0x176a13cc1cd03a6) (w 0x964121842d028e 0x1e043ad8187016a 0xbce13e833d0da6 0x50409f85810821))) (q (q (w 0x13e41b285670ad6 0x17bc30f86410c2e 0x1a2419a842d172e 0x2f4c54f82e705ee) (w 0x1b4c3c0853305e6 0x9f419e83670b82 0x15a423e8ba2827f 0x18d42ec82b50b6a)) (q (w 0x1f7c2ee85d10486 0x1d6c58a8187016a 0xbac13e86d30f02 0xcf409f878513e6) (w 0x170436987810eb6 0x4fe3c3827d06ce 0x15a432085830bbd 0x10b40a780b909f2)))))) (q (q (q (q (q (w 0x94c21685db0322 0x85c10a82110666 0x9e43c3827d027e 0x1e241aa81d3039a) (w 0x1ccc36987810eb6 0xbd400e87010e36 0x191c14f814d0efe 0x760a682f51226)) (q (w 0x2f7209fc08f04b9 0xcbc19e414d887a 0x13140a58902829f 0x63c04589b08423) (w 0x1fac3c542158316 0x13fc1da42538e66 0x50c308828484f3 0xffc1648a17170e))) (q (q (w 0x258c4af8baf047e 0x1b4c3c0875b069e 0xbec17f8733058a 0x1dfc00e855d0f12) (w 0x257c1348bae850b 0x1e043ad829f869e 0xa1438082ff0da6 0x94c3bf87330f12)) (q (w 0x2edc39942858f16 0x1e2c3c4828515ba 0x52c0b38210850b 0xc2418986d48423) (w 0x1b5420d88ce85d7 0x152c2958529073a 0x74179c75d0a9a 0x1654455432f850a)))) (q (q (q (w 0x2e3219ac5bf100a 0x16e41ce85770aae 0x2afc29483351386 0x16fa19ac01d0eba) (w 0xcd21a9c5951386 0x142c197852b0c9a 0x94c14282e7103a 0x17c431b848a84a7)) (q (w 0x94e12984ee865f 0x23c3ee82f30ef9 0x7414282530e02 0x155c4bc42538e66) (w 0x234436a835305e7 0xb9c40e850b0c9a 0x1d74129852b0fd6 0x1ccc00e878b050a))) (q (q (w 0xcdc05d860a84a7 0x22f44ba43358676 0x9dc0da821c86a7 0x38407282e10606) (w 0x180430a82151362 0xd4c26784cb07ae 0x257c17381ff0592 0x1e043ad853306d6)) (q (w 0xd3c3bf82c50da6 0xa142d687330f16 0x2e0a0dac01d0e02 0x99454e8a9b1656) (w 0xb9c40e8ab50396 0xd3c0da878506d6 0x1e1c14287330f16 0x6d600e870104a6))))) (q (q (q (q (w 0x1f2210ac2e706d5 0x2a6c535421d81c2 0xb260f589ed05be 0xf5c2ef85870b8d) (w 0x132c36987810eb6 0x7fc1348353099e 0xd3c3bf836b12be 0x1e1c14287330f16)) (q (w 0x6d63a481b504a6 0x1e243448a89114d 0x94e1838bd083ff 0x1932142c01d03fe) (w 0xc0e14681611616 0x7741aaca9b14d9 0xc0c2aa86d506cb 0x13dc2b543038eba))) (q (q (w 0x10460e5850e874f 0x1e0c216c4f7157e 0x1e1418187870592 0x743ae82850a92) (w 0x2f42142c1b50e92 0x122e00e83038612 0x2afa27cc4bf11c1 0x10b43c345578396)) (q (w 0xb243c1864d11a2 0x10b63c2875d003a 0xa641e2867d0841 0x15dc40685751386) (w 0x13dc20845818b26 0x16043c38a9d0823 0xb243c1864d085a 0x15243c2875d003a)))) (q (q (q (w 0xa160da82850916 0x1c02216c0f90fe1 0xf1449b4285850a 0x6d2245c80d17d6) (w 0xa340b045878a92 0x16460e5851082c3 0x19942f7c19314b5 0x1f7c355807900fa)) (q (w 0xdaa2f8c73313ee 0x10bc2c74335866a 0x177c32485b30b6e 0x9a419a834906d2) (w 0x1e0436a81f90be2 0x170400e82c50da6 0xcd62ae8733042e 0xcd22c7c07d0cc9))) (q (q (w 0x29fa19ac01d02c2 0xcd42f8c78709ee 0x1e0c3c481ff0aaa 0xcd63c2864d0e66) (w 0xd241b782ff0bed 0x1b4c3c0836d0696 0x85c3c4801d058a 0x1cca2fbc50b0e66)) (q (w 0x35c0bf4601977a 0x4d430089370326 0x1d74291833b0daa 0x182e2908733042e) (w 0xe7413b85a50585 0x61409a8071029e 0x1ccc18380d702fe 0x64c3ae8937003a)))))))) (q (q (q (q (q (q (q (w 0x24dc0c98180829f 0x182c09a860100de 0x1ccc10b875d0676 0x53c5f442c38a42) (w 0x148c161834d0d56 0x9b4332852103fe 0xcd439987850bee 0xa140da87490b0e)) (q (w 0x1d74181848a829f 0x7fe1a686ab0be2 0x17c400e82150b01 0x1e1432681ff0e66) (w 0x7439987830a92 0x1d240da814f0a3e 0x7c1b8414f850a 0x23c12e818d031e))) (q (q (w 0xa160a588b483ff 0x2a72161c3cf10e1 0x384171430383ba 0x15fc35d43358396) (w 0x284c3ac45818d6e 0x17c617886a08b0f 0x1e5a143c8a1050d 0x4ba2fbc7c3098a)) (q (w 0x9dc16b4601804a 0x248446b460b8396 0x185622484ee8c23 0x218a30bc15b09dd) (w 0x26e40dd461f84da 0x83c0e582548c6f 0x4d4070834505c6 0x9b412ac18d031e)))) (q (q (q (w 0x240f483548c8f 0x19f6116895a8c93 0xd4323c07d0c8d 0x20e65dd82e2900b) (w 0x2014324867d0c85 0x2b2c5ab480588e6 0x248c169486f9216 0xbc4438c0f511a6)) (q (w 0x22ae32f865b1143 0x22f6324867d0029 0xd0a468c8df0ccd 0x23f61a2824915de) (w 0x56c0478839040e 0x196645e865911a2 0x22ac41cc837033a 0x100433a867308e6))) (q (q (w 0x10044558672917b 0x24261108b729157 0x1c00681ab05c9 0x248e57781c90022) (w 0x24b611086170689 0x26561a282470305 0x6744ca815b11a1 0x19d4339892308e6)) (q (w 0x22ac18883070802 0x22f645e8119023a 0xbc4468c8dd0d41 0x184446849f388e6) (w 0x237435088d508e6 0x1caa4f9c47313e6 0x1f0a450c9f31142 0x18c13249f391ba))))) (q (q (q (q (w 0x182e1a1860b140f 0x234c0458afb1181 0x1bbc3d687751216 0x11c439481930d72) (w 0x228435c89f308d6 0x2372460c8bd0326 0x1d643ab86a508e6 0x234623988d093e7)) (q (w 0x175e2eb85e702a1 0x74c04180bb11be 0x63c0c586a70d36 0x3d446e8b5705a6) (w 0x74e23988d105e2 0x1ca42f3c08f1215 0x64c46089f291a3 0x24413148c1917a))) (q (q (w 0x296e418863c9427 0x1e4170833f04c5 0x4d40c5818d01c2 0x20dc46e8a5a94d7) (w 0x20c43fb4a6d8fb2 0x1f6441b847314da 0x29b4418864294db 0x2a2536c8370fb2)) (q (w 0xd1454fc05700ba 0x2b3601f87f50c7a 0x72c595c20f04b9 0x2d7e16f834716b3) (w 0x2d9e1b582ff175d 0x2d9c44b836904a9 0xa5c57786b7047a 0x20dc566808f16be)))) (q (q (q (w 0x1a6c35886a7006a 0x2d9e09a88b4959b 0x11cc5368035159a 0x2dc62ed89bc959b) (w 0x2b3623988dd1599 0x18925b9c2490689 0x23c1ff8b838dfe 0x2e3627984cd09a2)) (q (w 0x1de42398a6d006a 0x2b3435d86f30f5e 0x1f0c46e86b8959b 0x9a44da8612972f) (w 0x42c411836b04d6 0x134c5368035058a 0x2b343e186b906c2 0x2304536c9f30326))) (q (q (w 0x1a7a460c8bd0326 0xcb40e986a110de 0x74e173847311ba 0xd0c14b88970d6d) (w 0xffc5d5469f91ba 0x3cc07784f3010a 0x1a7c09a818b031a 0x1a9c358869b03a6)) (q (w 0x74e23982e711ba 0x11cc0e988dd0d49 0x1a7e173887083a7 0x21be2ee80850319) (w 0x133426883ff0c4a 0x62c07980ef09e6 0xc1c4918b73026a 0x1aec34f872b0622)))))) (q (q (q (q (q (w 0x74c3bc87af0de6 0x227c35c41d388e6 0x74c3ab869f8f86 0x2304438c2e70232) (w 0x184245ec8bd0326 0x112438f88070c2e 0x27c1de80368c2f 0x3cc07785db0092)) (q (w 0xde2f0818d031e 0xd4024c7d91025 0xd140dd803700fa 0x216401bc35f06d2) (w 0x1d8c36d879b0216 0xd0c14b87a1052a 0x171a04fc2ff05f6 0x1b6c3cd810b006e))) (q (q (w 0x1e842bf82950ec6 0xbec3348343052e 0x16d43d1874d05fe 0xd0c14b87a10afe) (w 0x26545a040378f46 0x11da1dec11d0622 0x171c1af81bb07c6 0x1b6c3cd82ff013e)) (q (w 0x1e842bf89b30ec6 0xd1204fc343052e 0x27c41f80350092 0xde01b8343052a) (w 0x1e8c1a18289077a 0x15a2024c74d0cd2 0x9dc3d0857f0812 0x27e07e82e11606)))) (q (q (q (w 0x2d04496883f0e09 0x27c1738307077b 0x56c36e878d0fea 0x185c024815702a6) (w 0x1e943d1874d0892 0x227a024c8bd0cd2 0x1240ce409f900e 0x1d3404f86ae8093)) (q (w 0x23c5af409f8f4a 0xb8407e881308ef 0x171a2f0c837068e 0x1c1614b87a10afe) (w 0x1d3435783610bc2 0xb9c44f45e18f4a 0x1e943a686af0bc2 0x4d44c882e08bc3))) (q (q (w 0x1e9435783610e0a 0x1abc44f87a48e0b 0x27c2f0870505ce 0x1d343d180490326) (w 0x14ac4df4049917a 0x5442f486348e0b 0x115a0a8c0bd082a 0xd22f4c37f0706)) (q (w 0x72c12888bd84ca 0x2ec14348c180f2 0x108c2474287834e 0x60c2df83eb092e) (w 0x35c14882bb051e 0x123e552803487d7 0x2d7e4858079011e 0x11241f58b998132))))) (q (q (q (q (w 0xd21f5c1930092 0x2eae1108ba3941e 0xd141a180f507d6 0x2ebe136825887d7) (w 0x22361108035111a 0xfae0c983eb02e1 0x64c1f588d502e1 0x63404e865a87d7)) (q (w 0x4d40c580f506de 0x60c1238098813b 0x47404e8343068a 0xfac173831b0646) (w 0xd8a04ec1930092 0x29ac01a411d95e6 0xc5409a818d00fa 0x11a430082e286c7))) (q (q (w 0xd8c00a883901fa 0x55c0b98315106e 0x265457741738326 0x46c08f82e3040e) (w 0x1a1f5c3150b7e 0x60a535c7f5132a 0x6bc02bc34500ae 0x16a41ca80d914d6)) (q (w 0xc5441b828907d6 0x27402481730686 0x2bce20484aa82e7 0x36453580570fed) (w 0x20dc14483eb0b52 0x19d41b18343062a 0x1240c9809d02e6 0x134c07a86a080af)))) (q (q (q (w 0x22d401a409d8316 0xd8e1b0835282e7 0x27604e88d30d42 0x2721f5c3a510b9) (w 0x27602b8049026a 0x27604e88d50e55 0xd442ec22d0c79 0x6ec2e884e1002e)) (q (w 0x1a6c35886a70bb2 0x242c1af835b14d7 0x2ec604c835303f2 0x63c17682e914d5) (w 0xd145d8823d05a6 0x3d413b82910536 0x2ec647085be94d7 0x5145354bb78b2e))) (q (q (w 0x29ae1a186ad0292 0x29aa5dec2e90bb1 0x29ae469883b06c6 0x16fc2be89210ad1) (w 0x1ab4204899708d2 0x230416b45698d6e 0x2f2e15d8bb09243 0x29ac07a83630ad1)) (q (w 0x2df431e45699076 0xd451c822d0132 0xd144858079011e 0x2f4651c803494d7) (w 0xd8c5354bd3811e 0xd141178ba297b7 0x2f6e14d8bda97bb 0x175a5dbcbb70686))))))) (q (q (q (q (q (q (w 0x63c5f1c0850116 0xcb41a182a10162 0x2fa634d86a701ea 0x234c5f48bcb0685) (w 0x12945db836386c6 0xd0c14d8a6a976f 0x100c234845294d7 0x29ac2cb89610b7e)) (q (w 0x14743594a6b81ea 0xe7c1d284f50396 0x9fc4bb856b05ae 0x62c0c78be3017a) (w 0x3d41968a6b0d6e 0x29ae34d86a7094a 0x29aa580c22f1601 0x2742b48bb709a6))) (q (q (w 0x26f22b4c04900ae 0xd4a535c36d136a 0x1a845dbc36109a6 0x15c024856917d3) (w 0x2fb613b88d68ad3 0x2fb45f7c89f0d41 0x15c2b482e70686 0x27fc29e4569813a)) (q (w 0xfd404582ed0f7a 0xb4c5ee8139026e 0xd641ae818b031e 0xd0c13b8345041e) (w 0x24841b64bdd81ea 0xd0c13b8bf1831e 0x1cac35d80f517ba 0x15c04e856917bb)))) (q (q (q (w 0x18f43ec8172813b 0x13bc0af8bb7106e 0x5ce09a83150892 0x15a641b87d910b9) (w 0x111c0d78039160d 0x20dc2df85a9072a 0xcd412e485d862a 0x15a401a808f031e)) (q (w 0xcd61b08345041e 0xc5441b87d914b5 0x72c028825c8ad3 0x3bc17185d714b7) (w 0x63c0c680e101e6 0x1a6c2b48035011e 0x12941a984d30d4e 0x112419a819d09de))) (q (q (w 0x5ce0b98315065a 0x1f0409a8af30f31 0x238442e4335852e 0xcd619a815f0ad3) (w 0xd0407e80610fed 0xbca583c83705c2 0x243fa8007092e 0x20ec0af87f710ba)) (q (w 0xc5441b8289066a 0x5cc18a8b06866b 0xcd60b9819d066a 0x1bfc2958bd315dd) (w 0xffc1fe846b0c4a 0x1bcc3d7877909e6 0xbcc5774b078d76 0x217400487f5092e))))) (q (q (q (q (w 0x2f4e18a88370fee 0xd404788f307ad 0x13445e980471062 0x1de40ce8b07099a) (w 0xd0c35d86f30f5e 0x15c04e8173066a 0x64c51540578092 0x186a0b9c19d013b)) (q (w 0x22c19ac3fd08d6 0x63c2798139026e 0x1b243a783ff0316 0x1d6435284d30e8a) (w 0x1c5404e8b0781ea 0x15c515409d80ae 0xcd61ff833497a7 0x2e8c27980f301de))) (q (q (w 0x1d3c2b480471062 0x1a9426987450d92 0x1b2a2b4c7590326 0xb841a180fd101e) (w 0x2f4c18a88370ad2 0x15e0248057013a 0x3d404ec1150cd1 0x9b41b645698e3e)) (q (w 0x2f4e07a8114901f 0x2fc25f9c0570ad1 0x1e94357836101ea 0xa1c501879e97e3) (w 0x98c174820f045e 0x1e40458085113e 0xd45f8818f0316 0xd843b1832d0bce)))) (q (q (q (w 0x280e07a87a50d5e 0x1d3438f8bf30326 0x204c4ad4bf180ae 0x191c01a87d90dba) (w 0xc5441b80570e9a 0x19a40ce8bf10092 0xac42e3495b80ae 0x4e42ed89bd0563)) (q (w 0x3cc077889f031a 0x1e6c0478a0f06da 0x2fce1b087630db6 0xd43ec88310db9) (w 0xc5441b87a517e6 0x2fd6070898c97e7 0x1d340c98bf30d5d 0x12402b895b17e7))) (q (q (w 0x3d40b8404997e2 0xd402bc08f031e 0x2fc6190837292b7 0x100427984730ce5) (w 0x2af42698aba97ef 0x6640ca8bf997ee 0xf1c0214bfb97e2 0x2ffe2958aee97fb)) (q (w 0x12aa537ca6f0019 0xc341b94c01827a 0x301620086709807 0x342603cbfb0091) (w 0x97428983c9041e 0x3460ea83a516aa 0x1240cc8c070ad1 0x2eba024c0491806)))))) (q (q (q (q (q (w 0x8845d7c03500fa 0x1e45524c07841e 0x302e29580989813 0x25ea603cc070522) (w 0x301c47085bf0886 0xa445cc497b897e 0x2e6632d80f51756 0x244cb89690ccd)) (q (w 0x16fc00a84690932 0x262603c2bb051e 0x19c41168c07154a 0x2e64507803500c6) (w 0x25ec32d80f51756 0x6740ba834502e6 0x2f6a455c8ab0092 0x64c58383630522))) (q (q (w 0xd8c5f4871486c7 0x12cc25284bf0326 0x124455819309d2 0xd8c5ee875886c7) (w 0x22ac0c984e90966 0x12cc30543638092 0x124455819309d2 0x182e07a8ba301ea)) (q (w 0x1ca2450c8a113e5 0x64c1b188a10c16 0x5d41a143639156 0x13a425983428c17) (w 0x1241b188a18c16 0x196c44689be86c7 0x5d41a2820f17da 0xb9c024819d02e6)))) (q (q (q (w 0x5ce1b183230636 0x22365f68bef0e29 0x64c44688d70e55 0xd8c173827702e6) (w 0x5c20b9c0491142 0x9dc173819311ae 0x235c394488d86c6 0xb9c13b888d03a6)) (q (w 0x22840b983630232 0x110c2d441738092 0x12fc18a8bb086c7 0x2236024817306c6) (w 0x201623988050ce5 0x100441c48ab89e6 0x1d5a41cc19302e6 0x64c41c8473100a))) (q (q (w 0x20160c98abb02e6 0x19cc56d892d175d 0x2c4410782890892 0x5d41a28193097e) (w 0x223440283110092 0x1d5a402c173052a 0x12425f88051622 0x29b40b94805911a)) (q (w 0x21c44468805033a 0x124450888d100a 0x64c04e417397f6 0x1d32402c17301ea) (w 0x201640281731406 0xd1401a81e91025 0x46c0ba864705c6 0x2fcc2df819d0cd2))))) (w 0x1c7c14a8363062a 0x1240b9874d100a 0x237 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,117660227911766),(26,1425454),(27,185593172006746854070730877491764963287131058709471249),(34,92369178402950),(36,9298149907882778501207),(43,819734303528902703),(49,1171478),(59,94568470126730),(61,12953493683),(75,11678122127),(76,98968060395688),(78,9664462870),(79,9298276011422533255264),(104,8670433633237555601422),(109,9003105606939157643476),(138,180241),(141,623997042516494665067166638167),(142,2515266397298923014271456770277404),(159,3154460710),(166,14832836802),(167,117660630597718),(168,282277532887434866873424109578),(176,1139544311555612853),(178,119859250954395),(179,98410317701146),(183,136128234695639649958033888907136952672282),(184,100065222598710),(185,9298001274800886784087),(208,80273610948643),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,1135024766727962710),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(228,107214464712872),(233,41874576552914244385154003894541230167),(237,10847144912192706764806),(248,8523413684433464967302),(249,1035927981531660455),(250,1035923583082487942),(251,1035927981128999046),(255,14351864159360185090082),(264,8965680623108684742715),(265,247607957531446674360375828514),(266,12415672380),(268,50031806079026),(269,163425616307353245215308726278),(270,10134183995),(271,10994736881380184383498),(277,56630755123222),(282,837765199746654346),(283,1053937981860438154),(284,1053944578930204810),(285,1053944579064422538),(290,9150404751430072582169),(297,9335016373334398148694),(298,6899911046507344027662),(303,18943527408703889820046173562302840850),(316,8966176092743229816966),(321,11289668611578937106450),(322,6107389999),(323,282270278373146871828672757766),(329,1099011913835520147),(334,837769598330101906),(335,20771641853318679109707976815784820770),(336,1089971177462849682),(337,1089973376486105234),(338,869278850453979272),(343,1058448728716075162),(344,68723503734837),(353,58829979476015),(356,1040438178900009135),(357,31339772698638),(373,9187442420744721891414),(377,136903426326701),(378,1135024766325276758),(385,73146875104243433854066857),(407,2434136767347830231678982132613144),(410,2028481147634597923318648470061062),(424,14351864157160289263626),(425,9187041551993266511932),(426,873799495061987494),(434,873799495061987497),(440,14351864159359312551942),(445,106115221397649),(455,14794739153262386675778),(464,2028456387322249135360833805762570),(467,517972787932577842),(469,12027736550504451858438),(473,126458200129735),(474,1040455773099180166),(475,126457260597382),(478,4340898699164010898732525736624145),(490,12175328519691929477130),(491,15052993577441682882626),(493,14631395466),(494,15705137290),(495,6383294111765278867592),(498,563016480385097753),(500,129207784546474),(501,463924643527843887),(504,102815746875531),(515,284756435538809090376894529542),(520,91816939315303),(521,1040432681274646678),(522,12470512453668838203410),(528,981902380739747986),(529,1089988771796639890),(530,1089990970819895442),(534,64684283546847403920375894),(536,1094503917571096746),(543,139102986641621),(557,119861331779735),(571,6899911046516069056559),(581,9335174031207931773085),(582,9187518998433074962585),(583,11342561326),(584,1121515618656944322),(591,136354006220952),(592,106114214731921),(596,73450729886136926427529384),(618,2515266406971510306941989988876316),(619,1139532216458084546),(621,1117027414004408500),(624,14942159963120948363279),(628,138553297944732),(629,133603213631642),(636,14832836705),(637,194621209362531),(638,194621209395299),(640,1269774),(641,16242229475),(642,16242262243),(671,1121530462130856089),(683,128655344132135),(692,100065222590551),(704,9298248970029465772060),(707,9298140903428007329856),(710,13724918087124272185396),(711,963849490866233359),(712,11208024134),(724,9298262511619103187123),(740,75263528306205270498312221),(744,14351864145614343323654),(745,2028404386283927211470834052063238),(746,14499438098204019736582),(747,1825580289944514897476308764278790),(748,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,5111642645619340810821374734966880),(755,5838921775),(756,5839020054),(757,247603725700719154157431570448),(758,292764215704494102),(759,761194658957238414),(760,6715317470896962609180),(761,3187043),(762,102816082608267),(763,9298276025712023183453),(764,3350823),(765,3186987),(766,64684652625860011387723862),(768,65288783413194361027068039),(770,136900875968646),(771,68723436568605),(773,995398333932773533),(774,14757656497436332810258),(776,842257798552551479),(777,614054529363309102598229131288),(778,1785943),(779,74960485208104509712891991),(780,80273610948675),(781,2028448957264014187361744988487686),(782,9003105606931707560027),(783,544971292731105297),(784,14942313105852063088706),(785,80273610948709),(786,15052993570294320398402),(787,14462706768234112671750),(789,3187019),(790,63229100089431),(791,3187027),(793,1035908187906162790),(795,2028466285401511664810180064010246),(796,139102449631426),(797,1089951383434608754),(798,702641815480746012),(801,1116972981198831736),(804,101167352111239),(805,1053922586415644778),(806,15705358563),(807,136355885244595),(811,409875400350056518),(812,31074436817972990540451407731993804816),(829,684627416971264024),(830,102816082534539),(846,9298276034515499057352),(847,9298275991627162460216),(852,837771247530205330),(862,8670987639222433071242),(863,972895731106103367),(865,819735405792378934),(867,837749804301860922),(869,864771402066083904),(871,134156727574675),(872,30790016974873),(874,963869287847886934),(876,981864992377716826),(878,80273610948704),(880,66524144877593),(882,116005658124347),(884,58830046847058),(886,1121515068766748853),(888,8633918497494601662635),(890,1135006073687965820),(891,9335174032308114620610),(892,102266258800666),(895,15089828501748160110606),(898,1121496374854385718),(899,995415378108162204),(900,950361788171845811),(901,13355507810),(903,8670960626972128403595),(904,2535598340523962916471154676400194),(994,843843),(995,1117019161626460249),(996,6107389974),(997,12550815771),(998,977399330331181209),(999,58639802166859630468505734),(1000,2028448957264014187371642338213922),(1001,129205167079599),(1002,12549709851),(1003,102807558807566),(1004,828762948495417479),(1005,133603213631658),(1006,6107389966),(1007,481917598943272974),(1008,8965991420966902775942),(1009,544971292731129894),(1010,9298276039463032791218),(1011,3691192334),(1012,837771247731761298),(1013,68723839295544),(1014,1139547611231568050),(1015,869297544836251801),(1016,963850593868234838),(1017,2176963522319282823190),(1018,100616656593031),(1019,1134987379708313724),(1020,127005875364010),(1021,963870386218524806),(1022,9150548936445525671993),(1023,1040432131183337622),(1024,1117010367546597430),(1025,1121530462063755417),(1027,1116998272918749241),(1028,1121496924475826326),(1029,14315123807345938333762),(1030,1139547611231617208),(1031,35738154819601),(1032,12550815883),(1033,6899852479376994861102),(1034,129205167055014),(1035,1139547611231699122),(1036,1094503917571162290),(1037,138555176222822),(1038,136903559790678),(1039,1040432130981970062),(1040,1134992872366907451),(1041,68723839205405),(1042,8929061886975671803965),(1043,15503745190),(1044,783706608773414958),(1045,1053905541636317280),(1046,116560246309013),(1047,119857237196827),(1048,102816082436235),(1049,100617059377294),(1050,1035930179346415643),(1051,842274297670213779),(1053,138553096110173),(1054,1116994424628682904),(1055,35737886384145),(1056,770203506942501000),(1057,102816753819802),(1058,16616688732438838669006218255830958086),(1059,2028404384168011861222355525255174),(1060,544998782736703544),(1061,544999333096259609),(1062,481917598876090382),(1063,563016481592983602),(1064,1116976274834137143),(1065,9150422825756194070571),(1066,972895731106496535),(1067,463901001343385614),(1068,563016481593065532),(1069,544999333096251417),(1070,5111783779548679231942298262708362),(1071,129207784136843),(1072,129207784038539),(1073,66524816007216),(1074,96218408665131),(1075,16980344949),(1076,1116999922856960055),(1077,139102986346675),(1078,16979501149),(1079,15089733908563262324742),(1081,1103514963975757970),(1082,12953510057),(1083,463901551636135983),(1084,18943527403751223005433429638244778050),(1085,9150449786876590481433),(1086,7084252354570109820987),(1087,1116998273120706712),(1088,8486326530506415587462),(1089,1094477526070509718),(1090,1094477526070542490),(1091,8486466091509342396455),(1092,133605831188693),(1093,136905573990569),(1095,1581225),(1096,5838684185),(1097,1094498968359362743),(1098,828762948898046099),(1099,563016481593032760),(1100,563003285842837578),(1101,247615514018863101733507317766),(1102,1099011915513651410),(1103,68723839270941),(1104,1135028614683050145),(1105,106115221397657),(1106,50583642390587),(1107,66526359592985),(1108,58830046847005),(1109,337591182422388928746208061964652561227841),(1110,134702725243050),(1111,3959660566),(1112,563003285842771994),(1113,101712946692184),(1114,385050),(1115,1099011914909311159),(1116,106113409359929),(1117,129206844981442),(1118,11141234734),(1119,8486331036855090659496),(1120,3288653839),(1121,68727262158939),(1122,50031738896426),(1123,15234555974),(1124,950360688727310483),(1125,6107144214),(1126,48384350666807),(1127,1121529911972389045),(1128,1116992771199787055),(1129,5838921754),(1130,10402586679),(1131,47832514355250),(1132,14831853656),(1133,9298276039463033012434),(1134,68725987016733),(1135,68725987041368),(1136,14563418204),(1137,6913015895),(1138,7181492322),(1139,14942313112999425572930),(1140,213009),(1141,101167352135815),(1142,1121530462130938039),(1143,56630755123282),(1144,133605831123122),(1145,15089828501748159987722),(1146,123617277192009961460531234),(1147,68726658129949),(1148,15234588746),(1149,106115020071065),(1150,102816619495578),(1151,12507189738243388162054),(1152,7121276478999942758446),(1153,73448811145479500027363354),(1154,544999332492271641),(1155,1171482),(1156,842274847426207917),(1157,5838921742),(1158,1121529912375042229),(1159,517970588104065111),(1160,3691200537),(1161,16980582593),(1162,76171477315286115515269330),(1163,873794546387083410),(1164,314456800247770870948035793811314557714566),(1165,3959660561),(1166,9187451394952519974969),(1167,68725584314397),(1168,247725470584586255),(1169,6899906541266771706006),(1170,106115154288793),(1171,950328247362216010),(1172,1121529913046376658),(1173,127007821758658),(1175,68727597850712),(1176,282280555275775397087943393298),(1177,7181451355),(1178,139104932823221),(1179,1139532215182966941),(1180,1094503914618151085),(1181,63229100089435),(1182,1094498968963268755),(1183,127007284805717),(1184,116005658132571),(1185,122105197364106410166902818),(1186,68727597850716),(1187,1139544311555875029),(1188,134702725243034),(1189,1139531660124684344),(1190,15089733908562725429258),(1191,12953297041),(1192,102158438020457321854566470),(1193,614426),(1194,48384350273551),(1195,120409074057373),(1196,1121515617918664857),(1197,819750799357517911),(1198,129205166907531),(1199,68723839295536),(1200,1121529911972421813),(1201,4612231007314788229180),(1202,129205167038618),(1203,1094477526137757862),(1204,995415927595483293),(1205,1139547609755246786),(1206,16711688375),(1207,8929061901822569136274),(1208,1121529913046393045),(1209,75263528310739112467570774),(1210,9187577480348923600956),(1211,63227757641747),(1212,136903426408642),(1214,136902150979737),(1215,8929066404873380454570),(1216,1089973926376145066),(1217,842273746773524627),(1218,2089335797133173826439968242941962),(1219,68723839270965),(1220,972895730300797011),(1221,102816619602074),(1222,1269782),(1223,1099011914909573333),(1224,1237018),(1225,1089990971155439762),(1226,8117409660680814149780),(1227,517963990832963606),(1228,517963990832963654),(1229,8965991420965225054342),(1230,101167351095335),(1231,1139547609419415733),(1232,139104932823257),(1233,139104530170037),(1234,414381199000559645),(1235,102816082509963),(1236,68725651234845),(1237,12953297049),(1238,9150404769024406110233),(1239,66524816048153),(1240,15089733922307694616582),(1241,68727597441077),(1242,68725651284021),(1243,117269494144196338226946082),(1244,14942272563556993163270),(1245,35738087759897),(1246,122105197422654854925770786),(1247,819754099772031030),(1248,120409073991837),(1249,133605831155925),(1250,96218408689799),(1251,129205167055002),(1252,981904030141407378),(1253,5838675982),(1254,133603213615274),(1255,1058470171877130378),(1256,117657945710681),(1257,133603213394067),(1258,126456052375686),(1259,1121530463943221474),(1260,601707171482019217629267410998),(1261,1121529913046163637),(1262,127005338452137),(1263,12550750355),(1264,6107144206),(1265,91812442529806),(1266,481918149437308975),(1267,873796744135131270),(1268,8966135548799832473746),(1269,16616688737389691836617105506075492358),(1270,1040432681274695830),(1271,7158124910807975280774),(1272,35737819283481),(1274,69518621698681120282239015),(1275,35738087718941),(1276,121510666338460),(1277,1139544860774793372),(1278,517946396499173414),(1279,29922832695026112912244742),(1280,127008760782983),(1282,1035927976296177703),(1283,11745411094),(1284,896311994634002566),(1285,9335174031210079281335),(1286,139104597270739),(1287,385046),(1288,463901001410535438),(1289,96218677125259),(1290,923325895078453384),(1291,562985691509047338),(1292,8929034874177625145458),(1293,837768498281513018),(1294,98967791960232),(1295,102264245854266),(1296,106665178685610),(1297,106665178685613),(1298,864790096045736000),(1299,824256600088977543),(1300,12886081600),(1301,105562780737600),(1302,1116998273120755879),(1303,1094503917571063974),(1304,1035945574924869696),(1305,101716571013289),(1306,995413179554291858),(1307,12483428410),(1308,102816082665626),(1309,102816753819818),(1310,9298276039463032750258),(1311,657604719695413345),(1312,9150287705671201398812),(1313,9150566928848098377817),(1314,833266548525547670),(1315,837755298839748666),(1316,13355270158),(1317,968374537145409671),(1318,128652524994657),(1319,119856431898714),(1320,136349106503777),(1321,9298248963432396005392),(1322,8486321992267675230262),(1323,1139506374780477578),(1324,1094503914618134703),(1325,752126978106179595),(1326,8670987648018593210506),(1327,1058470170803527855),(1328,117657408643158),(1329,14630912090),(1330,127008761045127),(1331,96218610016391),(1332,11745288327),(1333,1000293334364213400925985169442),(1335,1103484724587069579),(1336,11745468582),(1337,8633913992245572624550),(1338,1053944579802652841),(1339,65289410570967669760229521),(1340,70729060363004822636822699),(1341,9003105602539030462620),(1342,58830046847002),(1343,58830449238063),(1344,12282306710),(1345,129208120148162),(1346,517972787932479526),(1347,136902150955161),(1348,136353804386393),(1349,129204361732238),(1350,134704335896755),(1351,133605830836307),(1352,16644178040),(1353,1135035757280059467),(1354,1103483076057931942),(1355,1053925882802675799),(1356,1089954680358510679),(1357,11745411211),(1358,8929061902373466046630),(1359,94017976098952),(1360,139102986379445),(1361,8117342099539577962640),(1362,11745435790),(1363,7158178969947227742342),(1364,9187582042779671871669),(1365,65288783476248604570755208),(1366,16617053857906804222925970537476907014),(1367,9335155995369348284597),(1368,616555801939071663091001532552),(1369,73146875099735434166681735),(1370,63229100089382),(1371,13356155047),(1372,12953510069),(1373,138548129792097),(1374,85771571437596),(1375,128655344132262),(1376,869296445190430892),(1377,9298276034515498795176),(1378,4929100957977402469016370397888576),(1379,6912925734),(1380,11745214503),(1381,11744370703),(1382,2810231486197280904761944737219688371057254465),(1383,126453501706337),(1384,11745468558),(1385,1135033558256771143),(1386,101167351849095),(1387,873794545380376715),(1388,480375143361745342276480090246),(1389,1116991675178483832),(1390,9298249001915302977622),(1391,58830449500202),(1392,9298023757610624966720),(1393,1116994424628740248),(1394,102816283811987),(1395,968375087236792473),(1396,76171477315281164759933111),(1397,12550815917),(1398,124806650757288),(1399,842273747646120104),(1400,58639543853887556504600710),(1401,517964540790104090),(1402,9150404784419448447030),(1403,129205636915375),(1404,1094498966211616915),(1405,15089733908563463725062),(1406,123615100178949695544115210),(1407,106115221364881),(1408,8670811983992216232071),(1409,1094477526137757831),(1410,6899911046515666509959),(1412,968375087236792467),(1413,1040432681274720431),(1414,8523238036351483216022),(1415,8080547705428576125083),(1416,66526963794007),(1417,544983387358937113),(1418,517946396499173398),(1419,8375664084311025746090),(1420,1121521114201645228),(1421,616567892008974100318041473176),(1422,810742502202212376),(1423,1053941280395296874),(1424,824254950418882710),(1425,7158147443101709697162),(1426,76171477315255875388407976),(1427,1139547611365703848),(1428,58830046847035),(1429,94011398602766),(1430,119857236893723),(1431,119857236893710),(1432,8486484121854260568154),(1433,119853948862539),(1434,4243215040154167599151),(1435,8486322025257118032006),(1436,117659959230487),(1437,66526963793945),(1438,837753101695549498),(1439,1089954680828477532),(1440,98967590600800),(1441,8633913992245572591751),(1442,837755298705260571),(1443,8486186851289478258711),(1444,54408008319304680359378960),(1445,1035926881885814886),(1446,1089970077414260850),(1447,9150620988537844391975),(1448,119859855179931),(1449,4966629423),(1450,56630687907887),(1451,47832514355238),(1452,94019451740174),(1453,1139544311555645621),(1454,35738154885145),(1455,11342110775),(1456,7932973744041330139274),(1457,1103488573884522677),(1458,1237039),(1459,1269807),(1460,120402966142999),(1461,702630267789516856),(1462,102261024579598),(1463,139104597270685),(1464,16616688747293212372292601787174699014),(1465,12550774938),(1466,138555110088899),(1467,1099011913835569335),(1468,127005875364013),(1469,720662262377971805),(1470,96218609991815),(1471,50031738871825),(1472,122408351372412926619615298),(1473,2028456387322249139864433433223182),(1474,11476492362),(1475,123315045737123898500644930),(1476,1058470171944239243),(1477,1002769215217660021804796280898),(1478,247617327555220516164811898909),(1479,1040432681274515591),(1480,6863017558368784269427),(1481,65288783485255803557019783),(1482,102816485163155),(1483,9298275991627162722392),(1485,9298249001915302723640),(1486,102816284008587),(1487,64684431138816591129526358),(1488,5903665253400882323595),(1489,1425430),(1490,129204361478283),(1491,129207784300683),(1492,1040455773099180175),(1494,7895909093815544946774),(1496,1121530459982667868),(1497,74961296887361746305032252),(1498,11745411087),(1499,1121465033202081821),(1500,963876433666162704),(1501,1237006),(1502,960671696029278924051612762146),(1503,563003285842772027),(1504,1058463572257210454),(1505,1121525514395730073),(1506,126456052441258),(1507,1121529912375124149),(1508,2028448957264014187375489957715974),(1509,9187307310556608471132),(1510,117657408552986),(1511,14362476630),(1512,102815948292142),(1513,5838921745),(1514,274752016621166614),(1515,116561924341929),(1516,139102449582249),(1519,11745443855),(1520,74961296887361748654260310),(1521,222849156487367541195838472207),(1522,1121513967040430166),(1523,1139547609285165142),(1524,75262347588483764258873398),(1525,139104933011676),(1528,16711688345),(1530,1269911),(1531,1116971878935396439),(1532,9298275991628773335127),(1534,92368641532038),(1535,1121499123834839212),(1536,50583642456093),(1537,12953510041),(1538,133050571571297),(1540,11745435663),(1541,136901278720172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e0b98617013d 0x19a43d180370e99 0xb9c18883bc806f 0x64c0ba8669006e) (w 0x178201bc74d0892 0xa2401b84e90966 0x1e9408d87a306c6 0x124450804902e6)) (q (w 0x6646018568806f 0x127201bc173006e 0x1262df843d078a 0x19fa08dc22104c5) (w 0x91433f417391ae 0x21ec341424590a2 0x1b5c2eb436390a2 0x97413581da877b))) (q (q (w 0x14c0288b5504b2 0x63431285d70bf2 0x13cc26584cf07fe 0x283c04780f301de) (w 0x12760748ba283b7 0x2c8a2b4c0e9141d 0x16fa2ebc1c9001a 0x1d22f0c5a10636)) (q (w 0x35411b81830a9e 0x2fac15082490016 0x20b4063812e80eb 0x222c406859f0542) (w 0x17e62f0803f0646 0x26230bc42b09a9 0x4ba323c5e10bf2 0x12aa402c03f0646)))) (q (q (q (w 0x222c576444b8896 0x4400681629073 0x167c294863890a3 0xd4440548718b7e) (w 0x10a41f0808310f7 0xeec25584ad13c2 0x4f4263818b09e6 0xf840448aac8107)) (q (w 0x12b44f0840f0852 0x131c27983bb0956 0x17542f24089827a 0xb9c41f488d81ee) (w 0x24b613682551143 0x24b24bdc5490f75 0x152433749f380fa 0x29b604186b89407))) (q (q (w 0x2ab618883071245 0x112e279844b0315 0x114a556caad05c1 0x2c1e279818b094e) (w 0xd40c989f30cd1 0x2c8e1b0896293e7 0x56c49a80750685 0x1d60ce89c109be)) (q (w 0x9242e784b30689 0x2e662c982911816 0x25fe0e3824912fd 0x7545d5c3a51509) (w 0x7c431d86c30c66 0xe1c00780130ede 0x155432389590012 0x64c5cc85050aa6))))) (q (q (q (q (w 0x13bc2a48037006a 0x13bc03a80370892 0xd025ccc0370892 0x2ebe57586f18de2) (w 0x20143fd80290151 0x234c36147fb807e 0x37c3fd89590012 0x24d42e785d70b3e)) (q (w 0x4d4259815d00ee 0x13bc1a083431022 0x2ebc2a78aeb0892 0x112427780750326) (w 0x26fa03acb99006e 0x2da450740778bce 0x2e662cf82f28ff7 0x24d42f0849909ad))) (q (q (w 0x19cc178865a8933 0x1942a18236975f 0xd0c3278b73097a 0x270426f815b0b9e) (w 0x2346468803497b7 0x21b62da886d09e5 0x2f762e7864f0979 0xd1411b806511b2)) (q (w 0xd4378808f0a02 0x13345c14bed88e6 0x23425c1c4f307fa 0x23462aa854917da) (w 0x20442a48aeb046d 0x3d416982770682 0x1854468871f100e 0xf7203ac03700ea)))) (q (q (q (w 0x21cc25e80650a86 0x137c0ad85cf17d6 0x72c5d543dd9382 0x15545ff86f08a87) (w 0x6ac16f48d18a92 0x2fb6003800d1383 0x234601b88d100e9 0x2fbe1a18b730131)) (q (w 0x2a25f9c311060e 0xe540d7803915aa 0x2bac12587db0b4e 0x173c41b81c70492) (w 0x169c1ca81bc97f7 0xa5c1448099160a 0x2fec4c882e105c6 0x4d4259815f0b9e))) (q (q (w 0x2a7c11b4bfb906e 0x2fbc5b9803f0a92 0x2fec1a283430512 0x18cc5d5864a953f) (w 0x2a7c01b4bab8c76 0xdc4688bdb033a 0x21b230ac0750c2a 0x155449148d188e6)) (q (w 0x4645fdc311060e 0x1d601b80750c2a 0xd230ac1c317dd 0x13143334c0796ce) (w 0x301c5b94c0b8cea 0x303e223882c981b 0x1aaa608c4011815 0x1d243c58c13913e)))))) (q (q (q (q (q (w 0x2a402d8162982b 0x1a940418714982f 0x1d3c36487450e96 0x2dae5b5874c8107) (w 0x306604c85d7068d 0x63409a89490a56 0x12542df8035011e 0x30762eb83409837)) (q (w 0xc6c1918c1f8132 0x306e60684ef1836 0x9b441f82cb04b5 0x306c2768a608597) (w 0xb2c3344c1b80ea 0x306c165c74d0e3e 0x119a60dc035011e 0x3ec0668c21876e))) (q (q (w 0x3062611c163000a 0x147c5378c231292 0x12542df852b0a52 0x21464288c1894df) (w 0x13bc537831b0646 0x1e2c1b085c894df 0x172418d89728b93 0x29bc27687490d56)) (q (w 0x25ce41788b48b93 0x303460d81930b91 0x18844de4a6f80ea 0x218c23e835b181b) (w 0x199c17888df06d6 0x198432a866b0ce6 0x5c420083ff07fa 0x1cac30f86749847)))) (q (q (q (w 0xb2c5158c230f86 0x13b45e742cb811e 0x1ff460942cb8596 0x227a611c7490f16) (w 0x30963cb86ad05e2 0x1dd43d686ef14d9 0x1ac434d8c0c94db 0x11f424183fd0d4e)) (q (w 0x258c46f836106b6 0x29b66128a6d10c6 0x29b43508b230e51 0x1e644f086ba94db) (w 0x20ec041808f14da 0x64c04f8c2309da 0xd403a8a6f0596 0x75428f866c813f))) (q (q (w 0x4d41a2820f04ba 0x5c401a8401031a 0x262165c035011e 0x19b42aa8a6d8a46) (w 0xa9c15587e303aa 0x9ac09a811d0686 0xdbc1b5818d04d2 0x1954335867305e2)) (q (w 0x170419681710802 0x23c01a8a2b02d6 0x1e3c26a4a2b806a 0x3096278886c94df) (w 0x27c1658a2b0339 0x306c30f87a28597 0xb2c3a6871f0cd2 0x12645f342cb806a))))) (q (q (q (q (w 0x2f9e2778a2b8eba 0x175c07d80bf1009 0x20441a0834302c6 0x12542f084ed0c8e) (w 0x191e26388a8817f 0x64c5f38555017d 0xd4409c818c817f 0x1bc413b82d30bb2)) (q (w 0xdaa402c035011e 0x15244028c1b86b2 0x1e043ad86d30e36 0x7e401a836f04d2) (w 0xd12402c5550daa 0xd442598047046e 0x9dc15d82d30b9e 0xa9c2ec85490de2))) (q (q (w 0xdbc134880504d6 0x1b4c3c0875b0aaa 0x1892402c0350e36 0x1aaa613c4d1099a) (w 0x1d243fe84ef100a 0x30a65248466900b 0x21b420180e108d2 0x9dc1e786e905a6)) (q (w 0xd404786f10d6a 0x309417884ed0d5a 0x1ae417885550a92 0x23c4f08796984b) (w 0xd144ef81629857 0x306c2ec4c2d846e 0x30be28485b29837 0x1db260dc5d11835)))) (q (q (q (w 0x30c61c1875f0dd2 0x30ce0d281a304b9 0x30c261ac3ff184d 0x30cc60d875f098e) (w 0x3c46168047185e 0x1bc413b82d301da 0xdbc134826b0a92 0x23c6128c2b05e2)) (q (w 0x306e2768555006a 0x306c38e89e10d41 0x20c01a84ed011e 0xdaa041c03509da) (w 0x20c4b94c1b85e2 0x64c05f880509da 0x1d401a809f0596 0x36430081f4813f))) (q (q (w 0xb8c1038495091a 0x16a405fc3150202 0x2b9c24a819d0b7e 0x27c18a8075179e) (w 0x119c1c388708597 0x67414b80bf084a 0x13b457384950202 0x20dc03a82cb179e)) (q (w 0x1e2a165c09f062a 0x64c3558749176e 0x1d43bf84ef1456 0x109423346018596) (w 0x7d424688718a32 0x81c607812f0072 0x40414b85bf05c6 0x18042768ae7092a))))))) (q (q (q (q (q (q (w 0xc5441b82cb0326 0x278c17142cb813e 0x180603a8bce891b 0x1e2c1b084d312c5) (w 0xb9c12a49738f12 0x278e047825586de 0x120c515c3fd0c41 0xd644de84f308fa)) (q (w 0xd436987810eb6 0xff417d8c0c86b3 0x13cc1b5847d0906 0xd436987810eb6) (w 0x30365b282e2976f 0xd645db4c25840e 0xd40c986ab13c6 0x136c5b2812e86b3))) (q (q (w 0xa5c607803f0622 0x15245b186f10daa 0x15543ae80350b9e 0x1aac4b98359097e) (w 0x1d243c486010326 0xb2c03a809f0efe 0xd660e5825c80eb 0x18063ed8b591105)) (q (w 0x19d43008a530b89 0x23c08089e304da 0x29442768c11006a 0x278c496866893c7) (w 0x1802496c035011e 0x160c2d949e38202 0x18942ef82fb0b07 0x13cc23e848307fa)))) (q (q (q (w 0x198432a866b0ce2 0x954134826d04d6 0x95601a808f13c6 0x3640188919076d) (w 0x136c2d384670732 0x2b9c17182890c9e 0x12fc2e78bfb0202 0x23c08089e304aa)) (q (w 0x24b454889f3006a 0x1d40ce82cb013e 0x278435c40319452 0x2c8c3cc42558f2e) (w 0x16042e244db8d5a 0x1f022c0c96306c2 0x1ebc37986bb0112 0x22626d85810ef2))) (q (q (w 0x1e94357836110b1 0x9544f180890f42 0x226276883b011e 0xc4412ac20705c5) (w 0x15545568aef09b7 0x2bbc55645818202 0xd42c080888b4f 0x64c04f80750596)) (q (w 0x27843a540898062 0x64c04486a5011e 0xd403a84ed0062 0x1d61a7880e8063) (w 0x2263d286690e6e 0x1caa04fc14b0895 0x287c2f3865b00ea 0x1c7a044c14f0112))))) (q (q (q (q (w 0x53c02b82cb8bce 0x1c4a2c0c031006a 0x4ec0c6464f8bce 0x1a8442cc08f101f) (w 0x246601a864f0bce 0xc40a785810326 0x24b65ea836a8b03 0x12324f1c0f51745)) (q (w 0xc54246c18f01c2 0xd432e826d00fa 0x18924f9c0310b02 0xff44798b8308d6) (w 0x1b1437c813907fe 0xd404787390e5e 0x181400482f294a7 0x167c54e82071436))) (q (q (w 0x11a42df880d0bc2 0x30d42794aad862a 0x294c3514b238dfe 0xc40a789f30326) (w 0x2e0e136848c93e7 0x16fc294852b164d 0xd3c55d4b27862a 0x2f240c64bb786da)) (q (w 0x132c26780f307fe 0x133e1a78353031e 0x198432a866b0cea 0x2f260478bb704da) (w 0x1ac434d84cf0d75 0x23c0c6813b0d4e 0xd45e4819317f7 0x137c4d08b269793)))) (q (q (q (w 0x27cc5e484ef033a 0x2686018814f0b02 0x4ec0e5884d0d69 0x3840c682e30a92) (w 0x23c18a8035031e 0x2f244d08193109b 0x1604018814f006a 0x2e0c33449a193e6)) (q (w 0x2c9e40786ae93e7 0x23c4f98b838326 0x1cdc2c08315006a 0x12324d0c0311342) (w 0x2f262da89f385ce 0x1a8a5c6c4731719 0x23c50f81931646 0x1b14397873908e6))) (q (q (w 0x2f22607c14f0e82 0x173c2be8a5108e6 0x2ede5db84df011e 0x26da5e4c36910d9) (w 0xbec615c18d06e2 0x30b6507836b01e6 0xa7c33a8bc99792 0x1954335867308e6)) (q (w 0x2edc136826b0cc2 0x13bc0a7819d011e 0xd42c089a1181e 0xccc12c4bb78062) (w 0xdb40478c2f831a 0xda446886b8986f 0x1ae2468c821069a 0x1a6c6164c39901e)))))) (q (q (q (q (q (w 0x63409d86a70d62 0x30f628485b09877 0x23440478c3b1871 0x303c5db8193186e) (w 0x2684018814f006a 0x2286450848c91a3 0xd3435781930cd2 0x19a24d0c36d011e)) (q (w 0x23c4d0826d1706 0xc401a88d10e6e 0x203c35245818b02 0xd40478a290326) (w 0x160601885810e5a 0x13b420082850ccd 0x16040188035143e 0x2686142878c91a3))) (q (q (w 0xd44688b838e6e 0x23462c084ed0062 0x1a8c5dbc08f13c1 0x23c5974c0f8e6a) (w 0xdaa61dc4ed1873 0x303a61fc2fb0692 0x13b401880351876 0xc646881930b02)) (q (w 0x1606173816715cd 0x234604787dd0e95 0x30ee3be80f50e39 0x4d41718b590689) (w 0x1c925acc18d01c2 0x9b44504c418a92 0xd0457585d69143 0x310c4bf80989887)))) (q (q (q (w 0x31164a485be9887 0x5ec2df83ef12b1 0x35c18d894902fe 0x130c1f084ac87df) (w 0x311e4dc818c9293 0x258c431835b137a 0x89c1a24c49898a 0x2e7e0ab8b9e9897)) (q (w 0x58a626c06f0301 0x20b2627c003000a 0x110609881290882 0x1fd456a83df000d) (w 0xbca56ac98b0072 0xd14123818109b2 0x56c00483ef000e 0xd14123817a98a3))) (q (q (w 0x256e4ad8a6098a7 0xe4003806f015d 0x3542f386c298ab 0x306462bcc531896) (w 0x2f2a60cc15b18aa 0x35c1a1817f097e 0x70c48587049797 0x56c0478bcb1832)) (q (w 0x312c06a81be9797 0xfbc36a8c5518a6 0x2f2c295815b0eba 0x36417943ef806a) (w 0x2403b8bcb98a6 0x315c30889be80ef 0x2f2c36a407780ee 0x210c19180770eba))))) (q (q (q (q (w 0x56c01a83ef05ce 0xfbe01c80ae80ef 0x3541508b750fc2 0x1bc6298c4b0686) (w 0x238455542a182b6 0x126c084812c8c23 0x136430880410072 0xd0c0bf828f097e)) (q (w 0x76a308c15b01ae 0x1b0438b872b1002 0xd419685e70e42 0x1dc5ed816b094a) (w 0xf1424d4bcb89de 0x384094813101b2 0xfc1a1827705a6 0x2f2c38d87fd0daa))) (q (q (w 0x2f6c0ad86110542 0x13bc018895b00ee 0x184610583268543 0x256c03b82a11086) (w 0x1de277815b0062 0x2bbc62588a10029 0x20dc0ad803518a2 0x11dc047852b062a)) (q (w 0xa8601a815b062a 0x217404d81230149 0x2bbc0378c531896 0xa84295831515aa) (w 0xc5441b847707ba 0x22aa04dc15b006a 0xc4577824716f6 0x56c1a18295068a)))) (q (q (q (w 0xa8623988968247 0x9b433a86710ce6 0xa5c09182e706de 0x2f6c0ad80350686) (w 0x19cc23986588247 0x20dc55d848d04da 0xd404781230622 0x1dc04d8a6117b6)) (q (w 0x6fa091c4ef0062 0x1ddc56d8ad51896 0x76a1eec8371316 0x2b5430c81a10c46) (w 0xb140b5832d1896 0x11cc23b8aef106e 0x312c3fb43dd87ba 0x20dc4c586f515aa))) (q (q (w 0x48405743dd87ba 0x2862090c06f18a6 0xb9c0908adb0542 0xa845b986f48543) (w 0x262c1a18297052a 0x12940ad8bdb07ba 0x11cc0ed42a1806a 0x190c30c81a10c46)) (q (w 0xf76162832d1082 0xd141ee88410fed 0xc443fa883702d6 0x129401a82a1007e) (w 0xd12150cbdb02b6 0x312c006803f1082 0x262c41b8ad50fe2 0xc4409086d487bb)))))))) (q (q (q (q (q (q (q (w 0x26c09182a107ba 0xc40ad80771316 0x445a4407789de 0x179c5f4409b800e) (w 0x2400786c28243 0x1cac5f78499051e 0x2c8a091c3430bce 0x1a8439585f908d2)) (q (w 0x242c39086c10e2e 0x4840918343011e 0x1dc2778035180e 0xd440c7412192b6) (w 0xba42ec88b50272 0x172411e8c1505da 0x1b4c38d86ab17ce 0x23c090875b0f02))) (q (q (w 0x262090c077006a 0x200459141238576 0x1c8436087170d42 0x1dc01a808f13c6) (w 0x2014611428f8242 0x48603b8121051e 0x23ac17180250881 0x2dcc5ff428f81fa)) (q (w 0x140401a831508ee 0xa860908035011e 0x11c42358a2b14d5 0x1f0c5cb84d306c2) (w 0x1dd43d686ef0d72 0xa8401a8bf9159a 0x1a7a1eec0770242 0xb9c1a182db03a6)))) (q (q (q (w 0x4841508c0707ba 0x12fc5fb41d380ee 0x152411b806517ba 0x11dc1448615068a) (w 0x74c5f98a9f006a 0x48427782a1180e 0xa246258be480cb 0xa3c3f8815f08ee)) (q (w 0x169a0e9c315106e 0x1fc407e87f50aaa 0x1b52150c15f02ba 0x1fc41448c4b184a) (w 0xa8441b828f08ee 0x1aac0e9897304a6 0x13bc03b812100ca 0x5a2032c0350062))) (q (q (w 0x18ca03bc003000a 0x1c008800d0a3e 0x10455485be8243 0x173a0e9cab112b2) (w 0xc6c2d081d309c6 0x4c4003810884a7 0x167c1ce80410a5e 0x2eaa150c9590b7e)) (q (w 0x27a40f886c313ea 0x3c00983890d7a 0xe34004838b070e 0x3644bc43dd806a) (w 0x11060c0807102fe 0x110426e84d912f1 0xd40188089180e 0x1940a783dd09de))))) (q (q (q (q (w 0xa8403881808113 0x13bc26f8c4d04a6 0x1c44ac81328543 0x354008817d007e) (w 0x137c62682530542 0x9f431d42a189de 0x1c07a82d3102e 0x2bb40088099001a)) (q (w 0xb9c1918a1b137e 0x94c6038c4d0542 0xf7404484df00ae 0x53c01a803109de) (w 0x10c099408980ca 0x25644bc839901b2 0xf7618a852b0543 0x25e415080d91725))) (q (q (w 0xf743fa831512b2 0x14bc04c88be8543 0x5fa1eec3150a4a 0xf741ce80d90886) (w 0xc540e989590b7e 0x136406c817c83a7 0x11de06b81288883 0xf1c45f82dd0261)) (q (w 0x16fc2cf839d0a4a 0x1bda246c31512b2 0x25642f085bf07ba 0x81c54e43dd862a) (w 0x35c5514499901a 0x3400381aa89b3 0x12664068499153a 0x9522cfc09917d9)))) (q (q (q (w 0x6f4036817d022e 0xc5424c859f0fea 0x814094411789c6 0x35407c801105c6) (w 0x122c54e4117822e 0x71c0e18559091a 0x1cc0c04255862a 0xd41508b6709ba)) (q (w 0x1b1c03a87f68917 0x240078013002a 0x60203ac0350916 0x11044bc848b89ba) (w 0x1bc01a808f0a02 0x1b1c26787f68883 0x4c1be86cd0ece 0xd40478009001e))) (q (q (w 0x12342208074891b 0x1c012847680eb 0x110607e87f505c6 0x2702150c48d0541) (w 0x5640aa8477835e 0x3540de859e8933 0x604036817f01ae 0x110424c82a109ba)) (q (w 0x1b618a848d00ea 0x1b40e980710915 0x123403a84410932 0xc5408b406d862a) (w 0x1d412984d880eb 0x9541ee84410932 0x12f203ac4df062a 0xe2c1c481178a02)))))) (q (q (q (q (q (w 0x13bc03684df00ea 0xd40188089011e 0x53a036c065029e 0x22603680651232) (w 0x16fc30285951539 0xc540e382f3092e 0x22fc15d897483a7 0x74c295851f1436)) (q (w 0x1d0c351836109a6 0xd45fd8315091a 0x23c5568b2283a7 0x1b1439787390d46) (w 0xa3c0e9884d006a 0xc40368089062a 0x1b6032814f006a 0x2264af85e70e55))) (q (q (w 0x1c5c394829f0e55 0x9ac2f387210d82 0x53c01a864f0112 0x23c3ef8c408113) (w 0x74c0478bc883a7 0x1b0438b88010e52 0xd432785e70e42 0x2e1a044c089029e)) (q (w 0x23740ed41d39362 0xdba0edc473058a 0x16d2129c08f13e6 0x2e341b4811d056a) (w 0x11cc39c872f0d8a 0x176a12ac26b04d2 0x3cc07782e314b6 0x26f40c6818f01c2)))) (q (q (q (w 0xdac04782e705f6 0x1d040ed825304aa 0x1294362872f0e72 0x95661b803483b7) (w 0x1f0c4bd885303fd 0x1dd41a4834f136e 0xa7e01a86ef0f5a 0x184c0c681d31369)) (q (w 0x283c1b580f307fe 0x23c37787ad0eea 0xa862aa809883a7 0x184c26d82e1054e) (w 0x283c1b580e105ce 0x42c14f81d30f86 0xd41358269058a 0x74e01a81db04aa))) (q (q (w 0x135205dc0bb09c1 0x13cc2da83fd0866 0x1de43d783ff08e6 0xd341a7836910da) (w 0xfea14fc473094a 0x694616837f0702 0xb8461e8277066e 0x283c1b580e105ce)) (q (w 0x95414f808f08e6 0x22427781db03a6 0xd4032814f00da 0x1b604787d680cb) (w 0xee41d54089806a 0x14c12e83fb03aa 0xd141de8629041e 0xcb4224836111ea))))) (q (q (q (q (w 0x13b43af86d70f1e 0x147c3c841d3826a 0xd14107825d03aa 0x63409a84ed0e3a) (w 0x76e01a808f00ca 0x9563d3876916e1 0x95428487c51309 0x68c00f851f0b8a)) (q (w 0x5141a2820f04ba 0xd6c0c681350292 0x1314134818f06a6 0x17840904255811e) (w 0x4d45b9852b1036 0x75438b888c8243 0x9740d1801f0242 0x11240858345041e))) (q (q (w 0x5240a28135092a 0xd4047818f031a 0x19404481db04aa 0x21c40fa4121806a) (w 0x81c0128297088e 0x20dc2df8131025a 0x40418a82e305c2 0x13b401884950242)) (q (w 0x3c4623412180ca 0x9564de81db941e 0x1bbc3d6877506b6 0xba412a429f811e) (w 0x1eb43ba829f06d6 0x2d3a12ac08f0dde 0xaac39482d10a46 0xa9c1748adb06d6)))) (q (q (q (w 0x1f0c2aa81db137a 0x1eb43ba806d04aa 0x23c27687970dde 0x484394803500ca) (w 0x136c5b98aee8243 0x4040c681350686 0x1940908255811e 0x11c52b4121806a)) (q (w 0x1554041816b077a 0x4d40e983450f32 0x283c07680f1031a 0xd4047832d06d6) (w 0x74e276871d0ebe 0x74a14fc5210c71 0x1c74178886304d6 0x4842d6803509da))) (q (q (w 0xe0c62441d380ca 0xad444d811d1132 0x16dc2d9847d0a12 0x27841ff8c33011e) (w 0xcb450780ed01e2 0x9a41358369011e 0x48401a81d30112 0x7c5958344866f)) (q (w 0x6340c781351372 0x23c1ad8353937a 0xf7615a85b2877b 0x1cac041816b023a) (w 0x9a42d6832d077a 0x1b04390836904d6 0x74c04483370e2e 0x20e01a812100ca))))))) (q (q (q (q (q (q (w 0x18a410f88570755 0x5244dc85dd0bfe 0xd4a19bc37f028a 0x1c841b5808f05f6) (w 0x306c360871706da 0xd409081d30106 0x20c12a80348107 0x3c4615408380ca)) (q (w 0xd240478a0f185e 0x1e3c39a80350243 0x84c276875f0dae 0x1b5c3c78735006a) (w 0x13b438e84ed0ebe 0x94504846683a7 0xb8c0988a8d040e 0x84e18a8ae70b7e))) (q (q (w 0x1e5c24a81d30202 0x15243a141d389da 0x10a4374873d0b8a 0x202c26084f3085e) (w 0x5241fe83ff06a2 0x1b1439787390e26 0x23c5078285031a 0xc4032808303a6)) (q (w 0xd444db4255806a 0x1ce4389814905d2 0xa140c686c50e5e 0x23c507836d06d6) (w 0x40424a821286a7 0xc1c1468ae68427 0x84c14287408757 0xd401881d304aa)))) (q (q (q (w 0xdaa0e9c08300ca 0x1d7c38e82f10242 0x13b439a878f0dae 0x76c1ee89bc8243) (w 0x1ce438982f110c6 0xa1404786c50e5e 0xd409083530242 0x63419981fe8243)) (q (w 0xd240478c2f136e 0x13b43af86d70f1e 0xfec1f083d483b7 0xdc40a382170042) (w 0x26dc0c6862b03fe 0xdac507836d05f6 0xffc5c341ff811e 0x1d7c0ed81fe84ab))) (q (q (w 0x13b439a878f0dae 0x4741fe8b8a83b7 0x16cc15a83ff137a 0x9a439c872f0d8a) (w 0x94c01a836904d6 0x4842768c0f02d6 0x74c0ed8285006a 0x7fe01a80650106)) (q (w 0x9741fd83cf043d 0x17440e585fb0042 0x5240a282e3136e 0x283c37c82e705f6) (w 0x1ce439786c506d6 0xdb401a8269011e 0xd409081db0202 0x52c2c0836a8667))))) (q (q (q (q (w 0xd40ed81ff0666 0x19404181d30242 0x23c5ac818e80cb 0x48618884128107) (w 0xd0440888eb0359 0x76e2808b7283a7 0x63409a8bf30105 0x23c5078b690e3e)) (q (w 0x20e032803509de 0x7fe0ab81530db9 0x1762199c307117d 0xdac0c683710562) (w 0xd3c134826b01e6 0x1e6c3d28253141e 0xac604787630db6 0x6341b88c3f0bb1))) (q (q (w 0x283c134826b01e6 0x1b6c3cd87a304a6 0x2c9a1a9c08f0ec6 0x1d94158835300ea) (w 0x1cdc27782cb011e 0xd4032877f0106 0x267412e40758062 0x261a041c21713ca)) (q (w 0x6344dc81bb05d2 0x9ac0478a0f01e2 0x1e6c3d2808904d2 0x13b43c687630db6) (w 0x19438f803500ea 0x1b603687368113 0x4ac3ce80d9053d 0x2d0412e803f03aa)))) (q (q (q (w 0x26f42aa820f054e 0x1abc09a89b9068a 0x38407889e1031a 0x1d8c36d879b141e) (w 0x1cdc047878d0eca 0x154c3e6826d0cd2 0xc438f808900da 0xd403a84ed0eca)) (q (w 0xd2036c0650e6e 0x16a4573408984a6 0x125418a80bf0b7e 0x226044806c817f) (w 0x2fc171828f0c09 0x87a05fc101062a 0x7c1fd825d1666 0x26dc4dc85fb0042))) (q (q (w 0x6344d98149137a 0x1d8c36d879b141e 0x13b4134808f0f1a 0x136a10fc7a30f4a) (w 0x2fc10f42538202 0x1d401880350112 0x1554032873700da 0x1b408082530b4e)) (q (w 0x1b6032873700ea 0x1d403684ed1341 0x12aa032c03500ca 0x16fa036c4ad080e) (w 0x16da03ac31b0b2e 0x144a044c2f108e6 0x1342ed421f874a 0x9b62f886b8809b)))))) (q (q (q (q (q (w 0x3400380110c79 0xac610b8ade851f 0xb2e13e84090ad5 0x1e3c36b875f0fa1) (w 0x1ef4262879286a7 0x15d43848576877b 0xf7610b813e87ab 0x14d412e440783aa)) (q (w 0x7540478b5507d6 0x251c5eb8a2487d7 0x14dc27b875516b6 0x1d2c1e785530aaa) (w 0x1d1c1f5874909da 0x1d4a209c4070e5a 0x22c21f5c6fb07d6 0x1d2c1e7825d0faa))) (q (q (w 0xfac3a484ed011e 0x101c39684130eb2 0x19343a986fb03aa 0x23c06843eb8ea2) (w 0x143a068c7510e2a 0xea419b441389ea 0x22c41fd88a507fe 0xfcc2894337898a)) (q (w 0xcdc1e4854709ea 0x83c11f85490eb2 0x23c3a58a1104ba 0x1b24068874909da) (w 0x1c543a881d50e9a 0x1bec3a683eb0a66 0x2892068c0650e2a 0x178429583378aaa)))) (q (q (q (w 0x1d221f5c4ef092a 0x2b21f9c4ed13c6 0x7c428e8a01004a 0xe7c32f88f9085f) (w 0x1d4c1e783fb0802 0xfce1f987148883 0xe7c200842f0cbd 0x11041f9874a8917)) (q (w 0x23c068874d0062 0x3421f9c0650df6 0x122c1fd44418a3e 0x13b448587488917) (w 0x263c3a5448d8e96 0x15f42bf84c50eaa 0x6ec12185c70b96 0x109c5128621054e))) (q (q (w 0x152454185230eb2 0x9740e683fd07fe 0x151c107824904b2 0x1b243a7848b0792) (w 0x1c543a386fb0e8a 0x644078806c839b 0x13141ff8343026a 0x9dc13e872d091a)) (q (w 0x15243ac857f0ace 0x73427a84ff0eaa 0x1c543a686c90e9e 0x11043ab86fb011e) (w 0xfcc06880650062 0x84c1f580be81a3 0xc4316874909da 0x1bea018c06501a2))))) (q (q (q (q (w 0xdc40c840bf811e 0x9d4171860301c2 0x90c0e581d7039e 0x85c04187df04ba) (w 0x1cb429584a88107 0x1d1436484010106 0x2fc37d87510ea6 0x1d3418a80310eaa)) (q (w 0x1943a9875101a2 0x736202861a8063 0xf4c1e683ff03ae 0x2d544bb8a8508a2) (w 0x1d2a0e7c3a508e6 0x73c3a484ed1266 0x1d14364874f09ee 0x22cc04141d78df6))) (q (q (w 0x224c2ba872d0afa 0x1b2420084510806 0x2fc23983a50e8a 0x19343a681d70eaa) (w 0x1d4c018875701a2 0x20e03287510df6 0x92416187db0e59 0xeac3a58253144a)) (q (w 0x1bec041874909da 0x1d5c3a681d70eaa 0x3443a887530062 0x1bb4512403180ca) (w 0x152c295895912f2 0x34418a87470a9a 0x2fe018808380ca 0x17742d380470d79)))) (q (q (q (w 0x1014312854d09b6 0xff41ff80e101e6 0x25dc22a84510792 0x1d14364874f16aa) (w 0x1d4423983a50df6 0x75e3ab85030eaa 0x1d64109c57f1185 0x13b43a582758a92)) (q (w 0x2fc3ab81d70e92 0xc4068874d0eaa 0xa3419940bf80ca 0x3842a684db144a) (w 0x11cc3a883a508aa 0x2fc04187570e9a 0x75e03280d10062 0x2e449885890b89))) (q (q (w 0x22c41ff84ab0796 0x6442a48759098a 0x2b9c14b872d0296 0x13b43a5855d0e9e) (w 0xa1437d41918e92 0xcce3a484ed0e96 0x289419989390e59 0x1d241d581910622)) (q (w 0x20c3ab808f03ae 0x34437d874d017e 0x2312018c03100ca 0x147c0184083842e) (w 0x6460af8344817f 0x85c39688370d96 0x13bc047825d041e 0x1d4c28283b50396))))))))) (q (q (q (q (q (q (q (q (w 0xc45c780650df6 0x79419b41d781a2 0xcce17082e3051a 0xccc1e5c0e11745) (w 0x19401880d103ae 0xcce17385b683af 0xfae1888307066d 0x75e03280d103ae)) (q (w 0x20c39685551619 0x2b9c13b874b0df6 0x13b406881010062 0x3440eb83eb00ca) (w 0x1d520ebc0650ea6 0x2d8c51e43eb925e 0x85c3968297116e 0x1d1c1da81cb04ba))) (q (q (w 0x20dc0e943f38df6 0x13d453f872d052e 0x2e3c04783eb07e6 0x11cc01880d10e8e) (w 0x1bec3ab87490e9a 0x1d4c0eb8759017e 0x1d24239833300ca 0x19405f87570e9a)) (q (w 0x1d5c4a2875487d7 0xa5c041872c87e7 0x1d2c573827707e6 0x11a44c443f389da) (w 0xfec44b8899073e 0x1cb2202c7570eaa 0xb9c20288a50c02 0x1d2c1e784c507e6)))) (q (q (q (w 0xfac2768101011e 0x1bec05f80d10e9a 0x1943a981d70eb2 0x1d621f5c54903af) (w 0x11cc3aa83eb125e 0x1d3405f87570e92 0x9d43ab43eb80ca 0xfac3aa84ed0e96)) (q (w 0x1940eb80bf0e9a 0x15ec14c81ae84eb 0x83c21884b707b2 0x1bec277808f04ba) (w 0xed40e580650e8e 0x9d427f80d1171e 0x11cc199803103ae 0x2fc3ab874d0e92))) (q (q (w 0x83c19e40bf80ca 0x4842a68a2487d7 0x9d405f81010756 0x1940eb803101a2) (w 0x19613e80828063 0x1c9c3d984070f71 0x191c35140838e7e 0x3462808344817f)) (q (w 0x2ad20ebc3730061 0x2cbc39a427583aa 0x23c02b801d09da 0x1c9459a87b080af) (w 0xac438943f38e7a 0x1c8a158c4f704ea 0xfcc158873b00ca 0x13b400e42b18106))))) (q (q (q (q (w 0xb5439a840581ea 0x72203c1d513fa 0x1c5c39484ed039e 0x101c38e87210d82) (w 0x1e442028b14839f 0xfcc0e7873b0e46 0x1cda041c2b10106 0x1c7c3d0879d166a)) (q (w 0xc7418b8c430106 0xc40eb82e70642 0x13dc29c4083806a 0x75e1d288cc839f) (w 0x1cf2158c57f0b65 0x179c00e43f3850a 0x1c941f9879309da 0x191c03286a2880b))) (q (q (w 0x101401a80311356 0x191c3504407806a 0x101420389ab0883 0x72203c031006a) (w 0x1a8c39a84ed14a6 0x155409d828e8917 0xdcc19e831d062e 0x26ac245821704fa)) (q (w 0xd42038031080a 0x26ac40786a0851f 0xc41478713011e 0x19401a428f806a) (w 0x654217865c80cb 0xfec351839f0802 0xd41e7808f11ee 0x19601880650e86)))) (q (q (q (w 0x1c4c39583cf177d 0x141401a83f300ca 0xbd2032c28f0106 0x1e4c1f9c4ed0bce) (w 0x65435644058e4a 0x3d417a84ed06ee 0xcf41738b150276 0xd410b827d06e6)) (q (w 0xbd41f9873485eb 0x19420280350062 0x5c217ac035051e 0xed45d48027054a) (w 0x13b412e81cb0a3a 0x1c4c38e8217011e 0xd4018840505ea 0x19414780830a0a))) (q (q (w 0x1963238abc804f 0xd0c4bf87ef06e5 0xd4018808f0a02 0xddc0184027804e) (w 0x29842768a4e8107 0x1adc32387b8842f 0x179c3c3428f9356 0xd4147879509da)) (q (w 0x9e01880270e4e 0x1e32147cbb70d5d 0x1c7c4d5828f0ff6 0x9e01a8031004e) (w 0x19439e8b7f0cdd 0x26ac041819900ae 0x1fba032c031006a 0x194147c3730aaa)))))) (q (q (q (q (q (w 0xdd401842a58062 0x2aec46e8abc85eb 0x10160cc8aba87e7 0x2c92203c7dd0e85) (w 0xc5c1b9442f8132 0x10bc18e83728917 0x23c2458bf103b6 0xa9401380350062)) (q (w 0x11a4233402780ca 0x65442c86ae80cb 0xd4018873706ee 0xc414782a5804e) (w 0x13b447b878c851f 0xa3c3d280370efe 0xa9404181950d5e 0x9e01880270f3e))) (q (q (w 0x20e0e480110b3d 0x9e0138c030061 0xa3e0ca891b0d5d 0x23c02b89e11579) (w 0xd40cc8057832a 0x19a2152c03105ea 0x6641528737051e 0xdda147c03105ea)) (q (w 0x15c1bb42a58332 0x15e0188035054a 0x9c02b854d1681 0xc41478317063a) (w 0xa3e2a6885080af 0x13b41bb80371781 0xdcc18e8317051e 0x273a01bc9ab0a92)))) (q (q (q (w 0x9a147caed0bae 0x9e02b8031006e 0xb7c47580f90355 0x300c013403785c2) (w 0x20440b140278062 0x3a458340318686 0x1c36c405788ea 0x2b6a17ac011001a)) (q (w 0x1d02246c55510da 0x121c56d4497890e 0xc2c2468555163a 0x9c1738305061e) (w 0x121c328448d849a 0x126627984010ce6 0x1cb2246c48d06e5 0x12fc59d44a98fba))) (q (q (w 0xafc18485cf0eae 0x1234341820b066e 0x1d2a19bc24d004e 0x4d4276898b0952) (w 0x1a0c2b4818d0e92 0x9c24684a9811e 0xf2c17144cf849a 0x15542678a25040e)) (q (w 0xcde126848d066e 0x10c2246c309133d 0x253c60544cf8492 0x136625284f30802) (w 0x1f0a26ec94f0ca1 0x1262270c699090e 0x136427084c5129e 0x1366187824d004e))))) (q (q (q (q (w 0x144e252883b09e5 0x26a424bc4970d01 0x9340138a4109c2 0x136428984a51076) (w 0x253c33344d9861e 0x144c2768bb88a27 0x15a434c45358802 0x10042b484dc8b03)) (q (w 0x93401384d90a6a 0x2a242768a4289bb 0x13b45d6878a8a6b 0x167e27985899076) (w 0x160426985690ced 0x13cc2d4c24d004e 0x136429a84dd0b3e 0x1366187824d004e))) (q (q (w 0x13cc26ec4c51575 0x138426284988b3f 0x13641b9459f8b3e 0x1a6423a878a89b3) (w 0x179e0ad88fc8b93 0x85c2248bf909de 0x16a42c44217861e 0x14d42798217129e)) (q (w 0xc3c26c824d004e 0x11460b421786e6 0x9241258c4f13be 0x167c4a7885116e6) (w 0x9340138217094a 0xdcc187830509b2 0x14d4279421790ea 0x167e23a869089b3)))) (q (q (q (w 0x12a22d4c42f1699 0x9340138337042e 0x13b424e81b48953 0x234412680270d06) (w 0x6d619b82170e5a 0x28940edc08f03b5 0x6d419b82170952 0x85c2b48682836b)) (q (w 0x12a61268027066e 0x161c243852b0ead 0x1a0c254874909da 0x9340138337042e) (w 0x131437441b5836a 0xcde6088498842f 0x1e62254c4070f31 0x60a2c3c7430296))) (q (q (w 0x1a405545f180d6 0x40c08281b08bf3 0x1f0c30386b88bf7 0xd9c0da45ff8e82) (w 0x26400388808c03 0x7240038af08c0b 0x1540544607801a 0x291c39a461380b6)) (q (w 0x181618586048c2b 0x1a8c314c13d0e69 0x193e07c88948c57 0x196645787c90d59) (w 0x1a7e34084750e65 0x1b3633b84750d55 0x112376cb3d0e81 0x55c6254045841a))))))) (q (q (q (q (q (q (w 0x1be60638ae48def 0x2112384c75f14dd 0x9242eb4767834e 0x173c2a98aae8fab) (w 0xdd23efc4d70faf 0x18141b947fb860a 0x201607488ae8c0b 0x1a52422c38b0ae9)) (q (w 0x1f44f0484d9122 0x440d583b480fb 0x214e0e48007001a 0x1e8242cc295035d) (w 0x1cda42ec7a5112e 0x1832399c73308e6 0x209c16440018002 0x11cc3c5460d83d6))) (q (q (w 0x7ac55f48718f4a 0x223652086ae9103 0x17ea181c1c50605 0x203c35d48959536) (w 0xc341bc48a18e86 0x1a8c03e865c9157 0x2642bb407d8e6a 0x982457c55115da)) (q (w 0x66450f48b394e6 0x23163998740917f 0x2a6a468c2951611 0xa6458448eb83ba) (w 0x23f60488ba491ef 0x246636583010cf5 0x2dd40d88ae908ed 0xb94067896e92b7)))) (q (q (q (w 0x17e604885f892df 0xd141a182950359 0x10b6080842c92e7 0x25d606a81930251) (w 0x15e24bcc2311711 0xa541a3497b882e 0x1e45dd497f845e 0x29e02080a6930b)) (q (w 0x6340dd801b0099 0xcec17d82ff047e 0xd340c589f706d6 0x8fe14c893c809b) (w 0x6ba17dc2950685 0x8bc1a385470712 0x26f41b742ff92fe 0xf842e286210b5e))) (q (q (w 0x11f426289b31132 0x77413043e18906 0x25fe4d38972927b 0x23224c3c1930259) (w 0xf0c09748c9819e 0xe0c30b43c3877e 0x262603087da8c2f 0x2b7a4c7c0cb15f1)) (q (w 0x2224272499d89ee 0x73620681cc936f 0x842206c277151d 0xd8435149c1869e) (w 0xd1e116834693bf 0x15ea4bdc59912f5 0xeda4f1c299083a 0x2ce416a49e58782))))) (q (q (q (q (w 0xe2c00989e893e7 0xd8c38a49f5871a 0x27de0a08a7c86c7 0x1cb43a586a50ea6) (w 0x63c03f86669403 0x52c2554a098f92 0x1a0c1f2874c9433 0x2aec3d24a1f8eae)) (q (w 0x1e7c59988a4944b 0x291e07381149457 0x1f22529c51f0e81 0x59c4814a5781ce) (w 0xe5c1cc84e49207 0x26de1f689b694b7 0xfd44524a6189fe 0x12fc537c7dd14d7))) (q (q (w 0x1e5c48e836a94e7 0x1e343a5834f12c6 0x286253fc4bf14e6 0x2b041b94a8d8806) (w 0x2a3e30080350a9a 0x308254ec2770da1 0xa7254fc005018e 0x15e403d8a9f151e)) (q (w 0x13cc4d58a429547 0x2ab6274878d097e 0x26da557c3ed09c9 0x2ac628f89b78c9a) (w 0x23ec24c4aad955a 0x2a7c3f4829d06f6 0x139421b84430af2 0x13a425f8a8f07da)))) (q (q (q (w 0x1e345568a6114b6 0x12661968a7f14e6 0x1c461fe83ff0e21 0x1e3c3af8a7f89e6) (w 0x29cc3c684990b5a 0x12a224cc55d097e 0x12fc3cc832d14d6 0x2a7c3f444998932)) (q (w 0x110c2bc88ed0b7e 0x50448147e9886e 0x107414e414186ae 0x29ae0cb8a509207) (w 0x2b9a354c0c70d51 0x14542ba4a73862a 0x15dc18c8902951f 0x23b647685bf0aea))) (q (q (w 0x126624c843d155d 0x13ca481c94111b5 0x2cba4a0c78d1486 0x12fc0a584ad07ea) (w 0xeb410e8466955b 0x126450c8403126e 0x15d210ec4bf155a 0x28642018aad8b9a)) (q (w 0x126425f821d0c9a 0x35407d812a843b 0x62c05b8338956b 0x1ab4596834d009a) (w 0x1e5c36b878f0ebe 0x2d0c03486d8809b 0x2ad42aa8abf015e 0x199c01380410326)))))) (q (q (q (q (q (w 0xcb427984011486 0x13405bc9370f1a 0x126425f821d0e96 0xfb44a384e6809b) (w 0x1262521c4ff043b 0x1c1a026c04d0a92 0x10dc4fd4397872e 0x19344a389fa8e0f)) (q (w 0x2b062948936956b 0x1aa623186a90fd9 0x164c3838a8f08cd 0x2ad4196880d0d52) (w 0x2ca43c647078b26 0x2b043834a8f8f3e 0x12642a48499009a 0x31c28a8466809b))) (q (q (w 0x22244bd807b053a 0x1c1e19683ed09ce 0x19344f48a9f0af5 0x1c1e1cb832d0e0e) (w 0x134383843713f1 0x1c1e24c85490932 0x24dc290864d1559 0x1c1c24c84bf151a)) (q (w 0x126438384bf016e 0x1e3205bc4990a92 0x155450e47078c02 0x2ab643a8ab9151b) (w 0xd9c25f81b51455 0x13405b8aad006a 0xd42a487070932 0x2dc0268499155a)))) (q (q (q (w 0x10dc3548466816f 0xfb42928515073a 0xc6457685510c9a 0x164c406888b11da) (w 0x1264196804d016e 0x2de122836e809b 0x12642a484bf1455 0xd9c27c804c86cf)) (q (w 0xd9c27c878c86cf 0xe54272404d809a 0x15d42e683678726 0x136026838d0716) (w 0x12663a988a90d49 0x1ca428ac13d1221 0x215a354c6970d72 0x88404c4707811e))) (q (q (w 0x182c1a287538522 0x148c51b88ed82ea 0x266e33e899a9457 0xff4498814514f9) (w 0x237c374847d0906 0x12fc2248a53146f 0x1cdc3a187390aba 0x30a255ac04d0e7a)) (q (w 0x1ba408a840301c2 0x1e7c33483cf00fe 0x19cc3358a36959b 0x29f251bc4010cde) (w 0x9c4078858b0c6e 0x45423485b504de 0x1c7c4038acd10c6 0x1d8c36d879f0cd2))))) (q (q (q (q (w 0x28a451b87a30f36 0x1d4c1a1426f8892 0x12fc1374271868a 0x8b458b426f8aba) (w 0x404574895b10fe 0x292c17289670206 0x289231bc29703d6 0x147c55a863704de)) (q (w 0x18de0f689c484df 0x55c0a981ad122d 0x1d4e31b81579336 0x9be2748ab504de) (w 0x9bc39a875314c5 0x2dc2137c4e9009a 0x2f40788149136a 0x218c3748a0f031a))) (q (q (w 0x1d343d1871f011e 0x1e6c3b186db0f3e 0xfec20186be8ea7 0x256e1e786e90d7f) (w 0xf844b3c47d1261 0x256c37387a90f76 0xff4070818d028a 0x283c61884690776)) (q (w 0x23c2ae844909e6 0x12fc13780350ea6 0xf840138a1e87c3 0xff449843e184de) (w 0x283c21480b90906 0x1e943e186e909e6 0x11241f087af0f7a 0x9bc01a855d097e)))) (q (q (q (w 0x7bc082888287c3 0x1840a981ac8ea7 0x1d4c030c7db09d6 0x2ad427483e11263) (w 0x26d41a943e18a3e 0x9a423e848307fa 0x1c7443184f304d6 0x1c0c39a89310f2e)) (q (w 0x1e643a5878d0a3e 0x13a402684bf07c2 0xdda137c9b704de 0x2224326894f1456) (w 0xd4e02683ed09ca 0xfb427288f91111 0xf86026873d079e 0x120e3788291085d))) (q (q (w 0xdcc0ba84eb1079 0x148c013848306ee 0xd4c1f089b70907 0xd4e55884e904de) (w 0x148c24188ed06ed 0x1341a98735136e 0x9be55884e904de 0x14721a9c4631105)) (q (w 0x321f0c3b103da 0x39c50744838dee 0x1c0e18e88a28def 0x143a441c22d0359) (w 0x23d41b784fd03f6 0x202c31285af0be6 0x13cc1fe847d0b8a 0x1cdc39d83ff12c6)))))))) (q (q (q (q (q (q (w 0x157425f872d14c2 0x1ce4362826f0a66 0x1343a187410e5e 0x110c21e8aa289fb) (w 0x296c5308737086e 0x13427e83ed09ca 0x1f9c34044fd84de 0x9840ef89d48a67)) (q (w 0xa442a680990b5f 0x10dc2218b770af2 0x8bc53083ed09ca 0xb422f9c4fd04de) (w 0x13ca47cc2d3168e 0x23e438f867f135a 0xd8c43b48f9848a 0x23e647c87510e2a))) (q (q (w 0x10dc221857904ee 0xd401383ed09ca 0x9bc53085f3097e 0x5d42a083448be7) (w 0xfb4272888906ee 0x9bc27e84e90be6 0x10dc2218b768be7 0x17cc4d6caaf1337)) (q (w 0x29fc39b44fd89fa 0x17ce39c872f0e86 0x23b4576891718a5 0x25842bc888b0536) (w 0x10dc22284431112 0x8bc1f684e50922 0x25844458b1a91db 0x1f2a4dbc4370886)))) (q (q (q (w 0x26dc55747cb8522 0x287e1f6849093ab 0x13a4476802713aa 0x9bc27e85ad0be6) (w 0x17ce25f855d009a 0x13f427284910fd1 0x17cc1378a6114b6 0x5d41bb47e987da)) (q (w 0x258441c48ed92ca 0x139421b84431112 0x1fa4476814d07da 0x9bc27e84e90be6) (w 0x14ac2a68a1a8887 0x13f450f804d121a 0x110c4d6844304de 0x13cc1fe896684df))) (q (q (w 0x1ba41ff8a7d017a 0x1ce425f84490e82 0x1872221c73d0e6e 0x164c28f873d0c9a) (w 0x9bc2ae84bf0886 0x1cd2221c04d0e6a 0x2fe39b873d017e 0x152413744e5809a)) (q (w 0x1eea221c44309d3 0x97a27ec6b91152 0x25241dd847d01da 0x86a076c4f30316) (w 0xd74128801f0096 0x1f8c4ad8adf14fa 0xb4c07080b906d6 0x94617886e910c6))))) (q (q (q (q (w 0x9442aa8523163d 0x10f427a82770522 0xfb4273888912f6 0x259a128c4bf1862) (w 0x13cc0a283fd07fe 0x1ad435786e901da 0x12fc22482510d62 0x126425f84fd0aba)) (q (w 0x110c13784bf009a 0x94654d87e081db 0xa442aa852305e9 0x3b41f684e712f6) (w 0x1c7a076c44304de 0x3b4392871d0882 0x251c1cb863881db 0x3b613780ed0c9a))) (q (q (w 0x3b212fca4304dd 0x14b400340ed89d2 0x55c3268b5b0aaa 0x3b413789370a42) (w 0x1bdc349435d8886 0x1ba420688f88883 0x103437b868a881b 0x1c92220c64d0882)) (q (w 0x9c220871d081a 0x1484326835d006a 0x9bc0768937097e 0xc2076c26f0a92) (w 0x29b21aec41d0ae2 0xfb4273897b0522 0x110c0768373107a 0x251c31c440d84de)))) (q (q (q (w 0xe5c137840d0c9a 0xdcc51187ee881b 0x3b420680270883 0x14b4194440d8886) (w 0xddc305829106e6 0x110c076840d126e 0x3b420689ab04de 0x107437c8c20881b)) (q (w 0xd0c01884a3189e 0x184c0b1449992f6 0x22bc1b98209068a 0xddc2b785410336) (w 0xe5c24c82910536 0x97c57b8027043a 0x1034137844301da 0x87630583768413))) (q (q (w 0x15d423182070065 0xd1404b85410b9a 0xebc01e8175032e 0xa443f0809906ee) (w 0x2bdc4ae8937043a 0x3b420682090aa2 0x26da01ec26f0886 0x25e2c989fb087a)) (q (w 0x9c4458a2310a1 0x110c04b84950bc2 0x244c137803d0b26 0xf4560826f007a) (w 0x22a439e403d84de 0x155450d40978d46 0x2cf40b0810109b6 0x24dc3a085210c9a)))))) (q (q (q (q (q (w 0x9bc02684bf09ca 0x262427540ed807a 0x5d64cd89f882c3 0x21fa104c03d01da) (w 0x292c5818237004e 0x82403087db02c2 0x13a401e80ed052e 0x5d60ba803c81db)) (q (w 0x1cdc601849709e5 0x13401e80ed097e 0x146c25184668413 0x278c4c1830d0c9a) (w 0xc41ae88d10206 0x266c14b89fb072e 0xa5c13780ed043a 0x181210ec03d0412))) (q (q (w 0x24c403087fb020a 0x24e411781750c16 0x82414b8341043a 0x6c2076c03d01da) (w 0x1074505875302c2 0xb82082c59316ee 0x24e458c880d08b6 0xa5c5bb81050c9a)) (q (w 0x3b422185931416 0x19201ec26f007a 0x19616985b501c2 0x224c361838710d2) (w 0x9dc004800f0026 0xe2c2ba857d0af6 0x52076c777071a 0x139c20080651172)))) (q (q (q (w 0x164c3bb80ed0eca 0x15d436182770afa 0x1cc41b388930af6 0xe5400780130726) (w 0xe34004838b070e 0x6b200ac04d007a 0xf61728a4b0206 0xb82026c21513d9)) (q (w 0x3b64918aef1476 0x3b40ee8a3305c5 0x41613180348207 0xe740bac38d1089) (w 0xa1a104c5930aa6 0x25c39a421d8116 0x97e01581f6812f 0x9be18f83191439))) (q (q (w 0xc7e0c587c91689 0xd7623f84850c49 0xd9e1848a950b7d 0x1772145c28b1611) (w 0x7f44f543af81c6 0x96405a8051003e 0xab40c7818d04b6 0x62a00fc36f06da)) (q (w 0x2ce07181110166 0x7f618e83171699 0x2c56b425986f2 0xab61838b4c84b7) (w 0x46a206c9970e95 0x7ac28e443d8122 0x6d60da874c8887 0x13ba22dc30705c1))))) (w 0x49982ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,133605495619799),(14,117660227911766),(15,30225580753343826241011726),(19,1425561),(24,981887535050621074),(26,1425454),(27,7158165463548002771082),(30,532372856547274895651708911754),(34,10201669766),(36,9187577548526832779416),(38,8523220017002955939900),(43,53332421566489),(48,8965991420967171367046),(49,1171478),(50,532377692803698938757622718514),(54,284756435575738605669514952710),(58,1121529912375025817),(59,119859250946183),(61,12953493683),(62,8043618171439626534959),(65,828762948831117480),(68,544988887064780855),(75,8634058113479888044090),(76,98968060395688),(77,810742502202146832),(78,9664462870),(79,436899747497435195),(83,7416311777693990502540),(89,48382269923347),(91,1116992773347090480),(93,122406174435908355400884239),(95,1053962172055650362),(104,12550750222),(109,9003105606939157643476),(118,6899906536868590977174),(129,6899906538517992652950),(130,11409670190),(138,180241),(139,990912328639266830),(141,102816082665614),(142,2515266397298923014271456770277404),(144,1040432130579177622),(145,134702188298408),(159,3154460710),(160,8965680620359905665053),(166,14832836802),(167,117660630597718),(168,282277532887434866873424109578),(171,8965991420966634496134),(176,133603213631627),(178,119859250954395),(179,98410317701146),(183,136128234695639649958033888907136952672282),(184,100065222598710),(185,6715299437806151417880),(186,16376553667),(200,120409073991819),(208,80273610948643),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,105565397712943),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(228,107214464712872),(230,19109680895795185690677187267669344262),(231,63229100089386),(233,7158178974896976445586),(235,56630755123255),(237,12550774831),(248,8523413684433464967302),(249,1035927981531660455),(250,1035923583082487942),(251,1035927981128999046),(254,8929093428119875035250),(255,842259452384034912),(260,1139547611231584456),(264,8965680623108684742715),(265,563016481593106523),(266,12415672380),(267,563008783803703378),(268,50031806079026),(269,163425616307353245215308726278),(270,282270278373146871828672798730),(271,56631426211878),(277,56630755123222),(282,837765199746654346),(283,1053937981860438154),(284,1053944578930204810),(285,1053944579064422538),(287,1094498968963309715),(290,1116992773347090489),(296,73449401720560870023807110),(297,118209782292633),(298,15053106169082507141186),(300,8929093420972244148338),(301,106664373215371),(303,1035927981128999055),(310,9150404801458388541468),(311,1121502422503907500),(312,1094477525533655194),(314,517972787932356655),(316,8966176092743229816966),(321,11289668611578937106450),(322,6107389999),(323,282270278373146871828672757766),(325,968375087236817043),(327,8670951598329846628490),(329,1099011913835520147),(334,837769598330101906),(335,139103724798146),(336,139100301975720),(337,1089973376486105234),(338,12953264273),(342,73146838206245638688153714),(343,1058448728716075162),(344,68727597850680),(353,58829979476015),(356,1040438178900009135),(357,4243192539750297198647),(373,9187442420744721891414),(377,136903426326701),(378,981883686357368922),(381,102816619380883),(383,581900129672843494267743715462),(385,8929061902373466005673),(399,102265051111446),(407,2434136767347830231678982132613144),(409,12416131160),(410,2028481147634597923318648470061062),(411,9298276025714171052129),(419,842270998598467723),(424,14351864157160289263626),(425,8966086009753754329254),(426,873799495061987494),(428,91812375379982),(430,123314123386405014953541657),(433,9150449851754151936057),(434,873799495061987497),(435,1121515066753458342),(440,14351864159359312551942),(445,106115221397649),(455,14794739153262386675778),(459,121510666248348),(464,2028456387322249135360833805762570),(467,517972787932577842),(469,1094492919233421465),(471,123615100178949695544049670),(473,126458200129735),(474,1040455773099180166),(475,126457260597382),(478,9298212975316300472413),(481,7416487435122425118868),(485,1425559),(490,9003105606937009897652),(491,15052993577441682882626),(493,14631395466),(494,58827831894054),(495,6383294111765278867592),(496,1040455773166362759),(498,563016480385097753),(500,129207784546474),(501,94012204007450),(503,720660062750736519),(504,102815746875531),(505,1134992877668802648),(514,9298028296398651228257),(515,1135009369000992782),(518,65893541236683935987531798),(520,91816939315303),(521,15234555942),(522,12470512453668838203410),(528,981902380739747986),(529,1089988771796639890),(530,1089990970819895442),(534,6752197464743073595478),(535,9298276039459945676968),(536,1094503917571096746),(542,842269349196734603),(543,139102986641621),(544,873804443132747929),(545,1040455772025577647),(549,436899747497435162),(557,824258249557745814),(571,7158165463545855164550),(577,842272097640358027),(581,12953493657),(582,1139547609419407541),(583,11342561326),(584,1121515618656944322),(587,9150422813660022513722),(588,117660294799507),(590,11677655065),(591,136354006220952),(592,106114214731921),(596,1135026965348057102),(615,1094503917571096749),(618,2515266406971510306941989988876316),(619,1139532216458084546),(620,1116976276981907546),(622,1134986277444886619),(624,9298275989428407902297),(629,133603213631642),(636,14832836705),(637,194621209362531),(640,1269774),(641,16242229475),(642,16242262243),(649,981890832175677456),(650,50031470288921),(665,837753097467387918),(666,1116976276981891161),(671,1121530462130856089),(673,752164366870962263),(683,128655344132135),(692,5838856217),(704,1134990677303287855),(705,66528171458613),(707,1135026965348057115),(708,1134992874514653270),(710,13724918087124272185396),(711,963849490866233359),(712,11208024134),(719,8486186877131357364311),(723,6899906536868456636566),(724,9298276004824792498290),(727,1035927981598785705),(740,9298122867041077305433),(744,14351864145614343323654),(745,2028404386283927211470834052063238),(746,14499438098204019736582),(747,98967590625448),(748,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,1139547609419391129),(755,986391135013634205),(756,5839020054),(757,247603725700719154157431570448),(758,292764215704494102),(759,761194658957238414),(760,8117346601489736564875),(762,102816082608267),(763,9298276025712023183453),(764,788217906257338507),(765,1022435325195247754),(766,64684652625860011387723862),(767,9298276008122253246514),(768,106115153797167),(771,98967590600871),(774,127005942538415),(776,1116998273120780468),(778,981886983817895994),(779,307039356319764441215623823388),(780,80273610948675),(781,2028448957264014187361744988487686),(783,544971292731105297),(784,14942313105852063088706),(785,80273610948709),(786,15052993570294320398402),(787,14462706768234112671750),(788,981886977240703003),(789,981886983817609243),(790,63229100089431),(791,3187027),(793,1035908187906162790),(795,127005338247303),(796,139102449631426),(797,1089951383434608754),(798,702641815480746012),(801,1116972981198831736),(803,58830382391325),(804,101167352111239),(805,1053922586415644778),(806,15705358563),(807,828762948898070675),(811,409875400350056518),(812,119857236893718),(829,684627416971264024),(830,102816082534539),(846,9298276034515499057352),(847,7896044216647773003834),(852,9150404801464227528795),(862,8670987639222433071242),(863,7969961796231353679886),(865,819735405792378934),(867,837749804301860922),(869,864771402066083904),(870,7895909108658951888924),(871,134156727574675),(872,30790016974873),(874,963869287847886934),(876,981864992377716826),(878,80273610948704),(880,66524144877593),(882,116005658124347),(884,58830046847058),(886,1116994972370567226),(888,1053945129088696492),(890,1135006073687965820),(891,3691372569),(892,12550594707),(895,15089828501748160110606),(897,106114214764697),(898,1121496374854385718),(899,56628540203050),(900,539779337260333621221463228444),(901,13355507810),(903,8670960626972128403595),(904,309521281802241569701025751106),(921,963872582959571002),(947,2028404386284037923462673126735878),(994,843843),(995,1117019161626460249),(996,6107389974),(997,133603213615131),(998,977399330331181209),(999,58639802166859630468505734),(1000,2028448957264014187371642338213922),(1001,129205167079599),(1002,12080996520),(1003,1139531665427153077),(1004,828762948495417479),(1005,133603213631658),(1006,6107389966),(1007,1139531115671339189),(1008,8965991420966902775942),(1009,544971292731129894),(1010,9298276039463032791218),(1011,3691192334),(1013,68723839295544),(1014,1139547611231568050),(1015,869297544836251801),(1016,963850593868234838),(1017,2176963522319282823190),(1018,100616656593031),(1019,1134987379708313724),(1020,127005875364010),(1022,9150548936445525671993),(1023,1040432131183337622),(1024,1117010367546597430),(1025,1121530462063755417),(1026,47832715468825),(1027,1116998272918749241),(1028,1121496924475826326),(1029,14315123807345938333762),(1030,1139547611231617208),(1031,3959660558),(1032,12550815883),(1033,6899852479376994861102),(1034,129205167055014),(1035,1139547611231699122),(1036,1094503917571162290),(1037,138555176222822),(1038,136903559790678),(1039,1040432130981970062),(1040,1134992872366907451),(1041,68723839205405),(1042,8929061886975671803965),(1043,15503745190),(1044,783706608773414958),(1045,1053905541636317280),(1046,116560246309013),(1047,119857237196827),(1048,102816082436235),(1049,100617059377294),(1050,1035930179346415643),(1051,842274297670213779),(1053,138553096110173),(1054,1116994424628682904),(1055,35737886384145),(1056,770203506942501000),(1057,102816753819802),(1059,2028404384168011861222355525255174),(1060,544998782736703544),(1061,544999333096259609),(1062,1089954680358494234),(1063,563016481592983602),(1065,8523413693229423755432),(1066,972895731106496535),(1067,463901001343385614),(1068,7158178974346951868550),(1069,544999333096251417),(1070,9298248950786334326840),(1071,129207784136843),(1072,129207784038539),(1073,66524816007216),(1074,96218408665131),(1075,16980344949),(1076,1116999922856960055),(1077,139102986346675),(1078,1139477232688496696),(1079,15089733908563262324742),(1080,1135024762164027481),(1081,1103514963975757970),(1082,12953510057),(1083,463901551636135983),(1084,18943527403751223005433429638244778050),(1085,2028448957264014187373290934427658),(1086,7084252354570109820987),(1087,1116998273120706712),(1088,1053969318881452207),(1089,7158178969948368552070),(1090,1094477526070542490),(1091,8486466091509342396455),(1092,133605831188693),(1093,136905573990569),(1094,1116978479696125980),(1095,1581225),(1096,5838684185),(1097,1094498968359362743),(1098,8375790184001080443031),(1099,563016481593032760),(1100,563003285842837578),(1101,247615514018863101733507317766),(1102,1099011915513651410),(1103,68723839270941),(1104,1135009371148746766),(1105,106115221397657),(1106,50583642390587),(1107,66526359592985),(1109,106115154313369),(1110,134702725243050),(1112,563003285842771994),(1113,1053944579131539622),(1114,385050),(1115,1099011914909311159),(1116,106113409359929),(1117,129206844981442),(1118,11141234734),(1119,7121280970503532322874),(1120,3288653839),(1121,68727262158939),(1122,1117010367815032890),(1123,15234555974),(1124,116010826260627),(1125,6107144214),(1126,48384350666807),(1127,1121529911972389045),(1129,5838921754),(1130,10402586679),(1131,47832514355250),(1132,14831853656),(1133,9298276039463033012434),(1134,68725987016733),(1135,68725987041368),(1136,14563418204),(1137,6913015895),(1138,7181492322),(1139,14942313112999425572930),(1140,213009),(1141,100617059377291),(1143,56630755123282),(1144,133605831123122),(1145,15089828501748159987722),(1146,123617277192009961460531234),(1147,1094492919300546707),(1149,106115020071065),(1150,129204361502859),(1151,12507189738243388162054),(1152,7121276478999942758446),(1153,623996742166783315452032155739),(1154,544999332492271641),(1155,1171482),(1156,842274847426207917),(1157,5838921742),(1158,1121529912375042229),(1159,517970588104065111),(1160,3691200537),(1161,16980582593),(1162,76171477315286115515269330),(1163,873794546387083410),(1164,58034047809302028981575737),(1165,3959660561),(1166,9187451394952519974969),(1167,68725584314397),(1168,247725470584586255),(1170,106115154288793),(1171,950328247362216010),(1172,1121529913046376658),(1173,127007821758658),(1174,292766415130648598),(1175,68727597850712),(1177,7181451355),(1178,139104932823221),(1179,1139532215182966941),(1181,63229100089435),(1182,100617059385513),(1183,127007284805717),(1184,1117012564556611674),(1185,122105197364106410166902818),(1186,68727597850716),(1187,1139544311555875029),(1188,53332421484570),(1189,1139531660124684344),(1190,15089733908562725429258),(1191,12953297041),(1192,102158438020457321854566470),(1193,614426),(1194,48384350273551),(1195,120409074057373),(1196,1121515617918664857),(1199,68723839295536),(1200,1121529911972421813),(1201,4612231007314788229180),(1204,995415927595483293),(1205,1139547609755246786),(1206,16711688375),(1207,8929174493463661822102),(1208,1121529913046393045),(1209,7158178974345274146950),(1210,55616380669045303061651592),(1211,63227757641747),(1212,1058470171944280203),(1214,136902150979737),(1215,7158178974346683564166),(1216,1089973926376145066),(1217,842273746773524627),(1218,1237135),(1219,65288783368158364753363089),(1221,102816619602074),(1222,1269782),(1223,133605830647955),(1224,1237018),(1225,1089990971155439762),(1226,8117409660680814149780),(1227,517963990832963606),(1228,517963990832963654),(1230,517972787932651562),(1231,1139547609419415733),(1232,119853210361903),(1233,139104530170037),(1234,414381199000559645),(1235,102816082509963),(1236,68725651234845),(1237,12953297049),(1239,66524816048153),(1240,15089733922307694616582),(1241,68727597441077),(1242,68725651284021),(1244,14942272563556993163270),(1245,35738087759897),(1246,122105197422654854925770786),(1247,819754099772031030),(1248,8965680623108684783675),(1249,133605831155925),(1250,96218408689799),(1251,129205167055002),(1252,981904030141407378),(1253,5838675982),(1254,133603213615274),(1255,1058470171877130378),(1256,117657945710681),(1257,133603213394067),(1259,1121530463943221474),(1260,601707171482019217629267410998),(1261,1121529913046163637),(1262,127005338452137),(1263,6862891425685662310458),(1264,6107144206),(1265,1094498968694874259),(1266,15436669062),(1267,873796744135131270),(1268,8966135548799832473746),(1270,1040432681274695830),(1271,7158124910807975280774),(1272,35737819283481),(1273,7896026202246511779878),(1274,133603750527158),(1275,481935743770910749),(1278,517946396499173414),(1279,29922832695026112912244742),(1280,70730204092665337591070784),(1281,139097885458448),(1282,1035927976296177703),(1283,11745411094),(1284,119856431587350),(1286,139104597270739),(1287,385046),(1288,463901001410535438),(1289,96218677125259),(1290,923325895078453384),(1291,562985691509047338),(1292,50583642456123),(1293,837768498281513018),(1294,98967791960232),(1296,106665178685610),(1297,106665178685613),(1299,824256600088977543),(1302,1116998273120755879),(1303,1094503917571063974),(1304,1035945574924869696),(1305,101716571013289),(1306,995413179554291858),(1308,102816082665626),(1309,102816753819818),(1310,9298276039463032750258),(1311,657604719695413345),(1312,9150287705671201398812),(1314,833266548525547670),(1315,3691192337),(1316,13355270158),(1317,968374537145409671),(1318,128652524994657),(1319,119856431898714),(1320,136349106503777),(1321,127006076239930),(1322,8486321992267675230262),(1323,50031738937369),(1324,1094503914618134703),(1326,8670987648018593210506),(1327,1058470170803527855),(1330,127008761045127),(1331,96218610016391),(1332,11745288327),(1333,9150454343809243218017),(1335,6174761019),(1336,11745468582),(1337,1121514516997619865),(1338,1053944579802652841),(1339,65289410570967669760229521),(1340,70729060363004822636822699),(1341,9003105602539030462620),(1342,58830046847002),(1344,12282306710),(1345,129208120148162),(1346,517972787932479526),(1347,136902150955161),(1348,136353804386393),(1349,129204361732238),(1350,139100301942952),(1351,1053962166015328315),(1352,16644178040),(1353,1135035757280059467),(1355,1053925882802675799),(1356,1089954680358510679),(1357,11745411211),(1358,98410049232921),(1359,69521204589670402100715667),(1360,139102986379445),(1362,11745435790),(1363,7158178969947227742342),(1364,9187582042779671871669),(1365,65288783476248604570755208),(1366,139101174423727),(1369,73146875099735434166681735),(1371,13356155047),(1372,12953510069),(1373,138548129792097),(1374,85771571437596),(1375,128655344132262),(1377,9298276034515498795176),(1378,4929100957977402469016370397888576),(1379,6912925734),(1380,11745214503),(1381,11744370703),(1383,126453501706337),(1384,11745468558),(1385,1135033558256771143),(1388,480375143361745342276480090246),(1389,1116991675178483832),(1390,9298249001915302977622),(1391,58830449500202),(1392,9298023757610624966720),(1393,1116994424628740248),(1395,968375087236792473),(1396,76171477315281164759933111),(1397,12550815917),(1398,124806650757288),(1399,842273747646120104),(1401,517964540790104090),(1402,9150404784419448447030),(1403,129205636915375),(1405,15089733908563463725062),(1406,123615100178949695544115210),(1407,106115221364881),(1408,8670811983992216232071),(1409,1094477526137757831),(1410,6899911046515666509959),(1413,1040432681274720431),(1415,8080547705428576125083),(1416,66526963794007),(1417,544983387358937113),(1420,1121521114201645228),(1422,810742502202212376),(1423,1053941280395296874),(1424,824254950418882710),(1428,58830046847035),(1430,119857236893723),(1431,119857236893710),(1432,8486484121854260568154),(1435,8486322025257118032006),(1436,117659959230487),(1437,66526963793945),(1439,1089954680828477532),(1440,98967590600800),(1441,8633913992245572591751),(1445,1035926881885814886),(1446,1089970077414260850),(1448,119859855179931),(1449,4966629423),(1451,47832514355238),(1454,35738154885145),(1455,11342110775),(1456,7932973744041330139274),(1457,1103488573884522677),(1458,1237039),(1459,1269807),(1460,120402966142999),(1461,864776898751496248),(1462,102261024579598),(1463,139104597270685),(1465,12550774938),(1466,138555110088899),(1468,127005875364013),(1470,96218609991815),(1472,122408351372412926619615298),(1473,119859250462767),(1474,11476492362),(1475,123315045737123898500644930),(1480,6863017558368784269427),(1482,102816485163155),(1484,1139547611365654701),(1485,9298249001915302723640),(1486,102816284008587),(1487,7896048723000072126550),(1488,5903665253400882323595),(1489,1425430),(1491,129207784300683),(1492,1040455773099180175),(1495,9150404794861318774800),(1496,1121530459982667868),(1497,74961296887361746305032252),(1498,11745411087),(1501,1237006),(1502,960671696029278924051612762146),(1503,563003285842772027),(1505,1121525514395730073),(1506,126456052441258),(1507,1121529912375124149),(1510,117657408552986),(1511,14362476630),(1512,102815948292142),(1513,5838921745),(1514,274752016621166614),(1515,116561924341929),(1516,139102449582249),(1519,11745443855),(1520,74961296887361748654260310),(1521,222849156487367541195838472207),(1525,139104933011676),(1527,102816418168986),(1530,1269911),(1532,9298275991628773335127),(1534,92368641532038),(1535,1121499123834839212),(1536,50583642456093),(1537,12953510041),(1538,133050571571297),(1539,1425563),(1540,11745435663),(1541,9298140877039728304144),(1542,101167352037423),(1545,7895909093814806519864),(1549,66524816048183),(1550,842272098311569576),(1551,102816418201768),(1555,123314123386407213708361757),(1562,15052993577442286780445),(1564,119857236893743),(1565,981902378725490711),(1566,8121000024),(1570,9187451429043555442842),(1575,119857237680263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136e03c808f1179 0x1b52272c409095d 0x1c56c44e7926a 0x13f654584e9801a) (w 0x1736191831b0bad 0xd8a2f9ca3b1301 0x9f416b4245848a 0x196418f873486c7)) (q (w 0x182e18983648c0b 0x115a0a0c4c90281 0x184e257818907f2 0x225c072848900d9) (w 0x1876264813d0316 0x1966117851704c1 0x2b604980390159 0x1ad63f88b9f1729))) (q (q (w 0x1d4e01f820b12e9 0x1fa60a789250039 0x11a43fdc8df0efd 0x176404283509073) (w 0x1e041b589b306be 0xc8c3c4875b0da6 0x62c0fc871b05ce 0x4c2422c135031a)) (q (w 0xec3a488451072 0x56c3be8bf5173e 0x10fc24d48458fd2 0x4aa1dfc3bf126e) (w 0x2f3405283bf02ee 0x1d740c680790066 0x1fa45cf803b026a 0x1e2c5fa83230406)))) (q (q (q (w 0x25621dfc703108a 0x16d221fc75d0aa6 0x11a421f87890ffa 0x5e42e7857d0262) (w 0xec5fa83bf0252 0x1c0c422878b173e 0x5dc052403b8fd2 0x16f415f832682f3)) (q (w 0xefe0bb80ae864f 0xc9c1df89910251 0x23642e74327826a 0x1dfc5cf8039064e) (w 0x20e43c5432788d2 0xec0ad877d064e 0x5e4095403b8fd2 0x6340c5807901c2))) (q (q (w 0x2e7c01c803b026a 0x64c01dc94f0fd2 0x1e45dd812a82f3 0x6f403480ae864f) (w 0xfc19380d50eba 0x82c09843278326 0xfc0c983270052 0x1e243fe85b6864f)) (q (w 0x64c3ae8a1512b2 0xc9c2348703007e 0xc9e06a817c807f 0xe7201fc03f0bdd) (w 0x89c03383e7014e 0x60406c80d50fe2 0x743ae806f02f6 0x1ad2033c1930076))))) (q (q (q (q (w 0x1b5406b817b00d2 0x7401f81930076 0x210c36a406780ce 0x64c01d817b00de) (w 0x2aaa053c01d007e 0x1bc36a80a709f2 0xfc3bf817f02f6 0x19c01c81930076)) (q (w 0x35c1ef86d48077 0xe40c9803f0076 0x19e4c2803b80ce 0x12fc05088e10255) (w 0x1dfc0c9817f02f6 0xd12033c0670076 0x1bc1f787f100ba 0x19c06a80d70daa))) (q (q (w 0x64c01f803b02f2 0x111406f403b803a 0x19e01d8688807f 0x122053c31906e5) (w 0xb52024c80d12b2 0x12e421040d99182 0xd0c2bd88f1019a 0x97c13040df8522)) (q (w 0xbbc033417984c6 0x1c6c411836f0d56 0x5ee18b85fc80cf 0x12ba12fc58f1421) (w 0xefe1e78adf0ac6 0x16da1f3c8630e35 0x1d74173844113a2 0xf9c3a483ef86e6)))) (q (q (q (w 0xfbc00e43e7803a 0x18844a187e287df 0x11f429c83fd0ac2 0x1dfc1ff85b70b66) (w 0x1d6c3698781054e 0x148c36a836b0486 0x1d74510820f0442 0x15243c287870e36)) (q (w 0x1ff43a483e7003a 0x14e21f3c5ad07de 0x13dc1f7ca21041e 0x1d741f38783087f) (w 0x742a487850f0e 0x743ae83ee87cf 0x147c3c2878309ee 0x1e1c2a483e70f12))) (q (q (w 0xfbe28f878887cf 0x16ca220c5ad17c1 0x1116220837305ce 0xfbe1f383ef15ba) (w 0xdbc2b382c70a1d 0xb1e3c1878509ee 0x63a24dc52b02f1 0x143c2b388c1059a)) (q (w 0x8bc3c282c709ee 0x1e1c38d87490936 0x1e241f78783003a 0x9bc1b942c7888a) (w 0xb1c5e282cd8442 0xfbc00e84450f12 0x8bc0e78784858f 0x1e0c00e849b041e)))))) (q (q (q (q (q (w 0xb1c3c5857f0f12 0xb1e3c383e707de 0x159a1f3c5490a09 0x147c13b878915ba) (w 0x13d43c385410682 0x741f385050a06 0xfbe56e844087cf 0xb9c18c8b9b0f11)) (q (w 0x111644786d506e6 0x38434480390065 0x1fc416882d705de 0x19944ff80b104fe) (w 0x234040826b04d2 0x95c2878079010e 0x215c1d981f3054e 0x147c29486d503aa))) (q (q (w 0xfbc3c4852b103a 0xb1c38087870e36 0x8cc11484450e92 0xce2a4801d041e) (w 0x172c2b0836905a1 0x26f431083e30b8a 0x204033825e8103 0x144428784270746)) (q (w 0x1b540ea839d054e 0x1e24295881d0a52 0x1d74369878107de 0x1c043c3871b0eb6) (w 0x15243a4878b058e 0xf9c01983e90a9a 0xce2a4854d088a 0x11140e382491301)))) (q (q (q (w 0x29e41944067803a 0xdcc3f785f30416 0x7403385551226 0x14da033c2c70066) (w 0x12fc1e786e90abe 0x16943ef85cf0efa 0x1e2436a839d0882 0x1e0c40e85230a42)) (q (w 0x1d742a9855504ea 0xcc3c287870e36 0x20603382c70e02 0xfbc13a881d0f11) (w 0xb1c38087870e36 0xcc3c280670102 0x19e0e389808067 0xc743bf8a8910d9))) (q (q (w 0x1e2436a837305ce 0x6645e740819226 0x244c1bb8373107a 0x15e43678a34810f) (w 0x166c046c3430b9e 0x21c04082910453 0x15e2040c01d0066 0x7141488271146a)) (q (w 0xf3c29d40878d9e 0x2df40498bce8467 0x1b54510822d0fe2 0x1d742e786cf010e) (w 0x1d742cc8bd8810f 0x21c2cd86d504bf 0xca043c01d0066 0x1d745eb425f84be))))) (q (q (q (q (w 0x221a13ac5cf07da 0x15e413b82d10a46 0x1c042e78275086e 0x9fe295878884eb) (w 0xcc13f82f104e9 0x97c04087490e36 0x1bc2040c0870daa 0xcc04082910a92)) (q (w 0x2062aa8087003a 0x10dc25a80cd0841 0x1d242958bb2810f 0x9d644f878a84bf) (w 0x16fc23488dd0efd 0x9fe040878b0ffa 0x1d740bd8a23004d 0x2634421417b803a))) (q (q (w 0xdcc0bd8b390652 0x20413a417b803a 0x187c33242758e92 0x1c6c13a86ab0076) (w 0x2ec16942758e92 0x2dc4de818b031e 0x1b4c3c08b391366 0x2043c5871b0eb6)) (q (w 0x2ee3fe87490f12 0x20fc332803b1825 0x2ea01dc0810f16 0x2ee3fe878904ea) (w 0x145c13ac90704c9 0x1b5409a8ac301be 0x288c5108271045e 0x1d740bd80bb006a)))) (q (q (q (w 0x2ee00e80810066 0x199408a83d306a1 0x1fc42ec853b0126 0x162c12f86cf06be) (w 0x11043a487850afa 0x8b41178aa5041e 0x1b4c3c08a2106e6 0xcc38d875b0eba)) (q (w 0x1e2400e80810f16 0x20605d820b03f2 0x754178803b13e5 0x1e2404087010e36) (w 0xdcc3a485230f06 0x1b5201dc0bb0416 0x1d742cb859505e6 0x20420989d68103))) (q (q (w 0x1c6c0ea852b0066 0x602040c03b103a 0x25a40398183023e 0x1aac1ce868902b6) (w 0x9fc21a89c905de 0xb9c1b985bf0e92 0x15d413b829b05a2 0x14a438d875d0aee)) (q (w 0xcc00e89db0daa 0x1d7417940738a56 0x1cc2ca852b0daa 0x754040864d13b6) (w 0x147c00e80330e36 0x276a039c03b103a 0x288c57b86d50c9a 0x14ac28f8073006a))))))) (q (q (q (q (q (q (w 0x74019875d0076 0x10a4027861a803b 0x25244d288a50172 0x4ec0c5818d0036) (w 0x189200dc4f30776 0x211a019c46b08e2 0x80400c82430566 0x44c1b780b30222)) (q (w 0xd3c2e5403b831e 0xee01d836a80e7 0x1152040c2210681 0x1cb2059c9991876) (w 0xcf205dc74105e2 0x24241b9411184fa 0x115c2148414823f 0x10cc2c6417b88aa))) (q (q (w 0x6061a780730b8e 0xbb41a585d30319 0xdbc1b680f105d2 0xd242ec425f831e) (w 0x9fe0c383510672 0x62c16983711779 0x214045876704fe 0xdbc12f834b05da)) (q (w 0x64c53b425f86da 0xace117826284ff 0x4b2163c0fd0859 0x20a2176c12f0146) (w 0x99414a80e1141e 0xb6c324898505ba 0x1dfc4e5868c863b 0xe8e25984ee86bf)))) (q (q (q (w 0x1e7218ec31d0795 0x10343a443b39056 0x17d41e543d38eaa 0x109218ec31d05ba) (w 0x119428e43cb8872 0x16fa1f4c3b507cf 0xd121e5c9930796 0x76c04c43ed90be)) (q (w 0x76e144852b006a 0x8b408189171471 0x3c18e829503b6 0x180442e87a28207) (w 0xb9c01a80271512 0x47c14b896d06e6 0x226c35f884e83b7 0x38c23484890902))) (q (q (w 0x15fc50780170b6a 0x1e94346878d0dba 0x1e8c3cd86db0f42 0x22342418601011e) (w 0x1e342bf861d0b6a 0x1b6c3d087a50d1a 0xd430087a30f36 0xa5c13b81db09da)) (q (w 0x9c0e18289052a 0xc3c16d82e7023e 0x26200bc55506e6 0x5e00b828910ea) (w 0x30720edc1dd0105 0x47e1858305023e 0xc145a086011201 0x5c08f8aeb0616))))) (q (q (q (q (w 0x13b400a401786e6 0x15d425880da802b 0x201434b40db9112 0x47e3cb84ed0f12) (w 0x47c14ac1991155 0xdda08fc4010ce6 0x47c35c830594d6 0x1dd43d6801a823f)) (q (w 0x1ae43e184c50dde 0x47c18280170e82 0x47e55680170e82 0xc2c1818b7506a9) (w 0x2cec58e430583ba 0xc2c18680828617 0xc2e18286f5098a 0xc2a1f7c28d08b5))) (q (q (w 0xd4556811f1572 0x22fc1bc430b802e 0x13cc00b8497061a 0xd45568743098a) (w 0x1e43ee4379802e 0xd4185837915a2 0xb2418684d88617 0x1f943ca42c98ec2)) (q (w 0xb642a6864d128a 0x29c41b982c90f32 0xde6588811e8593 0x100429a82950cc9) (w 0xb24276837909e6 0x193208fcaad023e 0xb265bc82958a9a 0x28f42f8843b0845)))) (q (q (q (w 0xdcc1bb82d90336 0x2a6c12d805f097a 0x12fc0e3800f0016 0x96e5568c0309da) (w 0x96c04a81e914e1 0xcda12dc11f0592 0x2b42164c83b129e 0xdcc18682c904b6)) (q (w 0x2ab4126830b023e 0x272c33b425b92da 0x253c2c488a109a6 0x47c1b9830d04b6) (w 0x9341858017155a 0x1e4568411f92da 0x2494346411f823e 0x63c40780e90d5e))) (q (q (w 0x13b43bf80170e6e 0x96e5688079023e 0x2b4403c801716d9 0x47e08f825b0f1a) (w 0x2ae408f830f0105 0x2ab41828a1c84b7 0x47e55c811f002e 0x47e08f887504b5)) (q (w 0x59e070816705c1 0x23c276802706bd 0xd44d0811f006a 0x180408f80170e6e) (w 0xd200bc11f006a 0x47e03c808f0236 0x96e10188430bad 0x22ca164c2cd04c5)))))) (q (q (q (q (q (w 0x62a182ca1d03ba 0xc74171416782ce 0x6c41c588928617 0x1f6c37c830d835a) (w 0xfdc0e68450861f 0x309c37f80850116 0xc2e18582de86bf 0x15d20f1c1e30626)) (q (w 0x5406d43798b26 0x1036183864e81b7 0x27da187c161061d 0x72427444138992) (w 0x33e0678a9e8393 0x732059c4490165 0x64c2fc41cd8706 0xd1e0af83468843))) (q (q (w 0x4aa052c1930149 0x5dc211c0710f9a 0x64c01c8343014a 0x63447480790cce) (w 0xd2052c0ff0ec2 0x5de03c808f1516 0x18a2147c00d051d 0x72c185442d965a)) (q (w 0x25e59780968867 0x2fa21ac4ed1076 0x10de27680bf965e 0x262220c8610565) (w 0x105c541444590d6 0x297222ac175113a 0x2dd454144418882 0xa3a22dc59d0b36)))) (q (q (q (w 0x1206276854d0a46 0xc1db8b6508cd 0x12ce27689cf0913 0x93425984890469) (w 0xb6c01684668913 0x23ac1328355035a 0x122401a893d03ba 0x33c20b8395052e)) (q (w 0x270c1cc88f10902 0xb6e276854d051e 0x17142628a0504b9 0x1a2c073871c84bb) (w 0x1a64073872a8913 0x283c244825d0967 0x273a12ec20f011e 0xd4013825d07da))) (q (q (w 0x33c16d89e90882 0x270c1cc84ed0902 0x15d42be88f1128e 0x216c39540cf882e) (w 0x9763d287c30d32 0x1a2c3cb885b0e39 0x1b843d142db898a 0x120638f83ed8d1a)) (q (w 0x97612e85c505b6 0x1a7216dc22d1441 0x251c06789710736 0xd3c10c439b8732) (w 0x1e943c687370e9a 0x7ac54d81ae8433 0x23c41ca89e3096b 0x13261cd802707c2))))) (q (q (q (q (w 0x99404a861105d9 0x1d0c00d86ba89b3 0x1e643bc86f30f5e 0x258c41089de89d3) (w 0x143e50084f989d2 0x10c0c9883b0bfe 0x784516812f025a 0x27a400580c709b2)) (q (w 0xe6401383e10992 0x25c447882771386 0x33c20b8575088e 0x33e1cd894709da) (w 0x25c4478827704b9 0x13b420b85750afa 0xcda12ec0cf128e 0x33c2768971128e))) (q (q (w 0x59402a81848993 0x23c21b405582d2 0x2a941954165806a 0x6bc1f489ed0122) (w 0x1d0a1f4c3e103d6 0x14d221bc799050a 0xd42798497050a 0x23c41ca84c907d2)) (q (w 0x278c067839b12e2 0xc043f543e984ba 0x10dc262868b0e6a 0xf8425a44c9836a) (w 0xfa42fb84c9006a 0x13b4067825d13c6 0x23c44b88947072a 0xca41b940cf8736)))) (q (q (q (w 0x25e276809684bb 0xe6c4b8852304b9 0x99212ec0cf002e 0x9c15280950a32) (w 0x2c063846704ba 0x33c00b89e9000a 0xe6c20b88f11386 0x1abc0ca817e818f)) (q (w 0x1c7c4c783ed0282 0x33e39b801713d2 0x33c3a6834f0671 0x1e943c687370296) (w 0x23c413b8015018e 0x105c2ba844712e2 0x1f82063c94709da 0xe6c1ca83e105b6))) (q (q (w 0xd12067c8f1018e 0x119a113c22716ce 0xbe1d8851d005e 0x1f842918227085d) (w 0x31c0678035005e 0x251c47889710736 0xbe1ca84171386 0x7c40f08a23085d)) (q (w 0x2dd446d84610a3a 0x942063c297005e 0x33e15081e1104e 0x7c41c383ad0c71) (w 0x31c14b802f019e 0x15d42dc8466818f 0x31e28f80c6819f 0x89e38f86f70d19)))))))) (q (q (q (q (q (q (q (w 0x63435081351329 0x1bdc38e811f13c2 0x47e14b801509da 0x60a068c24701a1) (w 0x19da068c0d10a02 0x1a2c04780d113c2 0xbc06e8015023e 0x14740f380990536)) (q (w 0xf8401380350762 0x181a063c4ed018e 0x118428e820715d6 0xcaa063c0c70af6) (w 0x5c3ff82e1004e 0x181c2ac892a81a3 0xe2c230851d040e 0xbc2bd851f147a))) (q (q (w 0x2a461c807c823f 0x217c43080590306 0x2a40cf4059899e 0x5940c1818500b6) (w 0x5c01380150496 0xbc06e804500b2 0xe2c0f782d908ee 0x9c01a81e50132)) (q (w 0x107414e851d03d6 0x54063811f08c2 0x1194171404589da 0x33a02cc51d0b76) (w 0x15d402c82dd0a32 0x7941f382e280b3 0x16ac2aa80990416 0x15d408f802f00b2)))) (q (q (q (w 0xbc14f4059808a 0x166063805913ea 0x11402c851f11b5 0x8940bc4045805e) (w 0x63203ec28f00b3 0x16aa054cb2f0c56 0x278c45b830d03c6 0x1b0c3838632818f)) (q (w 0x107414d857a819f 0x33c0048bd6823f 0x8d410780c7023e 0xa3c022802f139e) (w 0xd4276854b0a9a 0x31c0078bd6818f 0x152c2a6828f005e 0x14ac2d540c789da))) (q (q (w 0x31c220802f07aa 0x33e276854d051e 0x24c13b83370431 0xd540d6803d0622) (w 0x23ac49e89e30a56 0x7741328441002e 0x153414780c7019e 0x1f743b041e789da)) (q (w 0x99403c81e70e62 0x31c22080cf03ba 0x31e276854d051e 0x14ac46d84631501) (w 0x79e1a98892819f 0x9a067c02f019d 0x119a0f7c32b157e 0xe2c1c381750b7a))))) (q (q (q (q (w 0xbc04c81ef05e6 0x79c0678017018e 0x5a20f7c2e305ca 0x2d44179405b80b6) (w 0x5a40bf424b8306 0x1ae037806b033e 0x5c27680150496 0x2644f180dd03ce)) (q (w 0x118c46d857b019e 0x7be0f78101005e 0x7bc0b28bb50869 0x15ea0f3c0c703ce) (w 0x98a0f7c2dd08c6 0x5940f481ab0446 0x278c2bd86070716 0x10d403c81e7019e))) (q (q (w 0x104c363424b818e 0x18f43fb86d90c96 0x5940f482630446 0x10d403c824b0132) (w 0x79c06789e3018e 0x285c50d424b89da 0x83c1118ac50dea 0x293a128c277002e)) (q (w 0x1f7439e4217842e 0x24425482170f26 0x864128826300f2 0x15d40d582770806) (w 0x13b406381750aee 0x7a4067801713c6 0x119a10bc1e7004e 0x29cc24a857113ca)))) (q (q (q (w 0x9c0f482170b56 0x79c0f78045005e 0x60c111816883df 0x1f74363416984c6) (w 0x85e03c80910db2 0x67c10b806b02d1 0x5c03581e9030a 0x7d403b818282d3)) (q (w 0x13b4303806b02d2 0x33c00b8045002a 0x7bc06e824b03ce 0xd2035c9e3005e) (w 0x1de0f4820f027e 0x72c24181ab0fb6 0x313c5ce81f481bb 0x13ac1c580dd02c6))) (q (q (w 0x79c03582971126 0x11427689e3019e 0xf5417985aa80d7 0x7cc0fb80091446) (w 0x70c0358045005e 0x16ac4fa82f2819f 0x376017806b07aa 0x4fe002800b0129)) (q (w 0x99a0b4cb7301b9 0x1e404780350442 0x7be549879883cf 0x5a409a81e70319) (w 0x240a067c0dd019e 0x26c60586670a56 0x8ca04dca4d0802 0x1e7c13080dd841e)))))) (q (q (q (q (q (w 0x31c017809b0f1a 0x5a601380cf09da 0x99413080931025 0x125442a41f3849a) (w 0xe2c1c38b75031e 0x2a6c03c8093037a 0x15ea0dec02704ca 0xf3c44c84030132)) (q (w 0x6f458f86f505ea 0x31c013816903e6 0x5a608f80cf09da 0x63c01a80790391) (w 0x26fc58e80e7141e 0x19ec3f386c2837b 0x99454d80790126 0x100c29588da83eb))) (q (q (w 0x1a4c10cc3cf1132 0x88e27687e70d16 0x88a125c2a9050d 0x1bdc34c4223811e) (w 0x86439542238446 0x13b4111871d0e4a 0x47c01781f5006a 0x1ac0678169037a)) (q (w 0x31c017809b018e 0xd204dc0cf09da 0x454507866903e6 0x26c38f868d01ce) (w 0x26e08f806b02d2 0x26c0b4c2070c0d 0x14ac5a0409b819e 0xf3c49389e8837b)))) (q (q (q (w 0x14ac58f80110dea 0x16ac0de852b05ea 0x1ac067809b07aa 0x1ae01784ed018e) (w 0xbd450d86e513d1 0x252a008cb1f0022 0x228c39682f109e2 0x216c340802714ea)) (q (w 0x52c38987410c2a 0x26e1e786e9095e 0x1a04389885b0e81 0x16bc01380350586) (w 0x100c4f4800b0472 0xffc43d409b8136 0x130c1e887c9018f 0x1db450c84af0982))) (q (q (w 0x33e0a586e70f52 0x6f600582390b5d 0x9c067840313d2 0x1cf43dd885b0d26) (w 0x2a6a04dc09b0e4a 0x9c5e28239040e 0x1c743cb885b0d16 0x26e27680150136)) (q (w 0x6f44f48403095d 0xd450283dc819f 0x1cdc0a583cf019e 0x4404d878d0f3e) (w 0x1ac1ea859309da 0x460358555008a 0x1dda04dc55500d5 0x2f5c004800f1232))))) (q (q (q (q (w 0x33e00b82e70106 0x6f600b832b0105 0x1d94343884b0eed 0x154c0de80cf17ae) (w 0x1ac0178305004e 0x46008809b13c6 0x205c104852f0131 0x1ac017809b0022)) (q (w 0x46035801510ce 0x1c4a04dc0150b9d 0x152400840bb8176 0x545f5401180d6) (w 0x2f620f9c06b019f 0xe2c0fac06b005e 0x8661b988688413 0x1f8432186c300ca))) (q (q (w 0x4444981f3023e 0x15d42be857b04ee 0x94600782da8447 0x82401380ff0446) (w 0x976232820b0022 0x974083800903e9 0x4408f82091126 0x1ac1c38bd8820f)) (q (w 0xbc104810708ce 0x1a4443b867e820f 0x1b44425872883eb 0x7d6240824503ea) (w 0x1920b1c25102c5 0x88c32186c305ce 0x224c22e81f3023e 0x15f42bd82770022)))) (q (q (q (w 0x1f32032c4590aea 0x19603280090aa6 0x58c1a2822d00d6 0x44276811f020e) (w 0x58c33e806482c7 0x196008806b020e 0x1940b1c3c50945 0x19608381f3005e)) (q (w 0xbc032802702c5 0x7d2017c10703e6 0xd41b985cf0afa 0x19613b82970652) (w 0x6f458e885b137d 0x2bac2be8b4115b6 0x19601380650aee 0x2bac110829702f1))) (q (q (w 0x7cc0178065183e 0x54022806b0022 0x288c60383448023 0x9240088aed071a) (w 0x992017c01115da 0xbc04b80790a2e 0x13b441d80110c9a 0x19bc594865c808b)) (q (w 0x253c52784dd0802 0x11601784ed008a 0xca2032c4ff00f9 0x5c4d583730a3e) (w 0x1ac41d8a8e80d7 0x19432680450e6e 0xbc27680170022 0x1ae2448a0e808b))))))) (q (q (q (q (q (q (w 0x1f63ee85330e25 0x5c047806b002e 0x114013803509da 0x4642334045805e) (w 0xe741948127075a 0x15b42cc864d06e6 0x173c5f585510ab2 0x5400b804506ee)) (q (w 0x1160088aed071a 0x29c204bcc1b0f2d 0x9c083c64d0a2e 0x2bb42a6801115da) (w 0x19408341198022 0x196276801115da 0x1ae047807d00d5 0xd2083c08f00f9))) (q (q (w 0xbc276806500d6 0x154432640658232 0x49e243894a8233 0x1544326860d1745) (w 0x173c2b782e101c2 0x58e00a8beb10fe 0xd3c28f82110f2d 0x52c0f58274837b)) (q (w 0x6f40da874b006a 0xd20deca5309da 0x13b40de843716f2 0xd3c2648962837b) (w 0x237a0f9c437036a 0x7cc2d68735092e 0x21fc3068035086e 0x6f627681bd0b5a)))) (q (q (q (w 0xd402681eb1129 0x1cdc3a68b83069e 0x58c14a81bd0f4a 0x60c05f404d89da) (w 0x91c1d88467024a 0x16c54d8261035e 0x9942b9829900f2 0x13fc0f587ff13da)) (q (w 0x9c1c6801509da 0x19402682950202 0x44576802f008a 0x1162a08bc4805f) (w 0xbc02285411279 0x14d2026c01109fe 0x82c606405b8fba 0xbc0268035040e))) (q (q (w 0x1f1c385846680cb 0x122425988df08d2 0x89c20b8a0f01c2 0x13b4295852d073a) (w 0xd427f84f5071a 0x442a4804d004e 0x13601780650a96 0x4402685230c99)) (q (w 0x23040c74011805e 0x1abc4a7874d10c6 0x39c28a82d5013a 0x63a017c68d05ee) (w 0x1cda026c2d51596 0x1963f5818d0f96 0x55c0c280390845 0x4406b8027002a))))) (q (q (q (q (w 0x145c2bd40bf8326 0x98c31b8217083a 0x83c13b817904c2 0xd3c0a5833b0672) (w 0x1d940e280bf0e6e 0x9c02680e10e9a 0x2dac008871f005e 0x1363d284ed0f1a)) (q (w 0x134334807f00c9 0x1e8c008874d100e 0x296439b404d8f4a 0x20bc53e81410f3e) (w 0x13447d883b0d5e 0x4438f802f004e 0x13b43c687a50f46 0xd40f4803c805f))) (q (q (w 0x23c3ed816100c2 0x2dac3f580650e6e 0x5c3a6828d0eca 0x118c2bc404d8022) (w 0xa3458587ff057e 0xc0402640658022 0x5c1d5874d0d1a 0x1e8c00887a5005e)) (q (w 0xbe00880151346 0xb4c0c781490439 0x1360738a570316 0xb9c18d871f0d1a) (w 0x15e422c85bf121a 0x165c3b182a70aba 0x13b43c6802f0022 0x200c52b868c824b)))) (q (q (q (w 0xa3415b87370e3e 0xbc2cb81250522 0xbe00884ed0f1a 0x1f0a092c5cf0f85) (w 0x1aea0a0c5970b36 0x10044658675032e 0x125434c837501ce 0x2f1c18c87990e56)) (q (w 0xbc00884ed019e 0x157417b804c82af 0x58e3bc8799054e 0x61620082a50ce9) (w 0x173c39581630d32 0x542768157024a 0x2412092c02f0022 0xdd4202869909c2))) (q (q (w 0xafc2cd81410e56 0x44092857d0b2e 0xafc1b94125805e 0x145435c41418022) (w 0x1a5c19b8377032e 0x55e2e087970e52 0x121c279894f1075 0x100c48f41638b82)) (q (w 0x65c15b86770af2 0x58c345837706e6 0x55e2e0833702ae 0x1cd441d81971411) (w 0xdd446f84f30912 0xc64234845912c2 0x442768157178e 0x50409285c1005e)))))) (q (q (q (q (q (w 0x100457f866682af 0x13b40088317005e 0x6be1488a7a82c7 0x2a40c383f51161) (w 0xbc0b181bd8c0a 0x13b400888fb035e 0x4960a08157024a 0x50622c8463025d)) (q (w 0x4a6094845f0265 0x15e422c84630261 0x4409482c10572 0x440e28bfc8253) (w 0x9401182648267 0x7140948bfd0047 0x4940ce80270022 0x4ac01181328253))) (q (q (w 0xaf42bc845908c6 0x4409482bf056e 0x8e092819d004e 0x18dc0e085171535) (w 0x15040bc41298c9a 0x9c00881c508aa 0x4420e82928267 0x44099812882af)) (q (w 0x55c0ba8023004e 0x70447e850e8253 0xadc2ff81410072 0x15d413b82910572) (w 0xbc00881290aee 0x5d40118027024a 0x55c276809b1076 0x26c18d88028137)))) (q (q (q (w 0x6f43cb409b8022 0x4a650084e909f2 0x119c176851b04c9 0x107408f80fb0c9a) (w 0xaec01181290062 0x13cc23482c1057e 0x13b401385971076 0x494008809b0b36)) (q (w 0x7dc132411f805e 0x4bc17680390253 0x116c47e817916c2 0x20ec2798469023e) (w 0xafc160859b16ea 0x9c011809b0b2e 0xbc00881c509da 0x1aa424386828047))) (q (q (w 0x13cc2708a41113e 0x4940178941048a 0x268c276883b0046 0x16fa01cc011002a) (w 0x165c2bc8459042a 0x2ec204dc0390022 0x165c017809b056e 0xe4067883b0022)) (q (w 0xd843a1409b89da 0xc208fc8210d46 0x13b404d811f0522 0xe42cb8157019e) (w 0x145435240398022 0xe438a874b0d06 0x8e09284ed0046 0xa44126802700d5))))) (q (q (q (q (w 0xb3a01cc4ed0022 0x1d2c345848905de 0xd3c4b1406b8e3a 0xd3c40180968137) (w 0x1d2c3cc873500d6 0x1c4a035c4ed0e3a 0x1f8c067c72b1382 0x1cb42628a6e8267)) (q (w 0x27043a041418eb2 0x4ce0a081330f86 0x1cac2c389110d31 0x200c2df846911be) (w 0xbc276806b0266 0x9dc00a89a3024a 0x4415b82910576 0x1f446080b680d7))) (q (q (w 0x218c4af874080fb 0x2d84176865c816f 0x98454d82650fba 0x16fc03e80b71182) (w 0xae446f840108d2 0xd415d8175056e 0x50403581cb0072 0x5400889a30522)) (q (w 0x97a01cc02f024a 0x1ebc3a184a91182 0x1ac0d180390ef2 0x444d182910282) (w 0x494276802f002a 0x268c1488141019e 0xbc09280150022 0x1ae04b871c8073)))) (q (q (q (w 0x1ac4018b5d0d15 0x1d2c3cc8735069e 0x49427680390e3a 0xa4415d80151346) (w 0x5fa01cc011056e 0x294244405580aa 0x1f60c683f51162 0xfd403e84ad0f31)) (q (w 0x1a6203ec18d0316 0x13142788097914e 0x23a460580bf0912 0x1f42fb818b01c2) (w 0x54c4088b750382 0x268c01c8343026a 0xbc00a80110046 0x2b843a540a589da))) (q (q (w 0xbc092807d014a 0x2dd40e0813509da 0x54c40880151346 0x8c01c80110686) (w 0x12244a984ae8047 0x11642df831b0316 0x8c2cb89610806 0x4401c8343026a)) (q (w 0x214063402389da 0x1ebc2c384a90316 0x130c39587790de6 0x268c01184c50982) (w 0x13b401780150022 0x165c401868a80fb 0x1fac0358b5d05ce 0x1d2c3cc8735069e))))))))) (q (q (q (q (q (q (q (q (w 0x49400a89a30e3a 0x1ae01184ed0022 0x1ba439e84ff0089 0x15dc2bc84031432) (w 0x29bc2e28742808b 0x41c01a40a58afa 0x1f40528045004e 0x544d1803900d6)) (q (w 0x182011c0230022 0x71c0e280ed00ee 0x118c17281cb0716 0xe60088023051a) (w 0x702022c05b09e5 0x23c01a8a4b11fa 0xe2c1d586ed008a 0xafc2bb864d083a))) (q (q (w 0x2434146846305c2 0xbc011801108b2 0x16d42e18096808b 0x1142fb836b09e2) (w 0xafc2e782e70756 0x54146846305c2 0x8c0088459121a 0x1a0a022c4ed005e)) (q (w 0x1d2c3ac875707ca 0xeac01784ed008a 0x173c22c890d002e 0xa3423182e1057e) (w 0x11600a80110046 0xafc2bb82e50a2e 0x8c146846305c2 0x1540cf80390022)))) (q (q (q (w 0xeac00b84ed0072 0x118c17082bd083a 0x540088023051a 0x19427f81648073) (w 0xe401882bf0aee 0x8c146846305c2 0x156276841d0022 0xc402a8045066d)) (q (w 0xb8415f85cf0072 0x1164231841d121a 0xa34017801509da 0xc601180110756) (w 0x1814034898d0305 0x74c07085fb066e 0x166c5ba88f705c2 0x233c2bd82bf0582))) (q (q (w 0xa341d580310af2 0x54008802f0046 0x1f542a3401189da 0x10343ec8476802b) (w 0x3d43914023860e 0x53c00b801c805f 0x11441d2802e8063 0x954279403988a6)) (q (w 0x1561dd816e808b 0x16e0b082370fb5 0x18609882bd0255 0x1a52032cb2d0c55) (w 0x1c9c3ca8771009a 0x1ae1738166809b 0x1de03c808f0209 0x62c07a88e90cb5))))) (q (q (q (q (w 0x25e23d88a680fb 0x29634582ef0e95 0x5f205bcb5d0ea9 0x2fe15180cb0182) (w 0x63c5078079091d 0x32e26d818e818f 0x33e33782330ccd 0x1d5c035c06b06d5)) (q (w 0x5c3ab834d002e 0x3b635c87410276 0x1e8c3cb84c70035 0x1ca4469803109da) (w 0x1eb4377877501da 0x6e35c87410276 0x1cea076cb210b4d 0x1c92082c73d09ee))) (q (q (w 0x5e4013410794aa 0x4ae2758714824b 0x164c02441319216 0x4ce1068bfc8093) (w 0x2bba0a0c84d0f0d 0x53e17182e50416 0x982002c0051565 0x1aba0abc1e90442)) (q (w 0x3f400241618802 0x5962cf879c82c7 0x6940d48adf0dcd 0xac1f8809482cf) (w 0xae110826104c6 0x194a0b7c48b1439 0x5bc60489e102c2 0xae1bb802b032a)))) (q (q (q (w 0x9940f68a3f03fd 0x54c09a818d00f2 0x19f4105883d1586 0xac194807b0686) (w 0x17041b9820b002e 0x5e2015c02b0336 0xac295851f059a 0x20bc488402b802e)) (q (w 0x1a5203dc71f0d1a 0x1ec35483e50562 0x9bc50e82bf035e 0xac0cc894f002e) (w 0x1294105837705ce 0x20f428f8bc480f7 0x66400b807b0442 0xae1b983770056))) (q (q (w 0x1c7c3468b130f45 0x54e20087a280f7 0x1e820b0c9bb0ba5 0x1f9c3934183980a) (w 0x23c0138695002e 0x229c3aa41958e1a 0x1e1a0cec695090e 0x1a5438684ed0ad2)) (q (w 0xb441278232833f 0x9a4135811d0556 0x15243dc89f106d6 0x131c3d586eb065a) (w 0x1c3417784c50f82 0x1cfa0d2c1950eaa 0xb420d2c1a514ae 0x1ecc2ef81d50556)))))) (q (q (q (q (q (w 0x9a4135851f0c4a 0x1efc23f848507fa 0x67427989f106d6 0xbbc3d587710dd6) (w 0x6543aa86950e1a 0x67c34a8795034a 0x237c47a835c834b 0x6bc2aa87c0835f)) (q (w 0xdbc1b58b4d04d6 0x1bac17383090626 0x1d5438687ab0ee2 0x15545a641af832a) (w 0x74e29587be837b 0x1ee426382c30239 0x1234234854909e6 0x1bac0e981bd054e))) (q (q (w 0x1c9c0ce87bf0f56 0x1f040cf8795034a 0x1d54386826b04d2 0x1304473411d832a) (w 0x26f42ef835d09e6 0x9ac08e836b05f2 0x1eac3b886eb04d2 0x1d5434a870d07fa)) (q (w 0x4760ca819f0f2a 0x90439f843304ad 0x6543aa870d0696 0x13cc26083d6837b) (w 0xdb20e9c3fd06ba 0x1d543868269037a 0x23d408e41bd832a 0x177c17c836f06d6)))) (q (q (q (w 0x1dc43d581d30dd6 0x1e541fe81af037a 0x694393819d0f7e 0x6543aa8695033e) (w 0x9ac17e836e823b 0x1a54386811d033b 0x4763d081950eaa 0x5140c580b9095d)) (q (w 0x476013811c8173 0x134c46e805506d5 0x64198828680ab 0x44c169804b056a) (w 0xbdc3f3885b0316 0x66243877101ce 0xaba089c0e717a9 0x56431d419593ce))) (q (q (w 0x8bc456419f82aa 0x6be1a7833a834b 0xd5c35b894f1809 0x1e840d787550676) (w 0x19c41e2827e835f 0x23a41ce80d50192 0x12f40a0843910e6 0x137c0cf84ed0b9e)) (q (w 0x154c3b982330f2a 0x4742aa8abf1686 0x15243dc853b0792 0x1f0419d832d104a) (w 0x44c34a4141835e 0x1c9c173855503fa 0x5043aa801706e6 0x44e0d787c10676))))) (q (q (q (q (w 0x50620580ef0c25 0x1e52089c1130e7d 0x1c9a0cfc4ed0466 0x3a407a869501da) (w 0x62c070819f0f0e 0x44c11782210f72 0x2d32089c11d041e 0x67e08e8a3b1466)) (q (w 0x44c08e8bdf0319 0x11a446c817c8227 0x3844ba82ed0142 0x64c3d08113026a) (w 0x24c048863b01aa 0x1e40c780a1823a 0x8e20d7c11d04c6 0x60421087c10a92))) (q (q (w 0x1cfc04583710c8a 0x1d5408e87710dd6 0xd0c089819304b2 0xb5c17482f104ee) (w 0x9940e5813505aa 0x6bc031818f023a 0x44c0c982590eaa 0x1044b487948303)) (q (w 0x1a4420814b02fa 0x35c4c580230e7e 0x6043938833169a 0x4d408e877300c6) (w 0x5f60d781930226 0x2d3415c8ba10045 0x4743b9883305c2 0x8cc3dc41818326)))) (q (q (q (w 0x1e543ee873f045e 0x1c9c07a878709da 0x3840c380a10302 0x4740d7820f02fa) (w 0x9ca050c113026a 0x18244218b4d03f2 0x1e543ee89b90e7e 0x3d4078878709da)) (q (w 0x47412687710dd6 0x5f60898187026a 0x5f43938b210559 0x3841b5836f0486) (w 0x64c12c8755023a 0x5f633880a105ce 0x1f020c0c3110559 0x52c3ca84df0136))) (q (q (w 0x1efc0bf873f097e 0x4d418d80d71086 0x2d341018a068137 0x1d54050817d0136) (w 0x44c08e819304b2 0x32a04dc6710f42 0x67c393825b01ea 0x4ec39f81350302)) (q (w 0x4f43ca84ed0f0e 0xa1c16b40a18226 0x2d7c39340cb8396 0x20c4533863b106e) (w 0x1e542768787023a 0x44c09d873f027a 0x22c065826482fb 0x1c9c07a818f00f2))))))) (q (q (q (q (q (q (w 0x5f45a682a70046 0x13b441887870142 0x4ec09c87950e7e 0x19c404d86b7027a) (w 0x44c08e87730ee2 0x26c20087a08137 0x12340a689348137 0x27c418087270f7e)) (q (w 0x1efa050c77306de 0x13cc59f8469091a 0x49c3df40cb8f42 0x13b40264127926a) (w 0x13cc0658a990f0e 0x2841b48127097e 0x1e84153809b0d2a 0x1c9c00c87be809b))) (q (q (w 0x1343aa8017014e 0x6604d86950f42 0x114c0c7804b02a1 0x1e1c1a78a9901d2) (w 0x1e544a784ed0eaa 0x5b426284cb0d6e 0x1e8408981830d2a 0x13cc59f8710809b)) (q (w 0x1dc400c87c1009a 0x6604d87a10f56 0x3a4026c955031d 0x13b43c38a990143) (w 0x1e842e584c50f2a 0x26c3e081278d2a 0x26bc3aa41398032 0x24d455087bf06e6)))) (q (q (q (w 0x1c9c05380b682a3 0x12fc59f80cb0f7e 0x1a5400c813902a2 0x2ed43f340198136) (w 0x5c1b987270406 0x12fc4a540a7823a 0x2cfc1808487016f 0x362065c6950f42)) (q (w 0x39c3f389f105de 0x32c3df860b0e4e 0x4743b980a70eaa 0x645a6809b0d2a) (w 0x26c05386948197 0x17b2053c019169a 0x25fc13b872701ce 0x36608e87730686))) (q (q (w 0x36439f834f024d 0x4d408e818314ce 0x2d3404d86950226 0x1d5406587c10032) (w 0x2e1c2e54019814e 0x1f04022834f08e2 0x1a544d587550aaa 0x1bac0c380e911e6)) (q (w 0x1adc0a387ab0ee2 0x1e5427687870276 0x64511873f0296 0x1e840898773023a) (w 0xfe427d853c8137 0x190431a817b074a 0x22c3dc820f1362 0x26c0c7817700ee))))) (q (q (q (q (w 0x1e1c0a187710dd6 0x1cfc0a5879509da 0x1dcc08e80191446 0xadc3ff40198226) (w 0x29e1d7835c8137 0xeec23e82b50fa1 0xdac2db85b30486 0x384031881e8197)) (q (w 0x2c443a640638ffe 0x15143ab84bd097e 0x89458583b51632 0x3240f5803d0e92) (w 0x1d1c11886cb018a 0x31600b87ff00c6 0x11ec3ab8b191751 0x36600b874903d6))) (q (q (w 0x31406c881907a5 0xf411280e11616 0x1a0c3a380c903d6 0x18c11886cb01f2) (w 0x7ac13280170ffe 0x18c014826480c7 0x262014c1eb0ffe 0x98415b82250416)) (q (w 0x1bec0f580290c1a 0x5c37d8881002e 0x53c5348aa68053 0x1d1c0148221067e) (w 0xa600b86fb03d6 0x8e40df80f910fd 0x7ac5034063802e 0x3263ff80e1018b)))) (q (q (q (w 0x98400b86fb0052 0xa600b86fb03d6 0x3661a7891d0fd5 0x62089c0171671) (w 0x130c405411d945e 0xafc57141278982 0x9bc00b8011011a 0x288419f83731446)) (q (w 0x9dc4e58172811b 0xdcc1738011003a 0x1e40468343002e 0xcfc1148c1e811b) (w 0x99209cc25b0406 0x28840088139011a 0x19ca046c3731446 0x1fbc046415180fe))) (q (q (w 0x6220b6c3731446 0x3ac09c826500f2 0x741b987ef0d0e 0x4d400b816d0e32) (w 0x28cc4e680988273 0x2a741a141738682 0x1fbc34381730272 0x5c38c837305ce)) (q (w 0x2354138413982da 0x4e400b87190386 0x4e600b801d02da 0x5b61c6838914bd) (w 0x5ce42183a31541 0xdcc0b9820b1439 0x5cc110806682e7 0x2e8c033c0170272)))))) (q (q (q (q (q (w 0x44e03380270226 0x4e61bf838116a5 0x620b9c0270d19 0x15ec00c41778fca) (w 0x5f6008801882f7 0x620c0c40308a5 0x12444cf41838fda 0x7440ec8766833f)) (q (w 0x86c1d4850c835f 0x271a0dec3cf0a7a 0x1ca20e8c0790a02 0x1e240c780f505f6) (w 0x75603c815d09da 0x7ce04980910c85 0x13ca0eac1d51522 0x49c40586e90852))) (q (q (w 0x63401081490ba2 0x63c1ff83fd07f6 0x1bbc3d6877500f2 0x1eec0ea8797079e) (w 0x19cc0f980b103a2 0x112a010c7a302a6 0x21ba0a9c4c7027a 0xff401980f301de)) (q (w 0x1d1436484f30316 0x22c57d41d18e9e 0x13cc1fe80330262 0x74409a813b0e5a) (w 0x4c63a787450d92 0x7460458afb1869 0x25420eac11b0b4d 0xa431a80331462)))) (q (q (q (w 0x234c07787150bba 0x21404581d10316 0x1d3c3a286c9011e 0x74626884cd0e92) (w 0x242c09a812b0e59 0x15740e8818d101e 0x1a940a981310e92 0x4ae3a680110e92)) (q (w 0x288c02480270649 0xe3457685cf0ab2 0x622008c0111226 0x98403c81cb0fe6) (w 0x502024c20f04c6 0x167444e4131828a 0xc441b24141922a 0x6262ae82a282a7))) (q (q (w 0x620e8c28d0031 0x165c00c41f38522 0x7e62cd801883eb 0x620fec5790031) (w 0x1f8400c41ff89fe 0x8262ae85048407 0x1092108c5730031 0x164c00c42158aba)) (q (w 0x86e20d8018842f 0x6210ec41f0031 0x165400c4223852e 0x8a614c8018844f) (w 0x6211bc55d0a05 0x23c400c42419126 0x93e4868018848f 0x62128c9db0031))))) (q (q (q (q (w 0x274c00c425593b2 0x966574801884af 0x6212dcb030031 0x2dd400c425d8fb6) (w 0x9a64b0801884cf 0x62135cbeb0031 0x10c400c4271901a 0x9fe2ae898084eb)) (q (w 0x62143c4cf0031 0x1574181428d913a 0x8fe11f80188523 0x62149c55d12dd) (w 0x221400c429593ea 0xa662ae85f2852f 0x6214dc3790031 0x37c00c417582ea))) (q (q (w 0xa76275801881bf 0xf2a06dc0db0031 0xc3400c429f8aba 0xa8e18780188543) (w 0x62153c9290031 0x157405f405b80b6 0x162ae8004817f 0x620b1c55d02c5)) (q (w 0x23400c427984f2 0x1d603a8018811b 0x62154c3ef0031 0x4400c412b8256) (w 0x660a080188023 0xd0a0a0cbaf0cbd 0xab60e3823910d6 0x8cc15dcb310a71)))) (q (q (q (w 0xb0e17889fc857b 0x13ca166c2330e49 0x11a4276871d098e 0xd7a167c6a10e3e) (w 0x1c5c360872107fe 0x1a84167801d09a2 0x2ce411542cf88d2 0xb3c47042d98e46)) (q (w 0x13c27242cf8e3e 0x49c2e88149031a 0x3bc07984f30772 0x252a027c0b3132e) (w 0x2ce234837505ce 0x1caa16dc27703f9 0x4ba16ec7130fd6 0x8840bc41338266))) (q (q (w 0x15f416d42e58386 0xf8c49f887885b7 0x1c5c3908b1107fe 0x5f400e84a50e32) (w 0x147c39488010a96 0xff443c42e982fa 0x1c5c390880107fe 0xbee0be801d094a)) (q (w 0x86c17d88c7054d 0x10ac47742a7884e 0x1ca440082fb1622 0xe74294817d003a) (w 0x1c8c38c82a70a96 0x48a153c71f05d2 0x86c123828d0a9a 0x81c2a58521073a)))))))) (q (q (q (q (q (q (w 0xe9439181ff023a 0x7438c82a7073e 0x2bd42d8411d82fa 0x11a428f821b8e52) (w 0x11a416c801c848f 0x1c644ac84910a3e 0x154c123872a854f 0x86c49f84d485b3)) (q (w 0x1c5c39082d9054e 0xf8c167816b0e32 0xffc38f846909e6 0x5c216cc4a50e3e) (w 0x12fc16780b3032e 0x1cac153872909e6 0x11a438e871f11be 0x1f3412285b68167))) (q (q (w 0x1ca4059804f003a 0x1c84234871d054e 0x1c7c38c87170d82 0x1d4a059c4ed009f) (w 0x8ac29886c301c2 0x108439183c5015a 0x9c200865b05b2 0x1c7c234804f059e)) (q (w 0xa9c059849f003a 0x13c0c98170809f 0x1c7c16780b3093e 0x1cac2a9804f854e) (w 0x152c12381068167 0x1c8a0cbc0b3009e 0x65c392824711ca 0x13e027854b0166)))) (q (q (q (w 0x2b405580690355 0x2a940e4406984ca 0x2ea411282088167 0x7ac50e826504c2) (w 0xa60da8028832f 0x99411782091751 0x148c50e41b584c2 0x9160b68af6844b)) (q (w 0x91e08f887d0eb1 0x1f0a04fc4bf013d 0x47c39642a790e2 0x194255411f848e) (w 0x219429e42479076 0x6be0d782d4859f 0x6ba16cc83b0b95 0x1cdc169818b028e))) (q (q (w 0x1e6c3b1879d05ca 0x39c28f823d0e3e 0xb9c13783210d1a 0x6be1b980170e3e) (w 0x52c3578b6f0f19 0x1a34073818b0276 0x29d45a0848b057e 0x1c7c2aa83730e6e)) (q (w 0x8cc3c6426f802e 0x23414c84ed041e 0x155413787ef00ce 0xdcc00b879f0eca) (w 0x66c31b888280cf 0xadc421895702ba 0x288c5108b4102de 0xddc3b2802b0f1a))))) (q (q (q (q (w 0xdcc033820b0f4a 0x52c276878c8337 0x1ec073801d0316 0x22cc24581cb0d1a) (w 0x6bc00b871f1682 0x66c39b83730416 0x13b45e9801c80f7 0x19a41ab82d90e3e)) (q (w 0x20f44d581990d5e 0x1e940cd873700f6 0x5c0d7837700ce 0x924561406786e6) (w 0x5c53a826f02f2 0x1ee0338373035e 0x2320cdc20b1585 0xb940cd87ef087e))) (q (q (w 0xdcc033879d00f6 0x5c3cf8765035e 0x2f447f841480cf 0xe9411584570852) (w 0x63c0c5804b0116 0x2360aa817e80f7 0x71c1848b050615 0x83c5ef83fa817b)) (q (w 0xe141c0837f0a7a 0x5fc09c803482ff 0x224419888d682ff 0x19820cdc2ef16ba) (w 0x1de20d7c401129e 0x1cbc5ae834f0a92 0x1d140bf876d048a 0x13b43ad41af835e)))) (q (q (q (w 0x9be3ee890b0ebe 0x3543af89690119 0x64c2908619177e 0x994330823103da) (w 0x9bc03c807f00ee 0x6bc342837d0702 0x5fc3b685490ef2 0x354122872e81ab)) (q (w 0x3563b1817f0eda 0x30020bfc0f50bd1 0x1d6c276875f098e 0xe0c06a86a702fe) (w 0x2d4c37e40d58ec6 0x3561c0837f01aa 0x3540bfc7c50ed1 0x151c49e8aec81ab))) (q (q (w 0x2ed41fd41af8a9a 0x1c5c0f5838106fe 0x5fc09c86fd01aa 0xbfc0ae81aa81ab) (w 0x4e60f4897902da 0x5fe04281490319 0x9be06a80e315f9 0x62c0c781451299)) (q (w 0x1a0c0e9817f04de 0x3543a686c90e9e 0xba6488868c85b3 0x13ba0f1c1e3000d) (w 0x70c02c42fb82fa 0x2d5c025824a80b3 0x354469890b05ae 0x3841718b388497)))))) (q (q (q (w 0x6760ce85de85ff 0x28e44418b950131 0x78a181c343068a 0x7e414640bd817a) (w 0x3d403d40198032 0x35436487150ea2 0x64c01283de83c7 0x28e4132883503ee)) (q (w 0x45403c81350cda 0x3d40c7818b00f6 0x5f40e18027003a 0x87c371402581aa) (w 0xb720d1c1a30352 0xbca10fc7191446 0x87c17385bf044e 0x11a40d180250e32))) (q (q (w 0x78c0be8027003a 0xa6a012c17d003a 0x1934012826b0962 0x9601382fb00b2) (w 0x1d448580790165 0x5f4013801d0e0a 0x96234802500ea 0x19a203ac1650f05)) (q (w 0x59639b86af1236 0x5c32f834d00d5 0x197409d88d30cb6 0x13b40188abd0802) (w 0x6644be416582ca 0xd3409d806a8333 0x83c03b880e83c7 0x87e1a6813b0676)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,6863013050369096867955),(3,98967590600839),(6,98967590600843),(8,5132066197616287397210596090118258),(10,1058470170803470504),(11,1581239),(12,9150643533480057020530),(13,136351925371000),(14,14362787926),(15,30225580753343826241011726),(16,1116995523670302840),(17,7158160958848662446218),(18,616563659883116681634249392217),(19,1425561),(20,127006479409216),(21,8633945524040234934363),(23,1035927976699158551),(24,14362820694),(25,123314123386405015691821122),(26,1425454),(27,7158165463548002771082),(28,1035927975759634514),(29,2028458857761755621914343507148810),(30,532372856547274895651708911754),(31,995394484165582994),(34,15053106169082507100226),(36,788162374074195990),(38,5906292758),(39,119309226369078),(42,20771215915279992976898767254022496282),(43,53332421566489),(44,1058472368484507821),(45,8633918500243380732018),(48,7969808679346279465096),(49,41210814433556603670356409465697288326),(50,119859250954267),(51,128655813894240),(52,480373631651000939538245886094),(53,824194469963718682),(54,284756435575738605669514952710),(57,68725651284027),(58,1035945572240769113),(59,1392655),(61,34458186293667915295375382),(62,100065222516762),(64,102816284008621),(65,828762948831117480),(67,121510397894811),(68,544988887064780855),(70,8117553768722064375955),(75,66526292484121),(76,98968060395688),(77,8523229028602338467990),(78,9664462870),(79,995348850070446139),(80,5906292761),(82,8043645190834743615543),(83,16617317561419301641822431885672923142),(84,119859250954254),(86,788217905988903047),(89,98967791960206),(91,1139477232420061240),(92,6107512851),(93,9150449853955188408377),(94,1121499123834781831),(95,544749838977813500052443857011),(98,127005875363862),(99,1384470),(100,127005875388591),(101,20106601917390557391911910291672465442),(103,1053962169236144144),(104,74961924036126762446684310),(106,67),(108,9187451394952520015931),(109,134155587002482),(110,11476492379),(111,1017931176080744562),(118,6899906538517992513686),(129,1121499123834839179),(130,8634112156672665083962),(131,8634112154473641828406),(136,517946396431958042),(137,139102583791803),(138,180241),(139,990912328639266830),(140,139103657812141),(141,102816082665614),(142,1058466321170055222),(143,1135012671697158205),(144,1040432130579177622),(145,134702188298408),(146,1035927981263224985),(147,117269494288334069109948482),(148,8486322025257118056582),(149,105563586183232),(152,6107619347),(153,65288783350142316842188934),(156,71032730817071915745009831),(159,9866182799),(160,9150449851753615007760),(166,14832836802),(167,842273747176308886),(168,136349106503695),(169,873798944769253529),(171,842273747377692807),(176,16616688747295327807977961454347427846),(177,6863013050369298194547),(178,120409006768272),(179,15704219683),(180,12081004711),(182,129205704024239),(183,869290946894037145),(184,100065222598710),(185,11677728792),(186,16376160370),(187,9298276030114432434290),(188,1035927981598785704),(189,124258908258418),(190,1761394),(191,745483),(192,116004383023126),(193,1139547609016713330),(194,1135013219238117473),(196,837768498751094899),(200,120409073991819),(202,581890458266250536892253683846),(203,69823362113466082128101491),(204,136902150922385),(205,391848905669009433),(206,1012665177679242373201192566809),(207,76473745537560085748187317),(208,80273610948643),(209,15435751459),(210,1103511113872875695),(213,873790146729820294),(214,873792345753075846),(215,8670879542385613070506),(216,124804368777350),(218,8523359635190152740979),(221,14905419600110310195234),(222,17780513774476179119704304491853660170),(223,873793445264703622),(224,873797843311214726),(228,810744151738220686),(230,2332724718724998253256490438705158),(231,63229100089386),(232,100617462112370),(233,15052993577442152562713),(234,56524034363537195648860302),(235,56630755123255),(237,6789226076824715755687),(241,100609676501021),(243,102815948390415),(247,1135035763588563019),(248,8523413684433464967302),(249,102816485367922),(250,136905640812658),(251,1035927981128999046),(252,139104664068210),(254,134154512908402),(255,129208120270962),(257,7158178972145177116786),(260,15705333875),(264,124808731189362),(265,563016481593106523),(266,981901281160478835),(267,139104933027954),(268,1116999922320089143),(269,9150404784419314008118),(270,120410684416114),(271,4362559517),(273,102816619585650),(274,127005674037420),(276,100617327632498),(277,56630755123222),(281,7181393962),(282,837765199746654346),(283,15436898419),(284,1053944578930204810),(285,1053944579064422538),(287,1017933924591100018),(288,1017928977057505394),(290,15772115119),(291,9298140900133431894098),(293,34457595853724774448676870),(295,1121515066753458290),(296,1121520564580032626),(297,118209782292633),(298,559615093345517799776568885302),(299,102814673166450),(300,76171477238698530483658866),(301,842274297670066290),(302,102816619511922),(303,30225580753349874091950114),(307,138555109695602),(308,1121511768487010418),(309,139104932823154),(310,9150404801458388541468),(311,1841990940970115082),(312,1139547609419415666),(314,1058472919582457970),(316,8671010163816297185394),(319,842273197957398643),(321,11289668611578937106450),(322,6107389999),(323,1058472919582482546),(325,968375087236817043),(326,1099007517198532722),(327,1058465771280498856),(328,6863017558368448749683),(329,7785363769252576936051),(330,107214867447922),(331,842273747041992818),(332,842274847359058035),(333,1139547610090717298),(334,102816619380850),(335,9187460449436949430387),(336,56524034345510701504708722),(337,842273745766760562),(338,12953264273),(339,1135043459901522009),(340,824258247879999602),(342,76473192157743226671022218),(343,1058448728716075162),(344,68727597850680),(345,129205167054990),(349,8486484121854260494378),(350,1035947768781037610),(353,4464630015532946874406),(355,824242854582894678),(356,1121502422638125198),(357,4243192539750297198647),(358,1053942374470172714),(359,6457108101408993591370),(364,105563317559360),(365,115456573587507),(370,1035930730847658157),(372,83569326612506),(373,9187442420744721891414),(374,65288783350142316842197135),(377,136903426326701),(378,981883686357368922),(381,1785970),(383,963871486468358167),(385,7158178969948167291014),(386,8633913996644156039340),(389,102816686727334),(398,102816619585687),(399,102265051111446),(403,66496823744058005826723980),(407,2434136767347830231678982132613144),(409,12416131160),(410,2028481147634597923318648470061062),(419,986391134678147211),(424,14351864157160289263626),(426,873799495061987494),(428,91812375379982),(430,123314123386405014953541657),(433,517946396431925270),(435,1121515066753458342),(440,14351864159359312551942),(445,106115221397649),(455,14794739153262386675778),(459,121510666248348),(464,2028456387322249135360833805762570),(467,517972787932577842),(473,1053968764360220768),(475,126457260597382),(478,9298212975316300472413),(479,4243233072144527474714),(481,7416487435122425118868),(493,14631395466),(501,94012204007450),(505,1134992877668802648),(515,1135009369000992782),(518,100617461899411),(520,91816939315303),(522,12470512453668838203410),(528,788216256721461387),(534,981886983817371675),(542,842269349196734603),(544,1058470171877269679),(545,1040455772025577647),(546,1139531664017686696),(571,7158165463545855164550),(577,842272097640358027),(580,981884784526180375),(582,1139547609419407541),(588,117660294799507),(589,1121522763267694762),(590,11677655065),(592,106114214731921),(618,2515266406971510306941989988876316),(619,1139532216458084546),(627,76473745560083579966652502),(637,194621209362531),(638,8670843511938991063182),(649,981890832175677456),(650,50031470288921),(666,1116976276981891161),(671,1121530462130856089),(673,752164366870962263),(683,128655344132135),(692,5838856217),(704,1134990677303287855),(705,66528171458613),(712,11208024134),(723,6899906536868456636566),(724,9298276004824792498290),(740,9298122867041077305433),(742,1121498023584948377),(744,14351864145614343323654),(746,14499438098204019736582),(749,14942159955973048975366),(750,15089733908562725388294),(752,1139547609419391129),(755,986391135013634205),(757,247603725700719154157431570448),(762,102816082608267),(770,119859250954262),(771,98967590600871),(773,1121502972125503657),(774,127005942538415),(778,981886983817895994),(779,307039356319764441215623823388),(785,80273610948709),(786,15052993570294320398402),(787,14462706768234112671750),(790,63229100089431),(791,3187027),(793,1035908187906162790),(795,127005338247303),(798,702641815480746012),(801,1116972981198831736),(803,58830382391325),(805,1053922586415644778),(806,15705358563),(811,409875400350056518),(812,1058472921260318895),(829,684627416971264024),(847,7896044216647773003834),(862,8670987639222433071242),(865,819735405792378934),(867,837749804301860922),(870,7895909108658951888924),(874,963869287847886934),(876,981864992377716826),(878,80273610948704),(884,58830046847058),(890,1135006073687965820),(891,3691372569),(895,15089828501748160110606),(897,106114214764697),(898,1121496374854385718),(900,539779337260333621221463228444),(903,8670960626972128403595),(921,963872582959571002),(996,6107389974),(998,977399330331181209),(999,58639802166859630468505734),(1001,129205167079599),(1002,12080996520),(1003,1139531665427153077),(1004,828762948495417479),(1006,6107389966),(1009,544971292731129894),(1011,3691192334),(1016,963850593868234838),(1018,100616656593031),(1019,1134987379708313724),(1020,127005875364010),(1021,963839045841649750),(1023,1040432131183337622),(1024,1117010367546597430),(1025,1121530462063755417),(1027,1116998272918749241),(1028,1121496924475826326),(1029,14315123807345938333762),(1034,129205167055014),(1037,138555176222822),(1043,15503745190),(1046,116560246309013),(1048,102816082436235),(1049,100617059377294),(1051,842274297670213779),(1057,102816753819802),(1060,544998782736703544),(1065,8523413693229423755432),(1068,7158178974346951868550),(1073,66524816007216),(1076,1116999922856960055),(1078,1139477232688496696),(1080,1135024762164027481),(1087,1116998273120706712),(1093,136905573990569),(1096,5838684185),(1099,563016481593032760),(1101,247615514018863101733507317766),(1107,66526359592985),(1110,134702725243050),(1113,1053944579131539622),(1114,385050),(1116,106113409359929),(1117,129206844981442),(1120,3288653839),(1121,68727262158939),(1122,1117010367815032890),(1124,116010826260627),(1126,48384350666807),(1129,5838921754),(1132,14831853656),(1134,68725987016733),(1135,68725987041368),(1137,6913015895),(1140,213009),(1141,100617059377291),(1143,56630755123282),(1145,15089828501748159987722),(1150,129204361502859),(1157,5838921742),(1159,517970588104065111),(1168,247725470584586255),(1174,292766415130648598),(1175,68727597850712),(1177,7181451355),(1178,139104932823221),(1179,1139532215182966941),(1181,63229100089435),(1182,100617059385513),(1191,12953297041),(1192,102158438020457321854566470),(1194,48384350273551),(1196,1121515617918664857),(1204,995415927595483293),(1205,1139547609755246786),(1209,7158178974345274146950),(1210,55616380669045303061651592),(1211,63227757641747),(1212,1058470171944280203),(1215,7158178974346683564166),(1217,842273746773524627),(1219,65288783368158364753363089),(1221,102816619602074),(1230,517972787932651562),(1235,102816082509963),(1236,68725651234845),(1237,12953297049),(1240,15089733922307694616582),(1242,68725651284021),(1244,14942272563556993163270),(1245,35738087759897),(1246,122105197422654854925770786),(1247,819754099772031030),(1250,96218408689799),(1251,129205167055002),(1253,5838675982),(1262,127005338452137),(1264,6107144206),(1266,15436669062),(1270,1040432681274695830),(1271,7158124910807975280774),(1281,139097885458448),(1283,11745411094),(1286,139104597270739),(1287,385046),(1289,96218677125259),(1292,50583642456123),(1294,98967791960232),(1297,106665178685613),(1299,824256600088977543),(1305,101716571013289),(1308,102816082665626),(1314,833266548525547670),(1315,3691192337),(1316,13355270158),(1317,968374537145409671),(1320,136349106503777),(1327,1058470170803527855),(1330,127008761045127),(1331,96218610016391),(1336,11745468582),(1345,129208120148162),(1346,517972787932479526),(1347,136902150955161),(1348,136353804386393),(1350,139100301942952),(1355,1053925882802675799),(1357,11745411211),(1360,139102986379445),(1364,9187582042779671871669),(1371,13356155047),(1373,138548129792097),(1375,128655344132262),(1377,9298276034515498795176),(1379,6912925734),(1380,11745214503),(1381,11744370703),(1383,126453501706337),(1385,1135033558256771143),(1395,968375087236792473),(1398,124806650757288),(1399,842273747646120104),(1401,517964540790104090),(1407,106115221364881),(1408,8670811983992216232071),(1415,8080547705428576125083),(1422,810742502202212376),(1424,824254950418882710),(1430,119857236893723),(1435,8486322025257118032006),(1436,117659959230487),(1437,66526963793945),(1440,98967590600800),(1441,8633913992245572591751),(1445,1035926881885814886),(1451,47832514355238),(1456,7932973744041330139274),(1457,1103488573884522677),(1459,1269807),(1460,120402966142999),(1465,12550774938),(1468,127005875364013),(1472,122408351372412926619615298),(1474,11476492362),(1475,123315045737123898500644930),(1480,6863017558368784269427),(1482,102816485163155),(1484,1139547611365654701),(1489,1425430),(1491,129207784300683),(1505,1121525514395730073),(1506,126456052441258),(1512,102815948292142),(1521,222849156487367541195838472207),(1527,102816418168986),(1532,9298275991628773335127),(1535,1121499123834839212),(1540,11745435663),(1549,66524816048183),(1566,8121000024),(1570,9187451429043555442842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e0bf8351024d 0xb7606a84f307fe 0x1ba41ff84291015 0xff40bf835109e2) (w 0x1e7422087b105ba 0x5f40138791046e 0x1c8c017801d09da 0xb7606a87a70dc6)) (q (w 0xc3618982070615 0xfec2ea83ff0c4d 0x3c606a818f01e2 0xc3e0a481451216) (w 0x216218bc0d50741 0x80c1a143198206 0x2bc02089688407 0x1060378193017e))) (q (q (w 0x51c045833512a9 0x2be06a818b031e 0x176a05fc0d5044d 0x3542ee422781aa) (w 0xca606a88f2864b 0xe3a19ac0d509a9 0x354405433781aa 0xd0606a86248673)) (q (w 0x17521a6c0d50ba1 0x3544dc435181aa 0xd5e06a89b086a7 0x2e1a1afc0d51701) (w 0x3541b8436581aa 0xdc606a86fe86d3 0x7a1bac0d517c5 0x3541ae401f81aa)))) (q (q (q (w 0xee06a803a86bb 0xcba12fc0d504bd 0x354019432f81aa 0x11606a80448067) (w 0x5820e9c0d503a5 0x354000416181aa 0x15606a80548003 0x6f2065c0d50195)) (q (w 0x35409341bd81aa 0x29e06a80a6824f 0x9aa03dc0d500f5 0xb6c16940d591b2) (w 0x5f406f426b8b6a 0x5f60b5842c81bf 0x22ca014c0170051 0x87c35d42db9686))) (q (q (w 0x23ba1bbc0170eb2 0x13cc1ff83fd0c2e 0x1294438837702d6 0x13b401887a50f5e) (w 0x10404c416b865a 0x1fdc01b80230452 0x1dec55d852b0842 0xc5401387d90f4a)) (q (w 0xde6074822a86ef 0x1aec1bb86990b92 0x1e9400b8759043e 0xdde19684ed0062) (w 0x206a04bc0970f85 0xddc3db437d8456 0x6ac081834686ef 0xc543ec830b106e))))) (q (q (q (q (w 0x142c40d4103804e 0x40c3a1837706ff 0x50c05741038ef6 0x1bcc3d7818b015f) (w 0x1e2c39580f50f4a 0x16021bbc74309da 0xe063c58035004e 0x1e2c07a85c906f9)) (q (w 0xe16117849a8707 0x7340e583cd059d 0x2a1403c80850116 0x1ef40c7845709ee) (w 0x6640eb8025070a 0x1edc56984010cea 0x3d41ff86f30f5e 0xe041c1837f0e56))) (q (q (w 0x1e2c252872b06ee 0xdf20ccc7a509da 0x1a642e4878b01d2 0x1e9427681990206) (w 0x25e04b86988207 0x1e2a0ccc78b004e 0x25e00b8759012e 0xb843a18a2315dd)) (q (w 0x1f0c3bd82e702d6 0x66404b8b210f6e 0x13b408180170eb2 0x3e44188476859f) (w 0x5ac16787d90e86 0x1dec55d85b705ce 0x1d640cc80970f86 0x1e9408182a7002e)))) (q (q (q (w 0x1fda0b5c4ed0f6e 0xb3e07c80fd1536 0x7ac167833313d9 0x1d640cc809702d6) (w 0x40c15387c3002e 0x2243c5409789da 0x25c39587a509da 0x1e92044c1030f86)) (q (w 0xbdc2db416b830a 0x2243ac816b0d32 0x13b408182a70f86 0x342044c0970e56) (w 0x70c0e387430446 0x25c07e82a2812f 0x193400b887f0e86 0x281a04bc74304b2))) (q (q (w 0x88c06440d181c2 0x96404b805b0c9a 0x2d9c14e405b8e86 0xd2064c743012f) (w 0x1d0c11180c90fa6 0xa8c170405b80b6 0xd2064c22304b6 0x20437a4097812e)) (q (w 0x32402d83090626 0x16e04b8223065a 0x20609380850699 0x5204bc1ff02ed) (w 0x8bc0f840c995da 0x49e14a81ac8207 0xc4276814b0db1 0x83c08882d701ea)))))) (q (q (q (q (q (w 0x14740e586c704fa 0x5ae0d881ad070e 0x1c6422186bd0475 0xe241c381b102d6) (w 0xa1c11a416b835a 0x5ac09384430476 0x6b41c483870362 0x23c1ac8826824f)) (q (w 0x6c41c38443006a 0x16da0b5c1ad041e 0x1fc4089847310d2 0x5de36e877709da) (w 0x192c0bb80dd0db1 0x1b0c0d6851f0a92 0x5a206ec12702d6 0xe1c0f8851d0442))) (q (q (w 0x147c173821882d3 0x14743f881cb16ae 0x6b41c381b109da 0xac20bbc16b0d86) (w 0xac28f877710d2 0x5a40f881b101be 0x6b41c381b10206 0x1b640b586c3024e)) (q (w 0xae06e87f702ee 0x22d40e9814904dd 0x1fc427686d9141e 0x1b74013867b1396) (w 0x23c01a86230342 0x11ac44d40dd806a 0x1024098865708e2 0x3da081c3a5121e)))) (q (q (q (w 0x17943b2810303a6 0xcf41408351064a 0x1b1c0a587c90222 0x83c4ce876f045e) (w 0x3740d686230342 0xbec36c802b0c66 0xdb207bc08b010a 0x5ea02ac36100aa)) (q (w 0x83c25e833f039e 0x14ea081c3890716 0x5b4325820f07ea 0xcf2098c1ad01ba) (w 0x5ec03d8277030e 0x20cc40485308293 0x1c6407082770d0e 0x234c0c5833d1122))) (q (q (w 0x3740d68391041e 0xca0b4c02b0d8e 0x5a40c3822b07fa 0x6840a48977064a) (w 0x1e41c581b10c46 0x3dc042808b094a 0x4c4363820f035a 0x4c60158633074a)) (q (w 0x3dc09884ed0fe1 0x8e207bc1ad0eca 0x1d1a098c5490aaa 0x45a039c073129e) (w 0x1cc31e4117897e 0x100433181171352 0x4c43fb83890716 0x6b436e86c701ee))))) (q (q (q (q (w 0x5b41c9855a80e7 0x1fc41b88032822f 0x3841fe846908ce 0x137c31e818f09e6) (w 0x68408b8103097e 0xe1c1c581b10c46 0x5b4325822101ee 0x18cc0d680dd00e6)) (q (w 0xce0d687650056 0xbea039c3a507f5 0xf3c107853d09ee 0x5b4325802b0c66) (w 0xcc36c80dd035a 0x1b1c07b87dc8057 0xae01986d90056 0xf601e8a4b0026))) (q (q (w 0x37649a84e3033d 0x110201ec2b70079 0x8dc22040f78cb2 0x2d8417641038a46) (w 0x26e04d89ec822f 0x120a098c9370fad 0xc940e941499316 0x38c360872102d3)) (q (w 0x5fc50786f701ca 0x22c0a2832481c7 0x74c137818f0316 0x5ae0bf86c10e42) (w 0xdec335865502d1 0x62c04582d9028a 0x39c52387e705de 0xb9c085817f02d6)))) (q (q (q (w 0x45428980a482ef 0x42c0bb84890e3a 0x1e41648796822b 0x181417b80a5006a) (w 0x122438e8a0f031e 0x5140b440a58216 0x62c04586b10d36 0x5ac07387e70a2a)) (q (w 0x29608a80a502fe 0x39c3f38acb05a9 0x38e071816b006a 0x63c16a8acb0069) (w 0x38c244871d141e 0x43a052c10b014a 0x5842f1820101a6 0x5f44dd814306d2))) (q (q (w 0x90c0f4897f0e6a 0xdbc1b58a0708fe 0x1b5c3c787610076 0x34e09a80170e96) (w 0x172c022848506c9 0xdd406e834b0f32 0xc943c787610d5a 0x22c27686d7010a)) (q (w 0x38c4d3817c81c7 0x8f4041828b0356 0x1e3c3b082270376 0x1e441981350dae) (w 0x1e5c17e82f905ce 0x21404580d30602 0x5c3a5818b031e 0x294507803503d2))))))) (q (q (q (q (q (q (w 0x52439a40e389da 0x4dc0a181ab0d5a 0x1d840f480e30162 0x1e4419818b026a) (w 0x2945078035031e 0x117c1b340e389da 0x38c18582e31722 0x34c17383010f2e)) (q (w 0x62c01a80850116 0x5c3a58a0f031e 0x34e27682fb014a 0x1c22071ca4505c5) (w 0x2cec1ff884907fa 0x14d439a817d069e 0xc24421836b0f2e 0x5c3a5810b05ce))) (q (q (w 0xff419a40e7826a 0x2cec1ff88971092 0x42c3cb85350602 0x1143cc410f8f1e) (w 0x43c2df80dd08d2 0x1cd4032817d06ae 0x39c17082890246 0x1e3c3b081c5038e)) (q (w 0x29400b874b0dae 0x39407084ed05f6 0x2dcc05e40dd81a6 0x11c0a3873512e6) (w 0x1d840858535014e 0x4d407286d70f1e 0x1cd41ab8044808f 0xbd42aa8b730f32)))) (q (q (q (w 0x11c45387970a56 0x1e3c09a80dd07fa 0x29400b874b0dae 0x11e06980e509da) (w 0x2f610782bb0f25 0x994131854903d6 0x1163c780450f32 0x9bc02283fd014d)) (q (w 0x22d403c8085006a 0x34c0728047031a 0xbec052878f0dae 0x5141a6404589da) (w 0x9bc0c7818b0116 0x1534147404782fe 0x15f444585bf0612 0x6a437781670ace))) (q (q (w 0x74c19c8047034e 0x11fc243846907fa 0x22c00040a7890a 0x34e0bf818f0f92) (w 0x52c14288e904e5 0xd34000836f0c06 0x103c06980e5021a 0x6e436f85670aca)) (q (w 0x142428381b70366 0x60bf82c5014e 0x1e9c0c683f70a19 0x15943d6851f094e) (w 0x29e2848507187a 0x11c0b385490de5 0xffc05381d30672 0x446f84f30982))))) (q (q (q (q (w 0x5c02283fd05b2 0x42c27682fb014a 0x634045806c8003 0xbe4155836a808b) (w 0x262c58e40478506 0x109c09a868105e6 0xcbc295804501b2 0x131446f83ff08d2)) (q (w 0x1a3c00b86830b5a 0x1b61fe86870cf2 0x1a2c2a4893b0d25 0x1a4403680a58d32) (w 0x232414f406d8d16 0x1f6424a89e508ce 0x1b40138101062a 0x13b417d84490a3e))) (q (q (w 0xfac082406d8002 0x75413188fd00ca 0x4bc02180a30326 0x11dc1cc843b025a) (w 0x100c464856b042a 0x622021c7d90716 0x20b415c84770906 0xedc1cc83c30182)) (q (w 0x9dc0218467070e 0x13b417d8ae70fb2 0x10e1298101004e 0x992051c7cf0b4d) (w 0x9c4f281e9005a 0x145118006805b 0xbec1298101004e 0x52c396400589da)))) (q (q (q (w 0x6f439e40078e96 0x5fc0a5873b020a 0x1e4c19883a6814f 0xdac05387910e6a) (w 0x63c0c680b5000e 0x1c3ea8076800f 0x181c11e8403049a 0x5c01382fb0526)) (q (w 0x545d383da800f 0xe2c00280a3000e 0xb9c183802d08ce 0x13b417d82370086) (w 0x161298101004e 0x94c3ff8b790131 0x1401381010136 0x2642a68208800b))) (q (q (w 0x14c43ff809b0886 0x94c002845d0926 0x13b417d80270202 0x237c052400580da) (w 0x292003c6910d16 0x1a4434586970426 0x2a6c01e832a805b 0x7ac30685230ff2)) (q (w 0x5c27682fb005a 0xb6000806d000a 0x2dcc58e8207029d 0x38409a86811316) (w 0xd450788b5050a 0x13b4002868b005a 0x7ec06540058002 0x218c1a1827705a2)))))) (q (q (q (q (q (w 0x16142e2402d85e2 0x1c052832f09e2 0xff4347851f0d22 0x1a0c016869707fe) (w 0x4f43408677129e 0x19e434781350296 0x1944345867f07fa 0x2fc02240078802)) (q (w 0x1a3c1ff80070316 0x1e345867f0cf2 0xf613e892104bd 0x200c395857d1185) (w 0x1c74382831b0bc2 0x10e27682fb009e 0x27742908131137d 0x191c10786a1178a))) (q (q (w 0x1cac2a48725059a 0x1c6402187290426 0x400380270e3a 0x1422484ed05f6) (w 0x1dc3ee87128087 0x10c0e3824904fe 0x13b417d80050e3a 0x84c2a681ee8087)) (q (w 0x1b143a0830f0aaa 0x1dc28587dd031a 0x70c124827f024a 0x8940134045838e) (w 0x1ac401686a4809f 0x25d435186b90d36 0x82c2508a670056 0x40c32e406d841a)))) (q (q (q (w 0x63409a806d019e 0x38410789e10fba 0x31c5e2807900ba 0x287420083fd0166) (w 0x13e0228027009e 0x85406683970559 0x2b0c03084670326 0x8dc418844116c2)) (q (w 0x7140bc84ed05f6 0x9c1e283990722 0x91c550812e80db 0x100c10a80c3072e) (w 0xbec03084670326 0x2d82030c39909da 0x1b403080ff166e 0xe441e283c1078e))) (q (q (w 0x9c0e281790a62 0x1cc40c9806880c3 0x63c3e4831f00f2 0x1c01380e101f6) (w 0xbec2248001000a 0x244034406d89da 0x1d02034c1930382 0x2463ee84070426)) (q (w 0x2a0c3e6841908cd 0x2ac11c8ab700e2 0x24403c807704ca 0x64c09880690016) (w 0x13c03086370a42 0x1c0138043008a 0x13b417d8001000a 0x1852034c06d0892))))) (q (q (q (q (w 0x1dc256820f0222 0x19603280a907ea 0x1cc43bb81cb0585 0x26ac03488270e8e) (w 0x114027806100ca 0xbec00080070086 0x1a6002844909da 0xf3c03b80b901e1)) (q (w 0x5fc009876f0056 0x4d45ca407182ce 0x13ca051c18d0123 0x1ea4040833908fa) (w 0xd3410782330f76 0x2c4051808b00ee 0x20c40b380710382 0x142c31b806901ee))) (q (q (w 0xff41ff802700c2 0x10c027804502fe 0x142248001000e 0x19b2022c4ed05f6) (w 0x194c27b81310a42 0x280c1e786470a6e 0x198c33982130cea 0x10c0278401008a)) (q (w 0x142248001000e 0x33a022c4ed05f6 0x192027c6631176 0x13c160806d130e) (w 0x1f5418d88030b46 0x2f1410784950a56 0x1400380270a3e 0x11429484490002)))) (q (q (q (w 0x13b420082fb0086 0x1ef41de85c4809f 0x200c2be804f0882 0x1f5415e831b0bc2) (w 0x147c11b8bc5041e 0x11424a80270a56 0xbec0008005000e 0x2f2022c44909da)) (q (w 0x13e11b8bc50882 0x210c0168aff0e95 0x1b5c3c78b73044a 0xb6333851f0f2e) (w 0x6341fa8b8500ed 0x3dc3c9802d026a 0xb620083fd009e 0x634088820f00ed))) (q (q (w 0xd2c0fd85ea809f 0x306c43187e30692 0x2a6c06b811680c3 0x1f5412485cd04ca) (w 0x14ac28f8bc503ee 0x1840568797092a 0x2cb44d581930e96 0xb439a827d009e)) (q (w 0x1d843c786d70cce 0x9342008043008a 0x40028007004e 0x627682fb0892) (w 0x1e7a002c14b009d 0x1e9419e83bf0a92 0x1ac03b834f041e 0x5c3a6814b0fba)))))))) (q (q (q (q (q (q (q (w 0xbec3c680050e3e 0x439b800109da 0x159c2a483b2800b 0xdac1ad82b50f4a) (w 0x183c4de804705f2 0x147c0c780e506a6 0xbec12680270d1a 0x14196879b0db6)) (q (w 0x51400b874d058a 0x1e27680010f1a 0xd43058a231681 0x44c58765000e) (w 0x1e002818d026a 0xd52016ca391681 0x1d9401681dd0416 0x160c4de40439316))) (q (q (w 0x1a3418080e506a6 0x63c0218035004e 0x63409a80070f46 0x1e343cd86db05f6) (w 0x5c3a6800509da 0x1b6c00f40078002 0x400b874d0f36 0x1e8c180836e803f)) (q (w 0xb4129860b0d1a 0x4d44c5801f006a 0x5c3a680050eca 0x1e0c680070002) (w 0x7ac1e783b30a79 0x83c11782650f3e 0x1e40478077006a 0x43c682fb000e)))) (q (q (q (w 0x201a003c00509da 0x1e7c1df82d10a3e 0x24438f878d041e 0x18dc0f086dd1682) (w 0x1e7c1e7853d0766 0x88411681cb00ce 0x9941598669041e 0x1e3403c807f00ee)) (q (w 0x7840f68302803f 0x14741e78a48805b 0xb440a82090f3e 0xecc499402d8eca) (w 0xb411b84410f3e 0xd400f818d026a 0x1bdc0b9401f8f1a 0x1c38f801f049a))) (q (q (w 0x1400084ed05f6 0xafc15b81fc8003 0x1e0458356800b 0x7e02880530a79) (w 0x1d3438f892d0e6d 0x2a243438b98805b 0x1a3400085c90002 0x42958a888087)) (q (w 0x2a242d08043163a 0x10e34680010b92 0x434484091431 0x1a7c4218bee808b) (w 0x1a345798135008a 0x2a24021888b0b7e 0x4344868b08d2 0x173c25f868712d6))))) (q (q (q (q (w 0x2a2434685c90086 0x27c2e740458002 0x1a0434685c90086 0x972023c0010d12) (w 0x9a2027c3090faa 0x13c0088843010e 0x1a2a008c0db0002 0x173c0228011008e)) (q (w 0x10c23485bf1116 0x4544868d0b92 0x149408c80988023 0x12c426b8183000a) (w 0x173c02280db0022 0x172402185bf1116 0x1a1c0008a8908d2 0x427740058d1a))) (q (q (w 0x10e4218c448023 0xd940a380070651 0x1a0c1a780d900d6 0x1a2433c868f002e) (w 0x2bc46940078002 0x1a3c003867f1672 0x1e00086890cf2 0x1161848b630b7d)) (q (w 0x153403a862d152d 0x1142958b1d0a3e 0x11c400280070d3e 0x2a24343868d0d12) (w 0xd02023c4690002 0x31c58e404f87fa 0x4d401a8a390086 0x19fc59c88d3141e)))) (q (q (q (w 0x11a4003869f008e 0x1a2434684711512 0x362003c0050002 0x11a400b868309e2) (w 0x454480050d1a 0xd5c02740478d02 0x2ce40c5818f0116 0x19e43478681008e)) (q (w 0x1a24346847108d6 0x15436640478002 0x41a1813502b6 0x1a3c00b86830446) (w 0x44002868d0cf2 0x16fa002c047000e 0x9a40fa84b91086 0x2c745118ba2809f))) (q (q (w 0x13c0028b390d0e 0x2a240088007008e 0x2a2429584690002 0x11400e40058002) (w 0x1e000875d0062 0x1c36a85550b91 0x11d400e8031061a 0x11a40008a89000a)) (q (w 0x5740af81be808f 0xd2028c3190686 0xff40ab835d033a 0x1e043698031136a) (w 0x11d400e80170e92 0x11c02884f1047a 0x1c18686d50022 0x11d400e80310eba)))))) (q (q (q (q (q (w 0x140008a8908d2 0x2d041248076800f 0xf8c06c4047891a 0xc941a080470112) (w 0x63c0a381430116 0x2a2423487370316 0x11bc23c879b0db6 0x1407480170e9a)) (q (w 0x79a023c0010efe 0x14401a818f03d2 0x11c0228b41141e 0x2a24234801101d2) (w 0x1c3bf8765000a 0x22e43a640458002 0xf4169809d0d5e 0xba40c7827d0276))) (q (q (w 0x3ac3cd86db0e6e 0x2d02028c0010efe 0xd409a8a390086 0x3ac0288a0f05d2) (w 0x2a2423480450e3e 0x4003877f000a 0x11407480c6808b 0x1400080070efe)) (q (w 0x11c028c2fb008b 0x253c3a64047800e 0x1fc35786690336 0x3a4174818f0276) (w 0x15639b80010efe 0x15438f80c7008d 0x1c3bf800501d2 0x4d45e840478002)))) (q (q (q (w 0x2d0402ac18b141e 0x1c3bf800501d2 0x1440228047009e 0x31c23480011512) (w 0x1c3bf800501d2 0x4d402140058002 0xc0405b878a800f 0x1df43a488df09e6)) (q (w 0x11600087890efe 0xc0444b886d0f15 0x43c4877f0e92 0x11e00280a1002e) (w 0x74027cb390099 0x11e0008005008e 0x11600b80050089 0x1e5c3a583010075))) (q (q (w 0x15c02586d70f1e 0x14074818f0316 0x1ed201dc045002e 0x21fc459404580f6) (w 0x1ed400b81eb0c1a 0x1e2400280e90456 0x15245d1804b8002 0x146000878901d2)) (q (w 0x18342d481d1012d 0xd402585230a9a 0x14411587b50ad2 0x1e240748047000a) (w 0x7ac13240358002 0x56c14e404b8042 0x1ed4025849c80a3 0x1e2407480350456))))) (q (q (q (q (w 0x21b201ac0050002 0x144355404b800a 0x14025808911ba 0x5c3a483010076) (w 0x11c0008031006a 0x16d42e1836a808f 0x146180804b89e6 0x22202bc3790ea1)) (q (w 0x14180805110da 0x144014805680a3 0x5c0028035008e 0x1445340298076) (w 0x5c014874d0f46 0xd60c0826a8053 0x7401dc0050099 0xa601480011672))) (q (q (w 0xa4000803b0d11 0x1a5c002892e808f 0x5202bc02900a3 0x7fc0f2828d096e) (w 0x545638690802b 0x72c0e885b10afa 0x1417382ff05c2 0x22402b86890d2e)) (q (w 0xa407080011672 0x11c2a480890096 0x1a5c00280110d1a 0x13a00ac0290d06) (w 0xa40008689002e 0x111200ac015000a 0xb8c1708555040e 0x38459c82e7097e)))) (q (q (q (w 0x14026886d09e6 0x1a3400086890d2e 0x14434c40478052 0x632025c029008e) (w 0xfdc18b84fb003e 0x1344a880ef074a 0xd7c19b863f0c62 0x13cc1fe83ff0996)) (q (w 0x19e4347800511be 0x12c34980010d12 0x5401480470d32 0x7e4608b56802b) (w 0x5601480150d19 0x139a014c8dd0d55 0x149c2798055097e 0x1dfc0188015000a))) (q (q (w 0xfdc54240478002 0x72c2a48785031e 0x542aa82eb0616 0x43c18031003a) (w 0x2ffc1704047808e 0x7400a855505d6 0x11c00080e10062 0x1e2c00287fa808f)) (q (w 0x14ac2f3404b8002 0x1df43bf88dd0d56 0xc4023878b0096 0x540028001003a) (w 0xa72023c0050142 0x88c00a81830972 0x12e000801d0062 0x16c1a1815b0051))))))) (q (q (q (q (q (q (w 0x14008877f0096 0x400e80310446 0x3a401d4029808e 0x76c18540298052) (w 0x5400280d48077 0x25443178338808f 0x13cc1f184cb07fe 0x5628f80148097)) (q (w 0x2140c6805300e5 0xf8c1ff88ef039a 0x13e11584f301e6 0x1a3c00280150d22) (w 0x1a3400086890cf2 0x14e17d80518052 0x14023804b0d31 0x1294028868d0d1e))) (q (q (w 0x1a2400a8691074a 0x1601480530002 0x7401881eb0369 0x26c0cb40158002) (w 0x9c06280e10242 0x6aa014c001000a 0x9940e481ed172a 0x1e451c87770a46)) (q (w 0xf446289a7026a 0x11cc3d686ef0eae 0x234c09a890b01ea 0x400a80291002) (w 0xdba023c005004e 0x242c403874d003e 0xa44008047003f 0x140138001002a)))) (q (q (q (w 0x15543eb89be808f 0x148c10d80890a42 0x13cc07a84bf0e32 0x401484ef009a) (w 0x7e00f871e80a3 0x54023802900a2 0x72200ac005004e 0x52014c0431472)) (q (w 0xb1c07640158a3e 0x7400280010062 0x12ec4e340438002 0x3e4590404794be) (w 0x1401189ef09fa 0xe24019854680a3 0x25402880138026 0x1464bc800502c6))) (q (q (w 0x14e4008721009d 0x68c0c7890b005e 0x15e239804c80ab 0x1540c3805b82a2) (w 0x1b14027406180fa 0x1963a087330e72 0x25e42a680430e76 0x9c11b800109de)) (q (w 0x2c3c4e34069800a 0x1cda035c22f02da 0x54c50e406980d2 0x4c036c0050046) (w 0x1c64bc800502c6 0x1c8a039c0f506c5 0x68c0e5807300a6 0x9c02a807904ca))))) (q (q (q (q (w 0x14e00a8001000a 0x1c403489790086 0x4277854d00d6 0x140138015046e) (w 0x10c0358071003e 0x427789790a9a 0x140138015046e 0x12ec580819480ab)) (q (w 0x153452f813901da 0x1c44bc800502da 0x14a455440698a9a 0x8dc023406b8b7e) (w 0x146034805080e3 0x1c8c017803d1215 0x1a60d187510f4e 0x49450e85cd00d5))) (q (q (w 0x14013852b12b2 0x26004801280d7 0x152c038805100d5 0x25e400480550a9a) (w 0x42778005004e 0x1b2009c015046e 0xc4414840518eee 0x10843364055800a)) (q (w 0x78c20080230d66 0x1dac3a8873b1696 0xc2011c005004e 0x1084528406580ca) (w 0x6e00280510036 0x6c2398c3d009d 0x8c00080310346 0x54002802700aa)))) (q (q (q (w 0x1acc2108ace8037 0x1d4439d863303c6 0x16441b34023800a 0x3842c880e280a3) (w 0xe940288469009a 0xc54041840d0046 0x1540b180310036 0x540008005004e)) (q (w 0x1ed4239892e8037 0x155404480010062 0x2b1c00a80110036 0x40188a710396) (w 0x14600280270036 0x1acc01b8041159d 0x1cec01181e30016 0x440b1876b0ea2))) (q (q (w 0xc5401381c7002a 0x2b1c00d8051000a 0x14418a8b910396 0xc4002801b038e) (w 0xecc471401b8002 0x4c00a801b0f3a 0x13ba00dc0010062 0x10c4758aef068e)) (q (w 0xde00280270002 0xdc110841104c1 0x1401387830f0a 0x8b40c840378002) (w 0xcc45640418c86 0xc7429f803b068e 0x11a42398041062a 0x3e407e804d09de)))))) (q (q (q (q (q (w 0x1401380ed01c2 0x2b1c3b540338002 0x88413081cb1446 0x1401380370066) (w 0x1406880268067 0x55c2fa86dc806f 0x9c01b80ed1306 0x1e7c3ce8543000a)) (q (w 0x5400d80330efe 0x1cea00dc0130002 0xce000801d00d2 0x400e805300c9) (w 0xce00a801b0066 0x9c019852b0251 0xc00d8015000a 0x35c099403780ba))) (q (q (w 0xcc295800d0636 0x6c005810908d2 0x284c0b280010006 0x440028027006e) (w 0x12f402f82628007 0x13cc01c84bf0806 0x284c0b281590006 0x740028027006e)) (q (w 0x4400080150036 0x9c24d80328007 0x8e400d8015000a 0x492001c0130006) (w 0x1400181c30492 0x63a001c01b002a 0xb2c3c68b69007a 0x1e6c39b871f0766)))) (q (q (q (w 0x54001874d0db6 0x400d801d0026 0xe945648a848007 0x9c3da80210f76) (w 0x2e000801d000a 0x1c8c5a5800711a5 0xa2003c001003a 0x62c0c7813500f2)) (q (w 0x3d4083850c801b 0x400e800d089a 0x14ac003802188d2 0x9c23484730016) (w 0x1e000801d000a 0x1c8407a86c1009d 0x1c02682dd01ea 0x740098015000a))) (q (q (w 0xb9400080030036 0xc00d8005004e 0x14ac0104007802a 0x9c009801f03ae) (w 0x7438f8003000a 0x1c3ce80010036 0x30240064003802a 0x12003c0f51216)) (q (w 0xa940b2400b854a 0xc009c005001b 0x6e4d58004802b 0x5c1b982210531) (w 0x6c00940218006 0x840b740298006 0xc00285230052 0xce00088528053))))) (q (q (q (q (w 0x1401380290021 0x444d580148053 0x18200ac0050006 0x11c0b780670a56) (w 0x8dc00b801d0016 0x4400280270042 0x40018029002a 0xc1c0e882de8007)) (q (w 0x56001800503d6 0x23ac49e80f90055 0x860028b210fea 0xc0fc80db0b9d) (w 0x288c19082668053 0x44c001800506e6 0x2994093402b8002 0x25e425b821d04ea))) (q (q (w 0x9c00181ff0032 0x9b200cc011000a 0x4ac1b580bb043e 0xa401bc11f0006) (w 0x540e388b30a2e 0x147c0028019004e 0x7fc2a680328053 0x8a43ff403b8006)) (q (w 0x2a6c3fc81bf00c6 0xc30689c5060a 0x9a01ec1eb104e 0xca020c005151a) (w 0x10401b404395da 0x594013803b007a 0x147c0148011000a 0x299c13c88b28053)))) (q (q (q (w 0xc00081c303c2 0x5940148005004e 0x16c48540298022 0xde018817101ea) (w 0x1401380150002 0xb6c04681c08077 0x64c210852112d2 0x35c0e380110076)) (q (w 0x9c00a82950052 0x147c00c8003000a 0x3d4403802c8033 0x9c00a80190e3e) (w 0x147c0008031000a 0x145bc8026802b 0x25a200cc0150086 0x554193402d8a42))) (q (q (w 0x108431b802d037e 0xa401b819300de 0x440008003052a 0x10c00c8005004e) (w 0x6400f4015802a 0x147c0008031002a 0x28340fe40158a46 0x4400181d103f2)) (q (w 0x32425b817a8033 0xa60018aed0132 0x8400880190aa2 0x1b200cc005004e) (w 0x542016c54d11fa 0xc4026818f08e6 0x1ec3ce40378002 0xaa407080370db6))))))))) (q (q (q (q (q (q (w 0x401884a5000a 0xde0088003002a 0xdc01dc54d0051 0x14013802d0022) (w 0x84001801904ce 0x47200cc005004e 0x164013402181ea 0x1bbc022402d800a)) (q (w 0x1294001803780ae 0x440008031007b 0x401880030042 0x1060088019002a) (w 0x18d419d81d906ad 0x11b420a804905aa 0xb4c01a845704f6 0x201c1a78021074a))) (q (q (w 0x1cdc3ce87a30e3e 0x224020874d0db6 0x9c00180190a92 0xc400884a5000a) (w 0x256200cc0150002 0x85c13881750a9e 0x93a01ac003000a 0x10600280031786)) (q (w 0x261c6800f0011 0x9c0088b210075 0x8c40d7400f800a 0x3c07c847707b2) (w 0x9c18a87d90082 0x440048019000a 0xc8c18d80288013 0x44002802d006a)))) (q (q (q (w 0xb6012804c801f 0x5400c84a5000a 0x401880090042 0x8a004c0030022) (w 0x140138abf03d2 0x24001864d047e 0x2b1a00cc0150022 0x8600080310aae)) (q (w 0x1401380090032 0x64010879c8033 0x540048005004e 0xffc1fe86168033) (w 0x87c27980390096 0x1c843898801074a 0xdc07a802f0e2a 0x4401884a50006))) (q (q (w 0x7c00c80150002 0x8600c80010062 0x2334011c7210095 0xa6c044804d089e) (w 0x1401280390806 0x193401884a50006 0x4400480010032 0x1ea004c021002a)) (q (w 0x1b6c3ce871f16d2 0xc00c80090043 0x440008031094a 0x12e414b4009802a) (w 0xc0d882a10482 0x5424c829c802b 0x41118347144e 0x4400280270006))))) (q (q (q (q (w 0x2004564824a802b 0x63c02680790116 0xcb400280270006 0x2400a8001003a) (w 0x1b0c24c82568033 0x10040a088310c6e 0x3d440087290b6e 0x1401380030032)) (q (w 0x2400a8001003a 0x153406f80328033 0xbe00181ff0a46 0x5400e8019003d) (w 0x80a00cc0010012 0x10f408d8093161e 0x1401380030442 0x147c00c40318022))) (q (q (w 0x12c2a480888033 0x7400884a50006 0xce00088010e42 0x6941a284b903f9) (w 0x8bc008800303e6 0xca01ac005004e 0x400e8723074a 0x20c412a4033802a)) (q (w 0x193406f89bf14ce 0x1c640b880310066 0x4400280270006 0xce00c8009002a) (w 0x3d400c803d0021 0x2400a801d0066 0x400e801f0002 0x22200fc009002a)))) (q (q (q (w 0x1294001800f0046 0x54000801d0022 0x19341288704801f 0x940b8800f0062) (w 0x143918719074a 0x7400884a50006 0x2400a80010032 0x3d4016400f803e)) (q (w 0x12940018005001e 0x400c801d0022 0x8400f8009002a 0x4425280030032) (w 0x40048015003a 0x2400980108013 0x2e0058008801f 0x6c007811317f2))) (q (q (w 0x2400b8001003a 0x19c017800c8027 0x14013801b0026 0x3628f80090022) (w 0x3e007801b0011 0x1c3c01f814d025d 0x25408489790422 0x2c3c0ef8205055e)) (q (w 0x28cc381813f102a 0xd411780290566 0x400b80110006 0x1401380090056) (w 0x2fe2008c00f0016 0x19c06f85a90e06 0xc13380110c9a 0xac00b800d003a)))))) (q (q (w 0x44c0058005004e 0xe0008009001e 0x3c0028245004d 0x11a40038170801b) (w 0x2a1c006806707e6 0x3c089800b0006 0x5c00e8005004e 0x10012)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h88 h94 h95 h103 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u56 := (R u120 Z2859 120)
  have u118 := (R (R u120 (R (R (R Z2909 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2910 u88 88) u104 104) u119 119) 120) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z982 18),(R u40 (R u39 Z2020 39) 40),Z3525⟩,⟨(R u39 Z310 39),Z1254,Z2239,Z3924⟩,⟨Z548,Z1413,(R Z2537 u114 114),Z4023⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1666 1) 34),Z2968,Z4116⟩⟩,⟨⟨(R u1 Z103 1),Z1051,Z2112,Z3637⟩,⟨Z380,Z1285,(R Z2274 u112 112),Z3944⟩,⟨Z605,Z1439,(R u120 (R u116 Z2679 116) 120),Z4042⟩,⟨Z830,(R u39 Z1751 39),Z3004,(R Z4138 u112 112)⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R u98 Z2158 98),Z3774⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2330,Z3983⟩,⟨Z628,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u118 Z2733 118),Z4063⟩,⟨(R u82 Z903 82),(R u116 (R u98 Z1828 98) 116),Z3177,Z4166⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u111 Z2207 111),Z3904⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2374,Z4003⟩,⟨(R Z665 u79 79),Z1516,Z2921,Z4084⟩,⟨Z950,(R u40 (R u34 Z1906 34) 40),Z3357,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1010 82),Z2076,Z3550⟩,⟨(R u15 Z317 15),Z1262,Z2243,Z3929⟩,⟨(R Z564 u79 79),Z1424,(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 (R u65 Z1692 65) 98),Z2977,Z4122⟩⟩,⟨⟨(R u65 Z125 65),Z1058,(R u34 Z2119 34),Z3651⟩,⟨(R (R Z402 u88 88) u104 104),(R u18 Z1290 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3948⟩,⟨Z612,Z1444,(R u120 (R u116 Z2690 116) 120),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1765 39),(R Z3016 u114 114),Z4143⟩⟩,⟨⟨(R u1 Z199 1),(R u118 (R u82 Z1109 82) 118),Z2170,Z3849⟩,⟨(R u65 Z447 65),Z1344,Z2339,Z3987⟩,⟨(R u15 Z633 15),Z1501,(R u120 (R u118 Z2781 118) 120),Z4068⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1852,(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z275,Z1184,Z2223,(R Z3909 u112 112)⟩,⟨(R u15 Z519 15),Z1395,(R Z2378 u112 112),Z4008⟩,⟨(R Z670 u79 79),Z1617,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4091⟩,⟨Z960,(R u118 (R u98 Z1937 98) 118),Z3449,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,Z2086,Z3561⟩,⟨Z329,Z1268,Z2257,Z3934⟩,⟨(R (R Z588 u16 16) u140 140),Z1428,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4033⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1730 98),Z2991,Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1065,(R u34 Z2132 34),Z3703⟩,⟨Z406,(R u18 Z1303 18),(R u111 Z2303 111),Z3953⟩,⟨Z616,Z1453,(R u116 (R Z2697 u114 114) 116),Z4052⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R (R (R (R Z3092 u52 52) u59 59) u64 64) u188 188),Z4153⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3895⟩,⟨Z455,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2344,Z3992⟩,⟨Z643,Z1507,(R u118 Z2788 118),Z4073⟩,⟨Z926,(R u39 Z1867 39),Z3317,Z926⟩⟩,⟨⟨Z288,Z1199,Z2228,Z3915⟩,⟨(R u15 Z529 15),Z1401,(R u40 Z2446 40),Z4014⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1653 u88 88) u94 94) u95 95),Z2948,Z4097⟩,⟨Z964,(R u118 (R u98 Z1950 98) 118),Z3493,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1043,Z2094,Z3613⟩,⟨(R (R Z351 u79 79) u103 103),Z1277,Z2269,Z3939⟩,⟨Z597,Z1433,(R u116 Z2630 116),Z4037⟩,⟨Z820,(R u98 Z1736 98),Z2997,Z4132⟩⟩,⟨⟨Z172,Z1074,(R u98 Z2151 98),Z3745⟩,⟨(R u1 Z421 1),(R u82 Z1322 82),(R u111 Z2315 111),Z3959⟩,⟨(R u15 Z620 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R (R Z2722 u54 54) u55 55) u61 61) u181 181),Z4057⟩,⟨(R u18 Z898 18),(R u40 (R u34 Z1800 34) 40),(R u116 Z3111 116),Z4159⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u111 Z2197 111),Z3900⟩,⟨Z498,Z1369,Z2362,Z3998⟩,⟨Z653,Z1512,(R u118 Z2799 118),Z4078⟩,⟨Z937,Z1898,Z3323,Z937⟩⟩,⟨⟨Z300,Z1236,Z2232,Z3920⟩,⟨Z541,Z1406,Z2511,Z4018⟩,⟨Z704,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4101⟩,⟨Z970,(R u39 Z1971 39),Z3506,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z998 82),Z2064,Z3545⟩,⟨(R u15 Z314 15),Z1256,Z2240,Z3925⟩,⟨Z554,Z1418,(R Z2538 u114 114),Z4024⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1668 1) 34),Z2969,Z4118⟩⟩,⟨⟨(R u65 Z115 65),Z1052,Z2114,Z3639⟩,⟨Z384,Z1286,(R Z2275 u112 112),Z3945⟩,⟨Z606,Z1440,(R u120 (R u116 Z2680 116) 120),Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1752 39),Z3007,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1087 18),(R u98 Z2160 98),Z3823⟩,⟨(R u65 Z441 65),(R Z1337 u94 94),Z2331,Z3984⟩,⟨(R u15 Z630 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u118 Z2736 118),Z4064⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3196,Z4167⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u111 Z2209 111),Z3905⟩,⟨(R u15 Z513 15),(R (R Z1392 u95 95) u123 123),Z2375,Z4005⟩,⟨(R Z666 u79 79),Z1525,Z2932,(R Z4085 u112 112)⟩,⟨Z951,(R u40 (R u34 Z1916 34) 40),Z3412,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u116 (R u82 Z1011 82) 116),Z2077,Z3553⟩,⟨(R u39 (R u15 Z318 15) 39),Z1264,Z2247,Z3930⟩,⟨Z565,Z1425,Z2594,Z4029⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),Z2978,Z4123⟩⟩,⟨⟨(R u65 Z126 65),Z1059,(R u34 Z2122 34),Z3661⟩,⟨(R (R Z403 u88 88) u104 104),(R u18 Z1293 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3950⟩,⟨Z613,Z1446,(R u120 (R u116 Z2691 116) 120),Z4049⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R Z3017 u114 114),Z4147⟩⟩,⟨⟨(R u1 Z205 1),(R u118 (R u82 Z1121 82) 118),Z2174,Z3854⟩,⟨(R u65 Z449 65),Z1349,Z2341,Z3988⟩,⟨(R u15 Z634 15),Z1502,(R u120 (R u118 Z2782 118) 120),Z4069⟩,⟨Z917,(R u39 Z1854 39),(R (R (R (R Z3201 u54 54) u61 61) u64 64) u190 190),Z917⟩⟩,⟨⟨Z281,Z1187,Z2224,Z3910⟩,⟨Z522,Z1398,(R Z2379 u112 112),Z4011⟩,⟨Z671,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4092⟩,⟨Z961,(R u98 Z1938 98),Z3488,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1032,Z2088,Z3582⟩,⟨Z332,Z1271,Z2258,Z3935⟩,⟨(R (R Z590 u16 16) u140 140),Z1429,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4034⟩,⟨Z814,(R u98 Z1731 98),Z2992,Z4128⟩⟩,⟨⟨Z139,Z1069,(R u34 Z2134 34),Z3704⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),(R u111 Z2306 111),Z3955⟩,⟨Z617,Z1455,Z2700,Z4054⟩,⟨(R u18 Z893 18),(R Z1793 u103 103),(R (R (R (R Z3093 u52 52) u59 59) u64 64) u188 188),Z4155⟩⟩,⟨⟨(R u1 Z212 1),Z1141,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3896⟩,⟨(R Z484 u2 2),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2345,Z3995⟩,⟨Z650,Z1508,(R u120 (R u118 Z2793 118) 120),Z4074⟩,⟨Z934,(R u39 Z1868 39),Z3318,Z934⟩⟩,⟨⟨Z293,(R Z1205 u56 56),Z2229,Z3916⟩,⟨(R u15 Z530 15),Z1402,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4015⟩,⟨Z698,(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z2958,Z4098⟩,⟨Z965,(R u40 (R u39 Z1959 39) 40),Z3495,Z965⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1044,Z2096,Z3632⟩,⟨(R (R Z352 u79 79) u103 103),Z1280,(R Z2270 u112 112),Z3941⟩,⟨Z598,Z1436,Z2636,Z4039⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),Z2998,(R Z4133 u112 112)⟩⟩,⟨⟨Z175,Z1075,(R u98 Z2152 98),Z3756⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),(R u111 Z2317 111),Z3960⟩,⟨(R u15 Z621 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R (R Z2724 u54 54) u55 55) u61 61) u181 181),Z4059⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1810 34) 40),(R u116 Z3112 116),Z4160⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2200,Z3901⟩,⟨Z501,Z1370,Z2363,(R Z3999 u112 112)⟩,⟨Z654,Z1513,(R u118 (R Z2804 u114 114) 118),Z4081⟩,⟨Z941,(R Z1900 u103 103),Z3325,Z941⟩⟩,⟨⟨(R u15 Z305 15),Z1247,Z2233,Z3921⟩,⟨Z542,Z1407,Z2512,Z4019⟩,⟨(R Z718 u94 94),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z2964 u123 123) u125 125),Z4102⟩,⟨(R u18 Z971 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3517,(R u18 Z971 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z999 82),Z2067,Z3546⟩,⟨(R u39 (R u15 Z315 15) 39),Z1259,Z2241,Z3926⟩,⟨Z558,Z1421,(R Z2539 u114 114),(R Z4025 u112 112)⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1669 1) 34),Z2971,Z4119⟩⟩,⟨⟨(R u65 Z117 65),Z1053,Z2115,Z3641⟩,⟨(R Z400 u88 88),Z1287,Z2276,Z3946⟩,⟨Z607,Z1441,(R u116 Z2681 116),Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1763 39),Z3010,(R Z4140 u112 112)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1088 18),(R u98 Z2161 98),Z3842⟩,⟨(R u65 Z443 65),Z1341,Z2332,Z3985⟩,⟨(R u15 Z631 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2745,Z4065⟩,⟨(R u82 Z907 82),(R u116 (R u98 Z1839 98) 116),(R (R (R (R Z3198 u54 54) u61 61) u64 64) u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u111 Z2214 111),Z3907⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),(R Z2376 u112 112),Z4006⟩,⟨(R Z667 u79 79),Z1526,(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4086 u112 112)⟩,⟨Z952,(R u40 (R u34 Z1918 34) 40),Z3424,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u116 (R u82 Z1012 82) 116),Z2080,Z3559⟩,⟨(R u39 Z319 39),Z1265,Z2252,(R Z3931 u112 112)⟩,⟨Z575,Z1426,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z4031⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),Z2989,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1063,(R u34 Z2125 34),Z3670⟩,⟨(R (R Z404 u88 88) u104 104),(R u18 Z1299 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3951⟩,⟨Z614,Z1447,(R u120 (R u116 Z2692 116) 120),Z4050⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,Z3071,Z4149⟩⟩,⟨⟨(R u1 Z206 1),Z1129,Z2179,Z3866⟩,⟨(R u65 Z450 65),Z1355,Z2342,Z3990⟩,⟨Z637,Z1503,(R u120 (R u118 Z2783 118) 120),(R Z4070 u112 112)⟩,⟨Z922,(R u39 Z1855 39),(R u118 Z3220 118),Z922⟩⟩,⟨⟨Z282,Z1190,Z2226,Z3912⟩,⟨(R u15 Z524 15),Z1399,(R u127 (R u111 Z2420 111) 127),Z4012⟩,⟨Z681,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2946,Z4093⟩,⟨Z962,(R u118 (R u98 Z1948 98) 118),Z3489,Z962⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1037,Z2089,Z3587⟩,⟨(R (R Z348 u79 79) u103 103),Z1273,Z2259,Z3937⟩,⟨Z594,Z1430,(R u116 Z2623 116),Z4035⟩,⟨Z815,(R u98 Z1732 98),Z2994,Z4130⟩⟩,⟨⟨Z141,Z1070,(R u98 Z2145 98),Z3706⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2309,Z3956⟩,⟨Z618,Z1464,Z2719,Z4055⟩,⟨(R u18 Z894 18),(R Z1794 u103 103),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1150 u31 31) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3898⟩,⟨Z486,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2354,Z3996⟩,⟨Z651,Z1509,(R u120 (R u118 Z2794 118) 120),Z4076⟩,⟨Z935,Z1877,Z3319,Z935⟩⟩,⟨⟨(R Z296 u66 66),(R Z1208 u56 56),Z2230,Z3917⟩,⟨(R u15 Z531 15),Z1403,Z2488,Z4016⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4099⟩,⟨Z966,(R u40 (R u39 Z1962 39) 40),Z3496,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1046,Z2106,Z3633⟩,⟨(R u40 Z363 40),Z1282,(R Z2271 u112 112),Z3942⟩,⟨Z603,Z1437,(R (R Z2646 u119 119) u123 123),Z4040⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3001,(R Z4135 u112 112)⟩⟩,⟨⟨Z177,Z1076,(R u98 Z2154 98),Z3765⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),(R Z2327 u125 125),Z3981⟩,⟨(R u15 Z622 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4060⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1812 34) 40),Z3113,Z4161⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u111 Z2201 111),Z3902⟩,⟨(R Z509 u66 66),Z1381,Z2364,(R Z4000 u112 112)⟩,⟨Z663,Z1514,Z2912,Z4082⟩,⟨Z948,(R Z1901 u103 103),Z3327,Z948⟩⟩,⟨⟨(R u15 Z308 15),Z1248,Z2235,Z3922⟩,⟨Z546,Z1411,Z2513,Z4020⟩,⟨Z719,Z1659,Z2965,Z4114⟩,⟨(R u18 Z972 18),(R u40 (R u39 Z2013 39) 40),Z3521,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u116 (R u82 Z1000 82) 116),Z2070,Z3547⟩,⟨(R u39 Z316 39),Z1260,Z2242,Z3927⟩,⟨(R Z559 u79 79),Z1423,(R u34 (R u18 Z2551 18) 34),Z4026⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1689 65) 98),Z2972,Z4121⟩⟩,⟨⟨(R u65 Z118 65),Z1057,Z2117,Z3644⟩,⟨(R Z401 u104 104),Z1288,Z2283,Z3947⟩,⟨Z610,Z1442,(R u116 Z2682 116),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1764 39),(R Z3015 u114 114),Z4141⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R u98 Z2163 98),Z3848⟩,⟨(R u65 Z446 65),Z1343,Z2333,Z3986⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4066⟩,⟨(R u82 Z910 82),(R u116 (R u98 Z1841 98) 116),(R (R (R (R Z3199 u54 54) u61 61) u64 64) u190 190),(R u82 Z910 82)⟩⟩,⟨⟨Z244,(R (R Z1181 u95 95) u119 119),(R Z2220 u123 123),Z3908⟩,⟨(R u15 Z518 15),Z1394,(R Z2377 u112 112),Z4007⟩,⟨(R Z668 u79 79),Z1606,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4089⟩,⟨Z953,(R u98 Z1936 98),Z3445,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1023,Z2083,Z3560⟩,⟨(R u39 (R u15 Z320 15) 39),Z1267,Z2253,Z3932⟩,⟨(R (R Z586 u16 16) u140 140),Z1427,(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z4032⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),Z2990,Z4125⟩⟩,⟨⟨(R u65 Z128 65),Z1064,(R u34 Z2131 34),Z3697⟩,⟨(R (R Z405 u88 88) u104 104),(R u18 Z1302 18),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3952 u112 112)⟩,⟨Z615,Z1452,(R u116 Z2693 116),Z4051⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,Z3087,Z4151⟩⟩,⟨⟨(R u1 Z207 1),Z1130,Z2185,Z3868⟩,⟨(R u65 Z452 65),(R (R Z1362 u31 31) u155 155),Z2343,Z3991⟩,⟨Z638,Z1504,(R u118 Z2787 118),Z4071⟩,⟨Z924,(R u39 Z1866 39),(R (R (R Z3226 u94 94) u125 125) u128 128),Z924⟩⟩,⟨⟨Z287,Z1196,Z2227,Z3913⟩,⟨(R u15 Z525 15),Z1400,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z4013⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2947,Z4094⟩,⟨Z963,(R u98 Z1949 98),Z3491,Z963⟩⟩⟩,⟨⟨⟨Z88,Z1038,Z2093,Z3602⟩,⟨(R (R Z350 u79 79) u103 103),Z1274,Z2265,Z3938⟩,⟨Z595,Z1432,(R u116 Z2624 116),Z4036⟩,⟨Z817,(R u98 Z1735 98),Z2995,Z4131⟩⟩,⟨⟨(R Z165 u2 2),Z1072,(R u98 Z2148 98),Z3726⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R u111 Z2313 111),Z3958⟩,⟨(R u15 Z619 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R (R Z2721 u54 54) u55 55) u61 61) u181 181),(R Z4056 u112 112)⟩,⟨(R u18 Z896 18),(R Z1795 u103 103),(R (R (R (R Z3096 u52 52) u59 59) u64 64) u188 188),Z4157⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3899⟩,⟨Z497,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2361,Z3997⟩,⟨Z652,Z1510,(R u120 (R u118 Z2795 118) 120),Z4077⟩,⟨Z936,Z1888,Z3321,Z936⟩⟩,⟨⟨(R Z298 u66 66),Z1235,Z2231,Z3918⟩,⟨Z536,Z1404,Z2499,Z4017⟩,⟨Z702,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4100⟩,⟨Z967,(R u40 (R u39 Z1965 39) 40),Z3498,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1048,Z2109,Z3635⟩,⟨(R (R Z374 u16 16) u136 136),Z1283,(R Z2272 u112 112),Z3943⟩,⟨Z604,Z1438,(R u120 (R u116 Z2678 116) 120),(R Z4041 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),Z1746,Z3003,(R Z4136 u112 112)⟩⟩,⟨⟨Z184,(R u18 Z1077 18),(R u98 Z2157 98),Z3773⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2329,Z3982⟩,⟨Z624,Z1490,(R u118 Z2732 118),Z4062⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4165⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1176 u88 88) u95 95),(R u111 Z2203 111),Z3903⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2365,Z4001⟩,⟨Z664,Z1515,Z2920,Z4083⟩,⟨Z949,Z1905,Z3328,Z949⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1251,Z2236,Z3923⟩,⟨Z547,Z1412,Z2525,Z4021⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1663 1) 34),Z2966,(R Z4115 u112 112)⟩,⟨(R u18 Z981 18),(R u40 (R u39 Z2016 39) 40),Z3524,(R u18 Z981 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
