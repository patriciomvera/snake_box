import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2541302 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133056342933606) (lf 155655) (lf 155655)) (lf 11745452175) (lf 66526426882121) (lf 3227943)) (node (lf 44533509398537) (lf 101717107957927) (lf 15504007367) (lf 3473755)) (node (lf 50029725442067) (lf 1745097) (lf 62129722695729) (lf 95667175669776)) (node (lf 100616656707719) (lf 7583965261) (lf 136905641107641) (lf 100067235512366))) (node (node (lf 4765048839) (lf 11879653521) (lf 190221619183642) (lf 3408183)) (node (lf 12013707411) (lf 66524279021593) (lf 136905372803273) (lf 3228009)) (node (lf 981886983818403978) (lf 126457260597382) (lf 1085497268139327664) (lf 12482723864)) (node (lf 12416589993) (lf 47834460741651) (lf 16980549869) (lf 12214640694))) (node (node (lf 5033385995) (lf 102816619602099) (lf 2072781) (lf 3195205)) (node (lf 5838675991) (lf 1414163272303001642) (lf 15906726059) (lf 3482023)) (node (lf 157231907782670) (lf 15638012041) (lf 1099011914909499570) (lf 10469531676)) (node (lf 102815948431499) (lf 1089990970954121427) (lf 3482023) (lf 138550948364346))) (node (node (lf 1140973579) (lf 3557187605) (lf 133056612294818) (lf 3162451)) (node (lf 31337759301641) (lf 68723570745373) (lf 139104127639725) (lf 3441021)) (node (lf 1482915) (lf 1679437) (lf 139104933028053) (lf 14362001443)) (node (lf 15906218155) (lf 48934106587159) (lf 3391773) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 133056611369066) (lf 1335431) (lf 1335431)) (lf 26941189333009) (lf 12691900403601495457864) (lf 3244331)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 66528037642343) (lf 3514795)) (node (lf 6107127827) (lf 5839069255) (lf 70926084153393) (lf 119856431841296)) (node (lf 127005875298439) (lf 7583965201) (lf 136905573990584) (lf 119858445107246))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 14698569883) (lf 3522871)) (node (lf 12013756563) (lf 136901614297269) (lf 1080992019110232232) (lf 3391851)) (node (lf 1279038238836817932) (lf 7047028807) (lf 1666395641519816786) (lf 827416)) (node (lf 8560118009301034123400) (lf 63227757748243) (lf 8658067569) (lf 133053121708086))) (node (node (lf 10403045515) (lf 133603213615283) (lf 1777873) (lf 3342661)) (node (lf 5838659603) (lf 102816351084699) (lf 1062978719843958954) (lf 3506547)) (node (lf 1319057) (lf 7181279307) (lf 66528306159701) (lf 126454307012636)) (node (lf 129205167022219) (lf 5973385299) (lf 3522823) (lf 15704342595))) (node (node (lf 139279) (lf 16443154611) (lf 958565) (lf 3375445)) (node (lf 48932092846101) (lf 12416589985) (lf 139104127393965) (lf 3383707)) (node (lf 98967590600866) (lf 7315529805) (lf 1135043461982617780) (lf 15435874339)) (node (lf 1062946280693907596) (lf 1540279456911376406) (lf 3440927) (lf 131956025983066)))) (node (node (node (node (lf 89070240874630) (lf 136355548954736) (lf 89070240874630) (lf 89070240874630)) (lf 11879702701) (lf 16711885015) (lf 3440943)) (node (lf 3422724115) (lf 100617260679318) (lf 66527500754985) (lf 3342691)) (node (lf 50031738707979) (lf 5839052807) (lf 13577380161132188794928) (lf 133050571571216)) (node (lf 3288670247) (lf 14027432081) (lf 70926889558125) (lf 131953073193006))) (node (node (lf 13745036271623) (lf 32439150206995) (lf 1794253) (lf 3473723)) (node (lf 29139004497941) (lf 16711622837) (lf 59930565173291) (lf 3244397)) (node (lf 10805813403) (lf 7047159881) (lf 134706483716307) (lf 16241279000)) (node (lf 32438747488267) (lf 102158438020455122562727954) (lf 3187075) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 1859683) (lf 3293515)) (node (lf 5838921751) (lf 12550750362) (lf 68726792478797) (lf 3424633)) (node (lf 811043) (lf 6107521035) (lf 68727597867093) (lf 136349911810076)) (node (lf 3288703019) (lf 1745107) (lf 3457297) (lf 16912449603))) (node (node (lf 3154239495) (lf 31339772796967) (lf 56631493189671) (lf 3424599)) (node (lf 10330573028832560988180) (lf 1441952) (lf 1974503) (lf 3506559)) (node (lf 56628540153895) (lf 1941709) (lf 70926621024345) (lf 16107044899)) (node (lf 1360113478899417126) (lf 118761685926086) (lf 3178789) (lf 15435874405)))) (node (node (node (node (lf 2617368583) (lf 138555109113976) (lf 2617368583) (lf 2617368583)) (lf 16174686383) (lf 1117012018962530504) (lf 3162419)) (node (lf 5570224147) (lf 31339772715033) (lf 108807751488355205353373736) (lf 3506535)) (node (lf 120409073868947) (lf 127008023060679) (lf 16175145169) (lf 286744)) (node (lf 7046832169) (lf 1080978823225868432) (lf 14020102025498824900668) (lf 102266795671606))) (node (node (lf 1138699) (lf 63225610002451) (lf 16980336845) (lf 3326269)) (node (lf 1237015) (lf 33539064487979) (lf 1630362445917470762) (lf 3375473)) (node (lf 157231907782670) (lf 13490512009) (lf 134156727894226) (lf 10940022812)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 3293443) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 8929061900174174208146) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 117657878806662) (lf 33539064438813) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 1859747) (lf 129207314768011) (lf 136905641320661) (lf 12214255651)) (node (lf 4094042157) (lf 2007253) (lf 3375385) (lf 128657222615126))) (node (node (lf 79174434898054) (lf 1396146674501828646) (lf 1612345298024710182) (lf 3277145)) (node (lf 1946378259) (lf 680003) (lf 1892527) (lf 3342721)) (node (lf 56628540137479) (lf 183623811153934) (lf 13872528070710125068344) (lf 16643981347)) (node (lf 97318524510375) (lf 118211594469526) (lf 3309861) (lf 16643981413))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354877866086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 792729753094504590) (lf 66526426882073) (lf 3309863)) (node (lf 10035244958226898321416) (lf 101717107957911) (lf 15504007335) (lf 3490139)) (node (lf 32437539397643) (lf 1745101) (lf 70926084186193) (lf 100065222246416)) (node (lf 127005875314855) (lf 5436448785) (lf 136904835801273) (lf 102266258800686))) (node (node (lf 79187223900077411688054791) (lf 16174686377) (lf 190221619118106) (lf 3424567)) (node (lf 10403111059) (lf 11511308765289750364200) (lf 136905372803241) (lf 3309929)) (node (lf 981886983751221386) (lf 126458200121478) (lf 1990771) (lf 548888)) (node (lf 15637815465) (lf 63228026200147) (lf 16980541676) (lf 126456051843126))) (node (node (lf 5033517067) (lf 100617462112403) (lf 1679517) (lf 3227973)) (node (lf 47830433718279) (lf 1414163272303001626) (lf 130307900334251) (lf 3539313)) (node (lf 10805813393) (lf 8560262142083443769480) (lf 133605831098546) (lf 117658213859356)) (node (lf 129205167038635) (lf 981902380739747986) (lf 3514795) (lf 14362001475))) (node (node (lf 25839664226311) (lf 7852171315) (lf 827491) (lf 3277139)) (node (lf 48929945346057) (lf 11658617006051033448476) (lf 139104396091597) (lf 3473789)) (node (lf 1417385) (lf 5436448843) (lf 139104933028021) (lf 14362632278)) (node (lf 11879686285) (lf 48934106488855) (lf 3522845) (lf 14630559834)))) (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 14564384981) (lf 3309867)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 62129454243913) (lf 3162467)) (node (lf 3959644171) (lf 6912811079) (lf 13577380161132188991568) (lf 126453501706256)) (node (lf 6715398561535624495238) (lf 62127843418129) (lf 136904768684216) (lf 11677769774))) (node (node (lf 13355901063) (lf 1466419) (lf 14698504347) (lf 3211577)) (node (lf 14161240211) (lf 12416639145) (lf 1117020816129196200) (lf 3457387)) (node (lf 1279055281468424212) (lf 4899528713) (lf 1666395641519816754) (lf 15435874328)) (node (lf 1400875) (lf 63228026183699) (lf 8658034801) (lf 136351656640566))) (node (node (lf 11476885643) (lf 102816619585683) (lf 1777825) (lf 3211591)) (node (lf 47832446984211) (lf 102816283967642) (lf 1941613) (lf 3342709)) (node (lf 319523) (lf 58829979623499) (lf 66528306159669) (lf 128653330300956)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3391755) (lf 16107044931))) (node (node (lf 3154255887) (lf 16443187381) (lf 1892455) (lf 3539285)) (node (lf 48932092846089) (lf 12349472928) (lf 1080994218401956012) (lf 3408255)) (node (lf 1368103) (lf 1679563) (lf 2039929) (lf 15436374118)) (node (lf 1433647) (lf 1540278906820018198) (lf 3473695) (lf 133055537627226)))) (node (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 136903762043081) (lf 3457327)) (node (lf 5570207763) (lf 1515577) (lf 66528037642313) (lf 3408231)) (node (lf 102814874558611) (lf 6912794631) (lf 13577380161131920359472) (lf 136349106503696)) (node (lf 3825541159) (lf 16174948553) (lf 70926889558077) (lf 133052584837166))) (node (node (lf 22541666230281) (lf 63225878454323) (lf 2072795) (lf 3506491)) (node (lf 46731190542357) (lf 16711622825) (lf 59930564976683) (lf 3309933)) (node (lf 720662262378037388) (lf 14027399367) (lf 134706483716275) (lf 16643981336)) (node (lf 58827831894059) (lf 120410953392339) (lf 3195139) (lf 119859250413626))) (node (node (lf 15944059559947) (lf 6863008549520194945170) (lf 63229100089443) (lf 3342667)) (node (lf 118209782145171) (lf 102816283967642) (lf 68726792478765) (lf 3449251)) (node (lf 1368227) (lf 7181262859) (lf 68727597867061) (lf 138548935098396)) (node (lf 4094009387) (lf 16443416787) (lf 3490065) (lf 119861129461846))) (node (node (lf 122887) (lf 31339772796951) (lf 1612345848116297798) (lf 3473751)) (node (lf 10330573028832560988168) (lf 12349472928) (lf 1974447) (lf 3539327)) (node (lf 30239724199943) (lf 5436432455) (lf 70926621024313) (lf 16107462768)) (node (lf 1360113478899417102) (lf 118761685926038) (lf 3195173) (lf 15704342629)))) (node (node (node (lf 4764852231) (lf 11879686289) (lf 1794139) (lf 3277107)) (node (lf 5570453523) (lf 66524279136297) (lf 136905372803303) (lf 3539303)) (node (lf 120409073868939) (lf 118210990497927) (lf 16175145137) (lf 1335320)) (node (lf 11879653543) (lf 1728595) (lf 1711438235534524476) (lf 12214362166))) (node (node (lf 2885804043) (lf 63225878437907) (lf 16980336797) (lf 3350935)) (node (lf 1677910035) (lf 33539064487963) (lf 1630362445917274154) (lf 3408241)) (node (lf 19193348118) (lf 14564335817) (lf 134156727894194) (lf 95667980976156)) (node (lf 90068884532266470469812234) (lf 120410953375891) (lf 3326211) (lf 131953878499386))) (node (node (lf 918820095555379338) (lf 1482805) (lf 133606435250403) (lf 3457359)) (node (lf 117659959222418) (lf 68723570860077) (lf 110016824881924623227781164) (lf 3375485)) (node (lf 368681) (lf 128657491853515) (lf 136905641320629) (lf 12215148598)) (node (lf 7315365933) (lf 1745045) (lf 3408153) (lf 131955757547606))) (node (node (lf 95667109314694) (lf 1396146674501828630) (lf 128108608643271) (lf 3359067)) (node (lf 1946378251) (lf 811075) (lf 131957100691630) (lf 9663873040)) (node (lf 88858040197222780681601030) (lf 183623811121166) (lf 13872496542763149099064) (lf 16644333688)) (node (lf 11879702699) (lf 1777753) (lf 3326245) (lf 16912449637))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 66526426865689) (lf 3326247)) (node (lf 10035389090457605750796) (lf 101717107859607) (lf 1044962122311188646) (lf 3539291)) (node (lf 50031738724379) (lf 14228750536) (lf 70926084186161) (lf 102264245534736)) (node (lf 100617059360903) (lf 7583965257) (lf 136905574121688) (lf 11677491246))) (node (node (lf 10134560903) (lf 132503030800529) (lf 1558295504352788506) (lf 3473719)) (node (lf 12013723795) (lf 11511308765289616048152) (lf 136904835670185) (lf 3342697)) (node (lf 1286173) (lf 1646665) (lf 64329148555347) (lf 14362001432)) (node (lf 12416524425) (lf 63228026216531) (lf 3129472) (lf 128655075131446))) (node (node (lf 80396297311661228071944203) (lf 133602945179827) (lf 2072733) (lf 3260741)) (node (lf 47832447000599) (lf 1414163272302936090) (lf 15772442827) (lf 3391859)) (node (lf 10805813393) (lf 1663051) (lf 2007157) (lf 119857237147676)) (node (lf 102816082649227) (lf 1089990970819895442) (lf 3547567) (lf 14630469699))) (node (node (lf 1140973575) (lf 4094107701) (lf 860261) (lf 3293523)) (node (lf 31337759285257) (lf 11658900734477227950124) (lf 139104396091565) (lf 3539325)) (node (lf 1482921) (lf 7315497035) (lf 1117027414004367540) (lf 14630469667)) (node (lf 15906250925) (lf 1540279456911474758) (lf 3359007) (lf 126458467762266)))) (node (node (node (node (lf 1335435) (lf 138554169589866) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 136903762043093) (lf 3359023)) (node (lf 7674638256168252850312) (lf 101167352135830) (lf 62129454243881) (lf 3228003)) (node (lf 6107127819) (lf 56630687899719) (lf 13577380161132188991536) (lf 128652524994576)) (node (lf 8486285992611741450374) (lf 62127843385361) (lf 1121530463204868280) (lf 126455514972206))) (node (node (lf 13356032135) (lf 32439284441139) (lf 120410617757850) (lf 3359035)) (node (lf 14161436819) (lf 16711622839) (lf 1117024664621220008) (lf 3539307)) (node (lf 1279055281468424204) (lf 5973352521) (lf 1666395641519685682) (lf 15704342552)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 1729453183732744304) (lf 138550679928886))) (node (node (lf 13624369291) (lf 133603213631667) (lf 1712289) (lf 3342663)) (node (lf 3691175943) (lf 12550815914) (lf 68727060930667) (lf 3252619)) (node (lf 352291) (lf 58829040082955) (lf 68727329415253) (lf 131951865233436)) (node (lf 8633913991695749628042) (lf 12544308436063486623764) (lf 3457291) (lf 16241279043))) (node (node (lf 3154239499) (lf 1098979476296319124) (lf 57731273482279) (lf 3359063)) (node (lf 10330428896601853558792) (lf 1507504) (lf 1135037413930401964) (lf 3441023)) (node (lf 30239724216359) (lf 1712333) (lf 70926621122665) (lf 15704342563)) (node (lf 26941189316623) (lf 119311441748119) (lf 3490079) (lf 136354072559706)))) (node (node (node (node (lf 4764803079) (lf 136355683172466) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 16711885013) (lf 3506479)) (node (lf 1812127763) (lf 31339772813337) (lf 66528037642281) (lf 3424615)) (node (lf 102814874558603) (lf 56630687883271) (lf 16175177961) (lf 138548129792016)) (node (lf 7046766631) (lf 14027399313) (lf 70926889492541) (lf 136351119769646))) (node (node (lf 40133852274697) (lf 32439284424723) (lf 1794205) (lf 3522875)) (node (lf 116558702747794) (lf 1116994424628740264) (lf 58830516477995) (lf 3342701)) (node (lf 1812127759) (lf 14564270279) (lf 134706483585203) (lf 16912449560)) (node (lf 58827026554891) (lf 133605092925651) (lf 3227907) (lf 12483076154))) (node (node (lf 24740957921293) (lf 8929061901273753084066) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 118209782145159) (lf 33539064504349) (lf 68727060930637) (lf 3539321)) (node (lf 1400995) (lf 58829979607051) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 3020251149) (lf 1777877) (lf 3522833) (lf 14362124374))) (node (node (lf 385039) (lf 31339772698647) (lf 1612345848116297766) (lf 3490135)) (node (lf 10330573028832560971784) (lf 581699) (lf 1925351) (lf 3277185)) (node (lf 56628540203047) (lf 5033746447) (lf 13872528070710125199448) (lf 16241279011)) (node (lf 1360113478899384334) (lf 972895731106496662) (lf 3227941) (lf 16107044965)))) (node (node (node (lf 2617434119) (lf 16174686381) (lf 50033349713947) (lf 3309875)) (node (lf 82814444134824463330082835) (lf 66524279136281) (lf 136904835915977) (lf 3178857)) (node (lf 981870491076804746) (lf 127008023044231) (lf 16174948529) (lf 11677319192)) (node (lf 12416524455) (lf 50033618231379) (lf 1711438235534458940) (lf 117659958689846))) (node (node (lf 5033287691) (lf 92484965266054652776169490) (lf 2072789) (lf 3547567)) (node (lf 1677910023) (lf 33539064422427) (lf 1630361895557480490) (lf 3441009)) (node (lf 19193348110) (lf 15638077641) (lf 134156727763122) (lf 100066027552796)) (node (lf 102816082665643) (lf 133605092909203) (lf 3350935) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 128658297348258) (lf 3490127)) (node (lf 117659959222406) (lf 68723570860061) (lf 139104396091627) (lf 3391869)) (node (lf 10773348927599370633250) (lf 119860459298954) (lf 139104664576213) (lf 12482723875)) (node (lf 11879686315) (lf 1761367) (lf 3424537) (lf 133055269191766))) (node (node (lf 44533509398543) (lf 1396146674501730326) (lf 15638257863) (lf 3391835)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 1974385) (lf 85771570872336)) (node (lf 88859811120682653817520134) (lf 183623408467982) (lf 13872528070709319761976) (lf 16912449571)) (node (lf 11879702695) (lf 66526426882133) (lf 3162407) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 26941189365777) (lf 66526426767385) (lf 3195179)) (node (lf 10035389090457605750792) (lf 100617327796375) (lf 1908841) (lf 3318163)) (node (lf 3959644179) (lf 1630279) (lf 70926084153425) (lf 117657408552976)) (node (lf 127005875364007) (lf 5436416017) (lf 136905574121656) (lf 117659421818926))) (node (node (lf 13355835527) (lf 16174686353) (lf 14698569931) (lf 3506487)) (node (lf 14161207443) (lf 12416639157) (lf 1117024664621465768) (lf 3359083)) (node (lf 33537051025421) (lf 5436416071) (lf 64329148424243) (lf 14630469656)) (node (lf 15637881001) (lf 50033618214931) (lf 8658067577) (lf 131953610063926))) (node (node (lf 11476770955) (lf 102816485367955) (lf 1135026967093543068) (lf 3293509)) (node (lf 3691175955) (lf 1414162721943142426) (lf 15772442795) (lf 3424627)) (node (lf 1319069) (lf 6107537483) (lf 68727597867123) (lf 10469810204)) (node (lf 129205167055019) (lf 1744981) (lf 3383707) (lf 15435874371))) (node (node (lf 3154255887) (lf 12416622771) (lf 893029) (lf 3342675)) (node (lf 48929945329673) (lf 11658900734476825231388) (lf 132507057627309) (lf 3359103)) (node (lf 1482925) (lf 5167996941) (lf 1135041812513849524) (lf 14631067738)) (node (lf 15906218125) (lf 1540279456911474710) (lf 3408159) (lf 128657491050586)))) (node (node (node (node (lf 1335443) (lf 133057014022256) (lf 1335443) (lf 1335443)) (lf 62125695639569) (lf 14564384969) (lf 3408175)) (node (lf 1204243) (lf 101167352037526) (lf 66527500755017) (lf 3309923)) (node (lf 6107389979) (lf 6912925767) (lf 13577312604388730732592) (lf 131951059927056)) (node (lf 1384489) (lf 16174948557) (lf 2072701) (lf 128654538260526))) (node (node (lf 7305658333200028598407) (lf 63225610018867) (lf 1794261) (lf 3391803)) (node (lf 15944596496403) (lf 136901614297257) (lf 1925227) (lf 3178861)) (node (lf 1279055281468375052) (lf 7047094345) (lf 1666395090623021106) (lf 16107044888)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 3162371) (lf 12482797626))) (node (node (lf 13624500363) (lf 133602945163411) (lf 14497218720) (lf 3244363)) (node (lf 5838659591) (lf 12550815898) (lf 62129722712109) (lf 3375481)) (node (lf 417827) (lf 7181393995) (lf 68727329415221) (lf 133051376877596)) (node (lf 1417261) (lf 14564368595) (lf 3375377) (lf 16643981379))) (node (node (lf 122891) (lf 1499191) (lf 57731273252903) (lf 3408215)) (node (lf 10330573011789929414664) (lf 1507488) (lf 1974507) (lf 3473791)) (node (lf 56628003282983) (lf 14027432077) (lf 66528306077753) (lf 15704809578)) (node (lf 25841409253391) (lf 118211661586583) (lf 3522847) (lf 138553095848026)))) (node (node (node (node (lf 1543626759) (lf 138554706460786) (lf 1543626759) (lf 1543626759)) (lf 11879702673) (lf 16711885001) (lf 3522863)) (node (lf 3422740499) (lf 66524279136309) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 120409073885339) (lf 98531217821732469624815622) (lf 16175177905) (lf 10469212184)) (node (lf 3825606697) (lf 16174948497) (lf 1711438235534524524) (lf 138550143057966))) (node (node (lf 92368641532038) (lf 63225878470707) (lf 16980336853) (lf 3277117)) (node (lf 116560313360530) (lf 1531963) (lf 1630362445917470794) (lf 3285391)) (node (lf 157231907782670) (lf 15638012103) (lf 133605898215603) (lf 10469269532)) (node (lf 58827831861259) (lf 133605361361107) (lf 3260675) (lf 126456320278586))) (node (node (lf 42333143965709) (lf 8929043885775664726162) (lf 106994141352965631956762658) (lf 3408207)) (node (lf 100065692762246) (lf 68723570860085) (lf 68727060930605) (lf 3187075)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 139104933028083) (lf 11678277678)) (node (lf 7315234859) (lf 16443449557) (lf 3424531) (lf 126458199326806))) (node (node (lf 96216999387271) (lf 30239992635415) (lf 1612345848116068390) (lf 3539287)) (node (lf 1269787) (lf 614467) (lf 1925295) (lf 3309953)) (node (lf 56628003266567) (lf 183623811153990) (lf 13872528070710125199416) (lf 16241680498)) (node (lf 1360112928808026126) (lf 118761685827734) (lf 3260709) (lf 16241279077)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 190221619183690) (lf 3359031)) (node (lf 10403094675) (lf 66524279119897) (lf 136904835915945) (lf 3211625)) (node (lf 981886983818403986) (lf 126458200129735) (lf 132506789224625) (lf 12214255640)) (node (lf 15637749927) (lf 63227757764691) (lf 1711436585663037500) (lf 119858981978166))) (node (node (lf 2885902347) (lf 92487031301390908245950482) (lf 1745053) (lf 3178821)) (node (lf 3691192343) (lf 32439015923739) (lf 15906726115) (lf 3457393)) (node (lf 19193315342) (lf 15638143177) (lf 1099011914909499570) (lf 102265050841116)) (node (lf 129204361732267) (lf 133605361344659) (lf 3449251) (lf 136351925076026))) (node (node (lf 1171471) (lf 4094074931) (lf 133056343859362) (lf 3539279)) (node (lf 48929945346069) (lf 68723570810909) (lf 139104127639757) (lf 3416479)) (node (lf 1417379) (lf 128656552321162) (lf 139104664576181) (lf 12483584058)) (node (lf 11611234445) (lf 48934106587207) (lf 3375389) (lf 136353804124246))) (node (node (lf 44531361882121) (lf 1396146124410372118) (lf 15638257831) (lf 3440987)) (node (lf 6107144219) (lf 1679561) (lf 62129722695761) (lf 10939924496)) (node (lf 100617059377319) (lf 1712209) (lf 136905641238713) (lf 16912769148)) (node (lf 11745452199) (lf 48934106603545) (lf 3211559) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136240dc3b907e1 0xbec23944d988ce 0x54423a481d85ea 0xcec182481f8296) (w 0x208e03381f29043 0x1842412c6e90bc9 0x43c09d48278da6 0x1a5436985e89053)) (q (w 0x20b607b82ce9057 0x1af2417c6d30da1 0x1832368c6d10da6 0x12243c6460d8dd2) (w 0x4fc41286ce9063 0x20d624485749067 0x20de3f2810f0f6d 0x20e62e386e70b49))) (q (q (w 0x1b9a41dc6e90d9d 0x1ba4316483d8dd2 0x20fe2e086968c5b 0x20f4367484188f2) (w 0x20d4421c5a5107b 0x20ee41d861e908b 0x17ba423c6e90d71 0x212e09e88498b8a)) (q (w 0x21362d286f3021e 0x7c22e9c6890ba5 0x6ac168484f82ea 0x214e30686b890a3) (w 0x169242ac24d0599 0x17b42e188578de2 0x184c36085ea90b3 0x2176087813c90b7)))) (q (q (q (w 0x4242fc1b303e5 0x1862430c15704a2 0x57411f85f10dae 0x218e13585688c33) (w 0x169c2a982d70b31 0x82c24a850c90cb 0xccc19d83f690cf 0x15f4368850c90d3)) (q (w 0x21ae2d384cd0912 0x4fa436c85b0279 0x99c129486f817e 0x21ce0f085a290e3) (w 0x1b6a43ac7630021 0x1b0432d48778b8e 0x21ee11182f290f3 0x197243ec393089d))) (q (q (w 0x21fe30a865d8d12 0x9f42dfc5bf0c45 0x19ee374867a9103 0x18ba441c5c30c65) (w 0x221e2f388858dbe 0x42441c8830d05 0x19ec36d47678ece 0x222e3bf80109113)) (q (w 0x19223afc75f0021 0x17ec17e888d8b7a 0x224637685a4911f 0x224e220843d0609) (w 0x7d444ac5c10c25 0x484005811e912f 0x486374861e823f 0x189a30fc83b04f9))))) (q (q (q (q (w 0x17b413e88998b86 0x227636986709137 0x22861f4889f8bd2 0x1b3c336c6e90cd9) (w 0x211c2f248a387d2 0x22962df85e88bcb 0x229e28985c50d85 0x8dc2f6889904fd)) (q (w 0x22a62e286769133 0x1bba3adc75b0021 0x22ae2d286130d82 0x171430b48ad83ea) (w 0x22c633b81f5115f 0xc12459c21105e1 0x1b7c36e44398872 0x170e2e185ec916b))) (q (q (w 0x17ca45bc19f02d1 0x22e60ae862b0db2 0x1dfc3cb821102d1 0x22f645081389177) (w 0x22ee45d82150f2d 0xbf23b1c76302d1 0x1dfc0b448bf8c7e 0x5742de85fa8eff)) (q (w 0x17ee2ab85888b7b 0x230617681dd0599 0x16242c5855b116d 0x12c16648b782a6) (w 0xa42462c2cf1187 0xbb2463c15302ae 0x221431048c98432 0x233613f82c31197)))) (q (q (q (w 0x1952467c5570a75 0x1ba432a487790ee 0x234e36f867c91a3 0x235e21088d58cde) (w 0x161246cc8a5026d 0x21e42f548db8aae 0xfa246fc37b11bb 0x188a454c6291152)) (q (w 0x8741784623904e 0x1cd42d4872e904f 0x238e208858a91c3 0x4fa472c8df027d) (w 0x184e30985c10bd6 0x1f92473c8a1027d 0x11da474c801074a 0x196c1bd48eb8912))) (q (q (w 0x1d5c00848ed8b82 0x231e463801091df 0x632309c61303e9 0x3f43a448f182a6) (w 0x1a2437848f38f6e 0x4fa2f6c5ed11eb 0x90416648f790b2 0x17062e086be91f3)) (q (w 0xb1247dc6e90d4d 0xad247ec2dd0366 0x1b1a47fc16302ce 0x211c35346c78da6) (w 0xdac1af49018972 0x5d43f24903885a 0x1b7c31049058f3e 0xb32484c6c5120f)))))) (q (q (q (q (q (w 0x24360d5890b8456 0xb3a487c6cf0af9 0x1b5c2d7491184ce 0x57400185f11227) (w 0x245e0d781b5122b 0x9ea362c6df0d89 0x16bc00149099212 0x1a9c25c45af8b62)) (q (w 0x22d435d45b18b8e 0x1a9e14e88808b8f 0x1aee13e883b0af9 0x18bc41dc6df0c1d) (w 0x246611182ec9103 0x246e3df81b30f29 0x166a2e2c5c50c69 0x5d423c491d8a8e))) (q (q (w 0x117e0ac845e923f 0x7d2316c62d0db5 0x1224487492190a6 0x248e244857c921f) (w 0x1c9232ac8470ca9 0x10dc21c4847853a 0x2fc46c827a886f 0x10a41684439853a)) (q (w 0x249636086aa91b3 0x12ea493c2370585 0x1b7c35449298366 0x168a310c6211257) (w 0xbb2496c4cb0a8a 0x214c0f9492f8556 0x1aa641d86a890a7 0x18fc330c6d70cc1)))) (q (q (q (w 0x24c610285109077 0xc82499c4cd0b39 0x24d61fc83f3066a 0x144249bc3b90859) (w 0x112c1f94939899a 0x24f636986949277 0x15da49fc4310609 0x187e14e84890c3e)) (q (w 0xfca4a0c3d50609 0x103c18249438146 0x188c0f849458816 0x251e20b83048c47) (w 0x117a483c9070cf9 0xc124a4c4c909ea 0x9ac2b3494b87a2 0x24fa4a6c5850b16))) (q (q (w 0x100c2bc494f885e 0x254e11582d292a3 0x16142c481a70951 0x255e0d1858a92ab) (w 0x14324acc9250975 0x229c30b495b88da 0xa340ce88f08c2f 0x424aec291114f)) (q (w 0x8a4178471b8e36 0x18fa4afc16502ce 0x18fe17e80031226 0x2cc05780350062) (w 0xbba489c0f101e6 0x13dc22e496190e2 0x8d448a496389f2 0x68415a4965845a))))) (q (q (q (q (w 0x25a617882ef12cf 0x113a4b5c3930609 0xc0c20c896d86da 0x934169496f85fe) (w 0x25ce15582ee92e3 0x8a2447c88f02b9 0x4143a149758346 0x12942c249778fa6)) (q (w 0x25ee126829092f3 0x14e24bec3b907e5 0x104c2c2497f87b2 0x69c2c44981894a) (w 0xcd41f949838b0a 0x19c381498587f2 0xdac21649878f02 0x262e060813a9313))) (q (q (w 0x179a4c6c24d0a85 0x20f42bc498f8dbe 0x26462a3883d8b4a 0x107c4c9c8d30dd5) (w 0xa8407949958b4a 0x241c13d49978066 0x241e1d282370842 0x26661a383510c7d)) (q (w 0xfca4cdc8870589 0x229409f499d8822 0x14d42b2499f84f6 0xdc427649a184d2) (w 0x269626684b69347 0x20a44c7c98f0cf9 0x18fa4d3c10f0846 0xf9406489a9873a)))) (q (q (q (w 0xe9c4d449ab87d2 0x11cc246817a9353 0x1bbc2d249ad88f2 0x1a5c4d8c6c1135f) (w 0x1a1c30189ad1367 0xc3c06780030b72 0x26a41f580c906a2 0x11cc1bd80190916)) (q (w 0x19c434a865b08f2 0x1bb437786d30d82 0x122e1a38351061e 0x25aa301c415128d) (w 0x3fc211438f871e 0xba42c54947869e 0x1b04340496b8a36 0x12f420f86ab8d56))) (q (q (w 0x9a416649ad869e 0x26de07e813a936b 0x17b62d285ed0279 0x1a2436449b980ea) (w 0x14ea4ddc6830a52 0x229413d49bd849a 0x4fa4dfc13b114b 0x4ea4e0c3e7113e)) (q (w 0x228409d49c390b2 0x25c60e489709143 0x16924e2c19b11e1 0x272636f89c78dd6) (w 0x43c4e149cb8dba 0x273e02f88f6939b 0x23d62d288f50ce9 0xc841fa49d187d2))))))) (q (q (q (q (q (q (w 0x2756045870093a7 0x1b7636e86df0dd5 0xbf24ebc9cb0b2d 0x69417946498c92) (w 0x276e201871c93b3 0x12244eec9b308e5 0x12fc29c49df8f22 0x19d6344867493c3)) (q (w 0x16724f1c0d113a1 0x278236ec5a50dba 0x171437949e187b2 0x18a24f2c5a5058e) (w 0x9ec37986298c7a 0xb7439d49e78b4a 0x27ae16e86dc93d3 0x27b61f8802b07e5))) (q (q (w 0x19ca4f7c2dd0585 0xbca4f8c3e90d82 0x26c435f49f3834e 0xbc24d8c50b0d7f) (w 0xb343c149f58446 0xc841f849f785ba 0xabc2c549f993da 0x27f6208895493f7)) (q (w 0x27864f083710609 0xa344ffc02911e1 0x27c434b4a018516 0xa340b289fe8d2f) (w 0x27c643185690516 0x16924ffc0d10275 0x15f2378c6f10b52 0x281614e8a039086)))) (q (q (q (w 0x27864f083711295 0x11ca4edc9db07c9 0xaac1454a078912 0x190e32182fc9413) (w 0xb14317c9c90c5d 0x282e24d85849393 0x27e2506c2ad051d 0x43c1634a0f8822)) (q (w 0x284e44987969423 0x5242274a158b52 0x278c50cc3fb142f 0x1c041bf878d061e) (w 0x4ea4f1c7910712 0xddc06883eb083a 0x1bcc31e85ef061e 0x196c37686d30ce2))) (q (q (w 0x1e342d286ef0d82 0x1e043c3841d93c6 0x17be3c88a15141e 0x17bc4f1c4310f11) (w 0x11043cb45ef860a 0x28760cf84a89437 0x26ac4cc810d0845 0xfa41d3839d019e)) (q (w 0x1bac36f867d07ca 0x286437686d30ce2 0xdfc1c483850e02 0xd843c587550f0a) (w 0x19c63c6830f0f22 0x8ac3c181ab1421 0x11442a1898d0992 0x19c41bb83450916))))) (q (q (q (q (w 0x9bc3c587550f0a 0x1bcc31e8635061e 0x169437786c10cb6 0x27843c88a150f1a) (w 0x283c3c385ef060a 0x108a245c30513c6 0x191c17e45ef821e 0x191e22885388c6b)) (q (w 0x1a5441a84730a8a 0x1bb437486d30d9e 0x19c624485ab0dce 0x14e42a182690ad1) (w 0x19c633885a49357 0x1e343c887950b56 0xbf4446860493c3 0x1544150817b111b))) (q (q (w 0x1a5441a857d08ea 0x1bb437486d30d9e 0x1e1450285a50dce 0x12242d5878b0eaa) (w 0x163c4d584510f2a 0x1e444f0830b0626 0x27e41fd871d0f1a 0x1a56245830506c2)) (q (w 0x12242d5830f13b9 0x11443c687910f2a 0x1e1c245858f1356 0x1262245ca130d2a) (w 0x6562398479032a 0x4f2245c4ef0915 0x1a5632d86c10bd6 0xbf2373c06906f6)))) (q (q (q (w 0x1bb61d886e99076 0x2552341c6890d05 0x1564181860309de 0x46c21646898916) (w 0x2776068827a9077 0x1e324f0c8450f21 0x27843c64a1993be 0x304451857493c3)) (q (w 0x1c7418784890806 0x27e43c384ef0f22 0x15143c686890f2a 0x122a451c48b07ae) (w 0xc3c3384a1f8816 0xfec3c684ef0f22 0x1a243ca8a1f0f0e 0x1e1c18789de8ce3))) (q (q (w 0x14e422887950f1a 0x228c34489f909de 0x102c4fc46718ce2 0x18be31782c29147) (w 0x277e3c68a070f21 0x19c42d3843d0f2d 0x122e24586890f2a 0x19c62d289930841)) (q (w 0xf542274689820a 0x28661878a189327 0x122a50fc30f06ed 0x3fc210448b89ea) (w 0x19f636f867d1443 0x23da375c5a50dd6 0xf442454a2380d2 0xa440ce818c944b)))))) (q (q (q (q (q (w 0x13bc20e418d851a 0x29c056818d0f02 0x1d5c51283c3000e 0x6363c387890916) (w 0x1baa20ec1490e01 0xc14221873b0736 0x122c3c4818d076a 0x1d5e034813c831b)) (q (w 0xc1c1bd4a2581fe 0x2e436083f70cb6 0x1a42d288f70dde 0xedc49f465b8e02) (w 0x1e4450a848b031a 0xab42c4418d89de 0x11760ac845c876f 0x62a12cc15704b1))) (q (q (w 0x564230418b82a6 0x95e0ab825688c3 0x9520e5c1550395 0x55c129425582ae) (w 0x7360aa81cc84a7 0x258a377c15710e1 0x16ac41a487182b2 0x125e2328496906b)) (q (w 0xd5a18bc2f5062d 0x5340dd435785ee 0x126623284988377 0x8fa2aac4690aa9) (w 0x53c11e423f829e 0x5ee0a5817a847b 0xec226dc46709b5 0xbe41d643b185f2)))) (q (q (q (w 0xebe17c83ae875b 0x5f20dcc14d0371 0x54422b417d8296 0x11560a8845488af) (w 0x219a22cc15108b1 0x55c4b048678b56 0x18660a7861892c3 0x266248bc14d122d)) (q (w 0xbe44d4496385ee 0x16e62dc80029333 0xa2ddc5bb0005 0x16d400145b38b66) (w 0xe2db80028b6b 0x112011c5c90045 0x172c02245b78b9a 0x2762eb809c808b))) (q (q (w 0x5722e4c5f102b9 0x17d40ae45cb8be6 0x175e2fb815c8b9b 0xbf20aec5f902b9) (w 0x191417e45f18c82 0x17ce33583cc85fb 0x16921e6c6690799 0x1bd42d645a58de6)) (q (w 0x17de37b85ac8beb 0x17822d6c6f90b59 0x1b7c02245e18dbe 0x177636985dc808b) (w 0x174204ec6d30139 0x1b042db45d18d82 0x175631e85d48b6f 0x8a2f1c63d0bc5))))) (q (q (q (q (w 0x1b5c34540238c7a 0x17f636b85fc8bf3 0x16ca303c6d90c0d 0x1b642e545b38db2) (w 0x17c636c85f08b97 0x180231ec6cd0d19 0x1b3435046018d9a 0x16d636685b48c83)) (q (w 0x190a2e6c6cd0b99 0x1adc00146438d9a 0x175e35b85d68007 0x194217ec6b705f9) (w 0x1a1c33246458d0e 0x16e634385b88ca3 0x181231ac6870c69 0x18ec31c46058c76))) (q (q (w 0x16ee31d85ba8c73 0x420a9c1530021 0x564008416182c2 0x5560aa801082b3) (w 0x420abc1570021 0x1dac008415f82be 0x19963bb80108c77 0x42334c7730021)) (q (w 0x1dec008466b8e72 0x1a2e3b780108d0f 0x5a2008c6ff0021 0x340b440098012) (w 0x3e0078168801b 0x11520b4c2fb08ad 0xbec22c445585f6 0x5a6231816888af)))) (q (q (q (w 0x115a22ac46308a9 0xf4c4d0445788c6 0x10041fe863488b3 0x63627a818c8803) (w 0x25fa346c34f143d 0xc141e8818d08ba 0x1ade46986568d43 0x1e02360c8850585)) (q (w 0x4144f746cd855a 0x1b5e14186ee8da7 0x1b660c6845d0a71 0x55a36fc0ad0a75) (w 0xf0a379c00d0012 0x1bd629c86df8dbe 0x1c7437bc10f1315 0x1084082873a8df3))) (q (q (w 0x170c37c46ff8886 0x234c4e3473990ae 0x1dbe1a789948ed7 0x6343c787738736) (w 0x284a36cc7890db2 0x1a44cf47778b4e 0x1c0438e8781017e 0x25b41158149055a)) (q (w 0x1ddc3ca85890526 0x1b640c6845d0a76 0x104436f477b8d42 0x14e43bb87950ef6) (w 0x1a84181845d0db2 0x11044d546d9831a 0x634350845d0606 0x123c248888e8dbf)))))))) (q (q (q (q (q (q (q (w 0x1dee2bf82ec8eef 0x13343c8896b0a42 0xdc41b689cb0b2e 0x155c3cb85450f1e) (w 0x25b40c686d90dbe 0x134c25b496b8d42 0x18d44cc815d06aa 0xa540bc8471061a)) (q (w 0x9fc1f4839d0326 0x1e0406283e713ce 0x24ac33a8629049a 0x271c42b85a50f06) (w 0x10443c3871d0e72 0x150c115896b07f6 0x11743aa87850f16 0x1e2435083610f1a))) (q (q (w 0x155c3cb818d0f1e 0x166a1aac6d90dbe 0x72a36fc44313d2 0xb340b387398096) (w 0x25ae4498569059e 0x265600380a712b9 0xb3a4d0c11d059d 0x272c36f49a98156)) (q (w 0x224c3cb896b0f06 0x14d42a2818d0606 0x25ae35086d906aa 0x271c469882d0841) (w 0x1bfa4f4c39b0f12 0x1e0c36f86db0cf6 0x1e5c1cd878913d2 0x27a635f85108dbf)))) (q (q (q (w 0x1a844b585570dbd 0x1b641aa85350a8a 0x1e542d38a1a86ab 0x262a4b5c6a10dbf) (w 0x1c7407f8947131e 0x283c3c384430e76 0x27be350818d0f1e 0x25aa509c44b05dd)) (q (w 0x263c09e496b93de 0x1c0407f806913df 0x110c0a4841f0e76 0xf0c208834f12da) (w 0x1e3c3c483031352 0x16e430e4a1f8736 0x98405f80bd047e 0x4ac38e89a70122))) (q (q (w 0x12cc08287550f0a 0x1b4c162859f036e 0xb742f185c50db6 0x1cec342867b020a) (w 0x1e3c3c484430dfe 0x1e0c3cb839b0a8a 0x14d436f8557143e 0x148c36c835512d6)) (q (w 0x2463c486a1031a 0x215c11fc5c31315 0x23d406083e684c3 0x4fa1aac3fb0e3a) (w 0x1c0406086d980d2 0x1a8421880908dbf 0x1a8636085e68123 0x150a360c3d112fd))))) (q (q (q (q (w 0xdf237fc53b07a6 0x1a0c4a3496b8d2a 0x13c43c8497f90ae 0x26bc49289a5143f) (w 0x1e242288797069e 0x10bc21e86c10f1e 0x289e0c68091060a 0x1e444d28925135d)) (q (w 0x15645054a298f1e 0x191e1cd86469457 0x288a516c0a70785 0x1a42517c7010182) (w 0x28ce0b48a318b76 0x2694039806f0176 0x2124492813d0276 0x3fc4a386850d02))) (q (q (w 0x110c39d4a35869e 0x1d543c2871d146a 0x28d63c787910a46 0x279c51bc29305dd) (w 0x8ac1268781018a 0x2442358a349473 0x23ba0c6c18d144e 0x28d6006800f0012)) (q (w 0x4fa51dc39b0a79 0x13c40c64a3d9092 0x1a541bc418d8122 0x20f251fc0690d2b) (w 0x63450d4a41853a 0xe2434a418d944e 0x3fc4c54a1b80d2 0x1e4426686dc9487)))) (q (q (q (w 0xa4c17646dd8f1e 0x27a626689e8948b 0x636513818d13c5 0xb3a4f1c39b07cd) (w 0xc741fc4a27849a 0x24450a8a1e948f 0x27e43c34091831a 0x285610282f0831b)) (q (w 0x287e032831306f5 0xdda524c3ab12c5 0x25fc3c74a4b860e 0x293e4e5859a949b) (w 0xf9a528c8890841 0x100c060842111aa 0x1c7407f818d074a 0x1cec048879307a2))) (q (q (w 0x1e542178789087e 0x107a0c6c30507aa 0x13341a785971112 0xdda529c4f50f1e) (w 0x13341a7859710ee 0x21dc27a878e90ef 0xe943c383f1060e 0xdfc3cb887794a6)) (q (w 0x1e5c2a3818d0f22 0xf4421787890f2a 0x1e4c18283d5087a 0xe243804a538122) (w 0x151c227814910ee 0x2443c987950f2e 0xf441ea8a530f22 0xc1421e842f0f12)))))) (q (q (q (q (q (w 0xe943754877831a 0x634278887694a7 0xf641ea8954831b 0xfc243bc18d060a) (w 0x98223ec78708fa 0x1cec52ac71d01fe 0xf5443b858508fa 0x1e2421f83d907a2)) (q (w 0x11f60c68305085e 0x11cc20f86830d31 0x1e1a34cc34f061e 0x2443c98a53141e) (w 0x1cec217878907a2 0xf5423e8a0b087e 0x6360c6830507b2 0x11f615882b31469))) (q (q (w 0x293a43bca510b35 0x21e41be4a4f85ba 0x1b4c293842094a3 0x227c09c45278b36) (w 0x26fe11b89be94a7 0xfc252bc0b91385 0x234c2124a4b9496 0x296e05c83f694b3)) (q (w 0xd563c383a506a9 0x297620180c11381 0x17b252cca59138d 0x298607f8a5f80d2) (w 0xf9425b89250ce5 0xe941a7830f08a6 0xc3c03488bc94c7 0x27b405188ee917b)))) (q (q (q (w 0x13d44f048ef87e6 0x3f43ab49e18a8e 0x51c380873b14cb 0x13544474a678292) (w 0x8142894a6989ae 0x15f4149856f05e6 0x1b3c2ba86b90d9e 0x295652a87868adf)) (q (w 0x23da535c5c50da5 0xe6c1f94a6d8182 0x149e082852694df 0x2652538c96d0319) (w 0x28943804995815a 0x1cec2d281491092 0x28963c48a71028e 0x3dc538c22b059d))) (q (q (w 0x29d6363867e94e7 0x26424ddc9bb083d 0x2443c983fb146e 0x11040c64a778f2a) (w 0x29de5128a770f2e 0xeba53cc05f06f9 0x16f435a46e98dd2 0x29e61838a7894f7)) (q (w 0x125428981970aed 0x29fe266859694fb 0xfdc1f880a70789 0x2a0e1cd84209503) (w 0x14ea542c22705e1 0x5c2dd4a878abe 0x2a261bd8377007a 0xf941f480990761))))) (q (q (q (q (w 0xec454486669517 0x2a261f283e90132 0x198c245832505f9 0x1e2c1f28a8b0736) (w 0xbc2331c7930f0a 0x89c1794a8b8286 0xddc01e8356951b 0x3545234a8f86f6)) (q (w 0x190632086b0948f 0x29fa358c31907e1 0xc741fb4a7f8a8e 0x2a4e08a82d09523) (w 0x293c39d4a958392 0x1e4c3ca8547086a 0xaec2cd4a4f8f2e 0x234c45a852d0842))) (q (q (w 0xe9444889c70d8e 0x151c3c38a4f0f12 0x293e3ca87970f26 0x1e0a498c93105e1) (w 0x14042bb4a4f949e 0x8ac25882c0952f 0xc3c248853b08e6 0x16f4278878d08ba)) (q (w 0x15142a985510c92 0x16742cd84d309a2 0x271c2e2893d116a 0x13bc3c785a51122) (w 0x1e543aa87850f16 0xb7404883250f0e 0x1e5c52784350e76 0x28643c644b18f06)))) (q (q (q (w 0x1a3c22b84f51433 0x166c26a85510c6a 0x12bc4e388b50b3a 0xb7425887910dba) (w 0x1e143c584350e76 0x1e0c3c387970f2a 0x293c04883250a46 0x212437c87868963)) (q (w 0x12c43c487830b4a 0x1b761d2876e8963 0x13bc3c784310f12 0x1be63c98787031a) (w 0xbbc1fd82931079 0x1b7c38e4a4f889e 0x151c3c38a4f0292 0x1be41c987950f26))) (q (q (w 0x1b7e2d288490f2e 0xf9237cc0cf12c5 0xe6c1f24a99861e 0x26ac1cd89da9537) (w 0x13c43c6845d061e 0x1e542778891113a 0x1b7c04883010f0e 0x1c7420189e08dbf)) (q (w 0x22d43c88a7f0f1e 0x26a24edc797138e 0x276c3c34a9d815a 0x276e3ca86df0f26) (w 0x28be38e8149145d 0x2a7e16781dd0e71 0x28e651c82cd05e2 0xc3c33183811511))))))) (q (q (q (q (q (q (w 0x154451c84f50f1a 0x113c1fd871d149e 0x1e5c3ca87550f0a 0x224444e84b10f0e) (w 0x1b7c3c888570cba 0x198e20d89db0a46 0x1e443c784cd1261 0x1002498c9af0b82)) (q (w 0x142c2b7868f06ca 0xc3c244845706ee 0x12bc27a878d1432 0x1e2c331837f1262) (w 0x1e1c3cb87950f0a 0x170442b865d1072 0x148c36f8791135e 0x10063c38a2f13b6))) (q (q (w 0x28e42b7c4f50f19 0xfec2be871d0912 0x198e448882f0f22 0x24c428984f51061) (w 0xa4c331844f06fe 0x1e5417882ef040a 0x170425887870f2e 0x276c36f8791135e)) (q (w 0xbfc2008447028e 0x10064ed80910602 0x142a258c1c305a1 0x2a021c0c38109aa) (w 0x21f2331c3010666 0x2a0236fca77081e 0x113a418c3010632 0x2e453749318cc6)))) (q (q (q (w 0xc1c18c89de93b7 0xee44d583f108a2 0x28924efc3010f2a 0x14b2517c18d0862) (w 0x112c36f4a398736 0x10040c68a2f0862 0xfcc1158a388dbf 0x1e0c07b8a2f859e)) (q (w 0x170c05c8a670eae 0x224442b88f70d8e 0x21f40a4870100d2 0x151c20086df081e) (w 0x1b7e3ca87970f26 0x10c453b844b1449 0x11542944a25831a 0x16f424483c90d22))) (q (q (w 0x29f4289899114d2 0xbbc1bf82050526 0x1b1c2a3844f05e2 0x26bc2e08891105e) (w 0x29f45344a3989ae 0x1c044f084050712 0xb7c51c81490e3a 0x1e143c584350e76)) (q (w 0x1704448882f0eaa 0x28942078325135e 0x29fc3c785970802 0x1e444e388b50b36) (w 0x1e4c3ca85470dbe 0x51c49846df8f2e 0xc0420786df088e 0x1b7e2008a2505fe))))) (q (q (q (q (w 0x1704498ca150a25 0x1e3a4f0c489135e 0x27843c684f50ede 0xfc41cd83b90f12) (w 0x113c3c8837f0666 0x244207879510fa 0x179a512c4010dbe 0x13bc4ef467d8cfa)) (q (w 0x117409f85e9127a 0xfc41f983190172 0x1a422383b91356 0x28940a381490e02) (w 0x24417f8301081e 0x258a200c4010dbe 0x4ec1d183ab017a 0x1c7407f84210846))) (q (q (w 0x1a0c36fc7550f16 0x1cec3c488570b86 0x224c2228433064a 0x29324efc7930802) (w 0x1e24222873b09de 0x1e32512c4010866 0x25fc3c784f513c2 0x1cec3ca844f06fe)) (q (w 0x10042198789088a 0x5ea4bfca250f22 0xa8414e80c30c0a 0x15f423b83e90d22) (w 0x2864244830f08ae 0x1e5425784f50f1a 0x24f444e89df0a46 0x29343c88891105e)))) (q (q (q (w 0xfec20787870e3a 0x1e24222873b12fe 0x10044ef80910866 0x93414540c3944a) (w 0x25fe46e83788c0b 0xe9c4e186f90845 0x234c37580ff073a 0xc943aa878b138e)) (q (w 0x10cc3c484450e76 0x1bae20089df0122 0x3fc4e189db0841 0x1cec22589c711a6) (w 0x30c2198789088a 0x30e37587870802 0xbb218dc31b07ed 0x99c12c4401855a))) (q (q (w 0xfaa375c291051e 0xc1237cc3a90192 0x2532206c413081a 0xdb441049df87b2) (w 0x12844a6482187aa 0x12744a649e18602 0xd142138a4a9433 0x21c071813e884f)) (q (w 0x674142818a944b 0x62e1fb84850052 0xa162b182a90b0d 0xb3416880a904ad) (w 0x128428587909473 0x1744ea4a4b890e 0x70c0e4805f00d2 0x2e42648205027e)))))) (q (q (q (q (q (w 0x1e441fb84cb0a26 0xcdc1a0833d1496 0xd0606184870942 0xc044eac33d1299) (w 0x293e4248756949b 0x194a20ec3890839 0x2a3c03780730b76 0x1be618786f906f6)) (q (w 0x2e41a089b70f05 0x1be43c383f7084e 0xcdc3c88381083a 0x25344f0844f090e) (w 0x1e5c3aa8785149a 0x1ae422f84350e76 0x19d432e85c31072 0x28643c6879310ae))) (q (q (w 0x1e242178431031a 0x292a1a0c4af0186 0x113c3c8841d099a 0x1e3c526894d13c2) (w 0x63441c86b90f2e 0x30c3c4842f0862 0x1b1c29443418682 0x10cc1a0441d9122)) (q (w 0xe6c4c443418f12 0x30409d83e701ee 0x19d42e1871d07f6 0x1e1c3c4860310ae) (w 0xd0606183410822 0x270a37cc241059d 0xc0c0c64a1981ee 0xffc38e418d8602)))) (q (q (q (w 0x1e143c583850c92 0x292c09a837a9497 0x11dc04a801d0b76 0x1e3418783e507d6) (w 0x108420f804109ea 0x19d4341893d0702 0x215c44886b90cba 0x25343c884871072)) (q (w 0x30c3aa878509de 0x1e4c1d28797031a 0x5942b3401d8682 0x13d44fe83818952) (w 0x2534540833709de 0xd0420d801d0f0e 0x1cea00ec18d0186 0x224c19284450dbe))) (q (q (w 0xd0442b85c30d06 0x165a00ec01d0f26 0x28a436d876f0a4a 0xd041a787931072) (w 0x743c78791099a 0x634061894d0936 0x2a043c345258f2e 0x253236fc307061e)) (q (w 0x24f436f8473090e 0x14943c684531122 0x743c787930836 0x14960c680c30682) (w 0x1e3c1a086dd0f25 0x20c444946dd803a 0xd0420d86dd0f0e 0x190426d46dd8a4a))))) (q (q (q (q (w 0xda427f81d7032a 0x11cc25b84bd065e 0x197449e892b06ee 0x1b7c42b8891138e) (w 0x163c36e878d08a6 0x1e3c1a7818d0a4a 0x30c2b5878b003a 0x763c983410836)) (q (w 0x2a62197c3a31491 0x10441aa4525874a 0xd043c9801d0186 0xd0647a8524803b) (w 0xd56245833707e1 0x122e12681c30599 0x4ea292c3bf0a85 0x2e41fc4641817e))) (q (q (w 0x23d61b683048dbb 0x15ba514ca9b0a71 0x13942d1456f861e 0x113c0a384469493) (w 0xcf417f818d0836 0x30c00e8091082e 0x13240e187829497 0x1144533847d0f1e)) (q (w 0x11cc26584cd068a 0x197449e850b06ee 0x215c44886b90b86 0x206c3c3830f1072) (w 0x1e5c5258789089e 0x1e3419e8337090e 0x24420b8589093a 0x111a533c0c3003a)))) (q (q (q (w 0x1c02537c44f028a 0x299c50bc389142e 0x74048833d082e 0x10ac2644a678186) (w 0x1e0c3c784b10386 0xb7426584cd08a2 0x24f42cd859708e6 0xc3c41c88910db6)) (q (w 0x206c21a87870e76 0x156c51a8a4b0f12 0x1e5c20b8a670a8a 0x1e342528337090e) (w 0x30c00e8091093a 0x299e1268a009497 0x1e0c15d89e70d99 0x14d421080f7059e))) (q (q (w 0xfdc1f880b90736 0xa4c0618091082e 0x166c42b86830f12 0x742a288390db6) (w 0xccc537865a8d9b 0x162c17f818d0d9a 0x24420b8a4b0b0a 0x196e3cb80c3003a)) (q (w 0x26641f581350841 0xddc1bd835100e6 0x1e3c32d87870ade 0x1a0c2cb84d5099a) (w 0x215c36d865d0cea 0x1d543c587891072 0x16142a28797064a 0x7404884171496))))))))) (q (q (q (q (q (q (q (q (w 0xb743c1465b8186 0x10d4477811b0e76 0x109e1dc8427085a 0x16ec12f80cb13cd) (w 0x123400c85cd02f6 0x1e3422b847308f2 0x194c27a863d0c02 0xdec547803d0c9e)) (q (w 0x109c3c3856f06ee 0x135426b84cd0f1e 0x197449e85970b36 0x20e442b88910db6) (w 0x1e143c5865b0836 0x15143cb85230eaa 0x292c2c582930b0a 0x30c00e8091082e))) (q (q (w 0x32c1bf8a168197 0x30c00e8091082e 0x132c17485208197 0x21f441c86db0b2e) (w 0x12842c2858b0a8a 0x6340658791071e 0x30c00e8091082e 0x155c1db40cb8f2e)) (q (w 0x7404884170196 0x131c169417b8186 0x14ec07b81050f06 0x279c341822b0842) (w 0x2e40bd878110ae 0xcdc1aa83f70736 0x111439d85890526 0x155c2c284330f12)))) (q (q (q (w 0x30c00e8091082e 0x17e42e4417b8196 0x5ec52a418d88ae 0x10cc3c484450e76) (w 0x127425084fb0196 0x105c06585570b0a 0x76061801d0122 0x12a2061c2dd0a4d)) (q (w 0x114c23940cb8346 0xc042b0895482f7 0x123627085a2884f 0x11d2293c33d0b09) (w 0x4fa2b7c49102e2 0xab4177460181a2 0x194e05c89e28c7b 0x196e1de80d307e5))) (q (q (w 0x28d2366c2830a7d 0x263c0a047838446 0x278e087842311df 0x10824a5c36b1295) (w 0x186c11e4a1793de 0x292e24e85848c37 0xf9a181c30309d5 0xe941f24a55874a)) (q (w 0x29be43082ce87cb 0x270606083a51381 0xfaa487c839121d 0x29f620f8a7791aa) (w 0xa2a441c8830589 0x158c2c44a898456 0x28d42b18586951f 0x28d610e822308fa))))) (q (q (q (q (w 0x1c0454dc0ff1435 0x2a860a381490e76 0x113c551c4171125 0x1b7c1aa8786954b) (w 0x12741cd878d061e 0x112c21e88930842 0x27021aacaa50f12 0x2fc4cf4aa780d2)) (q (w 0x2aae2af85a29553 0x26ea556c43d071d 0xe9453184530b22 0x104404887870f26) (w 0x169c3ca83fb082e 0x27bc4a34a63869e 0x1a4557c0ff13df 0x51c380873b1563))) (q (q (w 0x1e3c531844f0292 0x1e4427884ef0f1a 0x1c02531c01d0b52 0x1c743c98149154e) (w 0x105c20880910f0e 0xfec5318797154a 0x1a642b689ba9567 0x15b61a78453074a)) (q (w 0x1684290821d0f05 0x15b43c986f50abe 0x224c207833f0f0e 0x1e343c7845d087a) (w 0x16ac3c884f109de 0x298c3cb8ab30f2a 0x16122b6c789003a 0x1b7c469855706aa)))) (q (q (q (w 0x1e3409e86e70bce 0x13d41c4806901fe 0xd3c0a4878f0e02 0x1cec21e844f1542) (w 0x298c3cb856d088a 0x28d429043558f12 0x1e4425085850b42 0x1e5c2b6889306aa)) (q (w 0x1e3a1aac78914c6 0x52427787011562 0xd543ca85ab0f22 0x15b422784450e76) (w 0x743c48a630f2e 0x10541ec858486ab 0x1e443ca838f0a32 0x146600e85a90b4e))) (q (q (w 0x149e04885570a4d 0x1b7c264834514f9 0xe9427a878d08be 0x9f22b6c7890f26) (w 0x107c0b586850c52 0x118427d834f090a 0x774062856d0f1e 0x1c741d282f10f02)) (q (w 0x168414982ad08fa 0x198c2c2858b0f0e 0x224c2268333067a 0x2ab42938793087a) (w 0xd5441085190f2e 0x2ab43c845278f12 0x1e5c29387950b56 0xd5600e83550a32)))))) (q (q (q (q (q (w 0x180a28cc0c5120d 0x169c3ca85278862 0x15b421987968adb 0x167a2b6c355003a) (w 0x8ac4fb85e7116a 0x267c26581e1027e 0xba43c08521017e 0x151414982ad08fa)) (q (w 0x1c7403485850b16 0x1e5425081490e02 0x1cec2d485a70f22 0x10d42188797060a) (w 0x742278433085e 0x239223ec56d06aa 0xe3a2b6c0c1061e 0x16a43c886df885e))) (q (q (w 0x11f41aa801d0f2e 0x11f6159858a803b 0x761aa84330039 0x15b21aac1e50b45) (w 0x9ac2d1456d80d2 0x1e3e10282ec8f07 0x161c3cbc3d70acd 0x154c2a88a689043)) (q (w 0x27de0828420920f 0xb4251ac5330991 0x100c38f4a63838a 0x71c1694a7d8f56) (w 0x2ab602581549543 0x29a2559c2dd0b39 0x1e7a55ac493092a 0x4342dc4ab7869e)))) (q (q (q (w 0x10fc1824ab98212 0xda426d4abb8886 0x3c006875a957b 0xf3c29c4abf8012) (w 0x30438f4ac187ae 0xf941d288d69587 0x235e1ea893e87cb 0x28b2473c0c111cd)) (q (w 0x86c17843cf879e 0x28b612882ce927f 0x14963ad88610a49 0x2b16124855b0a75) (w 0x2692013c02707ed 0x2a416646478c8e 0x3fc09e4ac785a2 0x2b2e0b581f49593))) (q (q (w 0x25524efc9df0b09 0x2b2a1c0c94d0702 0x9a412b4acb915e 0x185e30b81f4959b) (w 0x214e49c81b310a5 0xcd4567c9891281 0x55a568c3f907e6 0xf4447a4ad3814a)) (q (w 0x9a412948f5885a 0x150a56ac5430a72 0x9a42a14ad78772 0x150a56cc3b90a72) (w 0x2b6e1dc8ad904a6 0xb1256ec187051d 0x1aa425d48819102 0x2b8618c830495bf))))) (q (q (q (q (w 0x5940ce82590519 0x2452571c6eb11e2 0x1c12572c17702de 0x8dc2964ae7841a) (w 0x9fc0d5895295d3 0x1b14296495383e2 0x2bb645781f095d7 0x2452577c2690b45)) (q (w 0xbb2578c2fb08c6 0xcdc1fb4af3843a 0x1ac0fa4af5867e 0x7840f3805095ef) (w 0x130422c85a280a3 0x2b3a57cc2d1059e 0x2b3e1fc83f30632 0x13aa57dc31907ed))) (q (q (w 0x2bf617685a303ca 0x7c4160816b1511 0x3d2544c8af0b8a 0xb7c48b4aff8162) (w 0x166626685989603 0x16ce2d985ff02f9 0x2c0e02980551229 0x40608080af0255)) (q (w 0x168a582c4530a55 0x130446c4b0789be 0x1bd42c386ef0b46 0x2c1c182840d067e) (w 0x155c29d8539015a 0x123437948d99582 0x23642c4898304ce 0x155c29d8539015a)))) (q (q (q (w 0x2b061c486e691b3 0xdea584c0bf11ed 0xe242894b0b861e 0x22ae45581f6961b) (w 0x2fc587c07511ed 0x2c4e0ba88ac9623 0x1e8c38f830f11cd 0x2c5e1598008962b)) (q (w 0x2c663dd80fd0e99 0x111a58dc0d1133d 0xdf258ec44f0262 0x182a58fc7ff061e) (w 0x1992590c1b90b72 0x22332c00d0012 0x1bca591c2150422 0x1d7a592c2150422))) (q (q (w 0xde23afc00d0012 0x3c3af46b78d6e 0x2c9e1e883c48ebf 0x19541bc4b298852) (w 0xe241a789390cab 0x2cb61ec85649657 0x1bfc4314b2f8b46 0x13845974b318a76)) (q (w 0x2cd61e883c29667 0x72c1b884f309d5 0xb3259bc8730b46 0x21c429d4b3984ce) (w 0x2cf646d84469677 0x2c0a59fcaf50955 0x1a440b44b418066 0xdda5a2c5bd1687))))))) (q (q (q (q (q (q (w 0xd3c1bc4b47869e 0xc1c52886809693 0xac458b4a51883e 0x2d2e12b82ce962f) (w 0x2d2a5a6c1c105a1 0x151c4044b4b9222 0x1c542a38710969f 0x2d4e28b85a296a3)) (q (w 0x2d5627784f108b9 0xd525abc96d088d 0x155c2d14b598aae 0x2d7622987a296b7) (w 0x224046836f00b9 0xd441a389988113 0x2d7e0fd8b3886df 0x71c275c37109d5))) (q (q (w 0x9ac59c8b618b46 0x2d9613382b496c7 0x28ea5b3cb3905dd 0xc042234a3b8a8a) (w 0xacc1794b6985fe 0x28b4055853c96d7 0x13ae27585a296db 0x2d8c1774b6f84d6)) (q (w 0x2dc62148b3496c7 0x2dce1f989ed01ad 0xe461c883950609 0x16245bac33f1439) (w 0x28742c54b778b0e 0x2ddc2b383d70602 0x26d402582ce96f3 0x12242864b7b84d2)))) (q (q (q (w 0x117e299845e96fb 0x12ae29084f10955 0xbb25bfc5630b45 0x13742d14b818566) (w 0x2e161a784229707 0xf1454080070641 0x16a426689b0970f 0x69c19f84ac9363)) (q (w 0x6cc25c44ad8b06 0x2e2643f81f48b07 0x223a5c5c49d0609 0x1725c6c0350066) (w 0x2340458143008e 0xa2a023c2ff0672 0x21044d7405d855a 0x100c390408b88a6))) (q (q (w 0x100c343408d8f7e 0xab42c548418e36 0x2e4615582f2971f 0x2b412c4b93842a) (w 0x2e5e1348535172b 0x20325ccc5c11619 0x9a41454b9b869e 0xfcc5cb828c973b)) (q (w 0x27e25cfc2ad076e 0xbb25d0c3f1066e 0x29412c4ba38422 0x1a2a5d2c28f0516) (w 0xac458b800d001e 0xcdc2c54ba78566 0x11bc0fa4ba987e2 0xb440e28ad288df))))) (q (q (q (q (w 0x87455f4bab859e 0x3f439e4bad8446 0x2ec64a2844e975f 0x2ece1c783910451) (w 0x235a561cac30f39 0xfb41e74bb5881e 0xfb60558b28879f 0x1bca49cc5a91271)) (q (w 0x169c48e46f3801e 0x24ce2d48932923b 0x2bc2331c33b0cc5 0x59c5994af182a2) (w 0x104e2098ba89653 0x2c82374c2f90dd1 0x59c5b14b21829a 0x21162d588449667))) (q (q (w 0x29a24c8c5a71321 0x119455a4a6988ce 0x241e2338906956b 0x1dda572c14b15c9) (w 0x1c06e477788ca 0x9445b640db81b6 0x29fe2d58a7e81bb 0x2cf2429c5a910a5)) (q (w 0x23fc1764b3d8822 0x1bfc2b4853a96c7 0x1e6405f872096db 0x2ede1d086349753) (w 0xbb25dcc45308e9 0xc3c23b4bbb854e 0x96400388f0977b 0x2f061878804977f)))) (q (q (q (w 0xa3c5e1c18716ed 0x20142448818978b 0x2f260328086978f 0x26625e5c51b0b0d) (w 0x9a4146430d861a 0xb7448e4bcd8b0e 0x20042448814979f 0x34007863a97a3)) (q (w 0x2f4e10a82111646 0x24006800f0d0d 0x84415382ad17ab 0x151c3f04bd78342) (w 0xd3c25e4bd98fba 0x2f7605180d697b7 0x2f7e09c834f12fd 0x10025f0c2810599))) (q (q (w 0x28c1674be3843a 0x2f9e39c82ce97cb 0x24ba5f4c16711f2 0x9345984beb8446) (w 0x1aae35584bc97db 0x2fbe5b6818308b9 0x2512596cb2d1491 0x12245864bf18886)) (q (w 0x17962f2813897e7 0x29a25fac14905dd 0x66c3024a69871a 0x151c3324bf794ce) (w 0x3400786871116 0x16c0f4488b8012 0x2f865f0820297f3 0x3c0ac4bfb8092)))))) (q (q (q (q (q (w 0x1bca5fec009001a 0x3c0a94bff8482 0x159a601c00d1803 0xe243884c0587a6) (w 0x204c2a3880e980f 0x23e40fc82ec9813 0x303611c8af09817 0xbb2607c5470f55)) (q (w 0x304e1598c11842a 0x2b1c168804d0239 0x30562298a06809b 0x16221c0c3d90701) (w 0x12242bb4c17936a 0x133427b87a49833 0x2bc0588b029837 0x14e260ec12d0256))) (q (q (w 0xee44f64c1f8772 0x3ec07c85ba9843 0x104029812c9847 0x309e1ff8648984b) (w 0x24e21acc3591075 0x24e22e3c9330b8e 0x8845ff483b8b82 0x44c1654c298436)) (q (w 0x1814014828c9857 0x2ffc1464c2d849a 0x362014c0290302 0x59c5b741818822) (w 0xfe419a894096df 0x100c52a433587e6 0x30be21483c29283 0x13ac59783030ac9)))) (q (q (q (w 0x136215804c8607 0x10ae19e833b0b15 0x30c612682410acd 0x30ce18181e5165d) (w 0x247234cc3a50d31 0x166a4e5c5a71396 0x1b6c51dc4211476 0x30d642b88390d06)) (q (w 0x128c61bc821171d 0x161c3cb858a9873 0x30f6159849f1877 0x1aea2c6c44b0b19) (w 0x1aee14e8403018a 0x2ff261fc23704f5 0x3c38d4c418562 0x1a2a38dc009001a))) (q (q (w 0x310e007800d0012 0x552622c1bd158d 0x2db2623c00f0012 0x312615682ab17fa) (w 0x2174625c0fd0e89 0x114c34c4c4d827a 0x6cc56f885e8d33 0x313e457885e95bf)) (q (w 0xbbc628c44b0b15 0x17a2629c2ed0a36 0x3f43a54c558d8e 0x221416082c30366) (w 0x161a160cc4d0bce 0x43c6254c578aae 0x316625088929897 0x1476174851d089d))))) (q (q (q (q (w 0x1474178844d0a41 0x314c62c85a30b02 0x180c2d085848a3b 0x138e62c851d09c6) (w 0x5d42c1862104f1 0x18861a789a68a3b 0x147611b84530a39 0x2fe2629c4f30039)) (q (w 0x2fc39241cd839a 0x232c1634bf981a2 0x6cc3d248cb84f6 0x3fc39f4c5b8f32) (w 0x1c8406087b098bb 0x2b0e5fc8ac298bf 0x5d4630c0bf0e55 0x2d265a487a498c7))) (q (q (w 0x31960f9885b10b9 0x18ea633c00d0021 0x31a6006800f0012 0x1992635c29d0e55) (w 0x5d43094665801e 0x2fc637c06718db 0x31c639087050f6e 0x21fe0f9887f06f1)) (q (w 0x2802639c0670e19 0x19c6324c758456 0x2bb657685a498ef 0x31e63d581751005) (w 0x31da627cc4f0b49 0xee45684c7b8366 0xcdc19f881a98fb 0xccc19d881a98ff)))) (q (q (q (w 0x320e2d489ae9903 0xc3c642c07506f9 0x3226068827c990f 0x9e2645c0fd0c81) (w 0x92454346238c46 0x188e0ba8622991b 0x814647c0750c25 0x324e03a813e9923)) (q (w 0x2ba264ac06d0b71 0x13342c14ae9874a 0x326610b82f0992f 0x70442a4c9b8292) (w 0x327e05283f2993b 0x32862d4838913d1 0x26fa441c8830845 0x4f24dfc79d1586))) (q (q (w 0x32960878ca380ce 0x329e2a385531689 0x5f2538ca710a59 0x32a60f881f30032) (w 0x32ae14d82970b79 0x14a2656c11310e9 0x2e40764caf8736 0x16c62d886ce9963)) (q (w 0xc5a659c9250971 0x13c43eb464d8c9a 0x16ba65bc175196b 0x126c2c3410b8216) (w 0x32ee56189c29973 0x1d0a65ec0b911ed 0x32cc6414cbf81fa 0xe42660c4cd1967)))))))) (q (q (q (q (q (q (q (w 0x33162278cc3887e 0x1662663cac30275 0x1bfc1e14cc98a8a 0x12cc2114ccb8a86) (w 0x2b0c13e4ccd8b3a 0xe6c2a28876999f 0x334610c82f090ef 0x16a41cd834f14b1)) (q (w 0x13dc3ed85430fb2 0x296608784f310e2 0x28ee45a88d31475 0x1f6252cca590fa5) (w 0x13dc59d87db1992 0x10d43a14cc989e6 0x332266ac0fd19a7 0x1f6a664c9c7116a))) (q (q (w 0x33242d48cd789e6 0xbc410b87069993 0x212466a81470eae 0x13cc3ed85a90b4a) (w 0x1ec416e87430f62 0x29663d88a591992 0x33262d488c90fb5 0x331a66cc14705e1)) (q (w 0xb0c663c6330b86 0x270c1498cc899b7 0x1f4c0878ac3137e 0x8dc66a8cda9993) (w 0x1ec43ee879d1992 0x336c16e8cd299b7 0x33263d887dd1992 0x3322669c14705dd)))) (q (q (q (w 0x221c0a04a5994b2 0x33543e94cc9858a 0x17046414cd5821e 0x3376158858899b7) (w 0x3342d74cdf8ab6 0x2a2e10b8a8a99c3 0x1a8666a86a10275 0x85410882670ec5)) (q (w 0x29640a382f105de 0xb7456186a099c7 0x8ac3d88ce30e86 0x2b0c13d46a194b2) (w 0x78c0994a598f3a 0x33964c7894699c7 0x15dc496c92d0a19 0x2a0e4698a8299cf))) (q (q (w 0x27dc1b380b30dd1 0x234c096812b0202 0xf2c2aa41018bc2 0xf2e11b862e86cf) (w 0x111421989771975 0x1f7c10c87db0b56 0x155635087e10f62 0x179c4d389bf0201)) (q (w 0x1e743ea86411586 0x2cc1d741018e4a 0x2c0c0ae81290ca2 0x1f5c11a817902e2) (w 0x13e44fb827b04fa 0x17a42f088d30b7e 0x26fc16a82d90bce 0x1c9438386411586))))) (q (q (q (q (w 0xbc442381490202 0x1d0c19287d312ee 0x155422288930866 0x1ec43b087d50f86) (w 0x1f7c35087e10f3a 0xebe07e8a5e8203 0x224c20b856319b9 0x155c43885388aab)) (q (w 0x2e8c14989bf0fba 0x27dc1cd85550ec6 0x1c9464585e711a6 0x1d0c3e989771826) (w 0x1e743d884450866 0x40608086a10fc2 0x1f6a2aac0cd027d 0x1a863eb865189e2))) (q (q (w 0x11d423c83290931 0xa6c0b682788dd3 0x6cc50a81f092ef 0x41c11a89e4934f) (w 0x269e0b689a6937f 0x172422b819908e9 0x1c42dd85af0d22 0x5d40f881f700da)) (q (w 0x7dc13b814099bb 0x41e083810a99d3 0x169c3d88cd51391 0xbba085c7e10fbe) (w 0x1f5c22d8ceb9662 0x1f543e184af19ba 0xb6c29187870ec2 0xb743a1814705ae)))) (q (q (q (w 0x22bc3ce89bf0216 0x8ac448893d0b4a 0x1f843ef85a713ca 0x26fe3d88cd50202) (w 0x1b403889a712c9 0x22bc4df87d919d2 0x215c2d289e50b86 0x1e743b087d50f86)) (q (w 0x169c66a81010f0e 0x1d0c0a382db0fbe 0x1ec43f0810b05ba 0x42e2d385ec80db) (w 0x7bc4b2829b199d 0x1f0c317810b00e2 0x33543ce87610faa 0x169431481ad0362))) (q (q (w 0x31c670410b8b4e 0x5040f7827e934f 0xae44bb85c9134e 0x170c314810b05ae) (w 0x1f543e188570b4a 0x169c66a879d0ec2 0x1f7c03681ad0362 0x1ec408087e10f0e)) (q (w 0x42e0ba86a080db 0x16a403a897783ee 0x18c44428895138e 0x170c4578ce88c63) (w 0x5024dfc8570b4a 0x33862e18cdd9586 0x16a44bb8ce98c2a 0xb1c03a879d137e)))))) (q (q (q (q (q (w 0x18c666a879d0c62 0x1ba24bbcce110ad 0x16f434886a508ae 0x1f540fa82090d42) (w 0x1a862b585230ec2 0x6c40b9816d12c9 0x269c0a049bf835a 0x82434d85c91092)) (q (w 0x1d843ea87c30d42 0x52417846a183ea 0x814350870719db 0x25dc2d489bf03ea) (w 0x1d843ea87c3045a 0x6b40d88cd50f3a 0x338431946a18366 0x1a824bbccd50586))) (q (q (w 0x1a8666a897719d2 0x215c13f85a90215 0x5042f485c30b7e 0x1e7435082b91586) (w 0x1f84036863119aa 0x1d408087870f62 0x30fa036c1010f0e 0x51c3ce8ac3146e)) (q (w 0x16fc16182dd0e86 0x33742f385e9110a 0x1f7411b87e119aa 0x1b43c3879d00ea) (w 0xbba036c1010f62 0x18c63b1810b8562 0x21f2350c20b120d 0x180c22749778c06)))) (q (q (q (w 0x2bde0ba8af699bb 0x113c670c4430c05 0x14ac1b3852e99d3 0x17e4365845506cf) (w 0x2362677c5c90b7a 0x10ec3e94cf188b6 0x133c32841118222 0x259434781690b06)) (q (w 0x1f6465f81110b72 0x8d44df84f5058a 0x148c3b087d50f86 0x10ee0b681730fae) (w 0x57422a854b0a55 0x1c464a44cf8d1e 0x160c01e8a3280e3 0x7640ed885f0976))) (q (q (w 0x217c2a28a9683b7 0xd9401e85a309b6 0x5a42c184bd0996 0x17242de85f90d6a) (w 0x13d43ec81db12ca 0x8b411a82b904e2 0x163c3b087d50f86 0x148c0b681730fae)) (q (w 0x15dc28084da807b 0x168c2dd85450d6a 0x12f426583650082 0x1d0a15cc58f0b06) (w 0xae2081c1030222 0x217c0ed85bb1686 0x1f0c13d8135012a 0x1f6442381030ec2))))) (q (q (q (q (w 0x24ac3eb89e509ea 0x169431488af138e 0x40e2918891105e 0x40c0d984f50fb1) (w 0x271c49587d7007a 0x224441785a5115e 0x18a42d2403d82e6 0x221466a82c48207)) (q (w 0x4d413e41118c1e 0x16944428629058a 0x13d43eb41db938e 0x18a466742b982ea) (w 0x1e7415c85a506cb 0x76c0fb42b98fb2 0x10ea0edc1b30222 0x1f744e388851256))) (q (q (w 0xae40ed8175046e 0x1d40fb41db8f3a 0x3322088c1b30222 0x44413b8cd500ea) (w 0x1f6c27787d90366 0x4463ce81db0b56 0x76e2d283650f39 0x1f740ed81750079)) (q (w 0xf63ce82370222 0x9f431385c30c81 0x32dc3ce87251586 0xaec01e85ab0fb6) (w 0xf63ce87df0222 0xf2088c8590281 0x1e1c3ce87b1108e 0xf63ef806d0202)))) (q (q (q (w 0x232a081c10314b1 0x6cc3ce8cd51586 0x16ac3ed84ef0fb2 0x1e743d888470206) (w 0xf43ef81010f0e 0x40e56189e6807b 0x1bd43018a4b08b9 0x13842748893087a)) (q (w 0xacc3b18b5b0866 0x17ea0edc5570562 0xf403681db1546 0x170c03a813683b7) (w 0x331c49341378c4e 0x33ba15cccd50f3a 0xb64362889510be 0x179c2f58067041a))) (q (q (w 0x51c09d87070e86 0xbbc3b087d50292 0xa4c132829902ea 0x2b0c09b8c3f04fe) (w 0x163c66a82b90e4a 0x8dc27187db0ad6 0xf40ed87dd0f3a 0x1b408087870f62)) (q (w 0x1b642d81f2807b 0x1d8a080c34f0bdd 0x330209bc225043e 0x9a45bc41db88a6) (w 0xcfc065421f96ee 0x1622065c5fb18ae 0xa142b184a9067e 0xa161228a86844b))))))) (q (q (q (q (q (q (w 0x13aa15cca7b09b5 0x24ac25e42bb8ac6 0x1a943744365938e 0x136e03a885c8877) (w 0x2e92280c34f1251 0x5ac5d2465182fe 0x1d442f46b583ea 0x232e1ca8892908f)) (q (w 0x33a2494c84909b5 0x217a4f2c43f071e 0x1d4a440c1b31102 0x1802519c74f0a8e) (w 0x7145494a4b80d2 0x4fc42d81f694b3 0x29ee51d85e690b7 0x2a4e17a82f907d5))) (q (q (w 0x27fe06888a513fd 0xb4248fc30f123d 0x3254bc2ed03ba 0xf646184b4396f6) (w 0x81403a81f296f7 0x32de58d871e992b 0x311a660c0c11925 0x308c3244c47801a)) (q (w 0x333e033870e998f 0x202a66ac0670e25 0x2b1a679c81109ba 0x33d612b800b0396) (w 0xa2a5f3cbe70599 0x240068cf782a6 0x1d3407f87e899f3 0x2b2e565828e99f7)))) (q (q (q (w 0x169467ec8491591 0x5d45c48b0a99ff 0x169405c8aca9713 0x8ac3174acb91ee) (w 0x34060c18ba48c5f 0x340e23484650ae9 0x1e7a682c49b0b15 0x1812683c7d301a2)) (q (w 0x2ffc5004d098306 0x32b608a8cac9a17 0x343600280070239 0x319e004800f18cd) (w 0x48a687c2690de5 0x1e62091c005000e 0x15842c44d11821e 0x33e63798cf88ac3))) (q (q (w 0x202a67bc15719ed 0xbdc4b5491b9236 0x2ad42894d1385ea 0x345e61885889a2b) (w 0x3466211832f0841 0xb3a68dc1751779 0x3c3354d1d8492 0x1d22335c00d0012)) (q (w 0x3c3344d1f861e 0x223a690c00d0012 0x348e3f187650f8a 0x1dc43fa87cb111d) (w 0x14ec05686ee9a4b 0x22e41524d278a72 0x22e6115827e854b 0xb32694c55b0b0d))))) (q (q (q (q (w 0xe7c31f48b99172 0xf9c18683e8873f 0x18fe0d98a10861b 0x1aae0d986ab0bdd) (w 0x311a444c8890b2d 0x5d45dc4a1183ba 0xc0c11186f29a57 0x34be07e813c9a5b)) (q (w 0x202a698ccfd0d09 0x34ce406880709c6 0x332a54dc34f1535 0x1c3269ac6f3001e) (w 0x34ba69bc7b9194a 0x1d46264d3980ea 0x1eec60c87be9a77 0x59c2754d3d8f6e))) (q (q (w 0xfd629883f49a7f 0x23f26a0c6f31995 0x6cc4034d4381fa 0x21743e04d458f76) (w 0x33e60078cf89a8f 0x35260b281670451 0x1e62573cae70f75 0x1ac3834baf975e)) (q (w 0x1c1407e86fc9a97 0x353e58c820d1a9b 0x1f9a65fccbf0f61 0x157c2754d379a6e) (w 0x231408e4d5182ce 0x19c47b4d53859e 0x2b2a6abc7071aab 0xa9c5ea4d5980ce)))) (q (q (q (w 0xbc4177821b0442 0x3c5fe8d409ab7 0x3400487669a83 0x3f44e14d5d801e) (w 0x12540a585b29abf 0x16ce106851303ea 0x35863dd84db0fd1 0x358e3f6810f0f7d)) (q (w 0x8146b2c0751595 0x28926b4c2ed1acf 0x2a3a512c8490baa 0x311c1664d6b8552) (w 0x1cd26b7cbff1adb 0x19c09f4d719982 0x35d6424813a9ae7 0x89c6904d778d0a))) (q (q (w 0x3046b94d798436 0x262c03386fa9ae7 0x328c3834d7b827a 0x37e06f812a9afb) (w 0x2b226b8cd710fc1 0x36063a98d7f80ea 0x1c2243dc2ab10f5 0x8340fa4d8380d6)) (q (w 0x36163f487091b06 0xde26c3c9910cc9 0x166a6c4c4231b06 0x362e3f087df17b2) (w 0x363609e898f1709 0x4ce09983db016d 0x233a6c7c21b05d5 0x28c5134d918de6)))))) (q (q (q (q (q (w 0x934616828d01b2 0x2cb60b38b2c9b27 0x13c45338b5517d9 0x30a66148a0094cf) (w 0xa3c1fc802d1269 0x218c1eb881a9b2b 0xee4598853d0902 0x36661ec88629b2f)) (q (w 0x1640f3835d0991 0x351c3f7405983be 0x79e1748ce283bf 0x338e15386f31891) (w 0x28226a3c143127d 0x31225f7c16517de 0x120c22e4c49854e 0x25ec1568bed1b37))) (q (q (w 0x5626cec24d051a 0x2f526cfc0d301aa 0x2c3a6c3c77f1b0e 0x2f3461b4da18172) (w 0x1d44564bcd855a 0x204c4c8880e915b 0x369603a81f49b47 0x369e51988350e91)) (q (w 0x36a63e081b31019 0x202c48d81db1021 0x36ae40c88151006 0x2654375802d15c5) (w 0x3402571c3f307ee 0x2f8c6854d0182ca 0x9045f44dad855a 0x2a44256848497d3)))) (q (q (q (w 0xa040e088c7063a 0x3dc16782d10496 0x12b66d18810863b 0x231e15581651871) (w 0x87429088691125 0x244ae4a9189ca 0xa14548895d8de6 0x13c42718b3f16aa)) (q (w 0x4c42148d0c9523 0x340048c009873 0x212e07b884a9803 0x14e21aac35509d5) (w 0x368e2ab85fb079e 0x28046d7c19b05d9 0x30b40aa4db18516 0x263462389950556))) (q (q (w 0x13ec24584c7050a 0x215412682cf0096 0xbc461c8154985b 0x30a61108c289873) (w 0xa34147819b17fd 0xaac4ae4db385da 0x36de08782c29b6b 0xb3c0ee80ab1871)) (q (w 0x93464e8855131a 0xb7403388809873 0x201c58c874d0e1e 0x8a26dcc8130f76) (w 0x32fc6be4dbb83ca 0x1cfc07f87b29b7b 0x345668a85109b7f 0x25226e0c49b171d))))) (q (q (q (q (w 0x35242004dc38996 0x83435f8b0c9b8b 0x2de65bc8ba48d7f 0x34ba016c02d11e1) (w 0x1ae428948f180ce 0x28045df8ba49b8f 0x1c3c2668b7c977f 0x2c126e4c7150e1a)) (q (w 0x2c1640788071812 0x16625a7c4cd169d 0x201440087fd0a8e 0x3f44dc45998ffe) (w 0x26dc41487449b97 0x373e26689d69b9b 0x18145f4848316d9 0x7ca6e8c4f5049a))) (q (q (w 0x2bcc6854dd390da 0x375649987e89a17 0x1d2a6ebc5471089 0x2cc26ecc7450a02) (w 0x338a6edc2910906 0x19a26eec2ab02be 0x18ee31d8687121e 0x35e2343c06b0e21)) (q (w 0x138c5964d798442 0x2f960528be49bbf 0x2df261ec1651879 0x138c4634b7d8b56) (w 0x11e1998046918f 0x26fa0a8c151194d 0x119c15c49bf829e 0x25960a789648573)))) (q (q (q (w 0xb4261bc2ad186d 0x169c68a404d809a 0xcee19d8a4c994f 0x302a0a8c46902a1) (w 0x16a44f44a4d854e 0x302e37982cc93d3 0x2c143ff4d1591f2 0x30244a84b059022)) (q (w 0x378639788110fb6 0x35b26f1c1e1188d 0x35245dd4d6d8de6 0x2e461108b909bcb) (w 0x36526f3c2a705dd 0x2e566da828d172a 0x29a2577c51715dd 0x144c2a985510542))) (q (q (w 0x29a62ba857d0a1a 0x4fa6cac06b10bd 0x8f405c861d00e2 0xea4115825d051a) (w 0x2124137841d0a56 0xa4c44886c70b4a 0x36d616f823c80e3 0x151c0338a6d0e69)) (q (w 0x35cc3874de996a2 0x19c5364deb8e5e 0x37b637e871714db 0x37be3868a6d0e59) (w 0x37ac6f78a7f1ae1 0x20e42d286db1092 0x1c2c536872a9ae3 0x37ac42284f51be3)))))))))) (q (q (q (q (w 0x35c42d28de91092 0x1c4453687309ae3 0x20a6b8cd711be7 0x2ec14f82a11606) (w 0x26442e780e1017a 0x19c10688391aae 0x1d0c3ee87070fb6 0x1f843b087d50f86)) (q (w 0x1f7a6b8cd710e4a 0x29b6389873314da 0xb4c0464d719ae2 0x6ac07b80fd0456) (w 0xf840f98d7b0a5a 0x23dc44a88490d8e 0x8344d785a51122 0x1cbc37d854700ce))) (q (q (w 0x100c38b87310e6a 0xe2c6638d7c85a7 0x355c5128849017a 0x101c033820d0b4a) (w 0x1d0c38387db080a 0x1c943b087d50f86 0xb4e5368d7105a6 0x14ac17c814f00e1)) (q (w 0x1c644886c7083a 0x37bc22984f11be1 0x35ec07e807109de 0x37a4424883d1bda) (w 0x1c66f982d30b4a 0x3dc07e82cf0119 0x1b1c2968d7b0456 0x215c44883e10b86)))) (q (q (q (w 0x1bec033854711ee 0x1c5c39887350806 0x2452038c0710806 0x20c6be820701f6) (w 0x3842e985c31606 0xa7c15080bd0176 0x1d844c888f710ae 0x1c1c03387c30faa)) (q (w 0x14b46da8d8a87c3 0x16e4333861d075a 0x2b2407d80fd1846 0x1b6c36384051afa) (w 0xf8405e80bb0b86 0x23dc42b88391122 0x1d0c3ee870700ce 0x1f843b087c317b2))) (q (q (w 0x29b413780710e4a 0x364a038c1470292 0x289c38243e19892 0x215c2e1813f00ce) (w 0x174c5138c5e8ba7 0x170c6bd80f701fa 0x51c0a488571bda 0x122c1f045d380e2)) (q (w 0x100c39a43e1849a 0x36f41f08d9c8917 0x215c47b85c30172 0x1c42e9870700ce) (w 0x38c149028e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,1425454),(17,130868802688602808906743815),(19,972895727079514247),(20,6899911046515666509959),(22,1035937327380496551),(30,117660227911766),(34,126033247002113479417102347),(35,60755865032504556324528270),(38,111612980969628),(40,8744666513181148037259),(44,71032730812560617791135882),(46,136901480038566),(54,1292559484488859662),(56,76171477184653134320893999),(68,435806883542358030672054009992),(69,4722884455657577693222),(70,1116994968142667834),(72,133604085973038),(78,127242468005662085500534803),(97,7708172398800220013494626989596701),(101,76473745663680668939780273),(109,14362787991),(110,134156727574675),(111,85837016983315714010193943),(128,190222692999227),(129,7896026189052372246578),(131,14351864159359312551942),(133,16711590048),(136,70370489188366),(143,119859250954395),(144,3383607),(145,119859250946183),(153,6641548528797816602764),(155,8892294512816187121750),(168,37783396502000237560561704),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(174,14905419600110310195234),(175,95117554827398),(176,99515601338502),(180,194621209362531),(189,13208386729564038815814),(190,10847144912192706764806),(192,1121515614361501830),(197,574474002033400409435051335854),(198,282282369181081190045405478946),(202,7302553858654636807934968194465862),(220,10994520702001000833034),(221,10994736881380184383498),(229,1053937981860438154),(230,39216972464638030314626379749688213642),(237,4612203994514123972650),(239,10552672637127211581454),(243,6826092539524871831700),(271,623997044361407791257462661287),(274,626472924366146514227314466984),(286,11289668611578937106450),(287,235851082842137),(297,837769598330101906),(298,1089973376620331187),(299,1089971177462849682),(300,1089973376486105234),(304,70374582861849),(322,1139544311555612853),(338,297135834677144667480610062360),(348,307042983687456028022492430370),(349,9335174029561348661420),(352,579421830598381365356782805006),(361,5111781311528573983147594773168175),(382,14794739153262386675778),(385,76473708765688922161709228),(390,465523393786755840861655188370248951742470),(395,12027736550504451858438),(397,972895730502123655),(398,39881525669779804142693864311362863131),(407,284756435538809090376894529542),(410,118211594518678),(413,1135044011537080521),(416,4722884453457749278807),(426,1139544862251368625),(427,12175328519691929477130),(428,1058466323049701515),(434,576519582752784426),(435,921139219441970303187357696050),(439,247615514129579596624601300998),(448,623997044472097268399620161736),(455,16174973137),(456,14228791441),(463,156546505898354161178027518096747805097990),(470,12470404365078758055954),(471,70372703838225),(472,12470512453668838203410),(475,136905573990583),(485,4722884429816101527578),(486,15200639582677662056468),(487,119861331779735),(498,4243161012903638253594),(502,16242073755),(506,74055672591451736891768982),(512,16711606448),(518,136903762043084),(521,1121514518809747640),(526,576524531696156754),(531,9335174029561080512725),(533,136903225057464),(539,16980336840),(540,4464359791306752598030),(541,1010267275345448851108805279782),(554,194620672491619),(555,194621209395299),(556,136355885244595),(558,15705358563),(559,134705611301043),(560,16242262243),(567,91277773661069779199713294),(574,136904768684201),(581,1134975283939188823),(582,139104597401773),(587,13282160193960348811304),(588,13282196226605859799080),(597,74962293209714411527602344),(598,76171477310785256679997496),(600,129205167038618),(615,549957784193497929607120731413282958934050),(620,13429788191944845393964),(621,157236270161967),(625,16980582641),(629,1139544862251368620),(640,13355929156955450859567),(652,284753715308032908034016755737),(654,284758853980834193189330411567),(658,601707171482019217629267410998),(659,16711901401),(682,157233853874183),(688,1139547609419653304),(694,463918595743883281),(695,13208413748962376736809),(705,13355929156955920621615),(710,1121530463204606113),(716,63143441566239147381290725659529494588),(722,3539072),(726,1837539574789636208),(727,14351864145614343323654),(728,1697916440328028202),(729,2256059431077121500592624726825006475894964675693590429702),(730,14647012050793696149510),(731,128451098641342737766514699),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,3449143),(736,3481969),(737,3514655),(738,3547451),(739,4612194984014522056752),(740,14315123789751604543522),(741,14499591230488700059682),(742,14647165183078376472610),(744,3481873),(746,3547409),(747,14794739135668052885538),(750,3449113),(752,3416349),(753,3547421),(754,202861640335374),(758,8590147598),(759,190221619118139),(760,14499591248083033849922),(761,15938509345626044121108),(762,1801510777770672240),(763,1819525176280154224),(764,3187043),(765,1139547611231617208),(766,3186983),(768,157236001693710),(769,16711885004),(770,1094477526137757862),(771,3219755),(774,3383599),(777,216198623187353614),(779,316946806048744545341571121166),(780,282280554095039643588122443794),(781,14757656497436332810258),(783,2596448045819939073177678917083158),(784,58829979475990),(785,31131906138138427236147242),(788,3547447),(790,3121467),(791,806214706070511642),(792,9187442413596889579606),(794,14942313105852063088706),(796,3350845),(797,5030631862443092946351995080081464),(798,16711606432),(799,11585037213481465954351),(800,157233853972505),(801,14647165200672710262850),(802,3318091),(803,896342341883292443312474710090),(804,15052993570294320398402),(806,15053002578592818323462),(808,73146875104243433854066857),(809,1540347081171599447),(810,202865264640014),(813,1094493471136735379),(814,3514703),(816,3187027),(817,1089990971021205705),(818,1089970077414260850),(820,1080944184179867760),(821,810742502202245148),(822,3383639),(824,70374851756058),(826,3514711),(829,3383643),(830,157786026164253),(833,3514715),(835,1089950282311655439),(836,576510785585897501),(837,1053922586415644778),(838,12322906983029065572432),(842,43985431379982),(843,1616840650576674838),(844,4243233079294843117655),(848,20771641895413477735140884063891873826),(851,15532703475857474396182),(852,2973999),(853,3948044634570071957551),(856,1040450275608510665),(858,6125886919503658430242193880244238),(859,190770636734478),(861,38690090808156164995727385),(863,576522881690099729),(864,16309305557),(866,3416435),(867,3449203),(870,73753441132041179422449815),(872,3088753),(873,11585118278274758623261),(875,837771247530205330),(876,19193315345),(878,118211594469399),(879,16175030481),(883,43985162944529),(884,891425031574052344718489354278),(885,8929061901822569136274),(886,2312442310028077872559061452996626),(887,837771247731761298),(888,28723617905),(889,98968060395688),(890,9003105606939157643476),(891,1288079527045980185),(892,102816619602074),(895,133605831123122),(909,98967590600728),(924,1053937981860438171),(939,19193348113),(941,819735405792378934),(943,837768498281513018),(945,963869287847886934),(947,981864992377716826),(949,2842752),(951,70375925571666),(953,116007067541595),(955,2454431560583041301546289728946210),(957,136905641238704),(959,1135006073687965820),(961,139104060121269),(967,1507377),(971,1135041812513890484),(1037,1094495120471548102),(1038,196819561537603),(1039,196819561537571),(1040,76171514204269013099806900),(1041,1360113478899417105),(1042,3383583),(1043,16174653600),(1044,157236270161942),(1045,2941215),(1046,12550815771),(1047,3449209),(1048,8929264583050610270409),(1049,25300221966),(1050,13872496542763753201752),(1051,1035947773545725979),(1052,3383424),(1053,15680295474736128458800),(1054,576527280542253112),(1055,3481959),(1056,9150242661980829327447),(1057,3088512),(1058,544999334170386520),(1059,1360145915297792047),(1060,3547423),(1061,29059407886),(1062,70374851567630),(1063,11142297321521979711530),(1064,12550619179),(1065,309519165923712734181814820878),(1066,133603213631658),(1067,3506304),(1068,2351232),(1069,211692274780913678),(1070,157236270161934),(1071,11142315338119512449038),(1072,1094477525801844870),(1073,1135043461982617785),(1074,14020088512500382261301),(1075,13577348635934796931113),(1076,118211527385238),(1077,309521583996834513706558095408),(1078,20334198798),(1079,157233853964302),(1080,1859759),(1081,139104596893867),(1082,963850593868234838),(1083,74054491553924620269092890),(1084,3481935),(1085,132503433453728),(1086,132505648308384),(1087,2951812344557387202574),(1088,32340979549718945017839630),(1089,3357640720776872411162),(1090,3416379),(1091,2580767),(1092,1562819447831298156),(1093,76171477310752275358351477),(1094,10884029409635961733186),(1095,2028448957264014187371642338213922),(1096,3440768),(1097,2072776),(1098,3481903),(1099,1914056233065955342),(1100,10588949044705714552854),(1101,1292563883072208918),(1102,3449175),(1103,2810143),(1104,396364600662245398),(1105,1035946126091108552),(1106,1292563883072307222),(1107,69519986937908557633470598),(1108,1400667868462891030),(1109,576486593645559822),(1110,70371965788198),(1111,3547439),(1112,1544761063621574670),(1113,11745468576),(1114,3416445),(1115,9187573042176412975271),(1116,11437823592292419944470),(1117,1135006074023149614),(1118,3800425643781877055505),(1119,14315123807345938333762),(1120,102816686686381),(1121,102816283844747),(1122,12550815883),(1123,1121529364296949929),(1124,16174743727),(1125,16980254865),(1126,18136064257745605194104854),(1127,1139547611231699122),(1128,3383631),(1129,3416411),(1130,2842967),(1131,14698619080),(1132,9335174031210683580598),(1133,1139547611231748312),(1134,2744607),(1135,157785287868430),(1136,138554572283928),(1137,136904768676024),(1138,43985162911758),(1139,396364600662237198),(1140,8929260079443331440723),(1141,13208413754460270542886),(1142,233651590184974),(1143,190767012429838),(1144,1288061932175335441),(1145,1035930179346415643),(1146,986403230916870298),(1147,8590114830),(1148,102816619602090),(1149,3383659),(1150,94905289007684416478355482),(1151,136351858475181),(1152,1661887643309064234),(1153,1053962723422060682),(1154,8486484158686758821927),(1155,2535600817311215543840439949131810),(1156,1670866251771428886),(1157,12550750259),(1158,12549775403),(1159,4722911480553876947000),(1160,102816753819802),(1161,3122240455364105195389349438561857214248787978),(1163,2170465435547780508135207559380998),(1164,16174743721),(1165,9150639005139001606187),(1166,1711436585998639164),(1167,13208332681419566800943),(1168,1661854653933207566),(1169,113643749955255696299327544),(1170,3481963),(1171,11585073225236054728730),(1172,238050374803503),(1173,3416427),(1174,111230510033572262423887920),(1175,12282364073),(1176,13577524284566937600080),(1177,1711436585461702716),(1178,1035946125889290374),(1179,1094495120404332698),(1180,13577366650333239574576),(1181,118211594166422),(1182,3449191),(1183,11611144337),(1184,103367622207080622914215958),(1185,972895731106144403),(1186,14564384972),(1187,190222692999197),(1188,1090000867967975594),(1189,14161633480),(1190,9298280542513307254996),(1191,1794248),(1192,113643749955257344492765209),(1193,6288294749438710112992674367979542),(1194,9187577558973267247304),(1195,1121515066820534441),(1196,1914089222441615402),(1197,911162558709718156508953706535),(1198,69519986946915757223903382),(1199,1080963428049485968),(1200,837769598262837394),(1201,247615514018863101733507317766),(1202,2028404386284037923462673126735878),(1203,1116994424628740273),(1204,136351657132192),(1205,40686628061198),(1206,14497194144),(1207,136353804820640),(1208,8966176068551893532811),(1209,12282306720),(1210,8855486591412219510928),(1211,1121528812058255520),(1212,1121530462131003561),(1213,1094477526070509718),(1214,1094495120471548054),(1215,157785287901198),(1216,1121530462063894697),(1217,136905573990569),(1218,118211594494102),(1219,819750799357165583),(1220,120410617782426),(1221,157236001456153),(1222,1094498968359362743),(1223,2842911),(1224,563016481593032760),(1225,14295892128),(1226,1035943925054292115),(1227,84629271881429188815798289),(1228,2028466291749516060052333485178886),(1229,1292566082363932698),(1230,136903627784342),(1231,252231819058135054),(1232,8043622687134687838346),(1233,138554371817644),(1234,13356005721448725102666),(1235,14351864157160289263626),(1236,116011027546259),(1237,9298276039463033012434),(1238,481939042305982506),(1239,3473536),(1240,563012083009781840),(1241,2941056),(1242,134702725243050),(1243,157234122432534),(1244,8590319642),(1245,4280162592939940921418),(1246,1099011914909311159),(1247,247607957310063223079140941863),(1248,4243161012903637884942),(1249,8590147606),(1250,1035925232752582790),(1251,3408000),(1252,576493741612023834),(1253,68727597850684),(1254,70374851567638),(1255,9597616150),(1256,576509136654090262),(1257,69521204589670402100478086),(1258,76171514204260216671445193),(1259,70377133736044),(1260,96768365953161),(1261,118761684885527),(1262,1396163716999209010),(1263,1135044011537268952),(1264,9298280542513911234761),(1265,409868251980546062),(1266,136905372205213),(1267,576491542320398358),(1268,563012083009585200),(1269,576529479028400157),(1270,118761685926023),(1271,481935189854076942),(1272,623996742240588306150480822446),(1273,128104917180576),(1274,16174620832),(1275,1558295504352665629),(1276,1035946675981140168),(1277,1121523865061089449),(1278,9187577558973267239112),(1279,391843957598208026),(1280,8486331036855090659496),(1281,576527279736946744),(1282,4722911475605067718681),(1283,13208413754460270772294),(1284,100617260703910),(1285,1121530463808970968),(1286,136901479940246),(1287,1121522765482574024),(1288,98967926169768),(1289,1777848),(1290,1310769),(1291,50033282203662),(1292,10402922518),(1293,62127373238289),(1294,1080992019110232231),(1295,1504258905759424519),(1296,190221619183645),(1297,8590114833),(1298,130869503854043088608698382),(1299,133603213631642),(1300,103372160682657724869828678),(1301,9187573055923462799573),(1302,133603213394067),(1303,916140918998382802898674155635),(1304,13097485548602093813766),(1305,9298248970029465772060),(1306,74055672631994578025996458),(1307,1310777),(1308,1089973926376145066),(1309,1032515441575166157706720935962),(1310,29058318350),(1311,43985431379985),(1312,4722911482202137485337),(1313,1288079527045734425),(1314,1441849),(1315,1040449725516931207),(1316,139104597450925),(1317,157236001693713),(1318,842273747780362407),(1319,29058351121),(1320,896266359129325582),(1321,188567989174286),(1322,12618090910408166268950),(1323,10134487066),(1324,102816082534539),(1325,118761685827607),(1326,544983389170769934),(1327,8590147601),(1328,70374851321873),(1329,102816082509963),(1330,157234122432529),(1331,623996742166850855707648311464),(1332,34349391988638091717850636670805590691855718359057),(1333,15975443367817631907869),(1334,9150548910053623005231),(1335,1094477524124123270),(1336,13651432872345567387730),(1337,12549775387),(1338,3039579),(1339,1562796904956870678),(1340,183631797674058),(1341,710651031360967286232948637722),(1342,1116992769119412278),(1343,14020088512500852465771),(1344,8929206035155875692742),(1345,229262335107098),(1346,16174547089),(1347,1139544311555596466),(1348,1072111691360620170398830813226),(1349,11745337489),(1350,132503500488849),(1351,1139547609419415733),(1352,626471111014243025886201053334),(1353,188022327369750),(1354,129205166907531),(1355,102816686645402),(1356,1540287703315832914),(1357,508965587872096273),(1358,14161502355),(1359,8633918497494803005611),(1360,1058448728716075162),(1361,16980582617),(1362,139104932724896),(1363,4243161012903637884945),(1364,252231819058159630),(1365,139104530301109),(1366,94018647244934),(1367,58829979230222),(1368,58829979230225),(1369,14020102025498287628317),(1370,2535600816102142132265419658395682),(1371,981884781506158646),(1372,14942272563556993163270),(1373,1638557),(1374,13429788193594314203180),(1375,819754099772031030),(1376,62127104802833),(1377,14362787863),(1378,1121529913046163637),(1379,12550750355),(1380,157236269916174),(1381,6789226048228889583630),(1382,1103514961828012178),(1383,8523382168583801094294),(1384,986406529988247702),(1385,98416425255046),(1386,8966135548799832473746),(1387,1094498968963571890),(1388,1094498968963571893),(1389,73450582456316567458594962),(1390,1040432681274695830),(1391,32644945066125572801159182),(1392,1040449725651321031),(1393,599232500218713710257996415126),(1394,2089335797133173826439968242941962),(1395,8855274904080005603375),(1396,111829918476942290041921591),(1397,1878064824006098994),(1398,576487143736950822),(1399,1139543209024053425),(1400,29922832695026112912244742),(1401,16174743725),(1402,128107534688406),(1403,11142297321521979711505),(1404,9335169523211398766746),(1405,1040450275608436886),(1406,9335151511563211997368),(1407,84628054252211733247762440),(1408,170158963913317241869693041469126936248326),(1409,16616688715103144019930474951534026758),(1410,7505115550093248009750285254524978),(1411,139104597401805),(1412,70372435369998),(1413,1504258906229702670),(1414,13577380161131920097297),(1415,8590319638),(1416,70372435550233),(1417,4722830383871055749134),(1418,8486321977422925709326),(1419,136901614207111),(1420,1080966175620202523),(1421,391843957598208014),(1422,76170370389031857075880091),(1423,100954161410866409458188302),(1424,163425616307353245215308726278),(1425,98967926202503),(1426,810746351097077906),(1427,133055538421906),(1428,1139547061408850093),(1429,316950433158366403385373106190),(1430,1139547061408899245),(1431,1139547061408858292),(1432,9298276039463032791218),(1433,9335133468024087371936),(1434,119861130453138),(1435,1139544861848199306),(1436,102816753819818),(1437,134156727500975),(1438,616567590367932118753854718108),(1439,9150634525731381903510),(1440,136123913954110099019494177768791812939782),(1441,1103484724587069579),(1442,282281160255261575416230772770),(1443,1504261105521393734),(1444,100953939833753197487767566),(1445,8929066406522781909138),(1446,102815948292235),(1447,73148645725928042867335277),(1448,9298248963432396005392),(1449,139104597450929),(1450,1974499),(1451,9298140916629864972444),(1452,1139547611231297709),(1453,139104933011692),(1454,8486321992267675230262),(1455,842274847292006575),(1456,76473561182699992212930731),(1457,136351657099437),(1458,1116994424628732072),(1459,102816485294240),(1460,138553096478876),(1461,136901010202784),(1462,9298276039463032750258),(1463,1139542662825058485),(1464,117661905412242),(1465,972895731106365586),(1466,1080992019110371495),(1467,9187577558973266985127),(1468,5111783787408652625982233968566452),(1469,1135041808822624435),(1470,13577348635934797389872),(1471,139104932954293),(1472,16711549097),(1473,139104597450987),(1474,190222692999194),(1475,599232500292505206097327055048),(1476,31133049948863736691679246),(1477,1121524415823773900),(1478,16617053857904990317674203731435069449),(1479,136904768684215),(1480,100616656650385),(1481,100617059377312),(1482,4908912641488401334861126035669142),(1483,134704335896755),(1484,15680308985534808981521),(1485,1135035757280059467),(1486,1103483076057931942),(1487,9187451444436852465814),(1488,1049465171511795922),(1489,12349464749),(1490,8929061902373466046630),(1491,1121524962492252266),(1492,102266795671575),(1493,842269347921715334),(1494,1085467577835462710),(1495,837769596718465051),(1496,118211460300960),(1497,7822360836893427728552),(1498,14698619095),(1499,1002761658176755697778466242579),(1500,13208386729564038815782),(1501,12282405040),(1502,1612345848116207654),(1503,599232499111769452597506064552),(1504,1135033558256771143),(1505,75264635363083714307678375),(1506,75264635363083714307678358),(1507,9298276032309361516649),(1508,10035389090457605701639),(1509,1121530463808585905),(1510,9298280542513306984598),(1511,14020088512500852023325),(1512,9150675058121249792105),(1513,1035926882221416550),(1514,1116991675178483832),(1515,833266548257185912),(1516,9298249001915302977622),(1517,1630361895557619754),(1518,100065961238662),(1519,3948013103322144882702),(1520,56524108186546687029100686),(1521,136905372393645),(1522,12550594707),(1523,1053945129088696492),(1524,1053945129424298158),(1525,16174735529),(1526,76171477315281164759933111),(1527,76171477315285562537951401),(1528,14564384925),(1529,111225898316026437949587473),(1530,1507473),(1531,73450729886136926427553966),(1532,14361747479),(1533,463045494264190460142392926347),(1534,124806650757288),(1535,842273747646120104),(1536,98967590600871),(1537,810742502202335366),(1538,1135041812513841332),(1539,1089950282312196177),(1540,9298249016208954138736),(1541,842272097908900008),(1542,2332722233172369314840953806209030),(1543,9150404784419448447030),(1544,12349464745),(1545,16711540905),(1546,108203325485551235583762502),(1547,9187451429043555442858),(1548,113643749955257346237980728),(1549,6715403041492127555638),(1550,386577385510921004679042050606237191643142),(1551,1099011914909573335),(1552,1094495120471548039),(1553,15089733908563463725062),(1554,10478088436826373234699),(1555,1010189298486272970121208676377),(1556,69520134538887693547716753),(1557,842270998262947987),(1558,76473524289235485099221166),(1559,963886882651070610),(1560,9298262511619103187123),(1561,76473708765688922161709233),(1562,73448811159008440851333146),(1563,9298280542513306984628),(1564,1094498966815826093),(1565,9298280542513306992820),(1566,1135044011537260713),(1567,11437499272096421175318),(1568,1121521114201555112),(1569,1053941280395296874),(1570,102816082665619),(1571,98967590625448),(1572,9298253489576172994732),(1573,119857236893723),(1574,1288149350664855566),(1575,4722848400468588486670),(1576,136904768422049),(1577,1974318),(1578,3039519),(1579,1139547611231748280),(1580,139104932995305),(1581,8633913996085943459883),(1582,837755298705260571),(1583,117660226895895),(1584,126450682748951),(1585,1035858154019414039),(1586,3357573160184586780686),(1587,810742502202146832),(1588,1035926881885814886),(1589,1035894441594265655),(1590,3800277003555106373646),(1591,3800277003555106373649),(1592,69520097465186833368743983),(1593,1053921484755820559),(1594,8486331036854822174771),(1595,3357573160184586780689),(1596,9150620988537844391975),(1597,3948013091778749390865),(1598,1094495120403939478),(1599,1094502817254269129),(1600,1094495120404390089),(1601,28455182449),(1602,183623408468015),(1603,1504258906229653551),(1604,1396163716999208998),(1605,1288061932712206361),(1606,1139544311555645621),(1607,26391433494550),(1608,97309933486102),(1609,19193520150),(1610,166038134448170),(1611,109412398870107956040917039),(1612,11745362065),(1613,1433745),(1614,1094477526070567051),(1615,972895731106341011),(1616,563012083009323025),(1617,157233317101585),(1618,1288079525166833681),(1619,61147023406922231373257586619848196130),(1620,747804643539490373091471999016),(1621,123617129618052973334986786),(1622,7896048723000072126550),(1623,1666447868389384290),(1624,10330856755609085313032),(1625,4612194984566090121258),(1626,132505513279574),(1627,6715006686787539238926),(1628,1121530463808970936),(1629,117659959033882),(1630,10134487054),(1631,963872585308356635),(1632,157236001628185),(1633,14027038865),(1634,118757994504337),(1636,2213875024314650247182),(1637,8966135553199758000274),(1638,7708172342585058639871938595741722),(1639,1080943082922696719),(1640,16174669984),(1641,1507485),(1642,1116971880478531599),(1643,117659489140822),(1644,1441949),(1645,24764194929),(1646,136903157973152),(1647,136905506881717),(1648,16711884957),(1649,9298253489576172945576),(1650,157787099979805),(1651,7627097211311223121392341482930224),(1652,136903157612701),(1653,9298276039463032733856),(1654,1441937),(1655,4125806661722910743014263376384913609589063714),(1656,9335174031210683621558),(1657,9335169524304802873450),(1658,599233708074473546525510582444),(1659,828762946549137542),(1660,828762948831117480),(1661,1080983767806246939),(1662,238050374557710),(1663,70374851321870),(1664,8929264565456276480169),(1665,1693423836756484184),(1666,1121528813870317752),(1667,981902378725490711),(1668,8966158054153451397289),(1669,72846266976329611840176296),(1670,119857237680263),(1671,134702188298408),(1672,837769592356388891),(1673,4496506894),(1674,842273747176341672),(1675,623997043402050974995499638963),(1676,856689267492555752711668318214),(1677,13208337187767973240879),(1678,133603213615258),(1679,1035913682041233436),(1680,1080962878159519856),(1681,539769061058762446553242501160),(1682,594245071879327059109264850984),(1683,9003105606937009922230),(1684,1121529913448792245),(1685,108203104088588605979025455),(1686,626472622208496599064076755116),(1687,157234122432526),(1688,190771374563342),(1689,1053910490579599466),(1690,73450582451812417672675496),(1691,86446830160559465074343983),(1692,157234122579997),(1693,1288149350664855599),(1694,7626800101776549144912080545464376),(1695,1139544862251368629),(1696,8966099522201434030248),(1697,11585118287070851620893),(1698,8855491099955487432747),(1699,11611119761),(1700,1080963428250927248),(1701,963849490866233359),(1702,837755302261776400),(1703,72542412068313880431288347),(1704,1139544312495554741),(1705,981887535050621074),(1706,70371898474513),(1708,6789226048228889583633),(1709,1116993323640430712),(1710,981883686357368922),(1711,70372703838230),(1712,10552618593931683037231),(1713,1117012566838542363),(1714,828762945340440623),(1715,828762948629430319),(1716,101167351726127),(1717,1139547609419407541),(1718,102816418201768),(1719,842273747713228968),(1721,1288077325338091537),(1722,29058351126),(1723,23286988822),(1724,98967925956720),(1725,1288108664104017946),(1726,10552501459652729757722),(1727,157236270063645),(1728,10552672603038190100527),(1729,981863889644150799),(1730,91282754799923772919242790),(1731,623996742129682639735615062072),(1732,856755460534849950235419336730),(1734,58829979205646),(1735,101166680899729),(1736,76473745663672969002844328),(1738,11142315338119512449041),(1739,623996742166805837305708224690),(1740,138555110105273),(1741,15705333927),(1742,9298253516514476351638),(1743,1022435325195247754),(1744,10134487087),(1745,76473745663672971553079447),(1746,166029477404710),(1747,7626810005901326202649757012918300),(1748,9298212957725321977899),(1749,5111781311528574073260272069755000),(1750,75264524637584925044097192),(1751,12349415591),(1752,1035929081647349934),(1753,842274297670369430),(1755,1414180314800414770),(1756,5111761502068101268258599800799279),(1757,8855504605810728960144),(1758,86446092146664835941842991),(1759,981886983817609243),(1760,1121528813870317751),(1761,1090000315997306989),(1762,9187559513235387695248),(1763,15200693639618360901680),(1764,61149599567608196705190767746540240912),(1765,70372703985693),(1766,1288149350664855574),(1767,576529479565713515),(1768,623996742166805819711441789102),(1769,216198623455821838),(1770,114856808282398597606752316),(1771,4612231017211802476632),(1772,896339318646545811890508259356),(1773,623996742166805818611863011478),(1774,76171292586608007025082502),(1775,139104463233197),(1776,7626810007715158032282966800859192),(1777,130304208887976),(1778,1080964528030990480),(1779,12282405024),(1780,5111766426625287488497162495123503),(1781,10552618553244786548783),(1782,5756032739718304489500),(1784,8486150862628325089327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541302,get4 s2541302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x378c0f08d2d125d 0xf8659782d1059e 0x215c2e18d7b1af9 0x7ac5f483e101ee) (w 0x1c122e9c0710292 0x199e07e8c5f1aaa 0x170c6de8d7b1bda 0x5242e9891590ae)) (q (w 0x2df466a45d3828e 0xaac176820503e6 0x3dc16881ab1bc6 0x22bc35c8deb1af6) (w 0x169441c8df10b86 0x132c0f58de510ae 0x24be0f58de5165e 0x1c1c3e9806719fd))) (q (q (w 0x13bc219892f0e86 0x51c03885d309ea 0x199c6bd45d38292 0x199e42b8ded0b86) (w 0x51c0a485d31229 0x30e46cd82908ba7 0x72c219811d0146 0x93442a82cf0096)) (q (w 0x24560f58915125f 0x12245ccc20d1731 0x36f43ed87d70bd6 0x30b433387df0e0e) (w 0x52448a84ef09ea 0x1c40f585d3028e 0x174e4c789f680e3 0x1002333c0c1136d)))) (q (q (q (w 0xab46b44915840a 0x834386407180e2 0x33fe0d98d45198f 0xe6422789930831) (w 0x225442f441992de 0x205c40788091906 0xd744a44d2d8f7a 0x355e04687b09aab)) (q (w 0x20f26b8c1050ea5 0x2f543b18d8b8806 0x18ea6c9c71b1116 0x92c615463b9082) (w 0x280c4c88bc69083 0x26444c587349857 0x366c4c587309b37 0x4cc07b883d17b2))) (q (q (w 0x264c1fd84471082 0xa9c149896f089e 0x25be42b85c305de 0x32b607b8d7b1959) (w 0x12cc2ff86070375 0x7d46c4817d0086 0x32b4009807503e6 0xb4c420813301ee)) (q (w 0x144c28884950912 0x774536896f06fe 0x7ac11481cf03c6 0xa9c15582b704de) (w 0x234c35c82f1040a 0x26bc43c8895138e 0x1b3c6f088570b86 0x1c417782931072))))) (q (q (q (q (w 0x1d8c06089408967 0x3574332871b17aa 0x224444e84b30436 0xbbc15382ab05e2) (w 0x19c56444b380e2 0x1c543f7875312df 0x1fac4b7874e995b 0xdfc6534d7b8e22)) (q (w 0x113c39187191b13 0x23420183fd05ae 0x366e4c889cb07f6 0x1cd43e086f70fdd) (w 0x32943e94db59b36 0x1faa652c7070f62 0x36d439887bd0dee 0x364c10d8a6d194a))) (q (q (w 0xaac15382051bc2 0x1c417782f10526 0x20e436786b90966 0xb4a259c8570b86) (w 0x8a40ee82d1022e 0x7ac17782f10556 0x1d8a169c4b300e2 0x1bde6c3871b0806)) (q (w 0xbc414982a70436 0x356c652cb9105de 0x3622169c07105a6 0x1ec4227840505ae) (w 0xfec39287610f86 0xb5e4e589911b36 0x1f8439a8de912a1 0xa4c1028de105ae)))) (q (q (q (w 0x1b3c35c82ef05e2 0x1c41698a6d1072 0x29b64db875285af 0x1cd43e086670ea5) (w 0x329416b4d898fc2 0x1c416b8d5b00e2 0x26dc21a874e85af 0x1cc43ee87bd0182)) (q (w 0x215c2e184b305ae 0x1bdc5ea42d385a6 0xbbc16bc293054e 0x1c4169887b104e) (w 0x5940d18c3685a7 0x1c431e82d28967 0x1bde18787e485a7 0x3132652c3e914aa))) (q (q (w 0xbba6cdc8570b86 0x378c68a4db580e2 0x34565978c3309c2 0x290c6dec4450cd5) (w 0x1c6c6ae88570b86 0x2ca41aa4a438ec6 0x10f42b284331486 0x379c6da82ab05e2)) (q (w 0x1d7a521c07105a6 0x19ac1d28d6f0d12 0x199421984451aba 0x1d8c6f3887b104e) (w 0x379c521882710f6 0x1c431e807105a6 0x1a26038897285a7 0x93442a81dd1891)))))) (q (q (q (q (q (w 0xd8c17d888c9487 0x24e464b84bb1952 0xb4a446c4cd0366 0xe2c4474c4999c6) (w 0x154c2a884950926 0x1ee44a88a6913d2 0x1d743dd808d0e0a 0x1efc3e087b50f5e)) (q (w 0x1b3c35c87b10e42 0x1544446488f9072 0x2f1c24a84890926 0x1ae4501883d1a06) (w 0x271c49588390d9e 0x27a2654c9af112a 0x113c39a8d0386fe 0x36d665483fb0806))) (q (q (w 0x200c266895b192d 0x6cc5768db51032 0x271c49588390d72 0x1ff4201890e92b7) (w 0x256e4ad880b0e5a 0x1f646dac4cd16f9 0x256c3f087df0fae 0x2d124adc8390d72)) (q (w 0x325c433886508c6 0x19c38a4865899a 0x20e436d86b910ca 0x217c23589c71256) (w 0x2bb40a589af112a 0x225442f8cd50366 0xe2c31a4b45935e 0x1254249815d194e)))) (q (q (q (w 0x254450185530aa2 0x1f2439687f30806 0x20343ec870d0eda 0x9bc4ad8b451016) (w 0x256e41c86cf0d72 0x223c4ad8deb0fb5 0x329a447c8570b86 0x1f1c38587690712)) (q (w 0x20f424485530aa2 0x256e41c86b91406 0x2d1637d8bf30e55 0x256e501895b178d) (w 0x100c3838bf30fad 0x20e435c8b4512b6 0x2fce1c48b0a92b7 0x3356389880319aa))) (q (q (w 0x26bc43c895b0fbe 0x2c2c1c18d2492b7 0x21e424885530aa2 0x1ac4d78a03107a) (w 0x1cbc38787ff0806 0x256c40888130fb6 0x223c27a8419064a 0x148c62481cf0436)) (q (w 0xbbc1498a43040a 0xb4c344807105e2 0x256e1c48852911f 0x1bcc29f86530521) (w 0x2bb42a2889d02d6 0x100c0d9883d1122 0x2ff43b1875f1886 0x81410e871b17aa))))) (q (q (q (q (w 0xbbc1788293054e 0x1a2444784ef14ce 0x14fe169807103d6 0xdea329ca930f85) (w 0x100c39647c380ea 0x7ac27d488f8fb2 0xbc40ee8d6e9487 0x1c82533cde710aa)) (q (w 0xa4c3d887bf1b16 0x299c17883550a8a 0x14fc17782d30d12 0x3c31d4a9380e2) (w 0x18ee3b18009001a 0x211e4d78895108d 0x211c405888f1079 0x81417782931526))) (q (q (w 0x1c417883550a8a 0x2d1439748478a7e 0x2d1666a88109527 0x25465a289511525) (w 0x1f7c3ed8c190fad 0x1ae4367887912a2 0x12342a28839135e 0x254610281eb0452)) (q (w 0x1bcc00784331995 0x254410d8bfd1527 0x379c17782f10526 0xb4c42384f500e2) (w 0x2a4a344c6890a7e 0x1a24413887b16aa 0xb4c038853f1bce 0xb4e10a801c80e3)))) (q (q (q (w 0x14fe155807105da 0x1a265be86d11069 0x55a368c0ff14a5 0x151c34448478496) (w 0xdd425d4689899a 0x19b447d813907d2 0x2df436186b91092 0x133445e87148cdb)) (q (w 0x1794288466d8cda 0x1c2c26680690712 0x179605c866d100a 0x20d426684530b61) (w 0x2f643f087dd0fae 0xc30d45b18bca 0x1f6c45e870e8007 0x16c605c85b10ffe))) (q (q (w 0x1f6438688bd0ff9 0x2df22d8c0b90b62 0x179622984cd1202 0x186e39587310e6a) (w 0x1f843ee85e50fad 0x1cba2f2c61b0806 0xa2230dc7db0806 0x6ac0fc80f70b62)) (q (w 0x8145ff82cd059e 0x22ec6da8bd28b63 0x8142f281ab11f2 0xba42d8888f0c36) (w 0x20e435c80710422 0x280c6158bd08b63 0x1f5c201872a8bcb 0x1cc42a387348c37))))))) (q (q (q (q (q (q (w 0x12242bb8bd90806 0x19b66f085e50c36 0x1b3c2d882ed0526 0x740a4853f1072) (w 0x1a409c45b180e2 0x3dc25c86ad1092 0x2ffc16682cf0356 0x1ccc06084cd1746)) (q (w 0x17c5f048f98fbe 0xba416b88f7037a 0x1c4c22980c111f2 0x204440588030e66) (w 0x16c440a87df1032 0x52429f8071003a 0x1edc201868885af 0x1ec43e087bd0f76))) (q (q (w 0x1cd229fc7b90e42 0x21142668bd90cce 0xb742cc45b196fa 0x2d3c4064599900a) (w 0x16645be88450b62 0x122c3f045b19b4e 0x223c30d8b7d099a 0x2c644c5448b8b62)) (q (w 0x122c2d8c7db0e5e 0x1ae436786db0b86 0x122e29f883910ae 0xa4c41c86cf0cd9) (w 0x122e245820505da 0x1efc3a880c11abd 0x122c29fc7df0e66 0x1c2a16bc14705ae)))) (q (q (q (w 0x1cd2245c8f314be 0x19b638b8731179e 0x1c4344c4f70039 0x13e400e42d785ae) (w 0xb5e03882d711f3 0x26dc22983e3140d 0xf8e20187170e62 0x23ee37d83af0e2d)) (q (w 0x2c6413049018806 0x1c5a130c7db0e5e 0x236046840305ba 0x2343a182dd0f61) (w 0x25460388c52811b 0x1a447342d785ae 0x1f8438a87351782 0x1f8439a84031317))) (q (q (w 0xa4c1538d9294a7 0x72549c211042a 0x2a4c1774b4580e2 0x2a4e16b8071003a) (w 0xbc25ecc5e50959 0x7216bc2d71526 0x29343024a9399a2 0x21c45f6860596da)) (q (w 0x24ca624c24d003a 0x199c3a4408d811a 0x332e3eb87b70e56 0x1ccc3df86670ea1) (w 0xe3431a4cd58fbe 0x357e03e89b0871b 0x26c4534807d027d 0x1c843dc870518be))))) (q (q (q (q (w 0x1d2c6af8a689b17 0x30433388f70dfa 0x170c41c86cf0d72 0x1f409e4d5f90ae) (w 0x1c1c65f89b114d2 0x1b3c35c8d5f0fb2 0x29a642b85c31072 0x26c409e807d16f9)) (q (w 0x1c5c39680fd099a 0x1ae46c58a690df6 0x215c2e188390d9e 0x24f4244881f103a) (w 0x2344474a699122 0x16c46c48cd514d2 0x170c0a381491996 0x13dc41c88570db6))) (q (q (w 0xb5c0388c49003a 0x236038801d09f2 0xa9c15588b30c75 0x7416bc2ef0526) (w 0x7427c808d00e2 0x2fbc500408d80e2 0x11741268bed09e6 0x2544046463b89de)) (q (w 0x25466398aca811b 0x20e435c850d099a 0x31266ac871294d3 0x3722639cd590e15) (w 0x1ae46248c731ab2 0xba400e81491072 0x198c1824c49840a 0x25b4227843f086a)))) (q (q (q (w 0x122453f87fc9ab3 0x2d3c2bb4d5f97a2 0x1b3c35c8d5f0a1a 0x1c526afc8390db6) (w 0x357c6c4cbc7161a 0x23da6afc8390d72 0x114c033841d13b6 0x302440387ff0e1e)) (q (w 0x83465049db901e 0x364e0a487131b17 0x4fc04380e10af9 0x21242ea8a25105e) (w 0xe2458686c30d7a 0x386398871117a2 0x3dc05c84b112b9 0x215c2e1813d027e))) (q (q (w 0x35a415382ab00ea 0x3ac2ba44b189f6 0x175441780870aee 0xe2458686c30d7a) (w 0x12c6258801c97a3 0x93422e8be916d9 0x1ffc106870a9b4f 0x378603a81109b93)) (q (w 0x2c0a6f4c48917a1 0x4e40428a1f01f2 0x152c42485d511a2 0x144c5e886c30d72) (w 0x2f7a468c0690712 0x36d46904bd181fe 0x8541028bd31886 0x7e450c82ca97bf)))))) (q (q (q (q (q (w 0x904146828b0172 0x2e8c41c86b917be 0x273e4e782029b6b 0x273a6dacdb505d9) (w 0x2e406a8157038a 0xa3c1258241164a 0x114c23a816b0516 0x204c4068805178e)) (q (w 0x273e448893d102e 0xb2c50cc0b91431 0xbb410a8bff051a 0x114c26684b90356) (w 0x205440888031016 0x2345d189cf1b6a 0xb2e4e3892b0962 0x31a24e7c21117bd))) (q (q (w 0x348444585770912 0xa0c013807897bf 0x6f416882cd0092 0x273c1788be10292) (w 0x2f641fd86b9011a 0xa9c1558bdf037a 0x20e436782cb0526 0xc1c52d40278962)) (q (w 0x114c239813f00f3 0x20344028bc700be 0x8445f088171026 0xfec5ef81bd004e) (w 0x2124258808d17b2 0x24f441c86cf0b4a 0xaac15382931122 0x2f42da40278596)))) (q (q (q (w 0x182409e813f012a 0x2f8402181b900be 0x73c0de89a50972 0x2f5c5ea8453099a) (w 0x204440187331016 0x20543bc87cf1032 0xb2c15382ab004e 0x16944e388491256)) (q (w 0x9e25881eb056e 0x9c5f6824d0c09 0x9e25884f708ba 0x6e61768c4905dd) (w 0x22ec6908cdb139d 0xb2e108821503d6 0x12c63db85990e91 0x13343dc89b70e95))) (q (q (w 0x21240a384b116fa 0x20e436d86b90b4a 0x1ae405c8d890b33 0x271c3628b051072) (w 0x20145e38bb88c0b 0x1baa45dc817101a 0x8ac121860503fa 0x9c1658217040a)) (q (w 0x1816511870e8487 0x5ac30285991175 0x90c146828b0172 0x224449e81b9042e) (w 0x90e1778027040a 0x20444058ca10e25 0x81410b82431032 0x276a0dcc2ed0372))))) (q (q (q (q (w 0xfec5ef821b1abe 0x7441c8bd90d9e 0xa9c149808d0596 0x90e0dc82050556) (w 0x9c1218bd71b55 0x51c6ac42438372 0x24cc16e8a328b33 0x142c1bf844f028e)) (q (w 0x151c5a788090f7a 0x2f641fd86db0d72 0x181641c86cf0aee 0x28cc1fb80b9136d) (w 0x114c5038599060e 0x181440b880d0f82 0x212404684890aee 0x24f441c86cf0b4a))) (q (q (w 0x9c5ec83fb1122 0x12c2302c1b90526 0xfec41c86db0b32 0x1ddc26889d68963) (w 0x1eec2bb84050466 0x3024403872f160a 0x203c3b887cb1026 0x2f7c0e784b10c0a)) (q (w 0x271c5ec86cf0d8a 0xa4c013808d1072 0x6e60dc82ab054e 0x13345598cd90ea1) (w 0x1efc40588390db6 0x90c0dc88191022 0x1e3c5be41b9804e 0x2e45364243899a)))) (q (q (q (w 0x5ac177828f028e 0x12c642488af03e2 0xbcc268c1490e29 0x36a42588205041a) (w 0x52453444b18f82 0x90c1778149198e 0x1ae42d284890962 0x2e441444b19072)) (q (w 0x2b6414687ef0b33 0x1f0422e82cb048a 0x18162d2884905da 0x2b6414685990fcd) (w 0x1ee422e82cb048a 0x74302824305da 0x20e442486b90962 0x6e4013808d0b4a))) (q (q (w 0x219416d8a888487 0x16643f244b18366 0x2f4c1228ad9051a 0x148c10284b1003a) (w 0x1b6c17688490ed2 0x169441c85c1124a 0x20143db87fd1906 0x9c22e808d0486)) (q (w 0x6cc54442438372 0xa342cc87e88963 0x1174165824515b2 0x51c3a645998f76) (w 0x12c416e82ef0c0b 0x204c1028599003a 0x1eec2d28849100e 0x9c046824305da)))))))) (q (q (q (q (q (q (q (w 0xdfc22742438372 0x1224487851307f6 0x2232258c8390d72 0x2194203840502b6) (w 0x1edc3fe872b1952 0x12c43b487f1100a 0x22bc35c86db1256 0x742d28839138e)) (q (w 0x148c013826f0596 0x81415382930372 0xfca0adc24305d2 0x1ecc510839b0d9a) (w 0x20bc2bb8545183e 0xfec35c86bd0cf6 0x1224149886b16fa 0x15442cb42cb899a))) (q (q (w 0xe2e1c5838c8963 0x1ecc07f834b0845 0x15142038c1f0c92 0x19ec41785770afa) (w 0xe2c28586b90d7a 0x133416f815d0b7a 0x83c3ae87af0f6a 0x1cfc258859d0596)) (q (w 0xa4c0a481470e0a 0x73c39084cd0912 0xbc415582a70ebe 0x56c0dc845d011a) (w 0x572165c0270486 0x524382820f0716 0x15442a983fb089e 0x142c2bb857d06fe)))) (q (q (q (w 0x1b842e0882f0a1a 0x1d7c0e782cb0dc6 0x9c3da87af0eba 0x90c15582a70526) (w 0x2172165c4cd0912 0xb743a286fd00fa 0x26c44998149028e 0x15dc2a28c1f089e)) (q (w 0x1b6c1fd837f0a1a 0x26c42e088490d9e 0x320c2d28839121e 0x117404684cd0596) (w 0x122412182930372 0x373416e80de80fb 0x1f9c0a3874b021e 0x15dc2a28c1f05e2))) (q (q (w 0x243c42485e30d9e 0x1ee439685a51072 0x9c22e808d00fa 0x56c12182930372) (w 0x1a438a407d8912 0xbc40a481df01bf 0x1b3c2bb8545183e 0x1f42d288391092)) (q (w 0x9c22e808d0912 0x56c12182930372 0x2acc66c874880fb 0x1ff426688390db6) (w 0x9c03e88050f6e 0x366460f407d82b6 0x41466689c882b7 0x204c16e815b0fd2))))) (q (q (q (q (w 0x234c41c86db100e 0x365400e415b938e 0x51c17882050422 0x56c3a68d470e1e) (w 0x1eec69085a5115e 0xa9c155807d100e 0x9c22e808d0486 0x2acc3a8407d8372)) (q (w 0x325c2368aec82b7 0x844286801d1236 0x2f540a382f1040a 0x56c66982a70556) (w 0x20e42e089250db6 0x202c26687bf1906 0x1f440188191022 0x1d5c387407d804e))) (q (q (w 0x21240adc1491632 0x353c09e41b98b4a 0x169442480751596 0x7417781df8292) (w 0x90e03e802709ee 0x4f438a8b990bd5 0xb2e03a80fd0292 0x1ef42a388431a79)) (q (w 0x19c070434b8526 0x3862a38b51041a 0x12244798ca30e15 0x21240a480e10aee) (w 0x1a2441c86cf0b4a 0x90c013829300fa 0x142a070c0270372 0x207c2bb85130d42)))) (q (q (q (w 0x272a0dcc489103a 0x20043a4838b85ba 0xdfc33684070372 0xa4c5ec83fb089e) (w 0x170441c86db0d9e 0x3841a58c83107e 0x721c6c0270486 0x1b3c5ef838d1166)) (q (w 0xaac15380e11072 0x1d32070c2430526 0xd2c070880f0716 0x1c52070c0270486) (w 0x24c21a5c14914ca 0x21241a5844f06fe 0x30ac2d286b907f6 0x1f043a988171072))) (q (q (w 0x9c0708813178e 0x1c12070c2430526 0x1edc24481490d7e 0x2e41dc893a8697) (w 0x212403a88f7189a 0x6e21a5c34b0b4a 0x1b3c49e844f06fe 0x22441fd84070d72)) (q (w 0x1edc390890f1072 0xed4182438b8526 0xdfc0dc832513f2 0x243c1fd844f12da) (w 0x2aca0dcc8390d9e 0x20f424a8493120e 0xe3641c86db1406 0x154c483820b194d)))))) (q (q (q (q (q (w 0x113c1bf859b1566 0xe341fd8407080a 0x1f1c3a4872b05ba 0x20fc36d81b90ed2) (w 0x82e64188390b82 0x113a1c6c3b513f1 0x11b62078b691902 0xee4218894513f1)) (q (w 0xd2c105838a8963 0x7404682430526 0x9c03e80e109ee 0x30d411586d28417) (w 0x11b425887e9020a 0x169442485c502b6 0x82c3dd874d05ba 0x82e01380e1011a))) (q (q (w 0x243c1fd838d16ad 0x1d4c165846d0962 0x204c4028bc70f82 0x38427b801d0416) (w 0x9c04682430526 0x59432840e180fa 0x90e66980e08417 0x1794165c3fb1ab1)) (q (w 0xa4c04680e1028e 0xdfc51242438486 0x16941fd8067089e 0xbc400e820517b2) (w 0x351c38781471166 0xa9c1558d210e5e 0x3841218cd30526 0x170441f81b88487)))) (q (q (q (w 0x2a0c2f341b99906 0xccc3f2813d07e2 0x4cc182843501ee 0x10fc32d896d089e) (w 0x1c2c0f1806b17e2 0x6e46348d4705e2 0xaac1538293003a 0x6e60a3808d09ee)) (q (w 0x1d5c05c80f718f9 0x1c3c4248b0f1ac2 0x6e46908d470b4a 0x38466982a70556) (w 0x90c27b801d011a 0x15f20dcc02700fa 0x1b0c35e882f144a 0x8141c4806b161a))) (q (q (w 0x1cd46a382f10e2a 0x334c14982ab19c6 0x6e44098bc7028e 0x38412184f7003a) (w 0x34e400e40e180fa 0x212403e875109ee 0x38401387bf0b4a 0x217421a87ec80fb)) (q (w 0x22cc389801d00ce 0xa9c1558bd51a8e 0x212403e814705de 0x38401387bf0b4a) (w 0x1c4453f870c804f 0x83442881f280fb 0x1b6c09e80f700fa 0x169441c88af1092))))) (q (q (q (q (w 0x6e60a480e180ea 0x2ec05e80fb0b65 0x297c1c488af0d72 0x1c542d2883911ee) (w 0x1d4c39a814900ea 0x9bc00e81b90fa2 0x6e601384f508d6 0x3dc49d839b14e1)) (q (w 0x212436280b90eae 0x1c3c2d289c7161e 0x203c60487910292 0x9c27c808d0372) (w 0x77e0ef801c8373 0x38c39642438372 0xe246508991010e 0x4f46a7807d1a5a))) (q (q (w 0x20e442485d50db6 0x256a03ec0750b4a 0x1f458740e3841a 0x1d4c1d7871480fb) (w 0x13d403ec07d0f82 0x7412182930292 0x3402121c1b9004e 0x13e4121434b8556)) (q (w 0x19c2f64243804e 0x740a48b190e1e 0x9c0dc824309f2 0x2ff464e8ddc8373) (w 0x374406a80d316da 0x13e46ce8bef17d2 0x1f9a121c4f5049a 0xb0447e822b1476)))) (q (q (q (w 0x179c44282dd01fa 0x13346ec438b989a 0x179c495838b0e96 0x3f4161438b989a) (w 0x90c0ef438d85ba 0x77e04680270372 0x18cc38785c31945 0x201c58c88fd0292)) (q (w 0x374a236c7bb0e9a 0x1c54106850b80ce 0x1d4c6d480fd0292 0x1ee2286c8130f82) (w 0x1c1457384f51942 0x12041fc4597803a 0x365c6cc82830a72 0x1d41c585998772))) (q (q (w 0x77c0a4859709ea 0x9c0dc8243003a 0x7427a846d011a 0x23401381b90486) (w 0x90c27a801d0a1a 0x13e404680270372 0x22bc6d241b9804e 0x8146b2801c83bf)) (q (w 0xe62236c1b905e6 0x2e44b6844f10d2 0x12b62568b0f07f6 0x288c52f80b90639) (w 0x12b4070877f0e2a 0x7415582a70526 0x6e427a846108da 0x1dfa070c08d004e))))))) (q (q (q (q (q (q (w 0x34844458c431b9e 0x9c27a80e1127e 0x11b415582a70372 0x1f603e84ac81c3) (w 0xb7407e80751101 0x86c3358c430ebe 0xaac15382f1040a 0x24fc3bf431d803a)) (q (w 0x6e403e831d863a 0x11b415582a70526 0x13d4070801d011a 0x3284382407d804e) (w 0x36e41c580e18f72 0x1fba1c5ca1500ea 0x20343a987151536 0x166418e838b1026))) (q (q (w 0x7417782a70556 0x23403e84f50486 0x9c27c81b9004e 0x1a2c650866880fb) (w 0x10fc1e28a470022 0x6e452f87148373 0x4cc07b8117022a 0x8a40f181dd1082)) (q (w 0xbc410282ab054e 0x6e627a814705de 0x351c165c2cb1b0d 0xa4c15382ab0372) (w 0x234121814705de 0x133a0dcc07d004e 0x6b415f84950b72 0x7cc09e85770362)))) (q (q (q (w 0xa4c05e80bb10be 0x22bc42486cf0d8a 0x20e44e38acb11ee 0x1f2121c5470b4a) (w 0x90c39642bf828e 0x1db43e487f31012 0x285403a80e1189e 0x83462740e1803a)) (q (w 0x38440687c10e2a 0x2342358075095a 0xafc1778293003a 0x9c27a80270372) (w 0xa4c15382ca81c3 0x9c15f834b05de 0x3846a381b9011a 0x31943f740e180fa))) (q (q (w 0x1eca121c7c11b52 0xb2e3dc87051656 0x110c4a28afb0609 0x1f9a18ecb310506) (w 0x179c42988d30842 0x3dc227814106fe 0x14f4099839b079e 0xe2e05c828301a6)) (q (w 0xe2c1fc85371bb5 0x10fc431831d0902 0xa9c27a822903c6 0x78e155859900ea) (w 0xbc218ec6b10609 0x166403a82cb03c6 0x9c27a808d05de 0x90a0f1ca15003a))))) (q (q (q (q (w 0x1d40f18715041a 0x13d404682ef0b32 0x31ea0f1c01d004e 0x1fa4121c2f1040a) (w 0x78c3dd88070e1e 0x13d400e82ef0b32 0x2b7a0f1c08d004e 0x133403a834f142a)) (q (w 0x34843bf8c431aba 0xbbc15385990ebe 0x13d40f18b911a8e 0x6e400e82bf01c2) (w 0x13e403e8027011a 0x3dc168407d804e 0xbc442481dd0eae 0xaac49c8bd50d86))) (q (q (w 0xbbc1068389054e 0x13d44058d930e26 0x364c6ad87951022 0x1e5440884f51016) (w 0x374c27a891a81c3 0x1c4c07e820d00ce 0x20440a381490ea2 0x20643ca80e10f7e)) (q (w 0x1c4a0dcc07d004e 0x202c03a80e31ab6 0x3843df87951022 0x9c0dc84f51032) (w 0x19c071407d80fa 0x9c27c807c81c3 0x1f66b4801c804f 0x151c4c883fb145d)))) (q (q (q (w 0x378c1c7852081c7 0x35ec49d82d10766 0x2e407b8b3f01c6 0xba403a88f7027a) (w 0x1f414982a70556 0x271c36288570b86 0x38e013808d003a 0x14bc20e854b0479)) (q (w 0x16e449d861d0736 0x2e404a80bd01f6 0x114c03388f7027a 0x1d4c40b87350e2a) (w 0x1df43e8880d100a 0x271c2e186c501c6 0xadc137801d10ae 0x51c013808d09de))) (q (q (w 0xe6c4fc40958292 0xfec229841d10fa 0x310c332888b18d2 0xbbc14982a71b0e) (w 0x25443d882701c7 0x256013808d09de 0x151c295845312a1 0x1ef20dcc9c70d8a)) (q (w 0x31cc0dc874f071a 0x280411582ed040a 0x742d285c51232 0x324c05c8ae28373) (w 0x215c2e1899107f6 0x350c40441e3803a 0x78c15fc74f0f7a 0x16942e281b90526)))))) (q (q (q (q (q (w 0x6e60a48147003a 0x1f043a988f10e29 0x170c0a381490372 0x234277801d10ae) (w 0x23204ac095004e 0x9c413887b01c6 0x256013809509de 0x14bc20e854f0479)) (q (w 0x24ec405839b08a6 0x3ec2dc84ef0c3a 0x2e405d80bd01fa 0x170c36288f7027a) (w 0x1c4c42b89c700ce 0x51c0a487510e66 0x1de4013808d04de 0x2f52071c8190f9e))) (q (q (w 0x38c43d88271bce 0x2544018795102a 0x34bc3a94095804e 0x13c404a40e38f82) (w 0x25bc3824095804e 0x34ec0dcc7b30e7e 0x78e0a488570b86 0xee411ec6c11355)) (q (w 0x234277845d03c6 0x254013863b003a 0x8ac5b641e3828e 0x16942e2863f0597) (w 0x35743798ad68717 0x379c3af8c430716 0x740f1887b104e 0x254277863b08ba)))) (q (q (q (w 0x5f2046c027011a 0x172c30c85ff0002 0x119c2c14001829e 0x97c0c8800108c6) (w 0x18fc16281f703b2 0x2254000c1b310be 0x179c2f588851256 0x13c40464095821e)) (q (w 0x9e01384f3004e 0xcd2046c2ab0415 0x378c166828307da 0x30cc0b182ed09d2) (w 0x2fa41f08303165e 0x1c0424488d083c7 0x1e343c9871d0e76 0x1e543c587550f0a))) (q (q (w 0x51c0c78b0f0f22 0x36cc05c8c290452 0x78c594820505d2 0x35ba105c027168a) (w 0x82c1768bbb0556 0x9c5a281e31652 0xbbc1558d148417 0x9c10582f11bce)) (q (w 0xcd661c81ca8417 0x82e0138c2d0415 0x2cb46b782a71a15 0x12c19a438b97d6) (w 0x93442a845d059e 0x9c105838b09de 0x293450c82888417 0x2ffc61982cf05d2))))) (q (q (q (q (w 0x9c10582150422 0x51c219811c8513 0x378c6228be10092 0xaac5978d6f07c2) (w 0x9c14482ed1776 0x379c61942898416 0x82c27b828905e2 0x28246b74289804e)) (q (w 0x117454381ff037a 0xa2427b824d10aa 0x82e013820b09e6 0x7410282e91ac9) (w 0x2eec6d08b948513 0x1c427d8b290512 0xa26013820b003a 0x122435c86cf19cd))) (q (q (w 0x34846348bd51072 0xbbc10282930556 0x2ca414482f11bce 0x19aa144c02709f6) (w 0x8ac31f43359b96 0x1efc6f487ba8717 0x2ff4379853a8767 0xecc38243cf891a)) (q (w 0x122c6cd872115ce 0x151421983b380ea 0xaac0a38149079e 0x7427d807d054e) (w 0x1f601382890416 0xbca1f0c0751b35 0xfe600e807d1ace 0x19ac4ae80fd14ad)))) (q (q (q (w 0x10cc1d9821b0ebe 0xf3c2a28445003a 0xaac27d8de705e2 0x82c144807d07f2) (w 0x15141aa407d804e 0xbb4448882f106a 0x170c0a38ccb0b62 0x2c34383428990ae)) (q (w 0xa246ab888f07c6 0x332c24482ed040a 0x51c0a485b119aa 0x24f442b85c3004e) (w 0x82c4d785c11122 0x33544878cca8513 0x32fc52f43b38b62 0x223c1f183f98e0e))) (q (q (w 0x335466583b31aae 0xa4c0a381490b62 0x22442e1893d0512 0x1f427b820b10ae) (w 0xece36889408513 0x211418785451451 0x170c33a853f1996 0x117413083f910ae)) (q (w 0xa2427b8149028e 0x14fa130c20b00fa 0x9841fc8d571202 0x98610581470292) (w 0xb5a144ca37121d 0x1bca130c07d04c2 0x31fc19c8b250352 0xa0c14383211746))))))))) (q (q (q (q (q (q (q (q (w 0x2b5c610881b07e6 0x6a632d82850772 0x2ee2143c0690e25 0x2e94621866502d6) (w 0x1c1454d87b285af 0x13aa19cc7b90e7e 0x211414985451746 0x2a6c3f243e3921e)) (q (w 0xfe63fe87490e16 0x1d443898a9b0fd9 0xfe41f1841d9016 0x9c03e84f70866) (w 0x1eca1f1c149028e 0x1cfc3828a9b0866 0x21cc27544618f72 0xa4417484590406))) (q (q (w 0xc1c475816b051e 0x2e402f83f307ee 0x170c49e8dcd189a 0xfec19c88571122) (w 0xfe420e802709ee 0x51c0a483e30866 0x1f413084f70416 0x10f41e24339804e)) (q (w 0xfdc1f880d30866 0x281c501830707f6 0x199416b84530526 0x224449e84891886) (w 0x19ac0828b8485af 0xfec0d484451aba 0x215c34182d70512 0x31a4621875f17aa)))) (q (q (q (w 0xce46f388b31726 0x98427b845d0416 0x56a0d4c02700fa 0x22cc6904261828e) (w 0x23604682611bce 0x9844598b931a41 0x215c2e1808d050a 0x1f427b845d0352)) (q (w 0x1d2203ec20b004e 0x31340dc408d936e 0x1d40a388570b86 0x7401384330292) (w 0x285442f41a98416 0x1d7c2d288af00ea 0x21ec6f388271886 0x82c00e84ef0352))) (q (q (w 0x1f603e84f300fa 0x6a603a809509b5 0xbbc61982ab14cd 0xeca105cde705e2) (w 0x1c043c480c100d2 0x1e543c9873b0e3a 0x78c03887870866 0x9c03e84f5125e)) (q (w 0x1eea038c149028e 0x353c0f941e388c2 0x16942e188af027a 0x7403a81b310ae) (w 0x1d2c1d7870c850b 0x13d40f18285850a 0x9c0a4814700fa 0x17f4357407180e2))))) (q (q (q (q (w 0x8426c849502fa 0xd1c586851103ea 0x170444a86e7035a 0x11140f1417d9436) (w 0xa263af82f10436 0x111419a893f0509 0x746f3834b0512 0x1f427a80710416)) (q (w 0x24fc3af4285804e 0x13d422281e31722 0x312c6e941e39bce 0xa2603a81b3142a) (w 0xe2463b817d0bd5 0x1f9c69b8a151896 0xa24403880b0e1a 0x11ac2c7826f0866))) (q (q (w 0x82c00e807503c6 0x9c03e84f500e2 0x1d404a8c4c82fb 0x2e4449f8c431aba) (w 0x78c222843302fa 0x82c00e82850a46 0x11ac13780711bce 0x13e4013807d09ea)) (q (w 0x1c603e84f100fa 0x2eaa03ec0bd1845 0xb3204ac0d90146 0x311a0bec28b03f2) (w 0x2ffc0be41e3837a 0x7e6060872e82fb 0x25c422e86f916d9 0x229c4bd420b849a)))) (q (q (q (w 0x2fb467b4285849a 0x92c0aa428982b2 0x200216bc2d1059e 0xcd652a83e9061e) (w 0xb5a19cc9951269 0x82c14442d794c6 0x2a405585428417 0xf8e2298bda8513)) (q (w 0x244a1cfc3a9073d 0x2da450e43a986c2 0xfe60a38b8f00ba 0x150a20ec55913f9) (w 0xd0a127c24f077a 0x11862538459806e 0x1cb2233c33b0731 0x28c5b9446d817e))) (q (q (w 0x122e10688968147 0x206a1c0c38112a9 0x2c45c644a795c2 0x1e62079c0f101e6) (w 0x12b63d2873d11fa 0x104451583b5141d 0x16ac2d38812876b 0x20345c287ee89b3)) (q (w 0x14366b887ee89d3 0x1f9a1adc36b06b5 0x2a6c38a436b9baa 0x14fe1cd8b728a6f) (w 0x1d9a2a5c0750039 0x2e406a868b0c42 0x169c2d488108ab3 0x23dc03487088b2f)))))) (q (q (q (q (q (w 0x43c2104599939a 0x20a42d9c98f0b3b 0xfc405c839b0bc7 0xe3c0a3844e8bcb) (w 0x16722fec43f0bdb 0x195449c45ff8ed6 0x2fc511461d8712 0x41416e88828c77)) (q (w 0x1c5c502873c8ca3 0xd3c32846558ea2 0x1d1426689ea8ca3 0x24ca336c5970fd2) (w 0x1b6c25d8b85057a 0x215c41c89250d06 0xaf626685a91906 0xaf233dc0bf1399))) (q (q (w 0x4043f442bd869e 0x1a2e3178c348203 0xb0426d822b14f5 0x221c62642c180ea) (w 0x1a86625807511fa 0xe6c21089290d09 0x2da408784f113f2 0x1d12357c4f3003a)) (q (w 0x7435787e70d42 0x81467646af89e6 0x7403a885f195a 0x1a14457884909e6) (w 0x20343f7850d170a 0x1abe2fe84ef0d5e 0x22aa358c22316d5 0xe6c2ff46bd82ea)))) (q (q (q (w 0x136e2d984da8d7f 0x1afc4fc45b38736 0x1c05289d28d7f 0x14f41db85890dde) (w 0x1d2a366c3d107b2 0x1a2a15ec74d057a 0x1672345c2dd020a 0x1b4619983f10736)) (q (w 0x51c22783910732 0x1a2c15e843f0886 0x1abc2cb89c711a6 0x1b8e49285008dc3) (w 0x348c0a883491349 0x26c44f4820f0912 0xdac1bf870905b6 0x15442278325072a))) (q (q (w 0x2aec49588b50aa6 0x19b44e38dcf028e 0x1f9c3f687e90b2e 0x113a107c6af0dc2) (w 0x13d435f46e1872a 0x83c357859716d2 0x1bae1de82528d7f 0x271c46986d11575)) (q (w 0x165c35f8147089e 0x322c39346bf8d5e 0x1a22377c7450da3 0xdfc3848513041a) (w 0x51c55d844f072a 0x1224038879f0dde 0x21243f684f50fca 0x1fa441c86b90b4a))))) (q (q (q (q (w 0x1abc2cb820f0d5e 0x2e2c2c2420f8d7e 0x194235fc43f0886 0xadc403874d1a8a) (w 0x1b5e05286d68ddf 0x1be61f984130a86 0x43c507887712a9 0x22245c2473b96d2)) (q (w 0x14c40c54755899a 0x1d7624e83190856 0x1b365b486cd16ad 0x43c27c82c10039) (w 0x133437186808583 0xb74377874b170a 0x1abc27a810f0582 0x113a160c4f9003a))) (q (q (w 0x2aec35f831d0eba 0x1b8e21f8443028e 0xb0610784f90582 0x1d762c2847b0a71) (w 0x11442e2838b0a75 0xd3c5c286ab0d0a 0xac4375438b821e 0xedc2c485390a76)) (q (w 0x1d343aa874a8d57 0x1d56087873b05ba 0x48c58b81e705e1 0xab41de80d7016e) (w 0x113c21586f910d2 0x156c3aa81471576 0x117436086ab0a8a 0x1abc160820f056e)))) (q (q (q (w 0x1be60a38ce8816f 0x27f42c28b69067a 0x1d9e05f873c8eab 0x2e5c2f1871707f2) (w 0x1b344fc82dd0736 0x1d5415b8b690e76 0xfe6357820f0582 0x48c58b80590265)) (q (w 0xef429880d7000a 0xccc43482ad07e2 0x51c55d844f0856 0x2dc3aa855b07f2) (w 0xb0410786af056e 0xacc4ab8b6a80b3 0x48e27c86e2816f 0x7409184f50ddd))) (q (q (w 0x1642d4820f09f2 0xe6c2e941338d5e 0x1b343a68a0f04c2 0xb0635782b716d2) (w 0x113c19985e510d1 0x4cc16081471576 0x16610780590b52 0x4ce1ec875d07e1)) (q (w 0x1a843f342c187a2 0x13e43a284f5003a 0xf6610780590246 0x1c243728c4b149d) (w 0x1b3416e81490b36 0x1a221fcc2b70e8a 0x18a43f3827d02ea 0xa4c3cf85a51b9e))))))) (q (q (q (q (q (q (w 0x21a42158b8f0172 0x51c55d844f067a 0x1f943aa854507f2 0x1643f485a907b2) (w 0x203202cc20f0d5e 0x62a107c76f09ea 0x32b20c5c58b09f2 0x11443608b570292)) (q (w 0x1a044248925097a 0x13a46d4834f0d0a 0x1fbc27a850d101a 0xf6615b84f9003a) (w 0x20641cd85ab041d 0x10fc2218123063a 0x1abc40987ef07b2 0x1d5c38a412380b2))) (q (q (w 0x2d5c34281491092 0x27e41cd83d113ee 0x1fbc5b487530a1a 0xf6626c8818841f) (w 0x43c03488ef0b39 0x1c541f880b90736 0x113c1c8833310d2 0x83c21f81471576)) (q (w 0x16609180590fde 0x13c42cb868b0579 0x1f9c278866c8247 0x16420884f50246) (w 0x1d2c2698dd88247 0x13cc2778777003a 0x15e43a685530aa2 0x24ac367829d0912)))) (q (q (q (w 0x1d0438b873d0caa 0x20e43a887490e6e 0x83e038868b138e 0x246c3a886511015) (w 0x165c2d384f309de 0x1f9a107c2b7041e 0x1fa469184ef09a6 0x154c2a88491091e)) (q (w 0x2acc2cd857d121e 0x1e7c45a86cf053a 0xb7403889c71072 0x1c9c3a287e50b4e) (w 0x48c1b0820f0fda 0xfec2088bf1128a 0x8545b5412380b2 0xaf60358b12841f))) (q (q (w 0x2692080c101100d 0x8ac67543f9869e 0x36a425e82c708a2 0x143415b84f3003a) (w 0x13644e3448f901a 0x234c2e28925091e 0x13a41a786850d02 0x143440c87ef101a)) (q (w 0x243c14e87ac891f 0x201426c881300e2 0x1cd424784f509de 0x10442258bf11032) (w 0x166091805907f6 0x150a091c7731355 0x123e1f98ad5014a 0xc6a248c89b0275))))) (q (q (q (q (w 0xe2c403431b81aa 0x224c02c44d38fd2 0x34dc0d982c689b3 0x108434288490b8a) (w 0xb1a274c2b7021e 0x312c626850d910e 0x1d427487e70366 0xe6c26c887d0292)) (q (w 0x117429d85390456 0x13a6279801d09e2 0x201a2e9c1b31359 0x1fa22f2c80b0b56) (w 0x14e2328c7ed0b56 0x13e422e8b3b0dd6 0x14f405280d68cab 0x1a2e1f989ed0cdb))) (q (q (w 0x1fb2350cc4b1bc1 0x1a842d585e50716 0x117418c83f70172 0x1a2c1de82530a76) (w 0xadc32a801d09a6 0xc7422e42539a7e 0xc0417f85390717 0x52453c846089a7)) (q (w 0xbc41558051089a 0x21e457e85a309d6 0xbfc2ce834f0d02 0x11442e9801c80a3) (w 0x142230c53b1676 0x6cc1aa801d09f2 0x11841158157058e 0x43c2ce86850b8a)))) (q (q (q (w 0x1794269839b0ca2 0x94c038865b0636 0x16427484d9023e 0x16422282b706b6) (w 0x47e0878a1680a3 0x5d4129c0bf10b5 0x1f943cf87270366 0x123c1cd84db0fce)) (q (w 0x74278845d00ea 0x4a21adc2b709e6 0x10140578d2300ae 0xb54163857b0c32) (w 0x1784442882f0322 0x17a442d8dd31992 0x324c0d98c4b0bce 0x1f9c3a287090e4e))) (q (q (w 0xe6c26d87e30fda 0x148414984871742 0x340e7821d15e6 0x21f40a4855900ea) (w 0x2e426c8325071e 0x196c2788beb1522 0x13cc00e835b04de 0x16842ae85450a46)) (q (w 0x3602c80510abe 0x1b420c8c38b091d 0x1d143cf88570b86 0x16ac389435b8bfe) (w 0x21a4227814902b6 0xadc31087570172 0x43c0adc6851092 0xd6c2f286510b3a)))))) (q (q (q (q (q (w 0xbfc15b81910736 0x43c0ad85ee86b7 0x1c42f28651069e 0x157400684d906b6) (w 0x1482006c05900a2 0x43c4774051843a 0x1114006415b8b3a 0x524370400d80b2)) (q (w 0x200c2d587fe86b7 0x5d428387a68717 0x21e41bd847908e6 0x5042f485eb127a) (w 0x123c05c830708a2 0x118615b83f307e2 0xe2c230839b023d 0x1d41f08651021e))) (q (q (w 0x13bc27b801d09ea 0x47e02c8445001a 0xf862b985711225 0x1a4416c82d50b79) (w 0x5dc0b78457183a 0x1c3c1f0847708e6 0x1fd43b8874d0e5e 0xe2438944619022)) (q (w 0xdec230848f8b56 0x17842ee893d10f2 0x17a42f5834706a2 0x5044f18d130bce) (w 0x2e4183810f00ea 0x16cc29183f307e2 0xe2c222889306b6 0x1c427a84ef0ca2)))) (q (q (q (w 0x12bc27b801d023e 0x1242006c059001a 0xf441f8411f817e 0xdc424e847b060a) (w 0x2ff42468b5b08ba 0x16144c186ab0562 0xadc00685570bf6 0x103c449400d80b2)) (q (w 0x3602c800d0283 0xab422e8da31789 0x138c69f865509f2 0x1d9c38b40598aae) (w 0x26f412689f088c3 0x20346728d8088f7 0x1dbc3a544d38ea6 0x24ac2a2864689b3))) (q (q (w 0xd3c4e38dcf0ede 0x13a61e888a289b7 0x271c4698a2109b1 0x1d446988a2089b3) (w 0x134c03a84d90b4e 0x12ac4f985208ab3 0x26ac1cd85588957 0x13c45aa809109d2)) (q (w 0x8f22accb6909e6 0xf4420583f10902 0xf662cb83d8847b 0x26ac24086dd161d) (w 0x8f41ec84d90736 0x15765b484f90122 0x13a44d5839b09b1 0x15641ec855d08ba))))) (q (q (q (q (w 0xe144d8455996d2 0xdac1708d230926 0x1b6c2a9855110ce 0x20e46e783610d72) (w 0x1fa40488447099a 0x2da427884f9047a 0x1fb42d387e70e8a 0x2c24393423d8fde)) (q (w 0x1e7c279809100ea 0x1fbc3f685a7004e 0x1c221b5cb690ab2 0x12244d883891936) (w 0x1f941b587e909f6 0x1fbc3f687e7047a 0x2b24230423d8ab2 0x1694424807511ee))) (q (q (w 0x3fc320436b87b2 0x2da41b58090870b 0x13bc1ec802709ee 0x8346e3436b847a) (w 0x3614384860d0712 0x20cc2be44938fd2 0xfec393829d017e 0x1d4249814916ae)) (q (w 0x13dc244809102ea 0x1fb43f287e90f3e 0x13a41ec802706d6 0x2da411e84f509de) (w 0x8f66bb8420804f 0x1ecc39f867d0371 0x2e3c2518dac86d7 0xd3c510874a8927)))) (q (q (q (w 0x118409f4551883e 0x1a144248ac908c3 0xa4c57945538aa2 0x16fc251827d1aba) (w 0x4fc10285e90a42 0x1c9c0ba80bf0c26 0x124c2a987e50f3e 0x24403a836b158a)) (q (w 0x11741cd84f30292 0x2d5c2788371141e 0x341da838f088e 0xed6013841116d2) (w 0x1d3437e834f0c39 0xb0420e44938e96 0x2a6c38242c18822 0x10763dc873f0f76))) (q (q (w 0x154e4038cfb13dd 0x15422acc075155d 0xc1c46983f10736 0x3fc09e86e70bce) (w 0x154c2ac870d0712 0x834249455d80ea 0x1d42ae874d0dfa 0x49c042449389a6)) (q (w 0x1b0c42485d5027a 0xe2410685110b8e 0x1fa438484cd0b52 0x124c3f787450fce) (w 0x104427c809100ea 0x1a42a941278292 0x16a43a6870f0927 0x14dc40944d389b2)))))))) (q (q (q (q (q (w 0x134e2698753101a 0x136626685a913ad 0x134c3f787e70fd2 0x255450785450736) (w 0xb045ab8149024e 0x9c2088b69076a 0x1c0a160c4ef024f 0x26821dac70b02ea)) (q (w 0x2440a4836b0392 0x14d429884c909ee 0x2d5c1b882c112aa 0xe6c1de894b088e) (w 0x49c27a8a0f09d2 0x345b480270822 0x9240de86f2804f 0x49e64f8b728123))) (q (q (w 0xb3a160ca5914dd 0x2942048c2d10122 0xdae1f983f70736 0x48a269c76f0f71) (w 0x169c278845d0d82 0x343dc87c10f7e 0x88c5b28b308247 0x369c0a382f105de)) (q (w 0x48c278845d0a6f 0x17b2091c02709e6 0x1174360855d8822 0x9c091857389e2) (w 0x117427985368247 0x3409187b309e2 0x48e0138573004e 0x62a0acc11302b1)))) (q (q (q (w 0x14c455d849d0632 0x110c20886bf063a 0x554166418b887e 0x296416088610226) (w 0x45608a81588583 0x1cbc0acc0bf1925 0x23fc5d945318f4e 0x68421f8bf1089e)) (q (w 0x1c427c82f105de 0x48c01383d9028e 0x113c1028d028a6f 0x1fa40a38bf105e2) (w 0x14da2b9c7ef0fce 0x134a29bc0270316 0x2d7c59244d387b2 0xbc417784fb1662))) (q (q (w 0xe6c26983bd028e 0x14dc22e86c11356 0x15cc00680270246 0x1ee2269c123004e) (w 0x1f043dd85a909b6 0x15ce093854289b7 0xb022bdc1c502a9 0x51c17884fb1646)) (q (w 0x9c09184db158a 0x14dc22e84d3001a 0x24419e8b1c8583 0x373c2a289810b0a) (w 0x1b0422184111576 0x48c3f485a90fce 0x1ecc29b845d0fde 0x9c269800d0582))))) (q (q (w 0x48e091853709f6 0xaf43db42c189ee 0x13d43cc870515ce 0x51c038835b10fa) (w 0x48c0138bf11576 0x343e087bf0b4e 0x48a269c2c1003a 0x257c4b344db89de)) (q (w 0x51c1ad82f105de 0x9c1608bf11576 0xa4c66944db89b6 0xc6c08a820a8a6f) (w 0x11ec5f88abb0cb6 0x9c21f84db09ea 0x45616084d30246 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,1338782651207984607975840436797446),(4,98967590600839),(6,133605294268475),(7,98967590600851),(8,657604719695413264),(14,1425454),(17,130868802688602808906743815),(19,1135040711391633564),(20,6899911046515666509959),(22,1035937327380496551),(30,117660227911766),(34,126033247002113479417102347),(35,60755865032504556324528270),(38,111612980969628),(40,1085497268139327661),(44,626472924476845011761926455471),(46,136901480038566),(54,1292559484488859662),(56,16644497536),(60,118761684787223),(62,123615100178951894835863575),(68,435806883542358030672054009992),(69,4722884455657577693222),(70,10552573523844911292438),(72,1094477525533655194),(74,963873136339771526),(78,127242468005662085500534803),(81,7969961829223346954391),(91,136903694557344),(97,7708172398800220013494626989596701),(101,76473745663680668939780273),(109,14362787991),(110,134156727574675),(111,138548129792015),(112,4612194984013112664081),(113,10552672619533012271118),(121,25577393810344079191474197003519500690074068238353),(128,12766227891575069737019),(129,7896026189052372246578),(131,14351864159359312551942),(133,16711590048),(136,70370489188366),(138,1135043461848449239),(143,252231818252861465),(144,3383607),(145,1135040712465400023),(147,972895731106365619),(153,75264598429080764576080082),(155,8892294512816187121750),(160,16980320471),(168,37783396502000237560561704),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,157233854144537),(173,409872650027057166),(174,14905419600110310195234),(175,95117554827398),(176,99515601338502),(180,194621209362531),(189,13208386729564038815814),(190,56524071293059089365827752),(192,1121515614361501830),(197,1121529913381937309),(198,282282369181081190045405478946),(200,4929204954915668785008088809160886),(202,7302553858654636807934968194465862),(212,34458333921665899053891631),(220,86446239720617425618026543),(221,10994736881380184383498),(229,1053937981860438154),(230,39216972464638030314626379749688213642),(237,4612203994514123972650),(239,238047489024038),(241,842272098110234792),(243,6826092539524871831700),(252,131948912238615),(263,136900943093920),(271,623997044361407791257462661287),(274,626472924366146514227314466984),(286,50033282203670),(287,235851082842137),(289,5903440038778924032017),(295,1094498968694874259),(297,2029353540382831616014),(298,1089973376620331187),(299,1089971177462849682),(300,1089973376486105234),(304,1288161447306862704),(322,73450729886136376067539078),(323,136349106503695),(324,133605830647955),(338,297135834677144667480610062360),(348,307042983687456028022492430370),(349,9335174029561348661420),(350,4722830383871055749137),(351,777499493317219479498777313327),(352,1135040711391633583),(357,9298276039463032750131),(361,11879653422),(363,842273747377537158),(382,14794739153262386675778),(385,76473708765688922161709228),(390,465523393786755840861655188370248951742470),(395,12027736550504451858438),(397,972895730502393991),(398,8523368657785053659340),(407,284756435538809090376894529542),(410,103372086837060417840930838),(412,69521167552047272040751238),(413,1135044011537080521),(416,4722884453457749278807),(421,1089998115900416169),(426,1139544862251368625),(427,12175328519691929477130),(428,1058466323049701515),(429,14497161361),(434,576519582752784426),(435,921139219441970303187357696050),(437,7969961796231890550798),(439,247615514129579596624601300998),(448,76171514204273412018995400),(450,1288079524898250777),(453,1117024664419311718),(454,1414199006430904349),(455,16174973137),(456,14228791441),(463,19109680895795185690677187267669344262),(468,3122383375952297372136621685297776514333548554),(470,12470404365078758055954),(471,70372703838225),(472,12470512453668838203410),(473,299616249482075197641676996622),(474,8486322008206566809616),(475,136905573990583),(485,4722884429816101527578),(486,15200639582677662056468),(487,9335151513212546351272),(492,138555110064257),(496,25577717216070220029365154163137664180975942377482),(497,13355960682153648021546),(498,4243161012903638253594),(502,16242073755),(506,74055672591451736891768982),(508,13356005721448725102683),(512,16711606448),(518,136903762043084),(521,1121514518809747640),(524,9150666042131673776272),(526,72544183090859548814827578),(531,9335174029561080512725),(533,136903225057464),(539,16980336840),(540,4464359791306752598030),(541,1010267275345448851108805279782),(554,194620672491619),(555,194621209395299),(556,574469467897426504579829334150),(558,15705358563),(559,134705611301043),(560,1288129559455301646),(563,76171514204273410609610896),(566,128649974439959),(567,91277773661069779199713294),(574,136904768684201),(581,15680241395252085268494),(582,139104597401773),(583,1116971881083052113),(584,252231818252861462),(585,594281949060913027016292540433),(587,13282160193960348811304),(588,13282196226605859799080),(595,73450766923757856256327884),(597,74962293209714411527602336),(598,6369256027706776000641441565368346),(600,1094501167986827464),(601,9298280542510018601129),(615,549957784193497929607120731413282958934050),(616,138549270642704),(620,68727262290027),(625,16980582641),(628,126458267345096),(629,1139544862251368620),(640,13355929156955450859567),(645,216198623455821841),(646,1292565532004139034),(652,284753715308032908034016755737),(654,284758853980834193189330411567),(658,601707171482019217629267410998),(659,16711901401),(664,1288161447038025775),(667,1286201),(671,972895729227022419),(677,1425423),(680,1558374124400369746),(681,594281949060913027016292540430),(682,157233853874183),(684,58829979377693),(686,1121528812796543133),(688,1139547609419653304),(694,463918595743883281),(695,13208413748962376736809),(697,8966135552100313743542),(701,842269349062525062),(705,13355929156955920621615),(710,1121530463204606113),(716,981863892194385942),(718,190221619183675),(722,3539072),(726,1837539574789636208),(727,14351864145614343323654),(728,10552618591732660142192),(730,14647012050793696149510),(731,128451098641342737766514699),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,3449143),(736,3481969),(737,3514655),(738,3547451),(740,14315123789751604543522),(741,14499591230488700059682),(742,14647165183078376472610),(744,3481873),(747,14794739135668052885538),(750,3449113),(752,3416349),(753,50033282474006),(754,1117024664687747178),(760,14499591248083033849922),(761,15938509345626044121108),(762,1801510777770672240),(763,1819525176280154224),(764,3187043),(765,1139547611231617208),(766,16175005853),(768,157236001693710),(769,16711885004),(770,131952200777756),(771,3219755),(774,3383599),(777,216198623187353614),(779,316946806048744545341571121166),(781,1035945570160394329),(783,2596448045819939073177678917083158),(785,31131906138138427236147242),(788,3547447),(790,3121467),(791,806214706070511642),(792,9187442413596889579606),(794,14942313105852063088706),(796,3350845),(797,70372435370001),(798,16711606432),(799,11585037213481465954351),(800,157233853972505),(801,14647165200672710262850),(802,3318091),(804,15052993570294320398402),(806,15053002578592818323462),(808,1117024663614005338),(809,188030850195478),(814,3514703),(816,3187027),(817,1089990971021205705),(818,1089970077414260850),(819,1288077326143430681),(820,1080944184179867760),(821,810742502202245148),(822,9003105598140648185990),(824,70374851756058),(826,3514711),(829,576510784042360857),(830,157786026164253),(833,3514715),(835,1089950282311655439),(836,1925166),(838,12322906983029065572432),(842,43985431379982),(843,1616840650576674838),(844,4243233079294843117655),(851,15532703475857474396182),(852,2973999),(856,136905372278944),(858,6125886919503658430242193880244238),(859,190770636734478),(861,38690090808156164995727385),(862,4722830383870988599310),(864,16309305557),(866,3416435),(867,3449203),(873,11585118278274758623261),(875,102266997989527),(876,19193315345),(879,16175030481),(883,43985162944529),(884,891425031574052344718489354278),(886,2312442310028077872559061452996626),(888,28723617905),(889,98968060395688),(890,9003105606939157643476),(891,1035947767103152199),(892,16711811229),(895,133605831123122),(909,98967590600728),(924,1053937981860438171),(938,623997044435194767554582872279),(939,19193348113),(941,819735405792378934),(943,837768498281513018),(945,963869287847886934),(951,70375925571666),(955,2454431560583041301546289728946210),(957,136905641238704),(959,1135006073687965820),(961,139104060121269),(967,1507377),(971,1135041812513890484),(993,183623811121199),(1037,1094495120471548102),(1040,76171514204269013099806900),(1041,1360113478899417105),(1042,3383583),(1043,16174653600),(1044,157236270161942),(1045,2941215),(1046,12550815771),(1047,3449209),(1048,8929264583050610270409),(1051,1035947773545725979),(1052,3383424),(1053,15680295474736128458800),(1054,576527280542253112),(1055,3481959),(1057,3088512),(1058,544999334170386520),(1059,842273747645841542),(1060,3547423),(1061,29059407886),(1062,70374851567630),(1063,11142297321521979711530),(1066,133603213631658),(1067,3506304),(1068,2351232),(1069,211692274780913678),(1071,11142315338119512449038),(1072,1094477525801844870),(1075,13577348635934796931113),(1078,20334198798),(1079,157233853964302),(1080,1859759),(1081,139104596893867),(1082,963850593868234838),(1084,3481935),(1085,132503433453728),(1086,132505648308384),(1087,2951812344557387202574),(1090,3416379),(1091,2580767),(1095,1053959968669909081),(1096,3440768),(1097,2072776),(1098,3481903),(1099,1914056233065955342),(1100,10588949044705714552854),(1101,1292563883072208918),(1102,3449175),(1103,2810143),(1104,396364600662245398),(1106,1292563883072307222),(1108,1400667868462891030),(1110,70371965788198),(1111,3547439),(1112,1544761063621574670),(1113,11745468576),(1114,3416445),(1115,9187573042176412975271),(1116,11437823592292419944470),(1118,3800425643781877055505),(1119,14315123807345938333762),(1120,102816686686381),(1121,102816283844747),(1122,12550815883),(1123,1121529364296949929),(1124,16174743727),(1125,16980254865),(1126,18136064257745605194104854),(1127,1139547611231699122),(1129,3416411),(1130,2842967),(1131,14698619080),(1132,9335174031210683580598),(1133,1139547611231748312),(1134,2744607),(1135,157785287868430),(1136,138554572283928),(1137,136904768676024),(1138,43985162911758),(1139,396364600662237198),(1140,8929260079443331440723),(1142,233651590184974),(1145,1035930179346415643),(1146,986403230916870298),(1147,8590114830),(1148,1892398),(1149,702640715297415192),(1151,136351858475181),(1153,1053962723422060682),(1154,8486484158686758821927),(1156,1670866251771428886),(1157,12550750259),(1158,12549775403),(1159,4722911480553876947000),(1160,102816753819802),(1161,3122240455364105195389349438561857214248787978),(1162,16711606321),(1163,2170465435547780508135207559380998),(1165,9150639005139001606187),(1166,1711436585998639164),(1167,13208332681419566800943),(1168,1661854653933207566),(1169,113643749955255696299327544),(1170,3481963),(1171,11585073225236054728730),(1173,3416427),(1174,111230510033572262423887920),(1178,1035946125889290374),(1179,1094495120404332698),(1182,3449191),(1183,11611144337),(1184,103367622207080622914215958),(1185,972895731106144403),(1186,14564384972),(1187,190222692999197),(1188,1090000867967975594),(1190,9298280542513307254996),(1191,1794248),(1193,6288294749438710112992674367979542),(1196,1914089222441615402),(1200,837769598262837394),(1201,247615514018863101733507317766),(1202,2028404386284037923462673126735878),(1204,136351657132192),(1205,40686628061198),(1206,14497194144),(1209,12282306720),(1210,8855486591412219510928),(1211,1121528812058255520),(1212,1121530462131003561),(1213,1094477526070509718),(1214,1094495120471548054),(1215,157785287901198),(1216,1121530462063894697),(1217,136905573990569),(1218,118211594494102),(1219,819750799357165583),(1220,120410617782426),(1221,9298194958721318092888),(1222,1094498968359362743),(1224,563016481593032760),(1225,14295892128),(1227,84629271881429188815798289),(1228,2028466291749516060052333485178886),(1229,1292566082363932698),(1230,136903627784342),(1231,252231819058135054),(1232,8043622687134687838346),(1233,138554371817644),(1235,14351864157160289263626),(1236,116011027546259),(1237,9298276039463033012434),(1238,481939042305982506),(1239,3473536),(1240,563012083009781840),(1241,2941056),(1242,134702725243050),(1243,157234122432534),(1244,8590319642),(1245,4280162592939940921418),(1246,1099011914909311159),(1247,247607957310063223079140941863),(1248,4243161012903637884942),(1249,8590147606),(1250,1035925232752582790),(1251,3408000),(1253,68727597850684),(1254,70374851567638),(1256,576509136654090262),(1258,76171514204260216671445193),(1259,70377133736044),(1260,96768365953161),(1262,1396163716999209010),(1263,1135044011537268952),(1264,9298280542513911234761),(1266,136905372205213),(1267,576491542320398358),(1268,563012083009585200),(1270,118761685926023),(1274,16174620832),(1275,1558295504352665629),(1276,1035946675981140168),(1277,1121523865061089449),(1279,391843957598208026),(1280,8486331036855090659496),(1285,1121530463808970968),(1286,136901479940246),(1288,98967926169768),(1289,1777848),(1290,1310769),(1291,50033282203662),(1293,62127373238289),(1294,1080992019110232231),(1295,1504258905759424519),(1296,190221619183645),(1297,8590114833),(1299,133603213631642),(1302,133603213394067),(1304,13097485548602093813766),(1306,74055672631994578025996458),(1307,1310777),(1308,1089973926376145066),(1310,29058318350),(1311,43985431379985),(1312,4722911482202137485337),(1313,131957100691503),(1314,1441849),(1316,139104597450925),(1317,157236001693713),(1318,842273747780362407),(1321,9298194958721318092921),(1322,12618090910408166268950),(1326,544983389170769934),(1327,8590147601),(1328,70374851321873),(1329,102816082509963),(1330,157234122432529),(1333,15975443367817631907869),(1336,13651432872345567387730),(1337,12549775387),(1338,3039579),(1339,1562796904956870678),(1342,1116992769119412278),(1344,8929206035155875692742),(1346,16174547089),(1349,11745337489),(1350,132503500488849),(1351,1139547609419415733),(1353,16174546990),(1354,129205166907531),(1355,102816686645402),(1356,1540287703315832914),(1357,508965587872096273),(1358,14161502355),(1359,8633918497494803005611),(1360,1058448728716075162),(1361,16980582617),(1362,139104932724896),(1363,4243161012903637884945),(1364,252231819058159630),(1365,139104530301109),(1366,94018647244934),(1367,58829979230222),(1368,58829979230225),(1370,2535600816102142132265419658395682),(1371,981884781506158646),(1372,14942272563556993163270),(1373,1638557),(1374,13429788193594314203180),(1375,819754099772031030),(1376,62127104802833),(1377,14362787863),(1378,1121529913046163637),(1379,12550750355),(1380,157236269916174),(1382,1103514961828012178),(1383,8523382168583801094294),(1384,986406529988247702),(1385,98416425255046),(1387,1094498968963571890),(1388,1094498968963571893),(1389,73450582456316567458594962),(1390,1040432681274695830),(1394,2089335797133173826439968242941962),(1395,8855274904080005603375),(1396,111829918476942290041921591),(1397,1878064824006098994),(1399,1139543209024053425),(1400,29922832695026112912244742),(1401,16174743725),(1402,128107534688406),(1403,11142297321521979711505),(1404,9335169523211398766746),(1407,84628054252211733247762440),(1408,170158963913317241869693041469126936248326),(1409,16616688715103144019930474951534026758),(1411,139104597401805),(1412,70372435369998),(1413,1504258906229702670),(1414,13577380161131920097297),(1415,8590319638),(1416,70372435550233),(1417,4722830383871055749134),(1418,8486321977422925709326),(1420,1080966175620202523),(1421,391843957598208014),(1423,100954161410866409458188302),(1424,163425616307353245215308726278),(1425,98967926202503),(1426,810746351097077906),(1427,133055538421906),(1428,1139547061408850093),(1431,1139547061408858292),(1433,9335133468024087371936),(1434,119861130453138),(1435,1139544861848199306),(1436,102816753819818),(1438,616567590367932118753854718108),(1440,136123913954110099019494177768791812939782),(1441,1103484724587069579),(1443,1504261105521393734),(1444,100953939833753197487767566),(1445,8929066406522781909138),(1446,102815948292235),(1449,139104597450929),(1450,1974499),(1452,1139547611231297709),(1453,139104933011692),(1454,8486321992267675230262),(1456,76473561182699992212930731),(1457,136351657099437),(1459,102816485294240),(1460,138553096478876),(1462,9298276039463032750258),(1463,1139542662825058485),(1464,117661905412242),(1465,972895731106365586),(1466,1080992019110371495),(1467,9187577558973266985127),(1468,5111783787408652625982233968566452),(1469,1135041808822624435),(1471,139104932954293),(1472,16711549097),(1473,139104597450987),(1474,190222692999194),(1475,599232500292505206097327055048),(1476,31133049948863736691679246),(1477,1121524415823773900),(1479,136904768684215),(1480,100616656650385),(1483,134704335896755),(1485,1135035757280059467),(1486,1103483076057931942),(1487,9187451444436852465814),(1488,1049465171511795922),(1489,12349464749),(1490,8929061902373466046630),(1491,1121524962492252266),(1492,102266795671575),(1493,842269347921715334),(1494,1085467577835462710),(1495,837769596718465051),(1496,118211460300960),(1497,7822360836893427728552),(1498,14698619095),(1499,1002761658176755697778466242579),(1500,13208386729564038815782),(1501,12282405040),(1502,1612345848116207654),(1503,599232499111769452597506064552),(1504,1135033558256771143),(1505,75264635363083714307678375),(1508,10035389090457605701639),(1509,1121530463808585905),(1510,9298280542513306984598),(1511,14020088512500852023325),(1512,3948013103322346209294),(1514,1116991675178483832),(1517,1630361895557619754),(1518,100065961238662),(1520,56524108186546687029100686),(1521,136905372393645),(1522,12550594707),(1523,1053945129088696492),(1524,1053945129424298158),(1525,16174735529),(1528,14564384925),(1529,12322934004626560786446),(1530,1507473),(1531,73450729886136926427553966),(1532,14361747479),(1533,463045494264190460142392926347),(1534,124806650757288),(1535,842273747646120104),(1536,98967590600871),(1537,810742502202335366),(1538,1135041812513841332),(1539,1089950282312196177),(1541,842272097908900008),(1542,2332722233172369314840953806209030),(1543,9150404784419448447030),(1544,12349464745),(1545,16711540905),(1546,108203325485551235583762502),(1547,9187451429043555442858),(1548,113643749955257346237980728),(1549,6715403041492127555638),(1550,386577385510921004679042050606237191643142),(1551,1099011914909573335),(1552,1094495120471548039),(1553,15089733908563463725062),(1554,10478088436826373234699),(1555,1010189298486272970121208676377),(1558,76473524289235485099221166),(1559,963886882651070610),(1560,9298262511619103187123),(1563,9298280542513306984628),(1565,9298280542513306992820),(1566,1135044011537260713),(1567,11437499272096421175318),(1568,1121521114201555112),(1569,1053941280395296874),(1570,102816082665619),(1571,98967590625448),(1573,119857236893723),(1574,1288149350664855566),(1576,136904768422049),(1577,1974318),(1578,3039519),(1579,1139547611231748280),(1580,139104932995305),(1581,8633913996085943459883),(1582,837755298705260571),(1583,117660226895895),(1584,126450682748951),(1585,1035858154019414039),(1587,810742502202146832),(1588,1035926881885814886),(1589,1035894441594265655),(1590,3800277003555106373646),(1591,3800277003555106373649),(1592,69520097465186833368743983),(1594,8486331036854822174771),(1596,9150620988537844391975),(1597,3948013091778749390865),(1598,1094495120403939478),(1599,1094502817254269129),(1600,1094495120404390089),(1602,183623408468015),(1603,1504258906229653551),(1604,1396163716999208998),(1605,1288061932712206361),(1606,1139544311555645621),(1607,26391433494550),(1608,97309933486102),(1609,19193520150),(1610,166038134448170),(1612,11745362065),(1613,1433745),(1614,1094477526070567051),(1616,563012083009323025),(1618,103371644061172647422779414),(1621,123617129618052973334986786),(1623,1666447868389384290),(1624,10330856755609085313032),(1625,4612194984566090121258),(1626,132505513279574),(1627,6715006686787539238926),(1628,1121530463808970936),(1629,117659959033882),(1630,10134487054),(1631,963872585308356635),(1632,157236001628185),(1633,14027038865),(1634,118757994504337),(1639,1080943082922696719),(1640,16174669984),(1641,1507485),(1643,117659489140822),(1646,136903157973152),(1647,136905506881717),(1648,16711884957),(1650,157787099979805),(1652,136903157612701),(1654,1441937),(1655,4125806661722910743014263376384913609589063714),(1656,9335174031210683621558),(1657,9335169524304802873450),(1658,599233708074473546525510582444),(1660,828762948831117480),(1661,1080983767806246939),(1662,238050374557710),(1663,594281947880267333963476230187),(1666,1121528813870317752),(1667,981902378725490711),(1668,8966158054153451397289),(1670,119857237680263),(1671,134702188298408),(1672,837769592356388891),(1673,4496506894),(1675,623997043402050974995499638963),(1676,856689267492555752711668318214),(1677,13208337187767973240879),(1678,133603213615258),(1679,1035913682041233436),(1680,1080962878159519856),(1681,539769061058762446553242501160),(1682,594245071879327059109264850984),(1683,9003105606937009922230),(1684,1121529913448792245),(1685,108203104088588605979025455),(1687,157234122432526),(1689,1053910490579599466),(1690,73450582451812417672675496),(1691,86446830160559465074343983),(1696,8966099522201434030248),(1698,8855491099955487432747),(1699,11611119761),(1700,1080963428250927248),(1701,963849490866233359),(1702,837755302261776400),(1704,1139544312495554741),(1705,981887535050621074),(1706,73148720008353628869181578),(1707,1117010367815032890),(1710,981883686357368922),(1713,1117012566838542363),(1717,1139547609419407541),(1718,102816418201768),(1721,1288077325338091537),(1722,29058351126),(1724,98967925956720),(1725,86447125308448151752818735),(1726,10552501459652729757722),(1727,157236270063645),(1729,981863889644150799),(1733,563012083009314833),(1734,58829979205646),(1735,101166680899729),(1736,76473745663672969002844328),(1741,981870489264152590),(1743,1022435325195247754),(1745,76473745663672971553079447),(1748,9298212957725321977899),(1750,75264524637584925044097192),(1751,12349415591),(1752,1035929081647349934),(1753,842274297670369430),(1755,1414180314800414770),(1757,8855504605810728960144),(1758,1139509673315336220),(1759,981886983817609243),(1760,1121528813870317751),(1761,1090000315997306989),(1762,9187559513235387695248),(1764,8855473062466562695215),(1766,1288149350664855574),(1769,216198623455821838),(1771,4612231017211802476632),(1775,139104463233197),(1777,130304208887976),(1778,1080964528030990480),(1779,12282405024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf2105cc6304f1 0x1d7c459801d15ce 0x10ac2d4855b0566 0x33a438287bb0eaa) (w 0x1e640a3835b0aba 0x10fc00687c10f6e 0x9c2088abb0316 0x132422f82cc88f7)) (q (w 0x2ecc1ae81e503ba 0x2a541788ce90eaa 0xb040a3855d016e 0x110c21f812308f6) (w 0x45420880270316 0x2e3c19e8ce88247 0x104455d8123028e 0x1e9a013c115004e))) (q (q (w 0x1c9a08ac7ff02ea 0xa4c55441239552 0x1eec2d5876e8317 0x6e400e42c189e6) (w 0x16416087be8373 0x1a14424835b0372 0x1ee41cd834f083e 0x10f422087b30322)) (q (w 0x1660a08893088a 0x2c320c8c0690e09 0x2b9c2d584891242 0x1ac3df84ef0f76) (w 0x13dc00e800d0e0a 0x26042468c408373 0x6e42ab88d90bf6 0x7427a87b702ea)))) (q (q (q (w 0x50402c84f706b6 0x343cc80271126 0x6e644d8c9280b3 0xb063ff8af70e1d) (w 0xc5c0dd86070c95 0x7cc0eb817306a2 0x14440fa837906f6 0xc5e385838900d6)) (q (w 0x185a1aecd7f0e91 0x6e223dc38900d6 0x11b40dc44d3817e 0x552236c7fd02ea) (w 0xb3416781c51a1a 0x2d8a26dc3bd0a6a 0x9a288c4eb06aa 0x3434167457d9126))) (q (q (w 0x144406b85350b2f 0x13c418e83f7077a 0xbfc4a283010632 0xfbc1a7836a863b) (w 0x694149834308da 0x145428b86f305da 0x32342d18a490a76 0x2abc3d2436b88ba)) (q (w 0x11742b9836b0e7a 0xa4c091879e86d7 0x168c28b82ed06d6 0xef46a9822b0a6a) (w 0xe3c00e80750ae6 0xbfc4a2830109e6 0x15ca091c31d08ba 0x48c27d851109b6))))) (q (q (q (q (w 0xbfc4a2831d08ba 0x48e01380590afa 0x12fc16685330b45 0x82c4cf431d898e) (w 0xb040ba83168417 0xa4c176820503ea 0x170444a88790416 0x4f42f485eb0b7e)) (q (w 0x1e9c56087028417 0x1fb421c87268583 0x285c328420b8416 0xfdc18382c10416) (w 0x3dc686822b01ae 0xe6c1de8af91aa6 0x13bc25783dd0ae6 0x13dc00e8075063a))) (q (q (w 0x224c0a0832506b6 0x16409184f5001a 0x48e0138445004e 0x3642105c1a10195) (w 0x35c57a42c197fa 0xb4456388931a1a 0x16144c182b11bc6 0x168c1b8840d0bf6)) (q (w 0x9c091855700b2 0x2ab202cc027088a 0x50451388550636 0x107a091c24f1126) (w 0x2152127c34f0d6e 0x7218bca270096 0x1114279873f0ab2 0x1efc03885ab0f76)))) (q (q (q (w 0x1c42d587ba863b 0xc743dc87bf09de 0x164013800d0f66 0x12046cf83f4801b) (w 0x2cdc091814108ba 0x16418b824d059a 0x30b2091c027001a 0xb340e384ef09ea)) (q (w 0x9c0068123049a 0x5041db400d80b2 0x9c02c800d0aae 0x27e42748b86801b) (w 0x18b43694027801a 0x2fc44184059979e 0x1944cc41239576 0x1a341be838300c2))) (q (q (w 0x2282030c30f069e 0x253c01340658182 0xac44138664862f 0x11f218ec6b105de) (w 0x170c3ab436b8946 0x1ef415f80fd0c66 0xa4c0dc42bf8e9e 0x1ea40ba80bf05da)) (q (w 0xfbe3c988011b5a 0x128c159882106d5 0xfba1fac4e302ca 0x1e4c40081751922) (w 0xfd46d687a9017e 0xfbe27984f10e62 0x5240a382bf0e21 0x1e4c27783ef063a)))))) (q (q (q (q (q (w 0xafe271881709e6 0xfa218ecc710f31 0xfbe06281751162 0x34d2028c4e700a1) (w 0x321a23ec6f50ab6 0x227c1f544a391ba 0x6844d18520897f 0xc8c22c44c782c6)) (q (w 0x10cc5aa86f48647 0x161222cc557087a 0x155c22c841118b2 0xee45aa857288b3) (w 0xc0417f855d167a 0x323a26dc4a1171e 0x18d40ae816f0412 0x321c1ff836305be))) (q (q (w 0xc3c03286e70b3e 0x1e843ac88b510f2 0x1e74381873d0f5a 0x344c4cf85e70bd6) (w 0x1e8a273c075027e 0x1c9228ac7d71636 0x14542738533996e 0x150c216822b01ee)) (q (w 0x1eda273c0751586 0x167c187874905ba 0x22d444e83eb1782 0xf409f85e70bd2) (w 0x139c1cd8535059a 0x13b400281cf06be 0x1d419184cb1bc6 0x2d542788ac30a42)))) (q (q (q (w 0x13cc174801d09de 0xdac21a887d06b6 0x2e3c1c9832505fe 0xa4c2c2855b0a8a) (w 0x116426d84a10b16 0x51c4134323857e 0xc8c5b48d4106bf 0x12842c2855b06d6)) (q (w 0xc8e15f845909b6 0x1ecc3dc8aaf0e7d 0xdb43bd805089b7 0x11f410e835f088e) (w 0x1b044a7800d0dea 0x11641b5832316aa 0x16041774051857e 0x105415f8b550dea))) (q (q (w 0x235c028844b0822 0x3302028c051082e 0x253a15fc4731056 0x148c271852713c2) (w 0x25fc09f432380a2 0xc3c34b891e86bf 0x28041348bbe86d7 0x111e1568dc1076e)) (q (w 0x1f943e98d1b0f3d 0x1d0c4a387d888b3 0x4fa23ec551074a 0x221c56444e7897e) (w 0x1f4c3a187b10da6 0x232422344ed8fc2 0x2fac15680510a46 0xfec2788ca4888f))))) (q (q (q (q (w 0x2274493879f088e 0x3042f385e9110a 0x1fbc393866705ba 0x14462584e30e8a) (w 0x31722a8c323028e 0x1d222acc13b1052 0x15761d2830f1442 0x17a4469889d07d6)) (q (w 0xe9427885590bce 0x1eca2bec14700a2 0x1a122a8c3230aa2 0xa34510822b14d6) (w 0x30415687170e6a 0x15f405c8ac318be 0x51c1ee8551074a 0x314a2a8c4e300a2))) (q (q (w 0xa3411584ed00ce 0x51c383803d055a 0x154419184e30292 0x162c24d80268afb) (w 0x126e20884e313c2 0xac46028a0b004d 0x10441f989e10936 0x148c19184e30afa)) (q (w 0x29c593449b80a2 0x126c02885230646 0x27842788320814f 0x148c27189ed07e2) (w 0x111c01e432180a2 0x31d2190c5510642 0x13b41568beb09e2 0x1d41908411007a)))) (q (q (q (w 0xc8c271814703d6 0x29e0538c530aa2 0xd7c1a7846d0f49 0xc8c27880268643) (w 0x138c028852313c2 0x2f9406c40278822 0x2ffc146805d0052 0xd7e1568be3118e)) (q (w 0x234c49e847d08b1 0x111e09f85e70bd2 0x161c27781cb1369 0xfd400782ed0a36) (w 0x29c57980510a46 0x23140b0400f8016 0x14429185870f2e 0x3c17684e30a36))) (q (q (w 0x2d0c4d04161814e 0x51c00781610b12 0x148c1fa8af30646 0x51c2cb80a700a2) (w 0x1f5a007c0a70646 0x2f2a0b0c79d18da 0xbb400786f304d2 0x14429183f515e6)) (q (w 0x2c2c2ae87e4801f 0x17ac469887911da 0x1f4a22cc13f0bce 0xc8656184590642) (w 0xdfc2908487088d 0x70c27880750642 0x2b0c0288c471bc6 0xac41748a390526))))))) (q (q (q (q (q (q (w 0x51c00e800f0566 0x29c013835f0646 0x3e27980510a46 0x9e69085a90efd) (w 0x28e2053c2b30562 0x28e2190c2ed0562 0x32bc216444782ce 0x12f425c83450b22)) (q (w 0x78a22cc92b0d8a 0xbb45c083210562 0xac40de876283c7 0xc861768b810642) (w 0x2c6a236c06917e5 0x1841d8809b148a 0x21e445f83eb0cc2 0xe0c1c383ff113a))) (q (q (w 0x239447385e90bd6 0x1ffc034830f027e 0x201c397870f0fb6 0x1dc43e587f50f4e) (w 0x1c52030c5231586 0xe6c29c855708da 0x17ac44e887907d6 0xec618785a90bd2)) (q (w 0x14e406e84331669 0x201223ec8710aae 0x1c543f086d90762 0x13dc03085a908fa) (w 0x3c0a4887109f2 0x1fa2030c1e31586 0x16a43a6870f0926 0x7ec5628c0a8763)))) (q (q (q (w 0x124e10a821110e2 0x126e10a82111ad9 0x161c20b84f90951 0x18417482150b12) (w 0x7ec16644ed801e 0x18424d84ed04d2 0xa6401980ec80c3 0x13b642486d88937)) (q (w 0x198a03cc07906f5 0x10d4091451b8866 0xd3c0d9887e8247 0x157610688f88aa3) (w 0x16222bec0b90db1 0xa3a2c8c2a9173a 0x1b0c0b588490afa 0x165e03a8b0d0c2e))) (q (q (w 0x19c036c06d027d 0x1400580d88b3f 0xce600383388b67 0x162c19b8a1d051d) (w 0x88433245c787ee 0x26fc13e45d385e6 0x17b64df81f48bab 0x1cc22f7c20d1045)) (q (w 0x1344a445ff817e 0x185e46e8bf28c0f 0xa340c2824b02a5 0xe943384153851e) (w 0x12fe25f81388c33 0x8dc30ec0fd13fd 0x18b6643801c8c43 0x1c3a319c4531015))))) (q (q (q (q (w 0x7d400e464780d2 0x1a446f86d88c97 0x234c07b84208cab 0x19c659c8a388cb7) (w 0x21e41f3836f06f1 0x17ac1888309113a 0x1a409f86550bd2 0x1a5e53a8ae88d17)) (q (w 0x104a350c0c10ca9 0x21f444946ab8526 0xf065c383c08d5f 0x1eca35fc3a507d5) (w 0x2802361cdcd0ab2 0x2ce42c446cd8afe 0x105c25446d18ac6 0x1b7633a83ea8da7))) (q (q (w 0x271a370c149127d 0xaac60846e395d6 0x1b940be82ec8dcb 0xdd41f5417d9746) (w 0x26ba1bac4250272 0x2d6451c46e592b2 0x1f8415887631422 0xf42d585a90fbe)) (q (w 0x2d6c3f046eb8342 0x34a2377c4cb099a 0x32cc3f046f58562 0x13f416684eb0356) (w 0x1144124855b02ce 0x2b1422d87d90dde 0x3284383445b807a 0x1f8410282210fb2)))) (q (q (q (w 0xacc62b82ed09ea 0x1b84383455b893e 0x7b413e46e19942 0xa4c3928ac310de) (w 0x18a4370820505da 0x1e742d485a51092 0x229432041ed8f0e 0x1b86392879d1586)) (q (w 0xb3414980f70456 0xd5443982ed05a2 0x1f640f687e10aae 0x156c3b184fd007a) (w 0x7b627c84f508b6 0xb345f381dd16c5 0xa74554845b8456 0xf43ef879d0e4a))) (q (q (w 0x13e43c380750ab7 0xb320f6c4f503da 0x18a44a946ef8492 0x1d43c3473b915e) (w 0x11ac56181608eab 0x1e1c5fa8707041a 0x2b0c036475d8eaa 0x352451c81ab0ecf)) (q (w 0x1c1c6a5820d05da 0xf40f6878709fa 0x1d765fa875d0fae 0x95a3b5cac30c25) (w 0x6ac338476d815a 0x1d740b0806d03da 0x1c1c1068d4b007a 0x78459741618f0e)))))) (q (q (q (q (q (w 0x2b0c0dc476f8ce2 0x7b43eb81750373 0x1d7414987870f3a 0x16ac3aa88f68ee7) (w 0x33b23aacac30fbe 0x1d5415982b11422 0x1dcc3388ac302c2 0x19c20b0c03d0eba)) (q (w 0x1d560ee81e516b6 0x9fa0dcc1b90f39 0x2b0c320875d94e6 0x170c01e879d0e4a) (w 0x1dce44888570b7e 0xc8403086eb05dd 0xf40b085ab0fbe 0x1bae29187730643))) (q (q (w 0x22444e185bf0eb9 0x16ac30f475d8b52 0x13f428887df0a8a 0x1f8439281ed0fae) (w 0x1bac3ee8ac30eba 0x1f8423e803d0f3a 0x1f743ce8ac30eba 0x13dc3758161007a)) (q (w 0xc8452f447d82c2 0x1bae27b81608c3f 0x2c8c17682930dc1 0x1dc383861f0492) (w 0x58411580a910ea 0x187e07b8049007a 0x58430f82010599 0x35d436a461f807a)))) (q (q (q (w 0xbb414985771586 0x16ac2448c47042a 0x13ac3ef85450abe 0x11743eb84fd119e) (w 0xb340de86eb03da 0x32ea0f6c161007a 0x7b60f687e10b52 0x2a41248b250405)) (q (w 0xf40b081ed0592 0x187c07b847d02d6 0x7b41908cba83db 0x16ac08141ed81ee) (w 0x304c17687df0526 0x8ac3ce8091042a 0xf40b081ed059e 0xc0c6098c468207))) (q (q (w 0x11f60de84eb04d2 0x12e422984f90fad 0x249423e87e1099a 0x40c3ee8321135e) (w 0x7b416782d10356 0x1f6401e816109fa 0x59c15d41038dd6 0x7b64da85a282c3)) (q (w 0x335a15dc783165d 0x3dc6be43218206 0x32e43cb8d0488fb 0x40c1cb87da8c3f) (w 0x1ac5898cb48dab 0x1e7410282270e0e 0xc843c381030fb6 0x1f644d98d2a8dc3))))) (q (q (q (q (w 0x111c4d146eb8fba 0xf426584b90356 0x13c43eb87d908a6 0x13bc4d789250fba) (w 0x14823aec1030fb6 0x1bac243875d0dc2 0x1e743c384f10fae 0xc8408187db09de)) (q (w 0x1c1c0f681368dc3 0x2c4c0f8806b0356 0x1f5c0ba82050a2e 0x10cc3e9413789e2) (w 0x148426584b7069e 0x114c01e86e1026e 0x1bac24387dd0fb2 0x1e743c384f10fae))) (q (q (w 0x26bc49285a5115e 0xc8408187db09de 0x11f41c988f4826f 0xde41a2834f0fa6) (w 0xdfc36a870700d6 0x215c424865d026e 0x1f6c27787d90b4a 0x4de19087870206)) (q (w 0x3c41386b10c61 0x1ce223ec5a70fbe 0x1e0c59c891109ba 0x352c277855a8c63) (w 0xc843c3863117ea 0x11f43f084e31bbe 0x4dc08187db007a 0x2c0258b4a8dab)))) (q (q (q (w 0x137411181cb05da 0x1b5459787631472 0x11f43f084e31bbe 0x1f6c01e8321026e) (w 0x352c2ad41378206 0x1e1c17884e30292 0x40c3ed822309de 0x40c3ed876309e6)) (q (w 0x138c47f8af289bb 0x1b5608187db0ab7 0xb3c29e80dd16e1 0x1b86124855f01bb) (w 0xf409b86d509ba 0x4de1a786e4807b 0xb3c2a18289185d 0x10a405583c289bb))) (q (q (w 0x13bc3ed40ab87a2 0x1e74561827e87a3 0x1f8423e85a48dab 0xf608187db007a) (w 0x1b540dc82731925 0x2124314879d02ea 0x40c3ed8cb5007a 0xf41908786807b)) (q (w 0x1c0c532873c807b 0x2b9a081c149028e 0x6e60fa81f719fe 0x1eac2d589230f45) (w 0xbbc0d08a1084e7 0x112c1a1432185e2 0x275a1a1c44d1126 0x524323444d8a8e)))))))) (q (q (q (q (q (q (q (w 0x1c3c64c879088fb 0x191e23e806900ea 0x1e4422b817708f1 0x13d427b85f90ffe) (w 0xe741b785e5117e 0xdf42108b8506c6 0x19bc43c883f11a6 0x1f2c1f483e50ce6)) (q (w 0x2f6a1f2c7f50ee2 0x17e42d78169036a 0x5a40da8a308ce7 0x22fc1b484b70976) (w 0x29541ce83a70ce6 0x1e44492889d07ce 0x13e4340867f100e 0xdcc3ff842309ea))) (q (q (w 0x19441f28311061e 0x105c3ed83d90866 0x1dc43e58325081e 0xf961fd86470fea) (w 0xe741d38673117d 0x249444e83e714aa 0x1a0433f88070f22 0x1ffc21184f509f2)) (q (w 0xc44193830f06e6 0xe763fa87710f96 0x19ce2228ce907b1 0x1cba1f2c1f907c9) (w 0xf6236ac3fb00ca 0x1b96219894f082e 0xc141b081f90739 0x1fa41fd83e50daa)))) (q (q (q (w 0xf620fcc6e519f6 0x1f6a1cec4110282 0x264c339839d03f2 0x108a0fcc37f089e) (w 0xe7621987e919f6 0x101421989630fd1 0xf643fa8771065a 0x1fa21f2c72f1022)) (q (w 0xf641a886738866 0x14c09e85e7008a 0x524387874d01f6 0x1b560fc8647028e) (w 0xbb40ae829315fd 0x8140408209040e 0x1bae2198cfa8dcb 0x19ca372c6e51ba5))) (q (q (w 0x13dc339c807069e 0x1dc42ee86e50f22 0x1c3c397874d0fea 0x1bac09e85e90292) (w 0x1dc43e585b9028e 0x1ce603f81288dcb 0x178405780bb01de 0x4f441285d90bce)) (q (w 0x1541c38d248ebb 0x4f42f585d10106 0xa4c14f80b30f1e 0xc4489899701de) (w 0x1f2c3ae86e5017a 0x20443a687f50ee2 0xd8c0a4870f0e5e 0x1bac09e88250bb2))))) (q (q (q (q (w 0x5dc23b46e5828e 0x203c3ff8791065e 0x179400684f509ee 0x1fa4210834f06e6) (w 0xcb42b887db0866 0x234c41f86e50806 0x1bac09e85e70bd6 0x20441ec87f50ee2)) (q (w 0x7e432381470e5e 0x234c1ce432f8daa 0xf642b8c13d0bce 0x1bac1978647028e) (w 0xcbe0fc814707b2 0x1b560a386eb0ae1 0x6b429182d50319 0x1dc43dd82590586))) (q (q (w 0x1fa20c6c22b0fea 0x2fdc40784331a32 0x37940b78177031a 0x179405284f70f22) (w 0x11cc0b584b5051e 0x1d343fa877108ee 0x1e420b7c7ff07b2 0x8140b581fd03ea)) (q (w 0xe1c1b9816e831b 0xa2c14780b907c2 0x1c3c3fa87710f96 0x1bac408872f0e9a) (w 0x5be176836307b2 0xf9416682350f75 0x1244489822b02f2 0x1f2c14e80bf0872)))) (q (q (q (w 0x17743a687f50ee2 0x6ac375813d0bd2 0x204419786d506c6 0x51c0a4870f0e5e) (w 0x96632381f907b2 0x10cc080800d1651 0x244c69084030fb6 0x5bc14982a70556)) (q (w 0x234c3fa87710f96 0x177449e86d506c6 0x4f42f388850bd2 0x1cbc40886470dd6) (w 0x52438781470e9a 0x1ffc12c87a703f2 0xcbc0d582cd0f76 0xdcc23b410187b2))) (q (q (w 0x1f2c1f0810102d6 0x17743a687f50ee2 0x1bac09e85e9127a 0x1cbc40886d506c6) (w 0xf640a381490e1e 0x4063ff864703f2 0x13dc016844b07ed 0x12d41b98478805b)) (q (w 0xaac0b5802d100e 0x30414682910fb6 0xcbc36a81010172 0x1bac09e85e9127a) (w 0x51c39783d90c8e 0x1ffc12c87a703f2 0xa040c682ec805b 0x138451a848c8203)))))) (q (q (q (q (q (w 0x34843398b29031b 0x4040b782a70556 0x1ffc12c87a7005a 0x6ac2f5889511a6) (w 0x24f419786d5068a 0x179c44285e90bba 0xf6432386eb027a 0xb60fc8149028e)) (q (w 0x1b5401684f50ce5 0xb60fc864707b2 0xcbc01680430739 0x1bac09e85e711a6) (w 0x7e40a3864707b2 0x4060598128805b 0x51c3a680fb0ae1 0x20a0b7c1f90c8e))) (q (q (w 0x34940798033032e 0x4a416f82e10166 0x1fd43b887cb025a 0x81420087a681e7) (w 0x39c07480831636 0x20c1c180f28107 0x10a44f687db0182 0x2b1c168822b02ae)) (q (w 0x253c3dd8325059a 0x4b409487e905ba 0x5bc409844b0846 0x178401c802d0e5e) (w 0x17442f485dd11a6 0x179c02281ab0bd6 0x5243878053027a 0x51c3a680fb0c8e)))) (q (q (q (w 0x3524176408383f2 0xcb419388e681cf 0x51c1ce881281d3 0x191c09e85e711a6) (w 0xffc077416f83f2 0xe6c35542598182 0x177442485f301ea 0xa4c65840f58bd2)) (q (w 0x203a140c41307e6 0xc9e1dc842914e2 0x1f6c07a83c90502 0x1eec225894f04b2) (w 0x1fa403f82dd0b26 0x2cc21181290256 0x51c3a681490e1e 0x1b1446985e10e5e))) (q (q (w 0x4f42f485dd0bce 0xc4c3ff40f58c8e 0x162c057849d0b76 0x1fc149894f01de) (w 0x108c07989130fd2 0x102420883f70172 0x52438787710fb6 0x15ac39781470e9a)) (q (w 0x179c46985e10106 0x17ac2e885e90bba 0xbf433c8649027a 0x5bc07a896b060e) (w 0x7e43fa87cb005a 0x12744a740f38c8e 0x28842c587e9065b 0x3b41fd83df0526))))) (q (q (q (q (w 0x2bc39c80c101de 0x3cc1888b1f0b5e 0x1dc43e588bf12d6 0x1d340a4870f0fea) (w 0x1784041872f028e 0x17a42ee85e711a6 0x191c09e85eb10f2 0x7e4016816f01ea)) (q (w 0x253c21187e88107 0x4f42f388d3064a 0x3cc1c1808281e7 0x7e40a4870f0c8e) (w 0x5241c1870e8107 0x1b4580812e81e7 0x964019808100fe 0x192440387910166))) (q (q (w 0x308c27a84f90b5a 0x21e41be8311163e 0x17a42f585e10bba 0x304074813f0bce) (w 0x1c3c3fa87710f96 0x3e42b5872f0292 0x191c01680f30e9a 0x2060fc81470106)) (q (w 0x3a616f82e10b91 0x3d657a8c7d1299 0x201c42d84f70f21 0x1534294845308e2) (w 0x1ffc1898c230c92 0xe6c407894d093a 0xdf418383f11036 0x204c3fa87710f96)))) (q (q (q (w 0x4fc2f58879064a 0x1b1407b80f50172 0x3d405c813f0bce 0x253c21782d10356) (w 0x2043ed84110866 0x3dc67d8b1901e6 0x51c3a686470106 0x16d2040c02d03f2)) (q (w 0x13dc327879102ee 0x11dc229880706ae 0x20e3b887cb08e6 0x159c5d581c917d1) (w 0x3d42c4866901ae 0x1f6c14989370776 0x17a42ee825901da 0x4c05e8031027e))) (q (q (w 0x1f2c32185b50166 0x10b439787f50ee2 0x2f64a78325085e 0x20c22984590d25) (w 0x2534243849d0ffe 0x139a041c813101e 0x20c1dc87db0182 0xdcc05e864f06ae)) (q (w 0x10bc1cd82d10356 0x1bac216844b129e 0x33ec07c80fb1632 0x1c3c32380f701fe) (w 0x1cbc0a3874d0292 0xd8c1a2802d03f2 0x30425f40838102 0x10b449b839b0fb6))))))) (q (q (q (q (q (q (w 0x12fc1ff86ec817b 0x15ca079c0c100ca 0x129c63f845d171e 0x2f421480f30fb6) (w 0x106c1ab8373095e 0xd1439787f50f96 0xc9418082ff06c6 0xf3c22e40f38a46)) (q (w 0xe6c29c8979093a 0x2da4210855711b6 0x105c66f81470fd2 0x124c5fb87a681eb) (w 0x162c176849b093a 0x1f6c1ff82931a4a 0xa0407780ed0f76 0x15416e82df0852))) (q (q (w 0x4a409580bd00fe 0x204c05780bb06e6 0x1c3c07a843301e6 0x1cbc0a3874d0292) (w 0x234c2f08363068a 0x4f42f485dd0bce 0x2f620b83250c8e 0x121c24e817b0ffd)) (q (w 0x10cc1ab894d06e6 0x105c18083630836 0xbf42fa40ed901e 0x2da4210858f0746) (w 0x2f440780ed0fd2 0x15ac0a387f50f96 0x179c469808106c6 0x20c09e85e9127a)))) (q (q (q (w 0xb419281f90c8e 0x12bc4a783b0817b 0x1a7c347819508ae 0xbf42f886350bea) (w 0x1fd43e5806507fe 0x3ce208831681db 0x15ac29180ed0fb6 0x114c0ca40ed8ffe)) (q (w 0xe942f883570d3e 0x30403284bf07fe 0x3b440780f30fb6 0x1fd43e5838706e6) (w 0x1cbc0a4870f028e 0x2041b1802d0ad6 0x20c09e85e9127a 0x1ffc05e81f90c8e))) (q (q (w 0xf2403f80ee81db 0x154a077c0b30202 0x3d63a6841b09ea 0x3b407a894f0fd1) (w 0x7e43238147017a 0x1274253894c817b 0x13d41d8894f0862 0x1fc12c87db0822)) (q (w 0x190c1e380b30252 0x1c3c3fa87cb070e 0x1cbc0a3874d0292 0x179c2f0808106c6) (w 0x20c09e85e90bba 0x163c32781f90c8e 0xb42b586450bee 0xa041cd832681db))))) (q (q (q (q (w 0x1f6c20880f316d2 0xb742c982590f76 0x2cc094812b00fe 0x1fd43e583870c86) (w 0x179c36285e10e9a 0x191c09e85e90bba 0x19142fb80ed0b1e 0x51c0a4870f0c9e)) (q (w 0xd8c016856b0e5e 0x1fe0fc80830102 0xb846e982091a49 0x204c3c880b10166) (w 0x10cc27b8c250252 0xd441a987e9100e 0x17841b1872f070e 0x191c041813d0bce))) (q (q (w 0x2f402980810086 0x1c3c0a3874d00fe 0xb5a03fc1f90292 0x8445f04081830a) (w 0x19a4024817d037a 0x20e0c28081188a 0x348446182a702a5 0x2040bf808317fe)) (q (w 0xb42041c28f0103 0xa441208b2517f6 0x20c0e2800b0102 0x2ce2198d0c8107) (w 0x34840a381e105a2 0xbb415582f1165e 0x19a44bd807107b2 0x9041258b250106)))) (q (q (q (w 0x20e0408a0d0102 0xa4205ecb6f0605 0x3482040c0810106 0xb32041c2a70556) (w 0x2041418083037a 0x43c3dd408182fa 0xad417640838fd2 0x3d62608b3681db)) (q (w 0x4be37d829d0e25 0xe320a9c67d0709 0x8dc645816f910e 0xbec25b87c882f7) (w 0x14440a417d85ee 0x16a42d3880f032b 0x46454e890284b3 0x52438841198016))) (q (q (w 0xaac1538d5c8503 0xb8633882ee85bf 0x345a17ec0670c25 0x30ec2548301067e) (w 0x36b2189c241049a 0x154c3f44327918e 0x28440d18342865f 0xa0c176433f85a2)) (q (w 0x12cc196831286af 0x90406a835f186e 0xd5c141824d108e 0x2a5c00440d58866) (w 0x35408e833f0966 0x9341ab863d028e 0xac01282410496 0x1afa004c283108e)))))) (q (q (q (q (q (w 0x187c1934025861e 0xa0c12684e309e6 0x46c16b402b8482 0xf1206ac009000a) (w 0x13e45d0411d87a6 0x10442c4858b023a 0x364141824d01aa 0x741258009000a)) (q (w 0x3660e4860681ab 0x140c08b7b0b11 0x476141824b0012 0x168424e80d909f5) (w 0x224c20b85890b16 0x24126811d088a 0x3540f582830056 0xae20a85608013))) (q (q (w 0x35664988dd1909 0x1a5208ec5c31a5d 0xab467c4241869e 0x66c1058ba485af) (w 0x2e4317828c864f 0x1d3403a832e865b 0xabe1578d08865f 0xbca19fc38906f5)) (q (w 0xd7e0a48357842e 0x2ffa1c3c6030b15 0xa3c1468ba302fe 0xe8e2ab8354873b) (w 0x1c520b7c16f136d 0x2e7a1d8cda90b3e 0x1d0a1e2c0710822 0xf1e37e87171ae6)))) (q (q (q (w 0x1bca1e7c1470c79 0x5245c8893f1bce 0x34842d58bd487a7 0x2e446f3893f07bf) (w 0x86c20043e18292 0x10261558dae87cb 0x22141b382d51b6d 0xe942f144158d8a)) (q (w 0x8ac05c816e8853 0x10e6156805d051e 0x337c37a8b7500b9 0x169c3bf4245848a) (w 0x34bc1e3445997aa 0x96612c8816878f 0x11c609f83c718bd 0x1f62249c0fd0a15))) (q (q (w 0x313224dc70718f6 0x1a1421044e79092 0x126c1d284e7021e 0x1ec46ab89c08937) (w 0x126e00e849b0e42 0x270a273cc7b1011 0x12cc189432d865a 0xab42008db117ee)) (q (w 0x6145268c028627 0xe74004828b02fe 0xa3a0c2c2ad1746 0xab41cec05d0012) (w 0x87c23f8bcc8967 0x120c142421f855a 0xa44513828910e2 0x936126800717ca))))) (q (q (q (q (w 0x14e2142c4a50d99 0xadc67f44838aae 0x13a618084e88a17 0x18c20d3c1a7098d) (w 0x127414244c782ce 0xece06083b2850b 0x137217cc2f9073d 0x2a5406c439f8dfe)) (q (w 0x29e05383d881b3 0x113226ec5ab121d 0xaa4112444d8b4e 0x34e0698338844b) (w 0x2154c1670edd 0xc1c1f54001821e 0xfae24486ba8673 0x14e669780fd1335))) (q (q (w 0x87422c454d80ea 0xf6417782f1054e 0x307c11d82588aa7 0xe601c85b315ca) (w 0x160c229853b102d 0xa4401c81cd0996 0x203400e8431086a 0x10cc3e087fb0fa2)) (q (w 0x11642b4816b0456 0x22545dd82c703ee 0x17ac10288851256 0x34bc24980fd0bce) (w 0x1d438a82d905aa 0x36a42a981490a9a 0x1d4c00e8beb0f82 0x13c422e8805086a)))) (q (q (q (w 0x10cc1ec85a7085e 0x212c356403980e2 0x132c0f084b905a2 0x7a408d805a839b) (w 0x169c529405b85a2 0x57c08d8b4c83d3 0x52422581e90636 0xf645f5855308b2)) (q (w 0x1c4218842f060a 0xe45f481190866 0x1c421983d909e2 0x1f7c18782be8073) (w 0x121c0e081550636 0xc1421a852100b6 0x52436f8431085e 0x154c399821d0896))) (q (q (w 0x10cc03883d917d6 0x12fc1c182f880b7 0x1f7c187856d0182 0xa0c0ab83f30026) (w 0x6d407b83ed0236 0x7840e682d1059a 0x1ccc03a871300b6 0x11640a4844b15e6)) (q (w 0x20542298beb0aa6 0x2fa408c8569137a 0x202c3fc8779003a 0x13c422e8803064a) (w 0xe4218842f060a 0x4e038843307b2 0x1efc48d82dd0a99 0xe440c87510026))))))))) (q (q (q (q (q (q (q (q (w 0x13cc2198435003a 0x13bc038843307b2 0x4e038843307b2 0xb201cc14701c5) (w 0x3f43df405b891e 0x55658c85ab0ea2 0x55e38985ab0e1d 0x1c4c3f68ab11015)) (q (w 0x169c3f7415f8ea2 0x2abc40641c18fda 0x13bc0af85a70ea6 0x7041ec8149028e) (w 0x1c4a0afc01300e2 0x57a0e6c7150b4e 0x52403881cd00d2 0x1ff400087b682bf))) (q (q (w 0x22542f3892b110a 0x223c03240018bd6 0x321c187834f0e5a 0x1ec431f87d880cb) (w 0x74115800100ca 0x13cc2788543131a 0x221407f826f16aa 0x2b242f588790bce)) (q (w 0x30427883348003 0x43ee87310806 0x2b242f4889d0736 0x1f6452e872c8003) (w 0x234c0008425069e 0x607f8ac90bce 0x100c47384f11a3d 0x1bda032c7430e2e)))) (q (q (q (w 0x1c9c20188e709e2 0x603280010fa6 0x12f425b81d71579 0x18d434786b302d2) (w 0x19651f838301de 0x16bc02a80930251 0x1f143b288bf1a46 0xe8458140938fc6)) (q (w 0x244c14f80930202 0x16ac03283530692 0x265c3f187c50eca 0x1eca032c4030182) (w 0x19407b8c4b144e 0x17a42f0892b0bba 0xc2418783110bce 0x30452e88e7027e))) (q (q (w 0x1c243f387eb0806 0x4c3e987270e8a 0x57c2c78149028e 0x51c009800080cb) (w 0x201c0608bd08003 0x1cbc3a687db005a 0x16ac0a380650002 0x100c060868a8003)) (q (w 0x55c39787f50ee2 0x1960a484ef0b56 0x24e0a484ef00b5 0x13bc3f4406580ca) (w 0x4c00083d100ca 0x343f540018b56 0x4c00640658026 0x2abc3a740ef8002))))) (q (q (q (q (w 0x1940a380ef1012 0x90440340658002 0x203a016ccfb005a 0x403284ef001a) (w 0x3462000c5ab0026 0x21e41c58a1f0616 0x179c2f584f511a6 0x1fd43b887570dce)) (q (w 0x4c328815719f6 0x42d58149028e 0x1c6a032c4ef0126 0x1d8c6ae866b0766) (w 0x280457782ec8127 0x43c6c640ef977e 0xa9c16f8c430ebe 0x13cc6ef801301de))) (q (q (w 0x354a077c15f09e2 0x13cc06980ef17fe 0x57c6ef81470026 0x217c3f340d389e2) (w 0x17ac44a84db0936 0x8145f4801d08e2 0x24c1538bbb1192 0x4c6ef8beb01a6)) (q (w 0x148c0af8149028e 0x1942000c0650002 0x16ac0328001005a 0x1f7a000c1470026) (w 0x13d41c5800d0ada 0x2a6c2f2805b0e66 0x1c4c00987ed1022 0x51c00087510292)))) (q (q (q (w 0xa9c1558bd4805b 0x5401a8d1880cb 0x1941768205010e 0x179401688151652) (w 0x204402d8a9b1582 0x1ccc3fc877902be 0x234c07f81490e26 0x2b242f585d10bce)) (q (w 0x43f681470ea2 0x13bc405402d8026 0x1d443f6802d155e 0x1c40a380130002) (w 0x1c427981568003 0xb603a80690e02 0x319a000c1490002 0x3264016406580d2))) (q (q (w 0x2a12016c54b0002 0x169c3e040938002 0x1adc21140d38f7e 0x406000882681df) (w 0x1d7c27782431885 0x379c6338d5d1ada 0x2a4c049887b0026 0x1c2049c0010202)) (q (w 0x21540f28b2f07b2 0x379c049832105e2 0x25cc6b641018002 0x4060008de70202) (w 0x1f92094c00105dd 0x1f4c38487e917e6 0x4a6155812882bf 0x7a63a286670e4d)))))) (q (q (q (q (q (w 0x9063a885ab0e99 0x24c038844507b1 0x1eec2d587be8487 0x1cbc2b687da8507) (w 0xa461c583e102ae 0x7d421081771331 0x197c32b88af11a6 0x1de43fc87df1616)) (q (w 0xd1c19282910b56 0x34077841906a2 0x179427a8b290716 0xbc400e82050aa2) (w 0x41409483df1166 0x379c12182830482 0xf8432883d900b6 0xb4049810100e2))) (q (q (w 0xe72000c0130002 0x32c0fa8bbf02d6 0x2e8c176801d040a 0x58c0b38001055a) (w 0x2e946d184d08027 0x11440b584b3051e 0x2fcc283847308ee 0x33f432f869b1616)) (q (w 0x59c18785a90836 0xb600082ad05de 0x1cd438a83890ad9 0x57a038c5a90292) (w 0x4c30a865d0866 0xbbc016807107ca 0x11ac1ee8001055a 0x319c0d18b808027)))) (q (q (q (w 0x239c1fd8d6b0b16 0x415683890df6 0x254114402d8292 0xbb46d980290336) (w 0x24e00082ad073a 0x89438d856d18cd 0xc9a04ac46b0002 0x4060b28001055a)) (q (w 0x2e42fd83fb07d1 0x4156828f174a 0x7428481f48253 0x4a40b5817f08ee) (w 0x24f4049809502ca 0x197c32c88af113a 0xf740a4802d1616 0x7f4114402d861e))) (q (q (w 0xab41ce82ed0336 0xb431e40958002 0x1c431e402d8002 0x4e0008013005a) (w 0x3c2038c63d0001 0x18ac31a82a307fe 0x2c0c2e5815d015e 0x72094c05500ae)) (q (w 0x13e415784f50762 0x4a412d877f187a 0xc2404380850066 0x1a842ee85d10622) (w 0xe242ae85e90bd6 0x52438a80c1027e 0x1fec402873500e2 0x15ac13787d10efa))))) (q (q (q (q (w 0x57e00985a90002 0x90e5d2844b0bf5 0x72148c001055a 0x30040fa817f82fe) (w 0x17ac44a824302d6 0x4156813f0126 0x315c1a5424387ba 0xa7e00082ad093e)) (q (w 0x90c148820d02fd 0xa7c385872b0182 0x20bfc3dd0126 0x5240bf824385ae) (w 0x52427c8de482ff 0x40bf8165044a 0x40614f810082ff 0xa461798de70486))) (q (q (w 0x40af817f0c79 0x21b40fa415f8026 0xe74168816b01ee 0x11c214fc001055a) (w 0x5ac0fa86150b86 0x7745ad829f174a 0xbb400e8dbb040a 0xf7409283e51746)) (q (w 0xab40af816302ce 0x309c078415f8002 0xb0c118825d0b76 0x2c406080fd05aa) (w 0x13e40b5864a8163 0x4a405887c1073a 0x214019805700a6 0x17742e88895010e)))) (q (q (q (w 0x17ac1888309110a 0x4fc35085e70bd2 0x1c5406083890aba 0x1fec40281490e6a) (w 0xbbc0af87d10efa 0xab42b5826f0026 0x2712009c5a90002 0x10cc2c5849d1a1a)) (q (w 0x774301830505a2 0x2e8c17684410056 0xab41ce87e10126 0x242e3402b8002) (w 0x2542c588c108fe 0xe740a4802b0822 0x262d48001055a 0x90c5d1847f177d))) (q (q (w 0x35ac2fd81a3174a 0x415684110b16 0x745ad86b48057 0xab40b38ba303ca) (w 0x1932029c2050002 0x96c11285bd08d6 0x15402981010ec6 0x21400a832b0066)) (q (w 0x17ac2e88895010e 0x32fc69783891582 0x1f543b087250e0e 0x24102802b0f62) (w 0x52400081250026 0x24e2008000802b 0x5600080150801 0x8140fa81fd0039))))))) (q (q (q (q (q (q (w 0x2e5c145816b05da 0x1b9c44a830707e2 0x3f41c485eb076e 0x1c543e080390822) (w 0x240a480150fc2 0x16a40928001055a 0x152a009c0710026 0x5600082ad1746)) (q (w 0x37a01cc1010125 0x112c54740958292 0xab40a4803900ca 0x25400a80658002) (w 0x415682908163 0x4058863c81e3 0x60454740b18b52 0x36cc0148d6d17ca))) (q (q (w 0x25417680150336 0x4c058839d0c7a 0x4e00082ad0b52 0x175a00ac11d0c29) (w 0x21412d803300aa 0x14c1028243010e 0xe400082ad05da 0x1c3c2f585d1112a)) (q (w 0x9842fa807f0e5e 0x1fd4000856b0292 0x4c23e858f0ee2 0x4fc03e813c8053) (w 0x1f2c2b585ad0e5e 0x18542e1858f0ee2 0x5ac040801d03ea 0x814009847d073a)))) (q (q (q (w 0x4156802905da 0xa34513821e8053 0x4f41ce80b901ee 0x41568261027e) (w 0xce0a4870f00d2 0x5ac00e891503e9 0x4156839d0102 0x21450f8b408073)) (q (w 0x8ec10287ff010e 0x371412c82ed030e 0x1f2c121825b116e 0x174439787710fea) (w 0xe3421c844b0812 0x221444a80390f76 0x21e415688130bce 0x1c3c03480330bd6))) (q (q (w 0x4c014807f0292 0x84432540538002 0x5ac0298401040a 0x225401c87bb0872) (w 0x1c3c03480330bd6 0x401488130292 0x4e000863d0026 0xa63a985a90e99)) (q (w 0xab42b18bc31bc9 0x10443a140398002 0x67c3a489fb005a 0x1a400082430306) (w 0x51c3a980390dfa 0x1c40a485a90026 0x1d0c004802a805b 0x741028c8f0182))))) (q (q (q (q (w 0x1d4c0168ba305da 0x415681470e2e 0x16a4038816b0026 0x2600980710c0a) (w 0x2e941768dbb16b5 0x59c0b18ba307ca 0xb600084b3055a 0x40b284f90449)) (q (w 0x1d0c187817e8073 0xe24049802b0caa 0x1d3437e80f100ca 0x4c1e7802d07a6) (w 0xa3c05c84b300ba 0x2600082ad0012 0x4c00483cf0051 0x5bc40240098002))) (q (q (w 0x112c03840138e92 0x40d184008057 0x1cac060801280a7 0x1d41ee83c70946) (w 0x8ac22f84c9068a 0x84400e84fb050a 0x90c17681dd03ca 0xedc12280530952)) (q (w 0x51c00082ad0b16 0x4e01580710292 0x20fc05c8bbd0119 0x26bc146816b0b86) (w 0x2de4134859110ae 0x162c24383b70012 0x51c0098001055a 0xf12009c02b00e2)))) (q (q (q (w 0x51c65f802b997a 0xcb2029c06914be 0x1c5407e805585ba 0xab402986fd00cb) (w 0x1c40a481470026 0xaa009c0010012 0x185c36c402b8012 0x1a40158c5f0f62)) (q (w 0x52400987050f6e 0x2c6402a401380e2 0xae3a687bb1026 0x2400082ad0026) (w 0xaa009c071028e 0x51c0008009055a 0x122c00e402b80e2 0x34bc0b581870bd6))) (q (q (w 0x14e03480010872 0x14c3a580e111f1 0xebc3a94053828e 0x2b72029c14700a6) (w 0x13d40294055997a 0xac00980710012 0x17ac41d87b880a7 0x2e3c208847109ea)) (q (w 0x2400e8597090e 0x1f041c481470292 0x4156802b0aba 0x15403880690026) (w 0x4156805300d2 0x1c12009c0130012 0xab400986fd00ca 0x51c0a480010012)))))) (q (q (q (q (q (w 0x327461d401380e2 0x2fa4008847f0486 0x1c3455787090232 0xe740c381890306) (w 0x1d427a8001055a 0x51c0a486fd0e02 0x4c1ce818700e2 0x90a008c001055a)) (q (w 0xf5c6e28c311182 0x61c0c18587171e 0xae00082ad073a 0x170c35c8b0d0065) (w 0x240fa86150c1a 0xac243801102d6 0xe740c3801d00ea 0x52400082ad0026))) (q (q (w 0x46049820500e2 0x4c00081850625 0x2e8c5df40118022 0x32c08082250486) (w 0x2712009c001055a 0x28445d182d10166 0x2ddc0cd85630486 0xab40498013073a)) (q (w 0x4e0008011079e 0x18f4225847f0b15 0x4c00082ad073a 0x81400488ac8027) (w 0x8a2015c16b003a 0xac02e802d07a6 0x4400981010002 0x2e8c01c82428057)))) (q (q (q (w 0xab400981010056 0x420080110002 0x4e0a48a8c8023 0x44038800f0001) (w 0x1c9c05f879e8003 0xae1a780d48023 0x4f2016c29d0fd9 0x150a019cc4d1b7e)) (q (w 0x1fba01cc3bd04a2 0x31439540539736 0x401e40558f46 0x2a6402a83e680bb) (w 0x1961c48b8880ab 0x33a2038c20105a1 0x330c5d8407d9986 0x8dc02c40818886))) (q (q (w 0x1d4237837a80b3 0x83403a8b88811b 0xcf428f84a88127 0x1c0c54d87a4812b) (w 0x2e2a058c7a70e7a 0x72059c441087a 0x1a14424821106ba 0x11141a78699083e)) (q (w 0x32e1d280b3090e 0x3dc08282d10f71 0x21242238d3681c3 0x1a140a48211003a) (w 0x38430c84210012 0xe94065874b089e 0x128404a844503ba 0x7945ad80b31126))))) (q (q (q (q (w 0x7204ac1630866 0x1e7c683870918de 0x814004821b0422 0x28e42bf839c8197) (w 0x5ac0f487b30b46 0x26bc424883f08ea 0x7740b380cb0b4a 0x7945ad83dd090e)) (q (w 0x114c44984a1088a 0x2543f380b30fca 0x111c3de40958866 0x26bc2118009020a) (w 0x84c31640098d02 0x2443c868d180e 0x1fac40781dd069e 0x2024222874f0866))) (q (q (w 0x2540f28b5b1002 0x2605988930942 0xcdc0048a8100b9 0x7945ad843d1126) (w 0x212408140098866 0xe9408284210d0a 0x25639e879f0f32 0x5d468d81df0d35)) (q (w 0x1edc34b841e8197 0x25406587e511d2 0x200406587a8812b 0x2efc02e801d012a) (w 0x35542278a8101b2 0x10ac24e833709ee 0xd142a2857f1126 0x121c00489490b46)))) (q (q (q (w 0x7740b18167040a 0x2d6c220843d088a 0x35ea004c43303ca 0x108c342821b1092) (w 0x2563f5874f020a 0x1c441a2894909cd 0x8443c9821b012a 0x10cc3f581dd040a)) (q (w 0x2560f28b5b088a 0x1ef4065c001088d 0x7945ad81dd012a 0x1ac27a8b48812b) (w 0x1b1c57487030712 0x27dc340867f10f2 0x1e7a06cc01d074a 0x146439740e18c42))) (q (q (w 0x38408280d90f4e 0x8dc4848ae881b3 0x1c5c3a2873d018a 0x1c0c0358bf281e3) (w 0x1b1c57487a30f4e 0x27dc340867f10f2 0x1943844101874a 0x1fa43f2879f1b06)) (q (w 0x151407880d90202 0x814149801d0b0a 0x40048433088a 0x196108821b09c6) (w 0x366078842901c1 0x25400480650b15 0x386223873e80cb 0x7945ad81dd088d)))))))) (q (q (q (q (q (w 0x3fc0338a1681e3 0x86c1088705003a 0x2d6c07083a501e2 0x40ee844503ca) (w 0x38422387b281c3 0x77404a80650002 0x17421981e516b6 0xccc174844e80cb)) (q (w 0x194540858b1126 0x10f40f28b5b0012 0x3459740098866 0x2421981e502ce) (w 0x2561878c1480cb 0x38649f882702ad 0x3ba078cc4b1b7d 0xd3c068811100b6))) (q (q (w 0x244b4405b8162 0x3be000816705e2 0x1c0a080c5571305 0x215c06885c30eae) (w 0x291461f41199386 0x26da08ec5e90b7e 0x44b441299132 0x5fe688879e82bf)) (q (w 0x2042080c1010581 0x5241144181841a 0x61600780288307 0x61e14e80010e79) (w 0x62618a817908f1 0xe9452a88d513ed 0x67e49b800c8337 0x27820c3c1870e2d)))) (q (q (q (w 0xda425b41df8a46 0x349c2c441e586c6 0x1ee422987b683d3 0x84e5ae87a483fb) (w 0x6ea10fc6a50931 0x218455042258c16 0x1bcc1058b808463 0x3762ab80dd0dde)) (q (w 0x324a105c67507cd 0x32ac39e4243934e 0x1d1c39f82db0002 0x97c26742458e6e) (w 0x15dc60c8495156a 0x98626b85470b56 0x99412282b705c5 0x192431a863904c2))) (q (q (w 0x113436384d709aa 0x1cdc3a388911396 0x151c26c85ab0e82 0x16ac0c38578848b) (w 0x1d442d588430a8e 0x9862038716830f 0x98412284050e2d 0x16ac0c388390d9e)) (q (w 0x26a46a941878ea2 0x986208844e848b 0x4ce20681330609 0x202137c0311791) (w 0x17440424081828a 0xa542f581731606 0x2aa464986130532 0x51c3a78731017e))))) (q (q (q (q (w 0x1ea43fb87cd0eea 0x2c3a142c0670002 0xa2e00087a90bfe 0x1e4c1068c070509) (w 0xa16388808f0456 0x1cc4554829d0329 0x19c11580010f52 0x1e4c142880f0e22)) (q (w 0x1ea451b8aa8832b 0x19c0ca87310002 0x65611587930e22 0x25a2142cd8f0ba5) (w 0x24fc00086650566 0x91c0ca8149050a 0x200465c8182832b 0x17a42df827f02ea))) (q (q (w 0x60e00087a90f26 0x2aa4140c0670501 0x4fa142c0010f52 0x205417681830502) (w 0x2fc1778285053a 0x2b3411587a90f26 0x95c133816702ca 0x60e3988001032a)) (q (w 0x2fc320829d1149 0x458487a8832b 0x42c19042818e62 0xa36106859e850b) (w 0xa140a48711017e 0x16ac40a82cd0356 0x60c00087a90502 0x1d43c9880f0e62)))) (w 0xa2c3c942818f26 0x517 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1338782651207984607975840436797446),(4,1139547609419358381),(6,16309240023),(7,16712081569),(8,119858981978135),(9,16174743697),(10,166579971268622),(14,1425454),(17,130868802688602808906743815),(18,12618090917005437362198),(19,9298239976027773534337),(20,1135039057962737692),(21,481935192605712406),(22,9150566894760553275417),(25,1288149352678916110),(28,1094498968694907027),(30,14362787926),(34,126033247002113479417102347),(35,60755865032504556324528270),(38,111612980969628),(40,16712081522),(41,1135035763588563019),(42,12618608874393092939858),(44,37783396492986988307603485),(45,337599989571979007814065591606802469044238),(46,1753174),(48,75263528319747411435331713),(50,1139529467410391213),(54,216198623455789070),(56,102816082509967),(60,12323397936960361390094),(62,136899936362641),(63,131950053294161),(64,14429692049),(65,1080983769819512859),(68,435806883542358030672054009992),(69,4722884455657577693222),(70,100956448244176647748976687),(72,1094477525533655194),(73,34155954825249610090799121),(74,108203325485551235583762519),(78,127242468005662085500534803),(81,7969961829223346954391),(83,1135039059909247105),(85,14363025563),(88,72544183072845150305345590),(89,139104932929767),(91,136903694557344),(94,76473708765688922161750188),(97,7708172398800220013494626989596701),(101,133053457735850),(105,1135043458022514746),(106,40686628233238),(108,4422015950922751158397992354381846),(109,14362787991),(110,5132066197314535751325231877554346),(111,138548129792015),(112,1116987826082160656),(113,10552672619533012271118),(115,1080965077786804368),(116,117270416639030957860732957),(118,1116992775227048104),(119,139102717845664),(120,119859250954267),(121,136904634458312),(122,1139544862049525898),(128,9335174031209408135340),(129,1288129559791099958),(131,14351864159359312551942),(133,16711590048),(136,70370489188366),(138,8855473083357954695207),(140,819734305609277466),(142,10589223795069578305558),(143,252231818252861465),(144,3383607),(145,133056410869917),(147,972895731106365619),(148,4243016879570331869206),(151,1116971876250738704),(153,75264598429080214484648136),(155,576520133112717354),(160,16980320471),(168,37783396502000237560561704),(169,409872649758679065),(170,9150666026735557943323),(171,1117024658647949328),(172,157233854144537),(173,409872650027057166),(174,14905419600110310195234),(175,16644472992),(176,1139547611030438069),(180,194621209362531),(183,562982392370012182),(189,4612203964823819755545),(190,199027308986435),(191,981886985562406939),(192,9150665990444492906513),(193,1089973926174769266),(194,9298280497977985343516),(195,9150287690829002579996),(196,13208332681419566800903),(197,833196170988953614),(198,76473524266702093262626986),(200,102264245534735),(202,544965794837250073),(205,34759975017706603835269142),(207,133605092835482),(211,9298244509316630913193),(212,34458333921665899053891631),(220,747788327911460538984306098190),(221,10994736881380184383498),(224,1135043460169998426),(229,1053937981860438154),(230,1135043455203942416),(237,4612203994514123972650),(239,9298280541962477576307),(241,9187568522633732817071),(242,1630361895557537869),(243,6826092539524871831700),(244,75264635376617605148655798),(246,1139540460647653546),(252,1080951880157102161),(254,8634112156672665083962),(261,1932092624492707862),(263,136900943093920),(265,8634112154473641828406),(271,15053083657681976754216),(274,14905446625006609326090),(280,73450914353572713774268550),(286,50033282203670),(287,235851082842137),(288,1117024659453255708),(289,117578587792400664234311690),(290,981900729794314396),(294,133603213631635),(295,481935193411289102),(297,2029353540382831616014),(298,1089973376620331187),(299,1089971177462849682),(300,138554706501746),(304,136903627767968),(311,10035389090458142646279),(313,931005871429744064899861381174),(320,1090003063769776242),(321,1117024661466521658),(322,16711508128),(323,136349106503695),(324,133605830647955),(325,133052584951922),(326,508932599234871313),(338,297135834677144667480610062360),(340,76473708765659781815255213),(348,307042983687456028022492430370),(349,1139547061408858297),(350,4722830383871055749137),(357,9298276039463032750131),(361,11879653422),(368,1089973926376063136),(382,216198623187353617),(385,76473708765688922161709228),(390,465523393786755840861655188370248951742470),(395,126458334470344),(398,69520097636370898410143791),(400,12080996512),(401,16712081627),(407,8855491117550626799663),(412,1540340479806816278),(413,1135044011537080521),(415,1504264402646474766),(416,4722884453457749278807),(417,1139538262362431624),(426,1139544862251368625),(427,101166815117457),(428,1058466323049701515),(429,14497161361),(431,12349464721),(434,576519582752784426),(435,921139219441970303187357696050),(437,31133455813279747976585238),(439,247615514129579596624601300998),(442,856757880895007686586844528662),(448,76171514204273412018995400),(450,1288079524898250777),(451,136904768585912),(453,1117024664419311718),(455,16174973137),(456,14228791441),(463,1094498968627798194),(465,9335174031211019190449),(468,3122383375952297372136621685297776514333548554),(470,12470404365078758055954),(474,8486322008206566809616),(480,73148498570862451714842824),(485,4722884429816101527578),(486,15200639582677662056468),(492,138555110064257),(495,9150666023438097121409),(497,13355960682153648021546),(501,316949224232528772159135596569),(503,2089306092919755649107823954173966),(506,136905439977641),(508,13356005721448725102683),(518,136903762043084),(521,1121514518809747640),(522,69293554643706700057063938193233428509),(526,72544183090859548814827578),(531,9335174029561080512725),(539,16980336840),(541,1010267275345448851108805279782),(547,1089973926376087722),(554,194620672491619),(555,194621209395299),(556,9298276004824792498305),(557,9150639005689294733363),(558,15705358563),(560,1288129559455301646),(563,76171514204273410609610896),(566,1504264404861640721),(568,86446092146664835941523470),(573,38689795660229544629288977),(574,131952200777743),(577,1139547611231699154),(582,139104597401773),(584,252231818252861462),(585,2176931999321182937105),(587,13282160193960348811304),(595,73450766923757856256327884),(597,74962293209714411527602336),(598,6369256027706776000641441565368346),(600,1094501167986827464),(611,9335137971623983227054),(617,252231818856939545),(620,68727262290027),(621,8634058113479887765518),(622,544997684231733304),(625,16980582641),(628,15436800213),(629,1139544862251368620),(630,29058318353),(640,13355929156955450859567),(645,72544182901655031775617067),(646,1292565532004139034),(648,9335169528161147633846),(650,69521130654015936266649614),(653,1139543761061814473),(654,284758853980834193189330411567),(658,601707171482019217629267410998),(659,16711901401),(664,1288161447038025775),(665,7896026149469550739470),(667,1286201),(668,270248416054059022),(671,972895729227022419),(680,32342123342433154566053902),(682,157233853874183),(684,1288131758479073302),(685,139104395641005),(695,13208413748962376736809),(701,842269349062525062),(702,19194372113),(705,13355929156955920621615),(710,1121530463204606113),(716,981863892194385942),(718,190221619183675),(719,216198623455789073),(722,3539072),(727,14351864145614343323654),(728,10552618591732660142192),(731,128451098641342737766514699),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,3449143),(736,3481969),(737,3514655),(738,3547451),(740,14315123789751604543522),(742,14647165183078376472610),(744,3481873),(746,51509613241051774149857492653679403030),(747,14794739135668052885538),(750,3449113),(752,3416349),(754,1117024664687747178),(758,50180385245266858240042181398203031566),(759,1360149213027319825),(762,1801510777770672240),(764,3187043),(765,1139547611231617208),(766,16175005853),(768,157236001693710),(769,16711885004),(777,216198623187353614),(781,1035945570160394329),(782,3209999211993493815325),(785,31131906138138427236147242),(788,3547447),(793,9150638968851158327395),(797,70372435370001),(800,157233853972505),(808,1117024663614005338),(809,188030850195478),(813,229258577010770),(814,3514703),(816,3187027),(817,1089990971021205705),(818,1089970077414260850),(821,810742502202245148),(822,9003105598140648185990),(824,1089973926577488042),(826,3514711),(829,576510784042360857),(833,3514715),(835,1089950282311655439),(836,1925166),(851,15532703475857474396182),(852,2973999),(855,139104395919520),(856,136905372278944),(862,4722830383870988599310),(864,16309305557),(865,1288149352678916118),(866,3416435),(867,3449203),(872,9335174016364055011498),(873,9187559540726467076264),(875,102266997989527),(876,19193315345),(878,1932092074401251350),(879,16175030481),(880,1139544310750339253),(881,576524531696025650),(883,43985162944529),(884,891425031574052344718489354278),(887,133603213615274),(888,28723617905),(890,136905507012789),(892,16711811229),(909,98967590600728),(925,1072112596985051201050039861270),(938,76473745411448850015985837),(941,819735405792378934),(943,837768498281513018),(947,7896026145071303049230),(949,7896026145071303016462),(950,1089987120515678387),(955,2454431560583041301546289728946210),(959,1135006073687965820),(961,139104060121269),(993,183623811121199),(1037,1094495120471548102),(1042,3383583),(1043,16174653600),(1046,12550815771),(1047,3449209),(1048,8929264583050610270409),(1051,1035947773545725979),(1052,3383424),(1054,576527280542253112),(1055,3481959),(1058,544999334170386520),(1060,3547423),(1062,70374851567630),(1063,11142297321521979711530),(1067,3506304),(1068,2351232),(1069,211692274780913678),(1072,1094477525801844870),(1075,13577348635934796931113),(1080,1859759),(1081,139104596893867),(1084,3481935),(1086,132505648308384),(1090,3416379),(1096,3440768),(1097,2072776),(1098,3481903),(1099,1914056233065955342),(1102,3449175),(1108,1400667868462891030),(1113,11745468576),(1114,3416445),(1116,11437823592292419944470),(1118,3800425643781877055505),(1124,16174743727),(1125,16980254865),(1126,18136064257745605194104854),(1129,3416411),(1132,9335174031210683580598),(1133,1139547611231748312),(1136,138554572283928),(1137,136904768676024),(1138,43985162911758),(1139,396364600662237198),(1145,1035930179346415643),(1147,8590114830),(1148,1892398),(1149,702640715297415192),(1151,136351858475181),(1153,1053962723422060682),(1154,8486484158686758821927),(1157,12550750259),(1158,12549775403),(1160,102816753819802),(1161,3122240455364105195389349438561857214248787978),(1163,2170465435547780508135207559380998),(1165,9150639005139001606187),(1166,1711436585998639164),(1167,13208332681419566800943),(1170,3481963),(1171,11585073225236054728730),(1173,3416427),(1174,111230510033572262423887920),(1178,1035946125889290374),(1182,3449191),(1183,11611144337),(1184,103367622207080622914215958),(1185,972895731106144403),(1186,14564384972),(1187,190222692999197),(1191,1794248),(1200,837769598262837394),(1201,247615514018863101733507317766),(1202,2028404386284037923462673126735878),(1204,136351657132192),(1206,14497194144),(1210,8855486591412219510928),(1211,1121528812058255520),(1214,1094495120471548054),(1218,118211594494102),(1219,819750799357165583),(1220,120410617782426),(1221,9298194958721318092888),(1224,563016481593032760),(1230,136903627784342),(1231,252231819058135054),(1237,9298276039463033012434),(1238,481939042305982506),(1239,3473536),(1240,563012083009781840),(1242,134702725243050),(1243,157234122432534),(1244,8590319642),(1245,4280162592939940921418),(1247,247607957310063223079140941863),(1249,8590147606),(1253,68727597850684),(1254,70374851567638),(1256,576509136654090262),(1258,76171514204260216671445193),(1260,96768365953161),(1262,1396163716999209010),(1263,1135044011537268952),(1264,9298280542513911234761),(1266,136905372205213),(1267,576491542320398358),(1268,563012083009585200),(1270,118761685926023),(1274,16174620832),(1275,1558295504352665629),(1276,1035946675981140168),(1279,391843957598208026),(1289,1777848),(1290,1310769),(1293,62127373238289),(1297,8590114833),(1302,133603213394067),(1308,1089973926376145066),(1310,29058318350),(1312,4722911482202137485337),(1313,131957100691503),(1314,1441849),(1317,157236001693713),(1322,12618090910408166268950),(1326,544983389170769934),(1328,70374851321873),(1329,102816082509963),(1339,1562796904956870678),(1342,1116992769119412278),(1344,8929206035155875692742),(1346,16174547089),(1349,11745337489),(1351,1139547609419415733),(1356,1540287703315832914),(1357,508965587872096273),(1359,8633918497494803005611),(1361,16980582617),(1362,139104932724896),(1363,4243161012903637884945),(1364,252231819058159630),(1365,139104530301109),(1367,58829979230222),(1371,981884781506158646),(1372,14942272563556993163270),(1373,1638557),(1375,819754099772031030),(1376,62127104802833),(1377,14362787863),(1379,12550750355),(1380,157236269916174),(1382,1103514961828012178),(1383,8523382168583801094294),(1384,986406529988247702),(1385,98416425255046),(1387,1094498968963571890),(1388,1094498968963571893),(1389,73450582456316567458594962),(1394,2089335797133173826439968242941962),(1395,8855274904080005603375),(1400,29922832695026112912244742),(1401,16174743725),(1402,128107534688406),(1409,16616688715103144019930474951534026758),(1411,139104597401805),(1415,8590319638),(1416,70372435550233),(1417,4722830383871055749134),(1418,8486321977422925709326),(1421,391843957598208014),(1424,163425616307353245215308726278),(1431,1139547061408858292),(1433,9335133468024087371936),(1436,102816753819818),(1443,1504261105521393734),(1445,8929066406522781909138),(1449,139104597450929),(1450,1974499),(1453,139104933011692),(1456,76473561182699992212930731),(1457,136351657099437),(1459,102816485294240),(1460,138553096478876),(1462,9298276039463032750258),(1465,972895731106365586),(1471,139104932954293),(1472,16711549097),(1473,139104597450987),(1474,190222692999194),(1476,31133049948863736691679246),(1489,12349464749),(1491,1121524962492252266),(1492,102266795671575),(1494,1085467577835462710),(1495,837769596718465051),(1496,118211460300960),(1497,7822360836893427728552),(1498,14698619095),(1499,1002761658176755697778466242579),(1500,13208386729564038815782),(1504,1135033558256771143),(1511,14020088512500852023325),(1517,1630361895557619754),(1518,100065961238662),(1522,12550594707),(1523,1053945129088696492),(1530,1507473),(1532,14361747479),(1539,1089950282312196177),(1542,2332722233172369314840953806209030),(1543,9150404784419448447030),(1545,16711540905),(1547,9187451429043555442858),(1548,113643749955257346237980728),(1549,6715403041492127555638),(1550,386577385510921004679042050606237191643142),(1551,1099011914909573335),(1552,1094495120471548039),(1567,11437499272096421175318),(1569,1053941280395296874),(1571,98967590625448),(1576,136904768422049),(1577,1974318),(1578,3039519),(1581,8633913996085943459883),(1584,126450682748951),(1585,1035858154019414039),(1587,810742502202146832),(1588,1035926881885814886),(1589,1035894441594265655),(1590,3800277003555106373646),(1596,9150620988537844391975),(1597,3948013091778749390865),(1598,1094495120403939478),(1599,1094502817254269129),(1600,1094495120404390089),(1602,183623408468015),(1604,1396163716999208998),(1605,1288061932712206361),(1606,1139544311555645621),(1609,19193520150),(1610,166038134448170),(1612,11745362065),(1613,1433745),(1627,6715006686787539238926),(1632,157236001628185),(1634,118757994504337),(1639,1080943082922696719),(1640,16174669984),(1641,1507485),(1646,136903157973152),(1647,136905506881717),(1648,16711884957),(1650,157787099979805),(1652,136903157612701),(1655,4125806661722910743014263376384913609589063714),(1656,9335174031210683621558),(1657,9335169524304802873450),(1658,599233708074473546525510582444),(1661,1080983767806246939),(1670,119857237680263),(1671,134702188298408),(1673,4496506894),(1678,133603213615258),(1682,594245071879327059109264850984),(1685,108203104088588605979025455),(1687,157234122432526),(1689,1053910490579599466),(1698,8855491099955487432747),(1699,11611119761),(1700,1080963428250927248),(1702,837755302261776400),(1704,1139544312495554741),(1705,981887535050621074),(1710,981883686357368922),(1713,1117012566838542363),(1718,102816418201768),(1724,98967925956720),(1733,563012083009314833),(1734,58829979205646),(1741,981870489264152590),(1748,9298212957725321977899),(1757,8855504605810728960144),(1758,1139509673315336220),(1761,1090000315997306989),(1764,8855473062466562695215),(1769,216198623455821838),(1771,4612231017211802476632),(1775,139104463233197),(1777,130304208887976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541302 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x377c147c4ef17cd 0x60c140828b04b2 0x41403a8d8c8307 0x96422287eb0e9e) (w 0x13bc40442818f7a 0xa060c187930502 0x241768293023d 0xa2e39880010f52)) (q (w 0x199415984a5070d 0x180c3a781050516 0x158c22084451126 0x20040ba87bd0b46) (w 0x1ea43c9818309ea 0x2fc17e428b8002 0x52410287110523 0x43d482ef05da))) (q (q (w 0xacc1588664853f 0x1cc414584e1053e 0x1e4c27a880102ea 0x1c42145c0010f52) (w 0xbb40a4820518f6 0x83463d429f85de 0x1542151c1490e22 0x24fc3438c07040a)) (q (w 0xac433282a305e2 0xa2c404829f0566 0xa0440785ab102a 0x60c3de879304b2) (w 0x19ec39842818fd6 0x1ef414080010f52 0x253a0c1c7eb0306 0x2c42140c43112ee)))) (q (q (q (w 0x43d4843304b2 0x60e3c981830e62 0x17ac44a85ed0925 0x264212428b9a5e) (w 0x215c34181091386 0xa8e27b8182853f 0x26d2153c3850e61 0x6f406542ab838e)) (q (w 0xe9c06483748197 0xab627c81828193 0xa9a157c4f30305 0x205c3f586f10b86) (w 0x2aec449894f0e9e 0x1c42153c2af101e 0xfec157c35b0c76 0xab4400829d09ba))) (q (q (w 0xabc39842ad854e 0xab440a42af854e 0x1cc40c184f3101e 0xab430182ae855b) (w 0xe12156c2a705fe 0x13cc40742af99ca 0x60c55288150b56 0xabc404418384b2)) (q (w 0xabe39881470e9e 0x60c15784330fd5 0x2a6c3f5418384b2 0x1c4422284330e9e) (w 0x60c1c98395101e 0x202415382ad04b2 0xa7426e41838546 0x60c00087a884b3))))) (q (q (q (q (w 0xa8e1fd8a408307 0x6c2d780e91239 0x4ec09f80fb01f2 0x264436d88490542) (w 0x1cf441c85a513a2 0xa8c3ac879b0f42 0x11ea00dc00107f6 0x12c400640e9841a)) (q (w 0x375c39a40fb881e 0x1ccc0c182a19126 0x1cac20783fb01f6 0x13bc39740fb8822) (w 0x136207dc4f501f6 0xfe409b81af02a2 0x20e435c84cd10ce 0x5462d589af124a))) (q (q (w 0x5460a8894f0e4d 0x1cb40a888930e69 0x13c4399872f0e3a 0x103c07d846b09f2) (w 0x307c00641518822 0xfec42285450547 0x104439980fb08ba 0xa9e39781510e56)) (q (w 0x1cbc20783fb0541 0xa9c0c184110e66 0x1c72150c1510e56 0x1c7c1028219057a) (w 0x4c37d82ed0002 0x1cac1fd883d0526 0x1cd42d382a102a2 0xa8620887330282)))) (q (q (q (w 0x15142a382a30305 0x11740a087350542 0x104439980fb02a2 0x6d412185c881f7) (w 0x1ac58986bd040e 0x1c7c39487230e32 0x1c7400986fb0002 0x1cd42d385a51092)) (q (w 0xa5c14d872b0e5a 0xa4c000871f0e66 0x9e2121c2931192 0x13cc38e817508b6) (w 0x1c7c2d286290486 0x1cac39985a70002 0x1c5a121c4ef0e6a 0x3ec2cd82dd0bfa))) (q (q (w 0x1cd42d388390db6 0x90e12187210e66 0xee44be8c210cd9 0x151c0c1800d01f6) (w 0x1ccc39a82430a8a 0xa240cf42438002 0x41a280d716aa 0x13b4034865f06fa)) (q (w 0x2e440d83071842 0x35e00680fb12fa 0x21f406b81490df5 0x90c07d831713c2) (w 0x10cc00640d789e2 0x1c72150c0d70487 0x1c9c05c84f30056 0x13bc3968a81060e)))))) (q (q (q (q (q (w 0x35c07d84330542 0x98c2a487768057 0x14bc39981e503ae 0x16145a38473096e) (w 0x21e441f89250d8e 0x26b4340867f0a8a 0xfcc1cd841f1376 0x1cb4229834f0056)) (q (w 0x2a04183833709de 0x1cac0c187230e32 0x3ec21987271126 0x35c21e82a101ae) (w 0x2cc46d402b89e2 0x35e640894e8167 0x25f456b86d70b15 0x79618b800d18fe))) (q (q (w 0x1caa131c45307f1 0x144c396848909ea 0x3a2151c5ab13d2 0x1cac38e81750912) (w 0x438f84f509ee 0x3a6015872f0b56 0x2b24153c4330e4d 0x216439a84450e2e)) (q (w 0x1cb439985ab13d2 0xac397820d00ce 0x3a4015872f0712 0x2a6c15342ad8e66) (w 0x26c439a84450e2e 0x13e439584890712 0xac39782ad003a 0x3a639980e90e5a)))) (q (q (q (w 0x20e435c8a150545 0x113c449837f0e6a 0x16ac07d814906b6 0x1bea151c02b0e5e) (w 0x3a639982a301d2 0x2dc07786d11ad9 0xc1c56040ef850a 0x1bec39380ff1502)) (q (w 0x10cc21e82430292 0x3ec07781470e2e 0x3be074802b0e5e 0x1cd42d48a610e4d) (w 0x51c38b802b0e5e 0xa8e07781490df6 0xa8c4a7857d15e9 0x3a44ef85a51092))) (q (q (w 0x3bc39a85a901f6 0x52437d802b0e5e 0x25f45f28b728547 0xa8c00080fb0772) (w 0x32151c2a3001a 0x24fc38d40d781ae 0x35c17784670562 0xa8c227896d016e)) (q (w 0x3bc074802b01f6 0x1a403c86d8816f 0x119c28d839880f3 0x4141e540e986da) (w 0x1c9c39a85a905ba 0x2044a788930e2e 0x35c0c180e906b6 0x1c84000871f01f6))))) (q (q (q (q (w 0x3be015872f016e 0x10cc39a85a90221 0x2e41cd859d0e4e 0xc1c46983f707e2) (w 0x3f469786e70bce 0x1c5c37d838900d2 0x3bc22786f90292 0x1c84015872f01f6)) (q (w 0x123422e40ef816e 0x2cc2ab810103d2 0x1cd2080ccdf0002 0x253c449872700b2) (w 0x1c7c180843f0e2e 0x1ccc05b87210002 0x1e437d405981de 0x212432e80590722))) (q (q (w 0x3ec0c185a510ae 0xdfc07787330b56 0x16606b802b0e5e 0x113c0a3814911f5) (w 0x3bc39985ab00b2 0xac39780b70e42 0x132c280405981f6 0x2e1434089250b46)) (q (w 0x3be56b818280f3 0x16ac59980610e65 0x86410a872f1ada 0x1cba07dc0590002) (w 0x78c39985ab09e6 0x32e00080cb01f6 0x12e422984f90e55 0x132c0d589af124a)))) (q (q (q (w 0x78c15d86710e5a 0x60c00082ed09ee 0x32c08c40fb8196 0x2dc39282170002) (w 0xd5413482cf01ee 0x8546b6821909ee 0x1c0a065c0fb0422 0x1dc5548a7d117a)) (q (w 0x21845618cb70a2a 0xb3407b80490456 0xf402f820100e2 0xb241cf404989f2) (w 0x2aa453e88e680bf 0x1c0a038c03d196e 0x306430d407780d2 0xfa4143847d0b56))) (q (q (w 0x189c09086750d9e 0xf4038807713ba 0xc7c02380011586 0x8ac430802f060e) (w 0xa4c06d805f059e 0x155c2a2800105e2 0x35b40d2819d09d6 0x80c0e282ed191a)) (q (w 0x35b42ab819d0092 0x13dc176829309d6 0x13e44388c8d09e6 0x2ac24140478002) (w 0x11c0de82d111fe 0x11e176800110e2 0x35b4377855f16c1 0x11c10c82150422))))))) (q (q (q (q (q (q (w 0x86427b84ea808f 0x1fb4143805a8093 0x16e01e84031016 0x270c0ab8aa70ca1) (w 0x2b0c219805b0306 0xf402381470196 0x86459982170002 0xb3c07b85630556)) (q (w 0x8546b6804904d2 0x71c27980bc8093 0x12417681e30ce2 0x111a024c0470002) (w 0x40238049037a 0x1fa41468708808f 0xc1c53b84208093 0x3dc68680370686))) (q (q (w 0x19d419c405b8866 0x14b401b86c90686 0xb3c5a5822b000e 0x2b0c02483a500b6) (w 0x51c0a48433003a 0x151459782ed0afe 0x21cc0f0832103ba 0x60c6ef84470356)) (q (w 0x59c0238001007a 0x155c5b1403782c6 0x16e000887303ba 0x179c2f288d31709) (w 0x2b0c2ab813b1386 0x120c059845c80bf 0x4225805f0a22 0x2b1c21e83c301ee)))) (q (q (q (w 0x17e01b805b05a2 0xbbc178875512d1 0x17ea038c1670002 0x6544ff87ed0526) (w 0xf402f87270f3e 0x8ac16880f70002 0x1c4225805b059a 0x1340c6405f806e)) (q (w 0x1c4219813100be 0xdc02d82d1059a 0x37201bc0010ab6 0x13ac67888d90986) (w 0xdc000855716b6 0x684628404d89c6 0xdc6b68b810346 0x1340008a390642))) (q (q (w 0x36ea02dc563009b 0x99c17682ef0292 0x168c023804d02ca 0x2d2026c4e300b6) (w 0x9b202fc3db013e 0x68c2c6409f8562 0x27c6b68b810342 0xb34142813100be)) (q (w 0xdc02d804d059e 0x1b4486899e809b 0xed41f5870a80b7 0x19c37d871302ae) (w 0x5d4635405f999e 0x17c309805b18f2 0x16fc1498c88813f 0x37242f482ed02ea))))) (q (q (q (q (w 0x17c04f813f040a 0x24b42ba405f8002 0x17a42f5882f0b82 0x4fc24485ab041a) (w 0x1eac38187a70f46 0x2b0c02f8a7d130e 0x134023803d003a 0x261c58a405f8002)) (q (w 0x11c026803d14fa 0x16fc45c409f8002 0x4fc42d85e90356 0xa3a055c07502ea) (w 0x19c14e8aa90456 0x2ac401870b0e56 0x17c0268037013e 0x45618047003a))) (q (q (w 0x2ce426084ea80bf 0xbbc4b4826b0f06 0x402f8149150a 0x1e9a02fc04d006e) (w 0x13aa04fc72f018a 0x2ae5f3830304d2 0xdbc059c4330f3d 0xc4418487a10eb2)) (q (w 0xe2427887a6816b 0x17ac43c80b506f2 0x2b0c36c88e714ba 0x1eac01e8a7d00be) (w 0x1e04035871f009a 0x438180470002 0x1e0c26080aa816b 0x25a454286e11672)))) (q (q (q (w 0x4026803705de 0x2d40a480b5008e 0x2d6278805e8157 0xa4c176820500d9) (w 0x2b0c05581ab133e 0x11c000801d00ea 0x19446c685e48157 0x2ac16880f70232)) (q (w 0x13401e80750866 0x11c00e80b50292 0x17c27a822b0002 0xdc27a8be68157) (w 0xde055805f008e 0x2ce4488804b01e9 0x44b4826b0f06 0xde026803705de))) (q (q (w 0x35b45f382c903d9 0x11e11184ef0a2e 0x1e943cc81b30925 0x12e00e873d0e06) (w 0x5b4644819703e9 0x17ac44a85e90b7e 0xe9c4fb82e6809b 0x5742eb85b90c6e)) (q (w 0x1f9c08782c304ca 0x163c4b289dd0866 0x1fcc0d881ad029a 0x221400e81b30f92) (w 0x17a42df85e711a6 0x322414c872c80bf 0x17a42df805f02da 0x65202fc01d0366)))))) (q (q (q (q (q (w 0x2ae07e829d0baa 0x60c01e81410bf5 0x15ac6d48cef00be 0x4e42f386c502ea) (w 0x5b42e4810703de 0x26fc0b9814d035a 0x316c0d987c90fe6 0x17e000801d056e)) (q (w 0x164c6a2852b00a1 0x1b14161805f0b52 0x115409c85e7110a 0x16f42e48691020e) (w 0x5b40f781ad029a 0x1fcc4df817502e6 0xadc62d81b30f92 0xf202fc001003a))) (q (q (w 0xb7407988cd018a 0x27943a58b69020a 0x13c439687fd02ea 0x34cc11b82810fce) (w 0x15ac2718051001e 0x2d640380010f4a 0x43d2810f0329 0x32e0a086ae817b)) (q (w 0x43d282370179 0x17a42df80aa817b 0x51c3a58c8b017e 0x1f243f980010f4a) (w 0xc3c454827c8157 0x31427887fd02ea 0x1abc06583fb007a 0x43d2829d0156)))) (q (q (q (w 0x246c2d38da90e5a 0x201c0f587b9016a 0x3dc0ca872c8157 0xb341688d330456) (w 0x2d600087a50b1e 0x209c065cba705dd 0x20342d3880b001e 0x6ac40380ab016a)) (q (w 0x5841218a388157 0x17a05ac001006e 0x2aa402fc293052a 0x1d405f828b0c26) (w 0x1cb43a5870d0a16 0x1e940f581470292 0x1ee43e487f30002 0x17942d4880d016a))) (q (q (w 0x3760d580ab09fa 0x1e944df88cb0371 0x1ee43e487f30002 0x37455281ab016a) (w 0x16a440684fd0bca 0x17c13d40dd8156 0x16fc44a80dd04fe 0x2fc09f85e90bd6)) (q (w 0x43d281eb00ea 0x16a440680b50f72 0x6ac05584fd0bca 0x111426d405f8e5a) (w 0x13c43db40ab8866 0x2aa06ec27d02ea 0xa0c542870500d6 0x93a055c05f0366))))) (q (q (q (q (w 0x1ac0c1803d074a 0xccc38288db1502 0x11243d98391067a 0xdfc219843d1126) (w 0x6cc00080ab154a 0x1c46b640ab80be 0xbc433882490342 0x405582cd05de)) (q (w 0x2d9c22c40718356 0xdc425582230157 0xf644138945071e 0x6ac208840f0816) (w 0x69c17940f380e2 0x209c5b384590446 0x1cea07ac44907b2 0x295433b866f0cb6))) (q (q (w 0x5d41918d5d074a 0x13c438d8c69018a 0x402886b1175a 0x227418640fb840a) (w 0xfbc0fa83150c22 0x20140338175018a 0x1eb401e87150ff6 0x234c2ed41058002)) (q (w 0x1c5407b8913170a 0xb44062875306c2 0x1fbc6748603127e 0x1f443d6877f0e6a) (w 0x11241fd80010ff6 0xcba083c2b30526 0x16a427883050886 0x17c0da814d020e)))) (q (q (q (w 0x105c1ea8001007a 0x6ac03880f301ea 0x4842ec410785de 0x454014891304fa) (w 0x1e9c397870f013e 0x44600087f50f96 0x110c088882701f5 0x17c0da814d06c2)) (q (w 0x3d4000803d07f6 0xa4c0d5807101e6 0xf541828d7905de 0x6ac03880f5082e) (w 0x180c1b0810481f7 0x9c39a87ef127e 0x41c07d84fd0b52 0xfec02f81b5029a))) (q (q (w 0x3cc07a82ef0566 0x253c10281ab00e2 0x6ac03880f5082e 0x6ac07a810b05e2) (w 0x20fc48f40f380e2 0x3ee13e80f58c4a 0xd469283a10799 0x9bc043891701ca)) (q (w 0x1f2c3fa81af0b9e 0x1ac12740e580d6 0x7043608183074a 0xe5c36f838f039a) (w 0x13c422e844f06fe 0x209c05541058d62 0x5d406280fa8157 0x2afc634871b08a6)))))))) (q (q (q (q (q (q (q (w 0xbbc00082930562 0x2ac2788051104e 0x1c402f81ab020a 0x13c418b40ab81e6) (w 0x35c00082e081f7 0x4055803d089e 0x29a055c0f30356 0x35c23382ef127e)) (q (w 0x401e844f12da 0x16a4387410587b2 0x8bc48b41078e2a 0x9ec0b681730472) (w 0x16a43d3411184fa 0x189a08cc0010f5a 0x314090c27b047e 0xa4c08c81050e6a))) (q (q (w 0x27c090413185de 0x8ac09885a90e5e 0xb44166829301ee 0x2ac082811905de) (w 0x1c40d5800101e6 0xc54011869a8157 0x1c1403180310312 0xa6411c8013122e)) (q (w 0x9f413f8293052a 0x1ebc3da80c501ea 0x14439081750366 0x4e0d987b701a6) (w 0xf4208887d01f5 0x14427881fd0026 0x36a406985a90f76 0x403880ab18b6)))) (q (q (q (w 0x1fa2009c05f0366 0x49c1cd83b902a6 0x8e39782cd1472 0x2c6a018c2b101cd) (w 0x392031c1ab1216 0x21c04280eb00ae 0xbb42c482050a8a 0x1340318293052a)) (q (w 0x20942e88023007a 0x333c05f813f0bd6 0x42d4872f00fe 0x8e0d581eb0062) (w 0x2bc07c82e50255 0xa542eb89170c6e 0x6cc0a6806300af 0x17840b9816d035e))) (q (q (w 0x19c05f813f0bce 0x3e429f809c80e3 0x9c448b808f015e 0x5cc0b680bf052a) (w 0x17a4038803d00b6 0x2fc033813f0c26 0x1f444098735041a 0x46400080230ff6)) (q (w 0x16a43fd4023820e 0xd45db405b8fea 0xa54043815d122e 0x6bc0a6872f00fe) (w 0x16a40388734806b 0x184c1b08173006a 0xa4c17682050c06 0x174432983e700c6))))) (q (q (q (q (w 0x17a42f5804d113a 0x16c08c8067027e 0x4208803d07f6 0x401184111586) (w 0x2fc05b4023820e 0x83463640359586 0x18e0338813100a 0x17c05a80230309)) (q (w 0x4c0d58149028e 0x1e9c2d587aa8047 0x112c09340718002 0x2b1c4da82570a6a) (w 0xf642888037059a 0x4c0d580010046 0x53402b8aa88047 0x5b42d481af0366))) (q (q (w 0x179c2f0861302e6 0x15e03380bf027e 0x4041fd83a90c05 0x15c13881110306) (w 0x184c2f485dd0b7e 0x36a405f8067027e 0x1c8439f870515ce 0xa0c0a381490b52)) (q (w 0x316c3da87af1a8a 0x6cc0a680010046 0x8e009805f036a 0x4fc2f485bf01b9) (w 0x1c1448d8067053a 0x7ac0a4800f0e42 0x8c009805f0366 0x2164858aa880af)))) (q (q (q (w 0x21e03380570356 0x117463c82cb04fd 0x6ac00086ef09e2 0x19c09f85e90b7e) (w 0x1ba2047c02300ae 0x463c880308a6 0x13f4047818309e2 0x19c09f85e9127a)) (q (w 0x16f43528023053a 0xa6402f81af052a 0x17d2047c14d010e 0xa7427e808f0b1e) (w 0x6bc14a85d70046 0x21c14c814d00be 0x21e0118013001e 0x23e17a82f71909))) (q (q (w 0x1fe2042c29d0109 0x6ac0438085001e 0x15c00980670046 0x8c0078012810b) (w 0x1cd42d38732810f 0x2ac05b80368157 0x21602b8085010e 0xa4c1768227025d)) (q (w 0x4ec2f485bf04f6 0xb44271822b01ee 0x3c0e64087859a 0x15c04280870292) (w 0x15e01180130356 0x11e579804705d9 0x11c042c2430ce1 0x169c3d6803705a2)))))) (q (q (q (q (q (w 0x1e64000800f0f56 0xd402b40478002 0x6cc0098023008e 0x40f581ab00be) (w 0x11c02b80bf0e42 0x17c0d980130046 0x212009c1eb0356 0x2d4a011c0370002)) (q (w 0x11e111821d1a1e 0x2eb4278862318d1 0x4c000829304ce 0x87411182050456) (w 0x1eb42d387aa80af 0x7342cf80bf00bf 0x216000800f0156 0x89c023805705de))) (q (q (w 0x1cd2023c2050026 0x2fc02c40578b52 0x277413d803d010f 0x19c0f986110b7e) (w 0x86c08380b78002 0x8ac1778293014e 0x11c0098119040a 0x2fc01a872081a7)) (q (w 0xa4083859f0926 0x46406981470292 0x11c10280130002 0xac45fa8d4881a7) (w 0x37600083a304aa 0x524120849302ad 0x124c12040e5828e 0x2841ef81e701c2)))) (q (q (q (w 0x258413381a10152 0x37414180e505de 0x81400981eb0002 0x55a050c0d3008e) (w 0x57c0a480350b3e 0x2a6102800100e2 0x104406ec76d024d 0xd5413480a90746)) (q (w 0x4c00080a1006e 0xca023c0d3008e 0x33d2050c0f10a1a 0x99c00082550552) (w 0xdc5f2899c8153 0x95412b876d0152 0x402054c2670002 0x2d6c2258de3016a))) (q (q (w 0x2aa439740b58566 0x2de05b8067041a 0x4c05a807102ae 0x14ca069c1490526) (w 0x2b2405940e18542 0x2ce00081470e7a 0xb240e5804f033d 0x14447f80370046)) (q (w 0x8e00080a90a46 0x8c3cc80fd058d 0x1cf405985e7110a 0x34c03a80e11552) (w 0xa4c13381470152 0x7ac00082f105da 0x8e023822b0026 0x2ac0338aa900bd))))) (q (q (q (q (w 0x13e0a48001039a 0x3c08c80b7020d 0xa4c027c149009e 0x8ac00982f105da) (w 0x2b0a011c023008e 0x1ffa023c0bf00b2 0x41a054c8050b52 0x19c3b340b780ce)) (q (w 0x402f40d38002 0x5d4033825280bf 0x3c055805f039a 0x20142d3880281c3) (w 0x39e033853881cb 0x52400780e101c9 0x38600984f105e2 0x874111810b18d1))) (q (q (w 0x3841138205010a 0x2eb2075c4f10026 0x21407581750216 0x4c0708227040a) (w 0x2f6c6ae40f38002 0x14422983230216 0x3ac0f8860f1256 0x87411180f30196)) (q (w 0x3841138205010a 0x169c40540518026 0x3401e40cb901a 0xdf4229830f0306) (w 0x420d834f17b6 0x114c2a1818281d7 0xf454c891f0736 0x10c42278bb107f6)))) (q (q (q (w 0x1ac07581c10dbe 0x24ac44e893d0cba 0x213c30786110c2a 0x8c000845d01ca) (w 0x17c0098205010a 0x32c0708227039a 0x2f9a028c4f100a2 0x1aa425c40859bbe)) (q (w 0x32e0ba845303ee 0x138c070c00101d9 0x124c3af40e59556 0x89c10e8c670cd6) (w 0x3401b80e5040a 0x3965558433088a 0x392075c4331ab9 0x39602880130a2e))) (q (q (w 0x216c26d815b1209 0xe6c2788ac300ea 0x111400680370a7a 0x4c000855f0866) (w 0x39407080510046 0x1cb2072c05109c6 0x43c03c8cf3017a 0x1e602884e309fa)) (q (w 0x1f94393829d0a39 0x1e43cf87e70fda 0x132c02884e30002 0x1edc03a80ca80f3) (w 0x1e45f387b90f32 0x421985a109e2 0x132c011801303d6 0x3940c1805109ca))))))) (q (q (q (q (q (q (w 0x18542e1803280f3 0xbb4102807503e6 0x111421985650f06 0x138c009843d0b46) (w 0x7ac0118051010a 0x2ca03cc0e500f2 0x2b0c2e1802b02b2 0x40fb885b0c2a)) (q (w 0x56402c84708057 0x10cc4a3879e810b 0x2cc39e85e711a6 0xbc403a8001028e) (w 0x88c02880010f4a 0xd4c02240b380f2 0x8d44b28b03008b 0x23cc103827b045a))) (q (q (w 0x1fc43e387b70e92 0x41da8c630ffa 0x5cc0ba814b031e 0x16fc2f382930056) (w 0x17ac44a81f30bd2 0x58c1768be7010a 0x52411181eb0046 0x1e405989f5028e)) (q (w 0x13c4009807500a2 0x12f41a682b88057 0x5cc0b485b90b06 0x17e408e823502ea) (w 0x172405f8aa903ee 0x1cbc495889502ba 0x17ac3b887f50f96 0x76416a820d0bce)))) (q (q (q (w 0x55c07384931a5e 0xa0c22281490482 0xacc5f380710bca 0x4c0f58163031e) (w 0xa4c2c7802b0046 0x282028c2f105da 0x3c46e98ae7046e 0x250a03cc02b0026)) (q (w 0xdc1678d53048a 0x374c28287a6810b 0x60c04280f100f2 0x10cc22580e1016a) (w 0x4c00084cb0f06 0x144176802b0046 0x1461788149088a 0x8346e9882d0095))) (q (q (w 0x7ac00087a70e06 0x12e01580230026 0x23fc21985810109 0x41668be710e6) (w 0x9dc0244079888a 0x28425d81f7069e 0x17ac573892b112a 0x3c40198dd30bce)) (q (w 0x1c32024c02b0026 0x225402488070bde 0x14402580330bd6 0x10cc0a484450026) (w 0x8c17682f100f2 0xb32024c1eb0056 0x4230404b953e 0x1e60008ba880a3))))) (q (q (q (q (w 0x4c102801503e5 0x170c028813f00f2 0x4c10281f30c2a 0x7ac01180490096) (w 0x238c0694015888a 0x52411481070346 0x4c0f580a705de 0x126102802b07b2)) (q (w 0x38c69785a90f75 0x201a025c1470052 0x2592028c80d0b52 0xc4413e827b02da) (w 0x2ce000809f0143 0x1044227881b01d1 0xc1c059803d017b 0x1eec03f87e906f6))) (q (q (w 0x2f41ec40b38002 0xf406280a0817b 0x1f040298307017a 0x2cc2d4833f0e6a) (w 0xf6400082f7069e 0x41c028805b0232 0x140c0fc40a18056 0x282059c3790976)) (q (w 0x14400980b306a6 0x12c17782930056 0x73c0ee821b059a 0x16fc2e1865d0092) (w 0x183c30886151256 0x8c009820503e6 0x12a024c02b002a 0x216c30a80350b86)))) (q (q (q (w 0x464009800103ee 0x165460e40358056 0x60c1178c0c8097 0x1144242857f0a76) (w 0xb3c07b804b0972 0xc1c1a989650f76 0x204c03f87c306f2 0x8342f087cb0e5e)) (q (w 0x1b432f86ad0bce 0x9dc0548a3d027e 0x5ac0b6817502e6 0x41c014814f006a) (w 0x5240a3804f039e 0xbb41788293014e 0x46402d80510092 0x8c009801507b2))) (q (q (w 0x16a43f440138056 0x27c0628056802b 0x452011c1190002 0x7dc0f983b5041a) (w 0x4e03a80128057 0x6841148aa30011 0x12607e850c806b 0x2a92025caa30201)) (q (w 0xbba027c1491196 0x1f0202bc21b014e 0x1fba04fc7bb0b52 0xe2403f4015802a) (w 0x81427a80a91712 0x351c08382f100d6 0x16da050c1190026 0x26fc4b28b0306a2)))))) (q (q (q (q (q (w 0x52c0b98235045a 0x187468985eb009a 0x41c035813d09a6 0xa400a805b0232) (w 0x73c08780a1127e 0xbbc00a8293014e 0xc5c06b89d4802b 0x104427a844f09d2)) (q (w 0x18940ba8896809b 0x1ac27a827b0152 0xa4c16681070456 0xbbc142820500ae) (w 0x8c00a809f05e2 0x408c804d007a 0xd417840158026 0x5402781eb05de))) (q (q (w 0xc3c03588e4802b 0xd6c66e810706fe 0x8c4a78431082e 0x10cc054804d007a) (w 0x4c000801509ea 0x4a00ac01309de 0x24c37d402389de 0x2a94027872b06fe)) (q (w 0x8c39788e109ea 0x5438f8059007a 0x33ba00ac0130002 0x9ec161818304ca) (w 0x3f414581ad19e2 0x1cac44286c50b7e 0x5d42f385e90e42 0x18042d4803702da)))) (q (q (q (w 0x19c106806d0c26 0x1cbc470803d1586 0x16438c86fb0e2e 0x438f87230e52) (w 0x5242b58013095e 0xd600a800f028e 0x1362958c551915 0x15e11b846908c6)) (q (w 0xde2035c4f50025 0x115c11b81bb0086 0x182434886a50dd2 0x9f412e85cd0b7a) (w 0x16fc49e887904fe 0x1dc403f8209040e 0x184c42d85e90bd6 0x18c0ba813f0b52))) (q (q (w 0x41c05b80a9017e 0x10e00984af00b6 0x10cc042800d01b9 0x401b84110062) (w 0x3c0a3814903d6 0x2b9c18e4031802a 0x62c20940638002 0x18c11b807513f2)) (q (w 0x15ac01a80430062 0x540a4800f00d6 0xe1a036c4110306 0x2a0417f83370316) (w 0x18c11b80750782 0x1b420884270306 0x1ac02180310096 0x540a4800f006a))))) (q (q (q (q (w 0x1ac02184330ad6 0x540a4800f006a 0xa4c58d406d8ad6 0x25d203fc5a10b12) (w 0xa4c176858b0012 0x1fc2d1854501b2 0xf456184330896 0x12c0c1823700da)) (q (w 0x18c0a381eb0002 0x15ac01a80430062 0x52403a800f00d6 0x370c2874009802a) (w 0x2b041b9808d068a 0x6ac07e80131436 0x1e64381820d0926 0x40201ac0010f46))) (q (q (w 0x10e2ab8b070c06 0x8ec05783ab0139 0xb0a025c0fd0176 0xd2031c2d50466) (w 0x13d43d1403588d6 0x225443c8043006a 0x1e6469785eb0b82 0x46439e89870062)) (q (w 0x7ac00080090f4e 0x3c0a381490026 0xa440e64009802a 0x3e10283d9044e) (w 0x2402f80ab05e2 0x3e007805e802b 0x17a42df8a4504f9 0x19c05f800f027e)))) (q (q (q (w 0x2ac00a8149039a 0x602007c00900be 0x2fc2488291053a 0x13bc038815502ae) (w 0x4c1758149028e 0x2fc0878490802b 0x2e0c21980710ca2 0xadc00a829304d6)) (q (w 0x13bc14140158026 0x3dc08f80708063 0xbb448884c70526 0x4c0f580150062) (w 0xc62d5872e802b 0x5401ac73309de 0xd200ac0090026 0x82a01ac0130012))) (q (q (w 0x9f42a086270736 0xf4177829304ce 0x11441b540438002 0x157c27a838b0086) (w 0x314141819b0306 0x2ec41fd803d006e 0x19445d9824106b6 0x10cc21e84451126)) (q (w 0x4c0b380010882 0x5240048071006a 0x540f580231a92 0x13d41c5400f801e) (w 0x4c007807102ea 0x1daa007c0090046 0x5d40ab806500ce 0xe2c102821b0896))))))))) (q (q (q (q (q (q (q (q (w 0xf7c27a82ed12d2 0x2400782b500e2 0x5601180130002 0x3c22c821d01c1) (w 0x3e004801507b2 0x57a00ac0310e65 0x3e004800f02ca 0x8342f486a71021)) (q (w 0x19c14880bf027e 0x5d4007814902ae 0x1ac00480710716 0x4c00484ef002a) (w 0x150a007cc530013 0xa0c11b818310e2 0x8ac07f823d0736 0xe142f485bf04f6))) (q (q (w 0x51c12084330ca2 0x5405f82ed0526 0x1c4004801d05e2 0x9ec1158085001e) (w 0x2fc1c285e90b7e 0x1c400a82410ca2 0x51c2258433001e 0x4e17682f10526)) (q (w 0x13dc0fd89b506a9 0x84410c821507be 0x8e004801d0026 0x60c11b84530099) (w 0x17946a882410a8a 0x13dc1c5844506aa 0xf7c00a807109f2 0x8c1418211042a)))) (q (q (q (w 0x2400e80130432 0x64010837c8027 0x1b2c20a84b515e2 0x15ac02b804b0b7a) (w 0xb6403185eb10f2 0xb1c0db814d124e 0x64c07f85e7110a 0x17a42df827f187e)) (q (w 0x49420d82b70d86 0x1ca41524015846e 0xb640a68193002a 0xb1c0318c3f04fe) (w 0x17a444285bf124e 0x106c2b586c30bce 0x8dc15b812501fe 0x660438bf8802b))) (q (q (w 0x1d7a010c4e302c1 0x163c00a80211ada 0xe8c0c182111826 0x74009801909c6) (w 0x846de40158012 0x2400e80131826 0x2400e8211002a 0x40b08abe802b)) (q (w 0x4c27182111826 0x310a010c009003a 0x304c010801502c2 0x138c004801d0422) (w 0x138c05a40158026 0x1072010c0130562 0x138c00c8559023a 0x840f181830292))))) (q (q (q (q (w 0x51c009800105da 0x2400e801505e2 0xbc40a481470162 0x4c2718001002a) (w 0x1c9c08e8c8a802b 0x1e7c3a280110f66 0x78c0c184330002 0x445982110042)) (q (w 0x742228013002a 0x5460980eb0012 0x7400984e302c2 0x2e8c07540118012) (w 0x138c60981610022 0x2400e8013002a 0x4e2068a8e8023 0x2400e84f70021))) (q (q (w 0x565b681828023 0x2400e84f307b1 0x6dc02240218022 0x8d468989651606) (w 0x5e404f80fd045a 0x8ac13e82cd02e2 0x17a44cf85bf029e 0x14436c80690bce)) (q (w 0xa4c05381cf09ee 0x6402d8009003a 0x840a381850232 0x2a41788149020e) (w 0x13e41768011001e 0x462011c009003a 0xc6008800f0252 0x334a01ac00911f1)))) (q (q (q (w 0x3c0088211014e 0x10e004801d0046 0x8437a86d319bd 0x3c0088211004e) (w 0x2400e8023042a 0x5ec4c54045806a 0x23841778061013e 0x8400083fb0822)) (q (w 0xa410880a70232 0x7401182170086 0xd4008800f0012 0x2032025c0450306) (w 0x1b2c1b3845309ee 0x1b1449382d90b7a 0x179c0a58171110a 0x26dc07e803102f6))) (q (q (w 0x16c010856b046e 0x10c014802704b6 0x85402281830152 0x740118211006a) (w 0x46400c88e10012 0x27a014c011001e 0x29c0108029182e 0x12c0088211004e)) (q (w 0x2400e8023042a 0x1244db4023801e 0x9e01181ab046e 0x7401181fb05d9) (w 0x79401e40298012 0x2b0427c8bc108ba 0x9c0c181070002 0x221416282dd1026)))))) (q (q (q (q (q (w 0x46400c89b70bce 0x6f404f80fd0356 0x29c0df8147030a 0x8c14281490052) (w 0x2400e80210022 0x112c1424009801e 0x2600480230042 0x242d2400f90b2)) (q (w 0x8600488f68023 0x2c3a011c0091371 0x2442b40278012 0xc60048a228053) (w 0x32201ac3fd12c5 0xa4c1af40438212 0xdc26f8012808b 0x4e158816116fe))) (q (q (w 0x60a024c3b90305 0x21840c1404b8a7a 0x1462918256809b 0x60a02bc0090aed) (w 0x242cd405b877e 0x186128818280bf 0x279a031c9ab0305 0x148c54040658012)) (q (w 0x1ae004883880cf 0x26ba036c0091121 0x1b040c140718012 0x21600489c280ff) (w 0x20c2043c0090185 0x206c0c1408d8a46 0x276291833a8127 0xd0204fc5230cc5)))) (q (q (q (w 0x2b6c0c140a18012 0x2a656c8182814f 0x22a055c5250305 0x28b40c1408b8012) (w 0x2ce2918b4a815f 0x60a05acc210305 0x148c18140b7983e 0x2f663e81828177)) (q (w 0x2c4a061ccf10305 0x148c51c40c58012 0x32e0048d9a8193 0x2732069c4b10305) (w 0xa240c140d78012 0x36006818281b3 0x60a06ec0090d79 0x129c0c140918122))) (q (q (w 0x38e004859881c3 0xfd2072c5230701 0x148c56640e78a46 0x3ae004867a81d3) (w 0x4da076c00906c9 0x9340c140f38012 0x3e600486e281eb 0x60a07dc523088d)) (q (w 0x244264101833e 0xe601c8182820b 0x60a083cd1d0305 0x8c40c141098266) (w 0x4464be8182821f 0xa7a08ac5230ed9 0x148c09141198012 0x26004801a823b))))) (q (q (q (q (w 0x6e057857b05a1 0x1e9202fc54500bd 0xa4c50940af81e6 0x1eac0a087ad1322) (w 0x212079c3fb0822 0x3cc561411f9586 0xdc4db87988243 0x3cc39e80290b86)) (q (w 0x149c3cf41238242 0xfec014867514aa 0x3cc56180f3007a 0x303c004871e824b) (w 0x1eb409081250f56 0x26079803d0246 0x241fd85371321 0x3cc67087aa81e7))) (q (q (w 0x11143d640f38012 0x1b2004c00901e6 0x72079ca55113a 0x170c38f8cc11516) (w 0x9a090c03d0052 0x2b0c01041239586 0x49e0a28cc4824b 0x19a090c0810241)) (q (w 0xe241bd803d060e 0x10d421f807708da 0x1e9c00481210e06 0x1e8c3d386f10cba) (w 0x107a033c4450f5a 0x28406787ab006a 0xf40ef8043074a 0x2ec42e186750d06)))) (q (q (q (w 0xc941c9879f0052 0x2aec22184350042 0x4840a38077088a 0x1d643d087a300ce) (w 0x47456140358012 0xd409087030db2 0x49201ac0290b86 0x32021c12100ee)) (q (w 0x10e01a8043086a 0x1c0c1ee8ac30061 0x20fc03840678242 0x33e07f80228143) (w 0x3bc06c80a50179 0x26244a240a7814e 0x1840248b730092 0xd6422e80a701de))) (q (q (w 0x103405a80e10eb6 0x3bc03080491312 0x2ed405a4061814e 0x29e053811b0156) (w 0x1fc030843300c5 0x402030c0a70092 0x120422e84c50146 0x1845da80930222)) (q (w 0x24e56180618092 0xa2051c29d1321 0x51c4b640a78dba 0xa432e808e8157) (w 0x5d40508478811f 0x13c43e384f30f0a 0x1e1206cc2fb05ea 0x13dc0be408f811e))))))) (q (q (q (q (q (q (w 0x2494239837709fe 0x1b4038893d10f2 0x23c17d82f705ea 0x13e406c87cb0f8e) (w 0x43cd408f811e 0x43409e408f811e 0x1904397406f80de 0x1e9c07b80290b86)) (q (w 0x43d340d98002 0xc1c06a868881df 0x2e45da83f11206 0x10b41a2800b017a) (w 0x12a05ec05b01b2 0x179c11588b500be 0xb7406889b702de 0x10d4219874d1026))) (q (q (w 0x2f43ed87bb00b6 0xb3a025c0010f4e 0x12c003804d809a 0x16c2025c00b01b2) (w 0x16e01485c3086a 0x3640038acf1269 0x1c0058ad300b6 0x2b4c568405b815a)) (q (w 0x2b406c80070016 0x170c03a860080bf 0x13dc00e80bd8052 0x2c481824b0f4e) (w 0x17c3ed80d9015a 0x16e06c82cf00b6 0x50c29883570039 0x1943a6870f0526)))) (q (q (q (w 0x1cbc05f8c8b0db2 0x1e9c11b80290b86 0x12c02d87bb0002 0x1c089804c8097) (w 0x3ac3dd400b8016 0x1cbc02587e90016 0x1f6c06080d68017 0x1a4082404d8102)) (q (w 0x3d43dd804d0e1e 0x2c3d3804b0fd2 0x64018400b8e5e 0xc638780010f4e) (w 0x64026c3fb01e5 0x1fa400580010f4e 0x2e01881270096 0xc400580810fb5))) (q (q (w 0x2c67d80848017 0x2e07780190096 0x245a018c0190109 0x23c2dc405b811e) (w 0x35604785ba80bf 0x2c8206cc08f1571 0x23c57240ef811e 0xe047800281e7)) (q (w 0x3ba047c0010205 0xd3c5ed84b703ae 0x2860508bb881eb 0x1fb207fc0f70045) (w 0x8c00e410381ae 0x43605f8026820b 0x28e3df80a30f81 0x44e3a981870e99))))) (q (q (q (q (w 0x2ec4006809f1575 0x42418080e0813f 0x1040764109881a 0x6f400e4041807e) (w 0x100c060810281db 0x40e36c87048183 0x46e3d18a4b0e15 0x4760a6814b03ed)) (q (w 0x24a090c0430e79 0x20402e409381a2 0x4a600c8042824b 0x644a081250ab1) (w 0x382092c7050e42 0x3862178431176a 0x1a22095c019187d 0x3e007813d00ea))) (q (q (w 0x4be024898501a5 0x4c640180250fd9 0xb2039c0730aa9 0x16fc0a8812b01d6) (w 0x234449402d80da 0x1ecc36c8124811b 0x23401680190f7e 0x23601486750b86)) (q (w 0x1b0c0a380ab013d 0x28c0a8409f8032 0x170c04f83fb005a 0x30fa016c08d0052) (w 0x1b42df80e3008a 0x1c140268126808b 0x7436c80450f66 0x1740688c930d86)))) (q (q (q (w 0xb601485c3005a 0x1dc3d6835b1125 0x1cf40198bcf009b 0x1eac01a80090f32) (w 0xa436d85c3005a 0x34016c00100d6 0x326407187048067 0x170c64988f8811b)) (q (w 0x17406880a38052 0x6a447c40338066 0x2ae3cf87990f4a 0x401684f50066) (w 0x64051402d88d6 0x28e1ad894e8067 0x170c075cd2f00ee 0x243cc80290e7a))) (q (q (w 0x4019c033006a 0xb601680e1005a 0x7401680bd00b9 0x3f4011402d89f2) (w 0xb43cc80430e7a 0x8e00084f9003a 0x1c12016c411013d 0x7436c804500fa)) (q (w 0x3443618c93028e 0xa42e1802d00ba 0x13c3d640458046 0x1a0c2e28077010e) (w 0xa400880cb0db6 0xd439e879f00d6 0x402287990002 0x1b6404640458046)))))) (q (q (q (q (q (w 0x1b0c6498147003a 0x170c016805d01a2 0x13d405580230052 0xb62358001008a) (w 0x11602484310211 0x221407e84f50959 0x1cf403a8d2f0bce 0x2b0c146408d8f32)) (q (w 0x30c38187a718b6 0x2343d6804f09c6 0x11402e80bd00ce 0x8c00084f9003a) (w 0x40168033005a 0xb618c84368047 0x47a019c5270145 0x17c112404581ee))) (q (q (w 0x374062803f03a2 0xfe06380cd026a 0x1b6400e8c9b0e09 0xa42e18079004e) (w 0x1c9c0608258809f 0x35c04188371ac6 0x3ac39e4067810a 0x400c8009006a)) (q (w 0x21c0264079809e 0xd43cf873d0196 0x171403c80190012 0x4436d85c30d06) (w 0x13c000806b0052 0x24c097805c806b 0x5fc007404d8172 0x401a804d0032)))) (q (q (q (w 0x9c344400f8046 0x326c6a6400f801e 0x13ec042802100d2 0xd621a8023001e) (w 0xd7c1fd829304e5 0x34bc03b80a30066 0x643cc87a70e7a 0xa42e18435006a)) (q (w 0x13ec000806b0d9e 0x4f2019c023001e 0x9c03a8019175e 0x170c0198cd1003a) (w 0xce21a80010052 0x170c04286d91a99 0x23c3cc40358052 0xcc0a480350032))) (q (q (w 0x10d400080290b86 0x1c8412c87be8067 0xfec03387b70f76 0x1f4093805d1586) (w 0x10c0a380330102 0x4a2011c0230002 0x38c08140358002 0x170c0198023006a)) (q (w 0x3c401840238052 0x2e1201ac0330046 0x1e943cf80290d06 0x3c40078001006a) (w 0x2a12007c0330046 0x38c0c84023828e 0x10c00c80230042 0x8e00780330002))))) (q (q (q (q (w 0x3c400784f30209 0x72007c0330046 0x71c00e4023842e 0xd60e2801c8067) (w 0x1ea026c2010039 0x7fc00e404f83d6 0x19e0fd801c80bb 0x72034ca630039)) (q (w 0x306c00e40799826 0x1f6048801c80f7 0x72040c10f0039 0x6c00e40838af6) (w 0x76107801c8037 0x1044130809d01c9 0x23600c8026810f 0x1c32047c307014d))) (q (q (w 0x9439540918db2 0xadc00740258e4e 0x27607484ea8127 0x3c00980791ad9) (w 0x27e00780fb0027 0x3a053c2d1001d 0x70c00740ab848e 0x3060e4800e817b)) (q (w 0x3a019c033001d 0xb3c00740c3822e 0x35e076800e8197 0x3a01ac035001d) (w 0x1a400740e19222 0x38e04980ee80d3 0x3a059c0b3001d 0x1f400740e586b2)))) (q (q (q (w 0x326064800e80fb 0x3a01cc039001d 0x20400740e9820e 0xe04980028103) (w 0x3a01bc037001d 0x6c00740838106 0x6e04980f4801f 0x14ba01fc093007d)) (q (w 0x31c04b80990426 0x2dc03f85688127 0x303c294407f8152 0x200a04bc2130f5a) (w 0x2ac05d40998c66 0x1e8c0ed87ac8153 0x1ffc1f187e88157 0x114c08c801a816f))) (q (q (w 0x2494402880d00a6 0x44424806f00e2 0x20c1dd89028023 0x6e03480a70066) (w 0x11b414380950e19 0x170c05186010236 0x1c441f80290cba 0x10cc04b8c530096)) (q (w 0x19d4363805507f6 0x240c014806d0736 0xf403480330106 0xbb200dc0a70036) (w 0x29c033804b8166 0x20200dc01b000e 0x27b4031845d01ca 0x10bc0248433176a)))))))) (q (q (q (q (q (w 0x3e00d800e80a7 0x2b0c0d2808f005d 0x1f401e82ed01b6 0x14c026806700ba) (w 0x3c00289030736 0x16053801b0d12 0x20c62980a90195 0x32a007c0d70d12)) (q (w 0x3c0038c53013a 0x1f9a007c0d70d12 0x6e3f287ef03b6 0x32c0568ad31269) (w 0x1c2a017c083006a 0x24436c801104c6 0xa42e1801900e6 0x2c2008c071124a))) (q (q (w 0x250401240358086 0xe9404b80d10262 0xa433a802f007a 0x2c00d806d0d8e) (w 0x1a240d5800f0106 0x1fa2005cc53000a 0x1c025401b8036 0x24400880b6804b)) (q (w 0x9401180350032 0x1c449280290b86 0x314c34481ab0036 0x29c002800f0016) (w 0x3e00680368017 0x2ba008c01900c9 0x1e7c3d687a700f6 0x8ac17682930022)))) (q (q (q (w 0x311c169800f002a 0x6ac005800501d2 0x314c019845d01ae 0x1e944a3873c800b) (w 0x29a005c79f0086 0x2ac3d34005800a 0x46018800f8f4a 0x1c3c38681db0e15)) (q (w 0x10cc008401581be 0x74c0ea812c8023 0x5c008803b01c6 0x3dc09e80850126) (w 0xa42e1806b0bbe 0x44c344806d0d8e 0x314c00280c30866 0x3dc018800a8023))) (q (q (w 0x2e0148683000a 0x1da008c0110d12 0x10cc03f40178032 0x44344845d008a) (w 0x16344800b000a 0x311a005c4e30025 0x4606b810b003a 0x6401086d90029)) (q (w 0x314c00780110292 0x35c01485c30016 0x2e34480050356 0x1e4623400f814e) (w 0x3c05380e901ae 0x21c08f400f800a 0x2c002809f01ee 0x5c09e4005801e))))) (q (q (q (q (w 0x52401485c3010a 0x314c00780f7000a 0x47c00c8060800b 0x1400780f7010a) (w 0x3dc006811e8017 0x4002800b001e 0x1d4015400591f2 0x24d2005c071112a)) (q (w 0x14408a80a5000e 0xc82006c0cb006e 0x3e0d5800b0286 0x460a489d90111) (w 0x42009c0510195 0x4c003800f009e 0x2f4623800b0442 0x290c0d580050182))) (q (q (w 0x4f2003c0c9000a 0x1a005c021007e 0x3184010400f89de 0x4e086872a8023) (w 0xa42e1811d0015 0x9e2005c071112a 0x57200ac22f052e 0x34ac02f856f08ca)) (q (w 0x3340da81af08a6 0x47406e800b0126 0x1c441f88950042 0x16fc0ba80150d8e) (w 0x5e002807500da 0x6640da80d50875 0x31406e8093019a 0x11d403686c70042)))) (w 0x66038883f02ea 0x1de404c880b00ea 0x5e00284fd002e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,16322417255883433553510406),(2,46),(3,8855473083362518974579),(4,119309226369078),(5,477438189041475598),(6,9335088429278967316595),(7,8671005642625423458419),(8,126450682748942),(9,126450682748975),(10,11437526324480443850790),(11,614091105900292552231383523383),(12,21377026279407790071524577756815434329301763506190),(16,180238),(19,385046),(20,428),(22,1139537714016346311),(27,2072790),(28,124259243548786),(32,58830448975883),(33,12215099446),(35,12214263831),(36,120410953375858),(43,1693419988130267192),(44,1761304),(45,264949393471234821048244518918),(48,986406528108871734),(53,413),(54,420),(56,424),(69,517972787932479526),(70,450607),(73,111834272426507672301527059),(75,7505115550092952816780514607906870),(80,517972787999858726),(81,14698610833),(83,1392794),(90,986407080079450226),(101,1458330),(103,6107291677),(105,1035948325248499826),(106,1841990940500246534),(108,1824007879146037254),(112,12416622746),(115,136905372278899),(121,255045873156951779398740230154),(124,63779392602162),(127,1269807),(128,118211057238130),(136,986407080079573106),(142,166029410197518),(144,12214255644),(145,14362787887),(265,8634112154473641828406),(271,15053083657681976754216),(470,12470404365078758055954),(587,13282160193960348811304),(735,3449143),(737,3514655),(768,157236001693710),(814,3514703),(816,3187027),(867,3449203),(1098,3481903),(1224,563016481593032760),(1253,68727597850684),(1367,58829979230222),(1371,981884781506158646),(1375,819754099772031030),(1377,14362787863),(1465,972895731106365586),(1518,100065961238662),(1543,9150404784419448447030),(1602,183623408468015),(1610,166038134448170),(1733,563012083009314833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2541302 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1a8c33080d90759 0xf2419884970d3a 0x9dc4c8805701f2 0x1ac367816d04ea) (w 0x15a00dc0cd0a8e 0x7dc02d829b0332 0x33400d801503ea 0x84300813d0126)) (q (w 0x1ac36780290b86 0x1b1c2df8071112a 0x1ff43f8876900da 0x200c40280750a8e) (w 0x5627e8005002e 0x26c001825f1395 0x5dc00f808a8007 0x8409e80410006))) (q (q (w 0x1b1c29580290b86 0x303c3d2807500da 0x25c3d682130f56 0x1b1c00a87590f46) (w 0x1c002800f00da 0x1d40054003801a 0x140098005095e 0x2c2298018801f)) (q (w 0x1d40388895023a 0x44002856b09fa 0xc007800500ea 0x8ac065400b800e) (w 0x73c079854f0a56 0x3e03686c70f42 0xca40cc80d5043d 0x22c05081f5003e)))) (q (q (q (w 0x3c0738abe8023 0x4f404980410022 0x1d642b584fd0042 0x225401485c30f5a) (w 0x1e8c03686c700e2 0x13bc03a87a50426 0x1400680030016 0x32541764003800e)) (q (w 0xc05380e10356 0x3fc0028071112a 0x1d40024003800a 0x1c0238020800f) (w 0xb455b8c84800f 0xdc00283f7060e 0xa4010865d0172 0x1c00187a50012))) (q (q (w 0xc27a800500ea 0x3601380048017 0x362c381400f9586 0x1e9c00480050146) (w 0x2abc09040098f4a 0x1e943d680090f3e 0x1403a84f109ea 0x400580070006)) (q (w 0x1cf4067879e8007 0x2fc00640078086 0x40426280388013 0x44405a8b7317ba) (w 0x103c00180490002 0x1a005c00301a6 0x1402c800b0012 0x400784f50002))))) (q (w 0x260468004800f 0x2abc3cf80610245 0x1d43d280430e7a 0x1400380010012) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h96 h97 h110 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2541302 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4155,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u119 Z1171 119),Z2231,Z3501⟩,⟨Z372,Z1369,(R u119 Z2632 119),Z3738⟩,⟨Z625,(R u98 Z1736 98),Z2872,Z3900⟩,⟨Z951,(R u39 Z2014 39),Z3113,Z4017⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1225 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3574⟩,⟨(R u65 Z440 65),Z1414,Z2690,Z3795⟩,⟨(R Z668 u79 79),(R (R Z1795 u97 97) u103 103),(R Z2911 u128 128),(R Z3924 u76 76)⟩,⟨(R u82 Z1007 82),Z2068,(R u110 Z3220 110),Z4042⟩⟩,⟨⟨(R u1 Z212 1),Z1262,(R u112 (R u110 Z2369 110) 112),Z3633⟩,⟨(R u15 Z519 15),(R (R Z1469 u31 31) u61 61),(R u119 Z2730 119),Z3830⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1841 98),(R Z2963 u125 125),Z3947⟩,⟨Z1057,(R Z2111 u97 97),Z3335,Z4064⟩⟩,⟨⟨(R u39 Z304 39),(R u18 Z1296 18),(R (R Z2539 u97 97) u114 114),Z3697⟩,⟨Z573,Z1520,Z2788,Z3876⟩,⟨(R u82 Z903 82),Z1905,Z3003,Z3995⟩,⟨(R u82 Z1109 82),Z2174,Z3452,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1188,(R Z2244 u48 48),Z3521⟩,⟨Z400,(R Z1388 u95 95),Z2652,Z3763⟩,⟨(R u15 Z631 15),(R u39 Z1751 39),Z2877,Z3908⟩,⟨Z963,(R u39 Z2021 39),(R (R Z3120 u123 123) u128 128),Z4024⟩⟩,⟨⟨(R u65 Z128 65),Z1231,(R u110 Z2309 110),Z3579⟩,⟨(R u65 Z449 65),Z1424,(R Z2696 u114 114),Z3803⟩,⟨(R (R Z693 u16 16) u46 46),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),(R Z3932 u76 76)⟩,⟨Z1021,Z2080,(R u63 Z3266 63),Z4047⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R u112 (R u110 Z2472 110) 112),Z3641⟩,⟨(R u15 Z525 15),Z1490,(R Z2751 u125 125),Z3840⟩,⟨(R u112 (R u96 Z823 96) 112),(R u39 Z1855 39),Z2968,Z3955⟩,⟨Z1069,(R u34 Z2119 34),Z3349,Z4093⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3707⟩,⟨Z581,(R u96 Z1649 96),Z2799,Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1917 34),(R Z3017 u114 114),Z4005⟩,⟨(R Z1126 u94 94),(R (R Z2195 u47 47) u59 59),Z3463,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4163,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 Z1210 96),(R u112 Z2255 112),Z3539⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),Z2656,Z3774⟩,⟨Z638,(R u39 Z1764 39),(R Z2883 u55 55),Z3915⟩,⟨(R u18 Z971 18),(R u112 Z2052 112),Z3188,Z4030⟩⟩,⟨⟨Z146,Z1241,(R u112 (R u110 Z2357 110) 112),Z3594⟩,⟨Z471,(R u96 Z1433 96),Z2707,Z3813⟩,⟨(R u110 Z701 110),(R u34 Z1813 34),Z2946,(R Z3937 u76 76)⟩,⟨Z1037,Z2089,Z3318,Z4054⟩⟩,⟨⟨Z244,Z1280,Z2488,Z3668⟩,⟨(R u15 Z531 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2761,Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),Z2977,Z3959⟩,⟨(R u18 Z1077 18),(R u110 (R u98 Z2148 98) 110),Z3395,Z4101⟩⟩,⟨⟨(R u15 Z317 15),Z1343,Z2610,Z3719⟩,⟨(R Z588 u16 16),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u127 (R u119 Z2837 119) 127),Z3885⟩,⟨Z926,(R u110 (R u98 Z1948 98) 110),Z3088,Z4009⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3488,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1217 96),(R Z2273 u76 76),Z3553⟩,⟨(R u1 Z421 1),Z1402,Z2673,Z3791⟩,⟨Z663,Z1780,(R u119 Z2891 119),(R Z3920 u76 76)⟩,⟨(R u18 Z983 18),(R Z2060 u103 103),(R Z3199 u61 61),Z4034⟩⟩,⟨⟨Z194,Z1251,(R u110 Z2363 110),Z3604⟩,⟨Z512,Z1452,(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z3942⟩,⟨Z1044,Z2102,Z3325,Z4060⟩⟩,⟨⟨Z293,Z1286,Z2513,Z3683⟩,⟨(R (R Z560 u76 76) u79 79),Z1508,Z2778,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,Z2994,Z3983⟩,⟨(R u18 Z1087 18),(R u110 (R u98 Z2160 98) 110),Z3432,Z4119⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3729⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2850 119) 127),Z3892⟩,⟨Z937,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3094 u59 59),Z4013⟩,⟨Z1156,(R (R Z2222 u111 111) u123 123),Z3495,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4156,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1176 u95 95),Z2233,Z3505⟩,⟨(R Z374 u16 16),Z1370,(R u119 Z2633 119),Z3739⟩,⟨Z626,(R u98 Z1739 98),Z2873,Z3901⟩,⟨Z952,(R u39 Z2015 39),Z3117,Z4018⟩⟩,⟨⟨Z113,(R u96 Z1226 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3575⟩,⟨(R u65 Z443 65),(R Z1416 u32 32),Z2691,Z3799⟩,⟨(R Z670 u79 79),(R (R Z1798 u97 97) u103 103),Z2912,(R Z3926 u76 76)⟩,⟨(R u82 Z1009 82),Z2070,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1264,(R u112 (R u110 Z2370 110) 112),Z3635⟩,⟨Z521,(R (R Z1470 u31 31) u61 61),Z2733,Z3832⟩,⟨(R u96 Z817 96),Z1850,(R (R Z2964 u123 123) u125 125),Z3950⟩,⟨Z1058,(R Z2112 u97 97),Z3337,Z4081⟩⟩,⟨⟨Z306,(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨Z574,(R Z1521 u32 32),Z2793,Z3877⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z3004,Z3996⟩,⟨(R u82 Z1114 82),Z2179,Z3458,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,(R u112 Z2250 112),Z3524⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2653,Z3765⟩,⟨(R u15 Z632 15),(R u39 Z1752 39),(R Z2880 u55 55),Z3912⟩,⟨Z964,Z2027,(R (R Z3122 u123 123) u128 128),Z4026⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u110 Z2311 110),Z3582⟩,⟨(R u65 Z450 65),(R u96 Z1425 96),(R Z2697 u114 114),Z3806⟩,⟨(R (R Z694 u16 16) u46 46),(R u34 Z1803 34),(R (R Z2934 u59 59) u61 61),(R Z3934 u76 76)⟩,⟨Z1023,Z2083,(R u63 Z3269 63),Z4048⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R u112 (R u110 Z2474 110) 112),Z3644⟩,⟨Z528,(R (R Z1494 u94 94) u95 95),Z2753,Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,Z2969,Z3956⟩,⟨Z1072,(R u34 Z2125 34),Z3363,Z4095⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1329 82),Z2594,Z3715⟩,⟨Z585,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z2802 u114 114),Z3882⟩,⟨Z917,(R u110 (R u98 Z1936 98) 110),Z3071,Z4006⟩,⟨Z1129,(R (R Z2196 u47 47) u59 59),Z3464,Z4130⟩⟩⟩,⟨⟨⟨⟨Z88,Z4164,Z88,Z88⟩,Z1211,Z2257,Z3540⟩,⟨(R u1 Z415 1),Z1394,Z2664,Z3786⟩,⟨Z650,(R u39 Z1765 39),(R Z2884 u55 55),Z3916⟩,⟨(R u18 Z972 18),(R u112 Z2054 112),Z3190,Z4031⟩⟩,⟨⟨Z158,Z1242,(R u112 (R u110 Z2358 110) 112),Z3595⟩,⟨Z472,(R u96 Z1438 96),Z2710,Z3816⟩,⟨(R Z718 u94 94),(R u98 Z1826 98),Z2947,(R Z3938 u76 76)⟩,⟨Z1038,Z2091,Z3319,Z4055⟩⟩,⟨⟨Z249,Z1282,Z2499,Z3670⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2762,Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),Z2978,Z3960⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3397,Z4114⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1344,(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R Z590 u16 16),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u127 (R u119 Z2841 119) 127),Z3886⟩,⟨Z934,(R u39 Z1959 39),Z3089,Z4010⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3489,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1222 96),Z2276,Z3559⟩,⟨(R u1 Z426 1),Z1403,Z2678,Z3792⟩,⟨Z664,Z1781,(R u119 Z2892 119),(R Z3921 u76 76)⟩,⟨(R u82 Z997 82),Z2064,(R (R Z3200 u46 46) u61 61),Z4036⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R u110 Z2365 110),Z3613⟩,⟨(R u15 Z513 15),Z1453,(R (R Z2724 u55 55) u61 61),Z3827⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z3943⟩,⟨Z1048,Z2103,Z3327,Z4061⟩⟩,⟨⟨(R Z295 u66 66),Z1288,Z2525,Z3684⟩,⟨(R (R Z561 u76 76) u79 79),Z1509,Z2779,Z3873⟩,⟨(R u18 Z890 18),(R (R Z1899 u97 97) u103 103),Z2995,Z3984⟩,⟨(R u18 Z1094 18),(R u110 (R u98 Z2161 98) 110),Z3433,Z4120⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1364 u31 31) u59 59),Z2623,Z3733⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1669 1) 34),(R u119 (R Z2855 u103 103) 119),(R Z3895 u76 76)⟩,⟨Z938,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3095 u59 59),Z4014⟩,⟨(R u119 Z1159 119),Z2223,Z3496,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2239,Z3506⟩,⟨(R Z377 u16 16),Z1375,(R Z2644 u123 123),Z3741⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2874,Z3902⟩,⟨Z960,(R u39 Z2017 39),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨(R u65 Z116 65),Z1227,(R (R Z2302 u47 47) u61 61),Z3577⟩,⟨(R u65 Z446 65),(R Z1420 u32 32),Z2693,Z3800⟩,⟨Z671,Z1799,Z2920,(R Z3929 u76 76)⟩,⟨(R u82 Z1010 82),Z2076,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4045⟩⟩,⟨⟨Z218,Z1265,(R u112 (R u110 Z2371 110) 112),Z3637⟩,⟨Z522,(R (R Z1471 u31 31) u61 61),(R u119 Z2738 119),Z3835⟩,⟨(R u112 Z818 112),Z1852,Z2965,Z3951⟩,⟨Z1063,(R Z2115 u97 97),Z3339,Z4083⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨Z579,(R Z1522 u32 32),Z2794,Z3879⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R Z3015 u114 114),Z3997⟩,⟨(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),Z3460,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4161,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2252,Z3536⟩,⟨Z404,(R (R Z1390 u95 95) u123 123),Z2654,Z3769⟩,⟨(R u15 Z633 15),Z1754,(R Z2881 u55 55),Z3913⟩,⟨Z966,Z2030,(R Z3123 u128 128),Z4028⟩⟩,⟨⟨(R u65 Z130 65),Z1236,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨(R u65 Z452 65),(R u96 Z1427 96),(R Z2699 u114 114),Z3809⟩,⟨(R (R Z695 u16 16) u46 46),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3935 u76 76)⟩,⟨Z1025,Z2086,(R (R Z3290 u32 32) u48 48),Z4049⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R u112 (R u110 Z2476 110) 112),Z3651⟩,⟨(R u15 Z529 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2755,Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),Z1862,Z2971,Z3957⟩,⟨Z1075,(R Z2140 u46 46),Z3366,Z4097⟩⟩,⟨⟨(R u15 Z314 15),(R Z1337 u94 94),Z2598,Z3716⟩,⟨(R Z586 u16 16),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z2804 u114 114),Z3883⟩,⟨Z922,(R u110 (R u98 Z1942 98) 110),Z3082,Z4007⟩,⟨Z1135,Z2200,Z3465,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4165,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1213 96),(R u112 Z2261 112),Z3542⟩,⟨(R u1 Z417 1),Z1397,Z2665,Z3787⟩,⟨Z652,Z1766,(R u119 Z2886 119),Z3917⟩,⟨(R u18 Z974 18),(R u112 Z2055 112),Z3192,Z4032⟩⟩,⟨⟨Z159,Z1247,(R u112 (R u110 Z2359 110) 112),Z3596⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1444 u76 76),Z2719,Z3817⟩,⟨(R u15 Z735 15),(R u98 Z1827 98),Z2948,(R Z3939 u76 76)⟩,⟨Z1039,Z2093,Z3321,Z4057⟩⟩,⟨⟨Z261,Z1283,Z2511,Z3680⟩,⟨Z558,Z1506,Z2767,Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2991,Z3981⟩,⟨(R u18 Z1082 18),(R u110 (R u98 Z2154 98) 110),Z3399,Z4116⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1349,(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R Z591 u16 16),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2843 119) 127),Z3890⟩,⟨Z935,(R u39 Z1971 39),(R Z3092 u59 59),Z4011⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2220 u123 123),Z3491,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1223 96),Z2294,Z3560⟩,⟨Z429,Z1404,Z2681,Z3793⟩,⟨(R Z666 u79 79),Z1792,(R u119 Z2895 119),(R Z3922 u76 76)⟩,⟨(R u82 Z998 82),Z2065,(R (R Z3201 u46 46) u61 61),Z4039⟩⟩,⟨⟨(R u1 Z207 1),Z1256,(R u112 (R u110 Z2367 110) 112),Z3620⟩,⟨(R u15 Z517 15),Z1455,(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z3944⟩,⟨Z1051,Z2106,Z3328,Z4062⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),(R (R Z2537 u97 97) u114 114),Z3686⟩,⟨(R (R Z563 u76 76) u79 79),Z1510,Z2781,Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u97 97) u103 103),Z2997,Z3985⟩,⟨(R u82 Z1103 82),Z2170,Z3434,Z4121⟩⟩,⟨⟨Z363,(R (R Z1366 u31 31) u59 59),(R u119 Z2626 119),Z3735⟩,⟨(R u15 Z621 15),(R u34 (R Z1729 u2 2) 34),Z2859,Z3896⟩,⟨Z941,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3096 u59 59),Z4015⟩,⟨(R u119 Z1162 119),Z2226,Z3498,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1185,Z2243,Z3519⟩,⟨(R Z378 u16 16),Z1381,Z2647,Z3756⟩,⟨(R u15 Z630 15),Z1746,Z2876,Z3907⟩,⟨Z961,(R u39 Z2018 39),(R (R Z3119 u123 123) u128 128),Z4023⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1228 96),(R u110 Z2307 110),Z3578⟩,⟨(R u65 Z447 65),(R u96 Z1421 96),(R Z2695 u114 114),Z3801⟩,⟨Z679,(R u34 Z1800 34),Z2922,(R Z3930 u76 76)⟩,⟨(R u82 Z1011 82),Z2077,(R u63 Z3265 63),Z4046⟩⟩,⟨⟨(R u65 Z226 65),Z1267,(R u110 Z2380 110),Z3639⟩,⟨(R u15 Z524 15),(R (R Z1473 u31 31) u61 61),(R u119 Z2739 119),Z3837⟩,⟨(R u112 (R u96 Z819 96) 112),(R u39 Z1854 39),Z2966,Z3953⟩,⟨Z1064,Z2117,Z3341,Z4091⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨Z580,(R Z1526 u32 32),Z2795,Z3880⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R Z3016 u114 114),Z3998⟩,⟨(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3462,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1201,(R u112 Z2254 112),Z3538⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2655,Z3773⟩,⟨(R u15 Z634 15),(R u39 Z1763 39),(R Z2882 u55 55),Z3914⟩,⟨Z970,(R u112 Z2051 112),Z3177,Z4029⟩⟩,⟨⟨Z139,Z1239,(R u112 (R u110 Z2356 110) 112),Z3591⟩,⟨Z460,Z1429,Z2700,Z3810⟩,⟨(R (R Z697 u16 16) u46 46),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),(R Z3936 u76 76)⟩,⟨Z1027,Z2088,Z3317,Z4051⟩⟩,⟨⟨(R u65 Z239 65),Z1277,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3665⟩,⟨(R u15 Z530 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2757,Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),Z2972,Z3958⟩,⟨Z1076,(R u98 Z2145 98),Z3392,Z4099⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1341,Z2604,Z3718⟩,⟨(R Z587 u16 16),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u127 (R u119 Z2834 119) 127),Z3884⟩,⟨Z924,(R u98 Z1944 98),Z3086,Z4008⟩,⟨Z1141,Z2211,Z3467,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1216 96),(R u112 Z2266 112),Z3543⟩,⟨(R u1 Z420 1),Z1398,Z2670,Z3789⟩,⟨Z654,Z1770,(R u119 Z2889 119),(R Z3918 u76 76)⟩,⟨(R u18 Z981 18),(R u112 Z2057 112),(R (R Z3198 u46 46) u61 61),Z4033⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1248,(R u110 Z2361 110),Z3602⟩,⟨(R (R Z509 u66 66) u76 76),Z1447,(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1828 98),Z2958,Z3941⟩,⟨Z1043,Z2096,Z3323,Z4059⟩⟩,⟨⟨Z262,Z1285,Z2512,Z3682⟩,⟨(R (R Z559 u76 76) u79 79),Z1507,Z2768,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2992,Z3982⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3405,Z4118⟩⟩,⟨⟨Z332,Z1355,(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2847 119) 127),Z3891⟩,⟨Z936,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3093 u59 59),Z4012⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3493,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3572⟩,⟨(R u65 Z437 65),Z1410,Z2682,Z3794⟩,⟨(R Z667 u79 79),(R (R Z1793 u97 97) u103 103),Z2904,(R Z3923 u76 76)⟩,⟨(R u82 Z1000 82),Z2067,(R (R Z3202 u46 46) u61 61),Z4040⟩⟩,⟨⟨(R u1 Z211 1),Z1259,(R u112 (R u110 Z2368 110) 112),Z3632⟩,⟨(R u15 Z518 15),Z1464,(R u119 Z2727 119),Z3829⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),(R Z2962 u123 123),Z3945⟩,⟨Z1053,Z2109,Z3333,Z4063⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2538 u97 97) u114 114),Z3688⟩,⟨Z569,Z1519,Z2787,Z3875⟩,⟨(R u82 Z902 82),(R (R Z1901 u97 97) u103 103),Z2998,Z3986⟩,⟨(R u82 Z1108 82),Z2172,Z3451,Z4122⟩⟩,⟨⟨Z366,(R (R Z1367 u31 31) u59 59),(R u119 Z2627 119),Z3737⟩,⟨(R u15 Z622 15),(R u98 Z1735 98),Z2871,Z3899⟩,⟨Z948,Z2011,Z3112,Z4016⟩,⟨(R u119 Z1168 119),Z2227,Z3500,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
