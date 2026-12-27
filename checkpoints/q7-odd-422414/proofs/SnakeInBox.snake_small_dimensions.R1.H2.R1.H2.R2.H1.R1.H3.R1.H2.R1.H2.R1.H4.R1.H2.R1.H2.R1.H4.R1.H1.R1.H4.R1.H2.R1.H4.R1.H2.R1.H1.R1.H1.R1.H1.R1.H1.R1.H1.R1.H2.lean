import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2048711 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136902151184565) (lf 136905574121688) (lf 141838208024582)) (node (lf 12013756563) (lf 14564270279) (lf 3178821) (lf 12013756563)) (node (lf 1035927981128999046) (lf 1777753) (lf 1572928) (lf 1035927981128999046)) (node (lf 132503030849709) (lf 129758144315562) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13355901063) (lf 68723839311931) (lf 8658067569) (lf 13355901063)) (node (lf 221203) (lf 5436448843) (lf 3318163) (lf 221203)) (node (lf 1400875) (lf 761885) (lf 138550143057966) (lf 1400875)) (node (lf 8855301943827497320592) (lf 1135037413930401964) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 13624500363) (lf 139101174472877) (lf 3514795) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 7583965261) (lf 3506547) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 16242262243) (lf 136355146301546) (lf 7315267629)) (node (lf 7852171315) (lf 1990771) (lf 7852171315) (lf 7852171315))) (node (node (lf 1187857) (lf 106115221553312) (lf 3506479) (lf 1187857)) (node (lf 160532187676712) (lf 14228807826) (lf 3539327) (lf 160532187676712)) (node (lf 97318524510375) (lf 136904835915945) (lf 97318524510375) (lf 97318524510375)) (node (lf 101717107957927) (lf 136905641320661) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 9799024774) (lf 1116998273120764072) (lf 2072701) (lf 9799024774)) (node (lf 116558702747794) (lf 14027399305) (lf 3162439) (lf 116558702747794)) (node (lf 3825606697) (lf 14564360392) (lf 1982578) (lf 3825606697)) (node (lf 106114751783057) (lf 68727060930637) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92368641532038) (lf 106115557187765) (lf 1056889) (lf 92368641532038)) (node (lf 102814874558603) (lf 14832771277) (lf 3490145) (lf 102814874558603)) (node (lf 102816082665643) (lf 121510263619740) (lf 131953610063926) (lf 102816082665643)) (node (lf 63225878470707) (lf 13577380161132188991568) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 95118293082253) (lf 9298010295745849426076) (lf 3408159) (lf 95118293082253)) (node (lf 157232310435854) (lf 16174948557) (lf 3424633) (lf 157232310435854)) (node (lf 11611234445) (lf 127558852821190) (lf 138554706460786) (lf 11611234445)) (node (lf 12416622771) (lf 1666395090623021106) (lf 12416622771) (lf 12416622771))) (node (node (lf 7674566190327676371080) (lf 1745101) (lf 3424567) (lf 7674566190327676371080)) (node (lf 12081004712) (lf 14564368595) (lf 102264245534736) (lf 12081004712)) (node (lf 96768768688270) (lf 1117024664621465768) (lf 96768768688270) (lf 96768768688270)) (node (lf 101167352135830) (lf 139104933028053) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 4764917767) (lf 102816351084699) (lf 139104664527069) (lf 4764917767)) (node (lf 188423) (lf 8560262142083443769480) (lf 3359063) (lf 188423)) (node (lf 15637749927) (lf 190221686292554) (lf 105563585773596) (lf 15637749927)) (node (lf 132503030833297) (lf 132507057873069) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 5033287691) (lf 103916399665309) (lf 1056833) (lf 5033287691)) (node (lf 103914654638235) (lf 8707854109071898132620) (lf 3309929) (lf 103914654638235)) (node (lf 129205167055019) (lf 1585337443753328672) (lf 131953878499386) (lf 129205167055019)) (node (lf 133602945179827) (lf 132507057856721) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 3154255887) (lf 11806492703664571285536) (lf 3522847) (lf 3154255887)) (node (lf 270365) (lf 16174948497) (lf 3391869) (lf 270365)) (node (lf 15906250925) (lf 127558852591782) (lf 15906250925) (lf 15906250925)) (node (lf 12416622741) (lf 134156727763122) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252833928) (lf 1468229558448218118) (lf 3522875) (lf 7674638256168252833928)) (node (lf 100616656707719) (lf 16443449557) (lf 131951059927056) (lf 100616656707719)) (node (lf 35737416622125) (lf 1925227) (lf 35737416622125) (lf 35737416622125)) (node (lf 66524816023607) (lf 1135043461982863540) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355786375) (lf 846779546229620890) (lf 139104597278908) (lf 13355786375)) (node (lf 12215050374) (lf 15772262603) (lf 3359067) (lf 12215050374)) (node (lf 12416524425) (lf 1810525) (lf 126455514972206) (lf 12416524425)) (node (lf 132504104607889) (lf 139104396091565) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10403045515) (lf 139100906021021) (lf 3326211) (lf 10403045515)) (node (lf 121508719763613) (lf 1663175) (lf 3457393) (lf 121508719763613)) (node (lf 1053937981860438154) (lf 63229100089443) (lf 128658296356966) (lf 1053937981860438154)) (node (lf 133603213598867) (lf 132506990739632) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 9731956871) (lf 106115288670369) (lf 3326245) (lf 9731956871)) (node (lf 106113677893777) (lf 1728595) (lf 3408255) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 13282196222757367775272) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 9002857885867424759956) (lf 68727597867123) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 10403094675) (lf 126457260597382) (lf 3473729) (lf 10403094675)) (node (lf 127005875298439) (lf 188022394601542) (lf 1277980) (lf 127005875298439)) (node (lf 62125695688721) (lf 130307900137643) (lf 62125695688721) (lf 62125695688721)) (node (lf 136901614297269) (lf 13872528070710125068344) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1138823) (lf 136902151184553) (lf 136905574121656) (lf 1138823)) (node (lf 14161240211) (lf 15638012103) (lf 3227973) (lf 14161240211)) (node (lf 1035927981531652230) (lf 729173) (lf 1884262) (lf 1035927981531652230)) (node (lf 106114751783081) (lf 129207784521898) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13356032135) (lf 68723839311925) (lf 1056893) (lf 13356032135)) (node (lf 221195) (lf 6241787981) (lf 3375457) (lf 221195)) (node (lf 58827831894059) (lf 8389369933) (lf 102266795671606) (lf 58827831894059)) (node (lf 8855301943827497287824) (lf 1135039063399170220) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 7453250302387237781643) (lf 139101174472861) (lf 3547567) (lf 7453250302387237781643)) (node (lf 1812127759) (lf 7583965257) (lf 3309941) (lf 1812127759)) (node (lf 7315365933) (lf 1892455) (lf 133057014022256) (lf 7315365933)) (node (lf 4094107701) (lf 1666395641519816786) (lf 4094107701) (lf 4094107701))) (node (node (lf 97317584773263) (lf 178126521466952) (lf 3522863) (lf 97317584773263)) (node (lf 1417385) (lf 1744981) (lf 1179664) (lf 1417385)) (node (lf 97318524510351) (lf 136905372803273) (lf 97318524510351) (lf 97318524510351)) (node (lf 101717107957911) (lf 136905641320629) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 2617368583) (lf 1414163272303001626) (lf 14020102025498824900700) (lf 2617368583)) (node (lf 116560313360530) (lf 15638143177) (lf 3342663) (lf 116560313360530)) (node (lf 7046832169) (lf 16644776148) (lf 2031736) (lf 7046832169)) (node (lf 132504104607919) (lf 68727060930605) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 109962438189190) (lf 106115557187757) (lf 8658034753) (lf 109962438189190)) (node (lf 85772310036618) (lf 15906513101) (lf 3514795) (lf 85772310036618)) (node (lf 102815948431499) (lf 6241853521) (lf 105565599039546) (lf 102815948431499)) (node (lf 11289920813158069854226) (lf 13577380161132188991536) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 918828891648401546) (lf 1581121) (lf 3440927) (lf 918828891648401546)) (node (lf 157231907782670) (lf 14027432081) (lf 3449251) (lf 157231907782670)) (node (lf 15906218155) (lf 127558852821158) (lf 138555109113976) (lf 15906218155)) (node (lf 12685058227) (lf 134706483716275) (lf 12685058227) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 14228750536) (lf 3506487) (lf 7674638247921714299016)) (node (lf 1368103) (lf 14832804051) (lf 105562780467216) (lf 1368103)) (node (lf 96768768655502) (lf 1080992019110232232) (lf 96768768655502) (lf 96768768655502)) (node (lf 101167352037526) (lf 139104933028021) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 9597689991) (lf 103366643826858) (lf 139104664527037) (lf 9597689991)) (node (lf 450583) (lf 1663051) (lf 3424599) (lf 450583)) (node (lf 12416589993) (lf 190221686292506) (lf 131951865233436) (lf 12416589993)) (node (lf 106114751733905) (lf 139104127639757) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 2885902347) (lf 139100906021045) (lf 3162371) (lf 2885902347)) (node (lf 121506840682651) (lf 1712331) (lf 3457387) (lf 121506840682651)) (node (lf 129204361715851) (lf 1585337443753263136) (lf 136351925076026) (lf 129204361715851)) (node (lf 133603213615283) (lf 132507057856689) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 3154239499) (lf 11806492703664302850080) (lf 3178789) (lf 3154239499)) (node (lf 4362346513) (lf 132505178579089) (lf 3416479) (lf 4362346513)) (node (lf 15906349229) (lf 127008761233574) (lf 15906349229) (lf 15906349229)) (node (lf 16443187381) (lf 1099011914909499570) (lf 16443187381) (lf 16443187381))) (node (node (lf 1812127763) (lf 15503794375) (lf 3350935) (lf 1812127763)) (node (lf 127005875314855) (lf 16443482325) (lf 133050571571216) (lf 127005875314855)) (node (lf 35737416622121) (lf 1630362445917470762) (lf 35737416622121) (lf 35737416622121)) (node (lf 66524816023605) (lf 1117027414004367540) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 10134610055) (lf 102816283967642) (lf 139104060407996) (lf 10134610055)) (node (lf 1269787) (lf 13758980235) (lf 3391835) (lf 1269787)) (node (lf 15637881001) (lf 761941) (lf 131953073193006) (lf 15637881001)) (node (lf 7084346957107568115856) (lf 132507057627309) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 11476787339) (lf 106115557138589) (lf 3350935) (lf 11476787339)) (node (lf 121508719730829) (lf 1630351) (lf 3482023) (lf 121508719730829)) (node (lf 1053944578930204810) (lf 133606435250403) (lf 131956831289446) (lf 1053944578930204810)) (node (lf 837769598330101906) (lf 132506990543024) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11745239183) (lf 106115490054320) (lf 3244331) (lf 11745239183)) (node (lf 10805805200) (lf 696403) (lf 3441023) (lf 10805805200)) (node (lf 1360113478899417102) (lf 136905372803303) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1396146674501828630) (lf 13724918087124272185396) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10403111059) (lf 5436416071) (lf 3506497) (lf 10403111059)) (node (lf 819750800968704134) (lf 188022394601494) (lf 1425454) (lf 819750800968704134)) (node (lf 62126769446929) (lf 129207851638955) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115288719529) (lf 13872528070709319761976) (lf 106115288719529) (lf 106115288719529))))) (node (node (node (node (lf 1204359) (lf 864792845495992488) (lf 136905573990584) (lf 1204359)) (node (lf 14161436819) (lf 14564335817) (lf 3293509) (lf 14161436819)) (node (lf 1384489) (lf 729161) (lf 1917034) (lf 1384489)) (node (lf 97318524493969) (lf 1941613) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 7305658333200028598407) (lf 68723839311917) (lf 8658067521) (lf 7305658333200028598407)) (node (lf 483355) (lf 14832738507) (lf 3408225) (lf 483355)) (node (lf 58827831861259) (lf 139103053717661) (lf 105565330604086) (lf 58827831861259)) (node (lf 8855301943827363070096) (lf 1974385) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 86321394720907) (lf 139100905906333) (lf 3383707) (lf 86321394720907)) (node (lf 157232310468630) (lf 7583965201) (lf 3252619) (lf 157232310468630)) (node (lf 11879686315) (lf 1612345298024710182) (lf 136355548954736) (lf 11879686315)) (node (lf 7852204085) (lf 1666395641519816754) (lf 7852204085) (lf 7852204085))) (node (node (lf 114910844690577) (lf 1679561) (lf 3162419) (lf 114910844690577)) (node (lf 1482921) (lf 6241820755) (lf 85771570872336) (lf 1482921)) (node (lf 97318524477583) (lf 136905372803241) (lf 97318524477583) (lf 97318524477583)) (node (lf 100617327796375) (lf 139104664576213) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 4764852231) (lf 1414162721943142426) (lf 14020102025498824769596) (lf 4764852231)) (node (lf 1237015) (lf 14564270217) (lf 3162443) (lf 1237015)) (node (lf 11879653543) (lf 16644776136) (lf 2064508) (lf 11879653543)) (node (lf 106114751766673) (lf 139104396091627) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1812062219) (lf 106115557187741) (lf 1056881) (lf 1812062219)) (node (lf 102265051635858) (lf 15906611405) (lf 3539297) (lf 102265051635858)) (node (lf 129205167038635) (lf 6241853473) (lf 126456320278586) (lf 129205167038635)) (node (lf 102816619602099) (lf 13577380161132188794928) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 918828892453707914) (lf 35738222010417) (lf 3473695) (lf 918828892453707914)) (node (lf 1318945) (lf 16174948553) (lf 3187075) (lf 1318945)) (node (lf 12685025453) (lf 1044962122311188646) (lf 12685025453) (lf 12685025453)) (node (lf 16443154611) (lf 134156727894226) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638256168252850316) (lf 1630279) (lf 3522871) (lf 7674638256168252850316)) (node (lf 56628540203047) (lf 16443416787) (lf 126453501706256) (lf 56628540203047)) (node (lf 96218677297294) (lf 1117020816129196200) (lf 96218677297294) (lf 96218677297294)) (node (lf 100617260679318) (lf 139104664330421) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 10134560903) (lf 103366643826842) (lf 139104597410012) (lf 10134560903)) (node (lf 10134634630) (lf 7181262859) (lf 3490135) (lf 10134634630)) (node (lf 11879653513) (lf 190221686226970) (lf 138548935098396) (lf 11879653513)) (node (lf 132504104607913) (lf 139104127639725) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 5033385995) (lf 103916399599773) (lf 3187075) (lf 5033385995)) (node (lf 103914386186381) (lf 1712327) (lf 3375473) (lf 103914386186381)) (node (lf 129205167022219) (lf 1585337443484827680) (lf 128655746220096) (lf 129205167022219)) (node (lf 102816619585683) (lf 132507057660081) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 3154239495) (lf 106115557171377) (lf 3227941) (lf 3154239495)) (node (lf 270353) (lf 132505178546321) (lf 3359103) (lf 270353)) (node (lf 15906218125) (lf 1908841) (lf 15906218125) (lf 15906218125)) (node (lf 16443220149) (lf 133605831098546) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570256915) (lf 13490512007) (lf 3375425) (lf 5570256915)) (node (lf 100617059360903) (lf 14832803989) (lf 136349106503696) (lf 100617059360903)) (node (lf 35737416622097) (lf 130307900334283) (lf 35737416622097) (lf 35737416622097)) (node (lf 66524816023593) (lf 1135041812513849524) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 11208351879) (lf 1548349) (lf 3129472) (lf 11208351879)) (node (lf 237595) (lf 15772246155) (lf 3490139) (lf 237595)) (node (lf 15637749897) (lf 761933) (lf 133052584837166) (lf 15637749897)) (node (lf 8855301943827497320616) (lf 139104127393965) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 11476885643) (lf 139101174472885) (lf 3449251) (lf 11476885643)) (node (lf 6936696433977169445004) (lf 114362766901390) (lf 3391859) (lf 6936696433977169445004)) (node (lf 1417261) (lf 15705358563) (lf 138553901154406) (lf 1417261)) (node (lf 1089971177462849682) (lf 132506722107568) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 11745222795) (lf 106115490054304) (lf 3440943) (lf 11745222795)) (node (lf 12886220956) (lf 942163) (lf 3473791) (lf 12886220956)) (node (lf 1360113478899384334) (lf 132506789404841) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1396146674501730326) (lf 13724936101522781667380) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 12013723795) (lf 5973352521) (lf 3522881) (lf 12013723795)) (node (lf 1035927981531660455) (lf 188022394503190) (lf 1490998) (lf 1035927981531660455)) (node (lf 106114751783085) (lf 129758144512202) (lf 106114751783085) (lf 106114751783085)) (node (lf 136902151184567) (lf 136905641238745) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1204363) (lf 1116994424628740264) (lf 136904768684216) (lf 1204363)) (node (lf 7748434236364146507923) (lf 15638077641) (lf 3342661) (lf 7748434236364146507923)) (node (lf 3825541159) (lf 991321) (lf 1966192) (lf 3825541159)) (node (lf 132503030849705) (lf 68727060930667) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110512261177481) (lf 68723839311901) (lf 8658034801) (lf 110512261177481)) (node (lf 102814874558611) (lf 15906480331) (lf 3440993) (lf 102814874558611)) (node (lf 10994736874783114616842) (lf 139103053652125) (lf 128655075131446) (lf 10994736874783114616842)) (node (lf 1466419) (lf 62129454063665) (lf 1466419) (lf 1466419))) (node (node (lf 95117487743115) (lf 7084401006900703232156) (lf 3359007) (lf 95117487743115)) (node (lf 157232310468622) (lf 12396716465226405969936) (lf 3375481) (lf 157232310468622)) (node (lf 12684992683) (lf 128108608643239) (lf 138554572243056) (lf 12684992683)) (node (lf 7852236853) (lf 1666395641519685682) (lf 7852236853) (lf 7852236853))) (node (node (lf 6493974569610265067656) (lf 1745097) (lf 3359031) (lf 6493974569610265067656)) (node (lf 1482925) (lf 7852466261) (lf 95667175669776) (lf 1482925)) (node (lf 96768768688294) (lf 136904835670185) (lf 96768768688294) (lf 96768768688294)) (node (lf 101167352135846) (lf 139104664576181) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 103916399648939) (lf 14020102025498287898684) (lf 2617434119)) (node (lf 188435) (lf 15638012041) (lf 3244369) (lf 188435)) (node (lf 12416524455) (lf 6241804315) (lf 102265050841116) (lf 12416524455)) (node (lf 132504104607917) (lf 132507057873101) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 2885804043) (lf 139101174472891) (lf 8657969217) (lf 2885804043)) (node (lf 102265051635850) (lf 15906480269) (lf 3457383) (lf 102265051635850)) (node (lf 102816082649227) (lf 5973352481) (lf 128655343566906) (lf 102816082649227)) (node (lf 100617462112403) (lf 13577380161131920359472) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 1171471) (lf 11806492703664571351072) (lf 3490079) (lf 1171471)) (node (lf 2214830097) (lf 14027399313) (lf 3375485) (lf 2214830097)) (node (lf 11879686285) (lf 1044962122311188646) (lf 11879686285) (lf 11879686285)) (node (lf 12685090997) (lf 134156727894194) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638256168252850312) (lf 6912811079) (lf 3391803) (lf 7674638256168252850312)) (node (lf 100617059377319) (lf 14832836821) (lf 128652524994576) (lf 100617059377319)) (node (lf 1450033) (lf 1117024664621220008) (lf 1450033) (lf 1450033)) (node (lf 1515577) (lf 1135043461982863572) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 103366643761306) (lf 139104597409980) (lf 11208302727)) (node (lf 12215050386) (lf 1486246156249423882) (lf 3539287) (lf 12215050386)) (node (lf 15637815465) (lf 190221015138330) (lf 105564793733166) (lf 15637815465)) (node (lf 132503030800529) (lf 139104396091597) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13624254603) (lf 139100906021037) (lf 3293443) (lf 13624254603)) (node (lf 121506840682645) (lf 1712271) (lf 3441009) (lf 121506840682645)) (node (lf 837765199746654346) (lf 1859683) (lf 131954281152576) (lf 837765199746654346)) (node (lf 133603213631667) (lf 132506990739664) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 9731956875) (lf 106115557105825) (lf 3309861) (lf 9731956875)) (node (lf 532513) (lf 1080978823225868432) (lf 3383707) (lf 532513)) (node (lf 1433647) (lf 66528037642343) (lf 1433647) (lf 1433647)) (node (lf 16443154581) (lf 2007157) (lf 16443154581) (lf 16443154581))) (node (node (lf 10134659219) (lf 15503777927) (lf 3440961) (lf 10134659219)) (node (lf 127005875364007) (lf 5973368855) (lf 138548129792016) (lf 127005875364007)) (node (lf 62126769446959) (lf 130307900334251) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115288719541) (lf 13872528070710125199448) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 11208417415) (lf 35738222026797) (lf 8658067577) (lf 11208417415)) (node (lf 3959660571) (lf 128656552321162) (lf 3539291) (lf 3959660571)) (node (lf 8560118009301034123400) (lf 1024093) (lf 136351119769646) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 1080994218401956012) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 13624369291) (lf 106115557073053) (lf 3482023) (lf 13624369291)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3424627) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 16242229475) (lf 131957099724906) (lf 4094009387)) (node (lf 1089973376486105234) (lf 1085497268139327664) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 11745222791) (lf 106115489988768) (lf 3457327) (lf 11745222791)) (node (lf 12886220944) (lf 679955) (lf 3506559) (lf 12886220944)) (node (lf 1360112928808026126) (lf 136904835915977) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1396146124410372118) (lf 139104933028083) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 14161207443) (lf 7047094345) (lf 3547567) (lf 14161207443)) (node (lf 1035923583082487942) (lf 188021991850006) (lf 1523770) (lf 1035923583082487942)) (node (lf 97318524526737) (lf 129758144512170) (lf 97318524526737) (lf 97318524526737)) (node (lf 136901614297257) (lf 136905641238713) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee0bc817b0a2d 0x5ec273817709d5 0x111e26b844682f7 0x11d222ec4cb08b9) (w 0x29406244e789ae 0x11f6221847c8a2f 0x11dc2a6c4cb0991 0x132426584b688ef)) (q (w 0x153e19d8348896f 0x1324253c4cb094d 0x15461fc83350993 0x128a2a9c35707ed) (w 0x135420e4555888e 0x135c2634445888a 0x156626b84d48aaf 0x157620e855b8946))) (q (q (w 0xb14276455f866a 0x10fc25745618a76 0x15642634345868a 0x155e2ab8466895f) (w 0x9aa2acc28706dd 0x1142165c2cb059e 0x4c40b642cf8886 0x159604d82168ac7)) (q (w 0x10722b3c17704a5 0x110c27044df89be 0x1132228c451083a 0x7a22b4c45f0976) (w 0x294063456b811a 0x15be091815a8adb 0x6ac22984cd08c9 0x7240dd41ab81c2)))) (q (q (q (w 0x51c0a584168377 0x15c61c683b688cb 0xdf22b9c3df07a1 0x134c2524575871a) (w 0x8e410a457789a2 0x15ee25584a88af3 0x14022bec19504c1 0x8f4074457f8862)) (q (w 0x10f621e84688b03 0x12622c1c5550665 0x11ba24cc4a309ae 0x10ec243446f89a6) (w 0x10722c2c45904c6 0x54412f44db89b6 0x117a2c3c2410836 0x1c0564589887e))) (q (q (w 0x135c23340ad815e 0x119e2658492815f 0x112a248c4d70921 0x12ec26e44d7887a) (w 0x162e0ae841d08be 0x97a231c44308c5 0x163e120858d82fa 0x113a2c8c4d309a1)) (q (w 0x45c201444f8882 0x110425483328b27 0x12a60be80e88883 0x97a2cac48104c5) (w 0x10ec22c45978482 0xf7c202443b81c2 0x12a60c184a888b3 0x8ac12d81450425))))) (q (q (q (q (w 0x166e11782148b33 0x167610a803d0425 0x96a2cfc1310701 0x6dc28445a18316) (w 0x16960da80088b47 0x151a2d3c4d30935 0x1002290c5210316 0x12a42cb45a987be)) (q (w 0x1174234459781d2 0x10fc22680c888bb 0x72c0f3444d88be 0xd4222fc0f70952) (w 0x3dc0b6446981ee 0x94427384d48b57 0x11340ae44d5883a 0x139e22880c8889b))) (q (q (w 0x16b621684290a89 0x16be11481ad0425 0x16c6142828b0779 0x147a21fc43f0971) (w 0x9a416b44b9860e 0x39c10342d784ce 0x5d412945b381c6 0x85c04081bc8b6b)) (q (w 0x132c25f45b78426 0xee415583a0897f 0x6d410a43a1877a 0x7240e782148997) (w 0x16ee0a280e88b73 0x5b4094811301d1 0x11740af45bd82d6 0x16fe266843288bb)))) (q (q (q (w 0x1706070800108a6 0x225ec4d30979 0x4ea219c4350866 0x10d60b6816b028a) (w 0x96a2e1c1f10a15 0x48c28f45c58492 0xb3413541238a66 0x110e22184708b8f)) (q (w 0xe0a238c33f0705 0xdfa2e4c03d007e 0x8cc07445cb871a 0xf5c10e84188b9b) (w 0x174616283ae8b9f 0x3fa2e9c38d0829 0x8dc07445d5821a 0xf5c20c45d78466))) (q (q (w 0x12ec25945d98632 0x51c0a681688967 0x176e08681688977 0x106a2eec1fb04b5) (w 0xe6407445df85e6 0x1236266848c8bc3 0x13c22f1c22f0831 0x5dc2f2c51b02ea)) (q (w 0x5ec2f245e782ae 0x17a61c383ac8bcb 0xfd22f5c0e30411 0x17b6200840703a6) (w 0x6860d180e30341 0x1004202811b06d5 0x10640a9839e8347 0x73c12f45ef882a)))))) (q (q (q (q (q (w 0x16fc24045f184c2 0x81a240c2630002 0x16fe12f825d0226 0x79a2f9c1b703d9) (w 0x6dc10d45f583de 0x17e611582168bef 0x9722c2c58501c1 0x10522fdc261029a)) (q (w 0xf7c20a45fd85e2 0x180607685028bff 0xcd2013c02704d5 0x43c0744603858a) (w 0x181e17983cc8c0b 0x182601c801d0011 0x182e200811b0809 0x314306c5550661))) (q (q (w 0x18460db83d48c1f 0xfe2309c4d30891 0xcc2257c41d095e 0x169c26c46158aba) (w 0xc7c20e83110c2f 0x135c06443118846 0xd6c1de461983b6 0x126e309849a8c37)) (q (w 0xb6e16f82db0901 0xb7e0e681d50425 0xaa2aac5550669 0x4e038806d0026) (w 0x5b218ac31f0629 0x126419845db8bb6 0x87410b44998626 0x135e26b81da8c27)))) (q (q (q (w 0xcc230ec20301d1 0x312249c493094e 0x136420e44a78aaa 0x187e18f86148aab) (w 0x107426884d309b1 0x121c13144d18816 0x134e0fd80e8890f 0x125226cc3b10801)) (q (w 0x110c27044958956 0x83620e820d0887 0x11b2310c29d0011 0x76c270846d88fe) (w 0x9e415e447f883a 0x7a400f80fe84f3 0x24c062462383ce 0x121425084c28c4b))) (q (q (w 0x7a21eec26307ba 0x43c203462780fe 0x98a314c3610696 0x9dc1a944838906) (w 0x18b61ad84008c57 0x1032317c11106d5 0x6c41e8463187ae 0x1214131463387c6)) (q (w 0xf6e26183da84c7 0x1272242c36501d1 0x110c20e449d8956 0x12ae04981da8887) (w 0x3a2221c4430415 0xcca261c1970322 0xc7c2adc41d0ab6 0x107430b83128c6b))))) (q (q (q (q (w 0x18de03e80088c2f 0x79a31cc35b076d 0x101231dc1e9003e 0x92c2f2463d83fa) (w 0x154e21385528bcb 0x117a301c42d0c05 0x10dc000425584aa 0x621c8000886f)) (q (w 0x38221cc45301c1 0x115c070445388aa 0x1156270841c81c3 0x122220ec4dd0839) (w 0x13142294457899a 0x117e262848288a7 0x98a21bc4a1086d 0x11cc00042638942))) (q (q (w 0x11ce211861e8003 0x3a2241c4230c69 0xf409c4489828e 0x131622284748943) (w 0x181a266c09d0c49 0xbb41ea44dd85d6 0x23c00042ed879e 0x10ea270c0c90122)) (q (w 0x3e40044225844a 0x181e11f825e8877 0xb8230fc07f05c1 0x1314129463f810a) (w 0x94c23b83fa8c83 0xeec1db816f06aa 0x190e16c83d088ef 0x312322c22f0835)))) (q (q (q (w 0x1032323c4df089e 0x80430e4649899e 0x192e262824e8c3b 0x15aa326c18d01d1) (w 0x173c1fc456b834e 0x124423e84c7049e 0xe242c244c7892e 0x5340cf438b8716)) (q (w 0x3a2327c26104ba 0x122c1384651839e 0xfa42f7448b8002 0x26c0d382148ca7) (w 0xc94193826a8cab 0x17f617785fc8caf 0xee232cc1cd0429 0x3a232dc3bb050e))) (q (q (w 0xa0c1a5465d839a 0x8bc10b465f86a6 0xa1414585708cc3 0x4d405482168cc7) (w 0x199e09682168ccb 0x79a334c1cf0c09 0x173c127466b836e 0x42c1ac45cf895e)) (q (w 0x114c22d81268217 0xd660fe825a824f 0xd2c1a4802301f5 0xd26180840481f7) (w 0xd8c135445383de 0x19b61fa840488b7 0x106a337c221049d 0x1062338c395046e))))))) (q (q (q (q (q (q (w 0xf0a339c3eb0466 0x221e1c4db097e 0x7e420244cb8996 0x8c40d682148ceb) (w 0xe54122841a8cef 0x19ee0ff84068cf3 0xd941dc8113080d 0xfac074467d871a)) (q (w 0x66e0a2819a8cff 0x1a061b580e507e9 0x3cc341c1ad01d1 0x19d61f186748d0b) (w 0xc22343c1530831 0x852344c26504d2 0x6cc1e8468b836e 0xe6420b468d87c6))) (q (q (w 0xf3431f83ce8d1f 0x1a46115825a8c7f 0x9aa349c11706d5 0xa64135438f871e) (w 0x1a561ca84168533 0x1a5e1c881910775 0x9c2329c65304d5 0x4617d82f90022)) (q (w 0x1602138c4c90661 0x99c19444c98482 0x1a6606c825c8b03 0xf6a34dc1fd04b9) (w 0x102c0e382e704c6 0xb242e341c7881e 0x198c2fe826a8593 0x44c1de42e7871a)))) (q (q (q (w 0x171e07c862a87b7 0x18ae07c827706a1 0x2260c4950981 0x9a41cf469d8146) (w 0xfec1d382528d3f 0x15ec2a68475066a 0xe9e26f84db088a 0xbe2350c2dd05f5)) (q (w 0xe6430e42f985ba 0x10541fe83b68d47 0x54420b43fd872e 0x1a9e11480e88d4b) (w 0x100c354c2f107e9 0x10fc1aa83ae8d57 0x7cc111824e875f 0x93c0e2840c8d5b))) (q (q (w 0x28c21b46af8446 0x5cc07046b18142 0xc8424c417182e2 0xbc417483cc82e7) (w 0x8ec11f80e88d67 0x1ade09882168d6b 0x4c42cf83b502d1 0x167e19d86b2876b)) (q (w 0xb8235cc18102d1 0x72c20c46bb85d2 0x187e174861e8d7b 0xc3235fc1b30425) (w 0x181a185c30b04ce 0x8ec12e430d831a 0x1b0621884de8c0f 0x1c408e828f0025))))) (q (q (q (q (w 0x1b0e08881008027 0x84a353c22b0d4d 0xeea362c2170102 0x27406346c7829a) (w 0x1b2e075815c8d93 0x68e2f686810345 0x3a22f6c4630d95 0x4fc2e046818296)) (q (w 0x170607b81ea827f 0xca2365c28b06a1 0x1b3620c8417055a 0x562367c4bd078d) (w 0x73420b46d188c6 0x1b560a983a28da7 0x106a139c2730d95 0x16c41c7439d873a))) (q (q (w 0xf1619c83c4871f 0x18fa2d8c363076d 0x1b5e35986cb87be 0x3a41ca8237082d) (w 0x101430581bb0392 0xf3c1e680850dae 0xa9c1c141bb87be 0x3b42c543cd86fe)) (q (w 0x162e04982fa879f 0x143236bc0d70a01 0x44c20146d9863e 0xe461c8837e8db7) (w 0x85a30cc0930c31 0x1b561e6837f0daa 0x1b140b4860902cd 0xbcc1f94609842e)))) (q (q (q (w 0x9c41fc46dd882e 0x86c0a3821484e3 0x1b8619d834a8dbf 0x59a371c1cf0425) (w 0x19c2372c113021e 0x1b7611b83950dba 0xfca373c2370b6d 0x1a1c20a45df8bbe)) (q (w 0xe561ca837e8d0f 0x1ba609484bb042d 0xfc2371c1c90dc5 0xc8428a43f18bbe) (w 0x7dc07445df863e 0x1bb6190850e8dd7 0x852377c38d0771 0x4ac10b41bd837a))) (q (q (w 0x6f62dc81bc8de3 0x105a375c1fb0dd5 0x44c2dd46f387be 0x124e24986a08deb) (w 0x4c4156c2ad073d 0x1b8c37bc419082e 0x16e430246f983a6 0x190e1eb86428c0b)) (q (w 0x98237dc1310dc9 0xab420c46fd8406 0x1be412e42ad882e 0x7c0b546f98452) (w 0x79c37fc6370036 0x604074470183d6 0xaa41944703830e 0x18ba154c2f30cae)))))) (q (q (q (q (q (w 0xca620184050516 0xbc4133862f080d 0x59a317c32907ea 0xeaa382c14b02a2) (w 0x1c260bb870786ae 0x106a385c22f04b5 0xee2154c4170552 0x8cc20b470d86b6)) (q (w 0x80c385423387d6 0x1c461c684168e1f 0x9aa389c2d101b5 0x1c4c1dd42d585aa) (w 0xa2c140854e8e27 0x1c560fe86908a9f 0x152e21184290a95 0xd1619c83450839))) (q (q (w 0x142a38bc1fd080d 0x7ec1304719860e 0x90412d471b8306 0x1c7e074871d82fa) (w 0x6fa01dc03b02cd 0x1c860f581e700fa 0x5aa391c0ef01d1 0xabc025403b8076)) (q (w 0x100c178838e8e4b 0xf221c7c4070742 0xe8616e86a10982 0x130618084070e31) (w 0x1ab22f4c4210bd1 0x39c36e441f883e 0x1b7621387088d5b 0x1aba37cc0e70df1)))) (q (q (q (w 0x10ac23b46af884a 0x131e21584c688ef 0x25e04b80050131 0xa7a04cc14b073d) (w 0x50c2c24709807e 0x16162d9825a8287 0x16ce0fb823d04b5 0x59c01d814b0275)) (q (w 0x1ca60fb825a8e4f 0xca2395c01b03d5 0xdba396c1eb01ee 0x18fa32fc34b0cbe) (w 0x10409b44dd89ba 0x100a020c37f06fa 0xf341d1413783aa 0x16c06d437f86fe))) (q (q (w 0x18fe03d80aa879b 0x132147c28f0055 0x16c03542af855e 0x1cc605380088e5f) (w 0x85238ac18f0e29 0x128410a473380f6 0x8a407385af0e6b 0x17760ca85dc8e6f)) (q (w 0x1a3a39cc3990835 0x1a42347c39907e2 0xf642a1473b82fa 0x58412d43d98a8e) (w 0x96a39ec2290b5e 0x1d06101873f8306 0x1b1410b803f0155 0x1d0e0988608807f))))) (q (q (q (q (w 0x1a0a318c6310809 0x84a3a2c18d0326 0x840f54747836e 0x19ac00f81e88e93) (w 0x1a0c0f4474b836e 0x105a3a6c01f01e2 0x1a7c1f943f187e2 0x74c1f9c2ad07e2)) (q (w 0xfa417784048d3f 0x1cae00e872a8e9f 0xa1e1438285080d 0xfd213ac2750579) (w 0x5b23a8c1b7035a 0x3dc0f3475381ea 0x7a434281ea8eab 0xc4c321840c8d0b))) (q (q (w 0x137c222849d099e 0x1aae35587168c87 0x1114324475786ca 0x100c35484068c93) (w 0x1d6e0ca825a8eb3 0x100a3aec1af03cd 0x19fc12d84170766 0x1d6e12d818f0eb6)) (q (w 0xb4c06d475f8992 0xfa41df828704d6 0x1bf412184030826 0x1d7c0ca875b06ca) (w 0x1d6e1ef8402877f 0x84a351c6a3077d 0x18741df475f845e 0x186630c84fc8ec3)))) (q (q (q (w 0x90420b83ff0771 0x1a8c3b0818f077e 0x1a8e214855e877f 0x13f23b0c09d0a1d) (w 0x15a42b647638126 0x8f412e476582b6 0x1da602884e28ecf 0x11523b2c0510ec9)) (q (w 0xb441de46d18da2 0x1db6210841c8ed7 0x4fa0eec09303b9 0x5660ae8159005e) (w 0x1d1a1cac12d0729 0x5dc128476f825a 0x41c0e280e08ee3 0x1dce0fe81e6838b))) (q (q (w 0xfbe1f782c90ae1 0x103419883d70691 0x179c0bd85368693 0x149c076853882f7) (w 0x672293c15d0ade 0x4540ce45718226 0x79a08ac06d00d2 0x60c07486830e7a)) (q (w 0x59a0cec25b0e76 0x97a2f3c21303c2 0x39c2f5473d831a 0x1dd607b87048bd7) (w 0x31a32fc0eb0cbd 0x8923bbc0a500a2 0x61407442238446 0xc7c199422582fe)))))))) (q (q (q (q (q (q (q (w 0x1dee38c86148ef3 0xb823bec35b0805 0x1012176c3d505da 0x1de21eac3e30402) (w 0x16823bcc421058a 0x1bba3bfc1cb0392 0x196c32b46ef86ba 0x1b0a3c0c3990836)) (q (w 0xf5c2e946c3803a 0x1e161ef84188f07 0xeaa3c3c1990ed5 0x80412e4789870e) (w 0x1e3635a80e90f17 0x6ea3c7c31f0819 0x14c21b433b8676 0xe341dd443780aa))) (q (q (w 0x1e4e2b4815a8f23 0xeec1de839b08b5 0xe6c16982d48737 0x79c01d86fe85a7) (w 0x18ba16ac0f70b82 0x105a1cdc329039a 0x1c0222dc1d3039e 0xce41e446ff8076)) (q (w 0xeec32d82a88793 0x1d6c14586928e03 0x73c0f3469388b2 0x3bc39047958396) (w 0xe3e1c783b88f2f 0x7f41ad818b0c45 0x1c9639280c08f33 0xd423cdc0f50dfd)))) (q (q (q (w 0xd743b5479d84da 0x3242b4815e8ed7 0x54c0a5821682bf 0x1e7e02f816a8ad3) (w 0x128c22485910691 0x135c3124349888e 0x176a049c09309af 0xd941c745db80ba)) (q (w 0x1e8602f816c871f 0x17e21c7c195071d 0x183a3d1c691028a 0x15435847a5813a) (w 0xbbc14583088f4f 0x19223d4c4050806 0x5fc0b44649863e 0x170c27e417f8252))) (q (q (w 0x170e2e185008f57 0x5aa1c8c12d0721 0x13520c2c18501de 0xc8430644d582ee) (w 0xbdc18944cd899a 0xa641be42f7893a 0xdf602884f08533 0x183609a829d0701)) (q (w 0x185426f82f70c8d 0x1e9619087a485ef 0x199a39ac7350425 0x8dc39c4667846e) (w 0x12bc2ec86148e73 0x1eb618f85468bb3 0x2aa3d7c31f09ed 0x8c432c47b18072))))) (q (q (q (q (w 0x17b62f681ea8463 0x191a32cc0a505ed 0x2342f647b3814a 0x1c822f6c4e708aa) (w 0x87c07047b581e6 0x3ac0f781ea81c3 0x101a3dbc15d04a6 0x8c420247b986b6)) (q (w 0x404782fa8463 0xfdc13f848705b6 0xc7418d841907ae 0x157c2a684670632) (w 0x28c16dc4db0c2a 0x139c1678091018e 0x1405543f788aa 0x52405e47bb8006))) (q (q (w 0x1bc23dec235042e 0xe413c46f1846a 0x914193839c8f7f 0x11640888720864f) (w 0x123c163439d880e 0x48c2a042c788be 0x65e0cb876a8247 0x117e2ce863b0011)) (q (w 0x135222ec45d03bd 0x1d44202448f885e 0x46c087834a89ab 0x10641bb84dc8697) (w 0x1b4c1f844dd882e 0x9ac1c982988a83 0x84c0d381de8533 0x1b4e06885108727)))) (q (q (q (w 0xa560518295062d 0x13ba347c2410d1d 0x1b22297c52f0eee 0x151a2c1c3210b06) (w 0x67a3b5c42d0846 0x13323e0c0e501ce 0x1d8417b44cd81a2 0x63c12d42f78cb2)) (q (w 0x1f0e3d484188ec3 0x1442f647c587d6 0x9740b780d909c6 0x17b612181fd06b2) (w 0xfdc029805505b5 0x90c2f687190a16 0x35432684e280a7 0x97408981f700ab))) (q (q (w 0x14c16dc0cd04be 0x1f1407440538486 0x97406d8193031a 0xc8417b43f786b2) (w 0x18fc0f445ed89f2 0x36c3a282150b3a 0x142a326c25b04ba 0x8bc32681ef0bb2)) (q (w 0x17b22ecc7190bda 0x7f41fb8053045e 0x13e21fbc0530bb2 0x14c1fb85d981a2) (w 0x36439e40538a02 0x13fc3bb80e909c6 0xbda1fbc1f708a2 0xfde1fb82f78bbe)))))) (q (q (q (q (q (w 0xfdc066805504bd 0x1ddc27143f783ee 0x1b6419845ed89fe 0x17b422384a30e7b) (w 0xb3c2f647c78e32 0x19743cc47c9895a 0x197631e8717031e 0x141c286877909c5)) (q (w 0x1cf4180865d0ef3 0x33406c87c70f92 0xbdc1fb825b04ba 0xfde1fb825d019a) (w 0x197618087170f8d 0xcc43d786030f59 0x19743ccc55d0e2f 0x3340c98195022e))) (q (q (w 0xfdc0fd825d04b6 0x193606c864c87ef 0x1a0c33b80a708bd 0x29e12d818f01d2) (w 0xc5424f82cf0189 0xaf404682930a1a 0x3e4395827703d6 0x99c16b836b0012)) (q (w 0x26c054863d07ea 0x130438c81b5036e 0x1c5c2cc87a30602 0x36c05387c1033e) (w 0x55c1fb825b04ba 0x29e1fb825d0c9a 0x29c0fe87190e79 0x1c643cc40a78aba)))) (q (q (q (w 0x43408b866b0d56 0x7ec12d8193032a 0xb6c1fb80a701ca 0x18f41808614814f) (w 0x7542ef877b0bbe 0xbda0c7c0a70476 0x63c05380e9047e 0x17620c7c0a70d4e)) (q (w 0x63e053818f0d6a 0xb6e0c980d90df9 0xbde0c980d904c1 0x17b4286831f0691) (w 0x87411682f70f8e 0xd260c781fb014e 0x43408b866b0d55 0x19221fac1fb01ca))) (q (q (w 0xc04286863d07ae 0xd2410e85df0c2a 0x177c3bd40a7814e 0x138a053c349014e) (w 0x176417b80d581aa 0x29e0c781fb014e 0x22a0c7c1fb0af9 0x2f605e80bf05ea)) (q (w 0x14e02980a70a01 0xc22053c2430d31 0x1d6c22c86b306ce 0xd26073868e817f) (w 0xcfa020c38d0081 0xc321fbc0e50f6a 0x294274430d81b2 0x116606480c500a2))))) (q (q (q (q (w 0x1cda22fc05109cd 0xa2c336449f835a 0x6b4355836b04ce 0x1d5a2aec1fd0c46) (w 0x1d822bec1fb01ca 0x1d9427a45ed8482 0x193635282ac89eb 0xca232ec2410d29)) (q (w 0x43412d466d87be 0x1a0a33bc1e70c46 0x1c2c0f481eb021a 0x67e0a8819e8d1f) (w 0x13bc27883870e0d 0xf641e2469589ee 0x14a1e2c5430a7e 0xe1c268424b8496))) (q (q (w 0x15862b085e887b3 0x144e27282c50a25 0x19c03682890055 0xa26152870880cf) (w 0xaba147c11d051d 0x55c0bd42af82aa 0x2a605486f082f7 0x1cca1a4c3bf0691)) (q (w 0x10bc2b3407d80fa 0x17a621387068acf 0x15f202ac0550dad 0x7fc1ce457d877e) (w 0x15462148550873b 0x1aaa324c4230c91 0xefc1c7469983fa 0x1a96211878e871f)))) (q (q (q (w 0xb4a1cec0e50739 0x3443d242d38322 0x34606885828d4f 0x14ea2c1c2450f01) (w 0x3a21e2c545078a 0x5ca1fac22907ea 0x51409c409f813e 0x15160fb876682e7)) (q (w 0x1b22355c45f09d1 0x13dc28a8051019e 0xfd60a683f4819f 0x12de2f484b70aa5) (w 0x13ec0c585f101d1 0x8fc2c6418f831e 0x1d3400444f781d2 0x14ec0bc84ec8aa7))) (q (q (w 0xb1616287ae82f3 0x96a2c6c0e50f2d 0x181a11fc23f02fa 0x14436445e983ee) (w 0x3a2287c50f09d2 0x113c3bb45f18cba 0xd5c2e886948c0f 0x14f42b0853886af)) (q (w 0x3bc01d435786ae 0x1ac02280dc8077 0x7cc0a1404580de 0x35c369414383ea) (w 0x131626285b48a73 0x13e229ec4730a19 0xb741e44561813a 0xee0c3803a8793))))))) (q (q (q (q (q (q (w 0x173a2dac0ef02cd 0x189a2e7c44508ea 0x73435e4085810a 0x189e09c86e28ba3) (w 0xeaa32ec05109f5 0x53c026469582ee 0xbac17983d28d6b 0x14962e1852487a7)) (q (w 0xc4a2e1c7270775 0x145c24d86bd814a 0xf8e1f1862c8937 0x1bf2318c1ef0c61) (w 0xe3432d46c98306 0x160613285808cb7 0x82a369c4290a15 0x10b4283420b814a))) (q (q (w 0x1a2c01e87308de3 0x108c28646fd8e8e 0x2a605480e88e0f 0x93c0b7821d0c11) (w 0x14ec07685288e13 0x1c2638482528e2f 0x1d1a393c1130d25 0x1d4a398c68b007a)) (q (w 0xefc2a447338036 0x152621684230a86 0x32239bc49505f9 0x8c3a4473d859e) (w 0xf8e1f180e88e93 0xc4a39ec73d092d 0x5a2189c4490b4e 0x1f2361c1670d86)))) (q (q (q (w 0x1d3404a80e90452 0x15f434181e90ee6 0x16da2bec1fd0e2a 0x1d4e385822f0402) (w 0x1d4c094861d0e15 0x1d5e02880c88ea7 0x126035804901b9 0x1d8602887930191)) (q (w 0x1e00180070129 0xaf41a9837b0681 0xb9403a84808ecb 0x3c083813e80eb) (w 0x5740ad80730066 0xb3c23180c9018e 0xe64363400f8386 0x126024806e8067))) (q (q (w 0x186a037c3e90c59 0x942039c63902a2 0x3e23e8253001e 0x41e23e84630f6d) (w 0xaa065c4510195 0x5843b2413f851a 0x3d42b1415b82c6 0x6d403d821a82c7)) (q (w 0x2520e1c1b503d2 0x51c33442e58e66 0x17cc2fb868b03d2 0xb7430b4147836e) (w 0x101c143830888a3 0xee61b283b90226 0x12061b286db0779 0xc5a30dc49505f1))))) (q (q (q (q (w 0x73c20c463985ba 0x1012334c3eb080a 0x1222345c3eb08b6 0x122620281cf0c16) (w 0xf6a36dc6e30b6d 0xffc20b476586ca 0x101434386508ecf 0x1492328c4190c16)) (q (w 0xffc39045258f56 0x18a433e83408d0f 0x3a22d4c3650b52 0x16a41f582c900e6) (w 0x19fa037c62d00de 0x101c20083990eca 0xd942f04401876e 0x121420045a98802))) (q (q (w 0x7bc36b8640890b 0x15bc29745e18afe 0x86422785890a1e 0x10c02784df083a) (w 0x1efc10b81bf0536 0xa6c15886570dae 0x1bcc2bf83e904d6 0x10c2f084048087)) (q (w 0x13ec0a7819102de 0x1bcc19f85cb0302 0xcc00483bb028a 0x10041b185a9090a) (w 0x1ce414487be8087 0x16242b7852b042e 0x13ac29a8051083a 0x15fc00484fb0086)))) (q (q (q (w 0x6440b7840106c6 0x1bcc19f85cb0302 0xeec24281450066 0x1a1c20b40438b52) (w 0xeec2ea86c50de6 0x14b41e785228433 0xa9413c429b8a4e 0x105c20d83e904d6)) (q (w 0x10742c4829b009e 0x13ec0b783630afe 0x60420080430432 0xcc379833f0b96) (w 0x16a41dd8485028a 0x100402182190dce 0x1bcc1dd8181028a 0x10e2d484850066))) (q (q (w 0x13ec06a876308b1 0x15fc2db84df089e 0xeec0a281810322 0x16a424280330de6) (w 0xcc3b3863a8303 0x106c32b87ba8433 0x60410c81bf042e 0x5143798043000a)) (q (w 0x16a41dd84850066 0x6f2019c40106c6 0x139a021c0050f76 0x5ac3b18539009e) (w 0x10c080857f0e6a 0xecc366833d07a6 0x19cc1198657071a 0x39c200836506c6)))))) (q (q (q (q (q (w 0x10140fc81cf0392 0x13a2021c03307d6 0x1440528009008a 0x139c3238087009e) (w 0xbac27d8539015a 0x170c3b180970cae 0x15fc080828f0cd2 0x7e40e881c906ca)) (q (w 0xecc01983eb080a 0x10041b1839704d6 0x1aaa022c043071a 0x1343238013014a) (w 0x195c27d80dd0a72 0x15fc33486c30ec6 0x10140fc840106c6 0x39c021813b07d6))) (q (q (w 0xecc02280030066 0xcc3458397071a 0x11ea009c06f0802 0x87415f824f0882) (w 0x12ec32e80d08067 0xcc074851109d6 0xb4436b82bf0afe 0x105418c8657056e)) (q (w 0x13640f7845b0552 0xb241f4860b080a 0xafc2ad4033859a 0x4e01980128087) (w 0x5aa019c38d0551 0x125417f40458952 0x21e0bb864080df 0xf42056c6cf0aa9)))) (q (q (q (w 0x1cfa068c1d50396 0x8a40ce410183f6 0x60616883ba8277 0x4da0dfc31f0661) (w 0x26c0624137839e 0x8ac0be8608839f 0x7408141d18252 0x8661e08470803b)) (q (w 0x5140a886f30db5 0xa6e09887088467 0x1ee2152c45b07e1 0x1282154c77d0d52) (w 0x116c37185b9071a 0xbac04182e08563 0xc0c182848685c3 0x97c37a825c85d7))) (q (q (w 0xe5e39b84de85ff 0x15521d9c5fb0afd 0xd242d643cf8afe 0x9821e9c57f0a96) (w 0xfd60fe869b07ea 0x179a09dc1f70275 0x1cec0be81290456 0x9c142806a8803)) (q (w 0x4cc1c1402784d6 0x4342b14133853a 0x17d214ec13102d2 0x2043d844418d06) (w 0x34e06987568103 0xdac133828b09a9 0x11660d681b70eb2 0x37c05e85810835))))) (q (q (q (q (w 0xc24132804b0132 0x101c201875905e2 0x4a40c28117030e 0x1ccc2dd820f0422) (w 0x6dc2b1879b008a 0x1cac0f281ad036a 0x1592025c1e30b4a 0x16c432381390826)) (q (w 0x2662bf81a10cc6 0x152405ec2dd078d 0x1da40648449097a 0x61e27d824b01aa) (w 0x2661eb80d50132 0x85c0d0c09b0c8d 0xc6410e841b06f2 0x14c36b861504a2))) (q (q (w 0x13ec13a8475053e 0x2640c9857f088a 0x1cac071811f02de 0x100c180828704ca) (w 0x2cc06e40998516 0x53c10b841b00d2 0x8dc02485bb02a2 0x53c3a2870a829f)) (q (w 0x2cc20d414f835a 0x1c2c327819f01b6 0x104e11b83bf0f46 0x1602144c28904e9) (w 0x191a144c2890f7a 0x15a404d84498afe 0x104c06f82890836 0xe5411b814f01aa)))) (q (q (q (w 0xcfc04c80e901bf 0x69c14583510eb2 0x1cac0f2808d036e 0xa1c0258021002a) (w 0x1694133808b03c6 0x37a04cc1ad036a 0xd9c1af80e9067e 0x26420284070ea2)) (q (w 0x54395808d036e 0x22c0f182870096 0x6b40da85a504ce 0x1b5c3a28260802b) (w 0xf1a045c0cd01aa 0x10141eb8449061e 0xaf414f82690612 0x18542af824b057e))) (q (q (w 0x84395808d034e 0x12fc0f1808b002a 0x184a04cc5a509b6 0x141c071848f0272) (w 0x1124009809b06d6 0x1434180824b00a6 0x12c04680990982 0x37e0f1808b002a)) (q (w 0x1d1432683d7030d 0x15f43b5822f0e16 0x78c04681a70afe 0x14220a7c1b70096) (w 0x37e0db814f01be 0xa7c15e82bf0c69 0xc04202875104d2 0x84395814f0132))))))))) (q (q (q (q (q (q (q (q (w 0x22c06f85090812 0x2660db85a503c6 0xcd419883210a25 0xabc2bd82b3022a) (w 0x8e426f838301ba 0x1054180857f041e 0x10142e985e30832 0xa641ca874f07d2)) (q (w 0x12c395850d067e 0x2640f1808b002a 0x3a206fc5a5036e 0x1a5208ac3650722) (w 0x1abc283827d0716 0xc7c02984730ab6 0x107421f845508fa 0x68a0a7c445099e))) (q (q (w 0x11cc0a7830105c6 0x1dac22c81050812 0x10243ac8355022a 0x540d6809901be) (w 0x6dc19f81e30116 0x2aa04cc04b09f6 0x37e33886670cae 0x6dc0d383a10a11)) (q (w 0x85c10e8648822b 0x169c1e7414f8136 0xafc15e8293062a 0x53c22284a30666) (w 0xf5c286824b063e 0x23408a8301080a 0x13ec04580210e56 0x4b406f876b03c6)))) (q (q (q (w 0xcdc1a080e906b6 0x2641a9835106c2 0x6d40db804b002a 0x169401081e5035a) (w 0x12e3b5824a802b 0x1bc412540998e16 0x52409c40df89f6 0xc04a411580d6)) (q (w 0x137a09cc1b5002a 0x10b4125414f8afe 0x68e12584fa830f 0x177c06e804300d1) (w 0x3a405480470a72 0xc147876b06c2 0x14340bb878880d3 0x78e3b585070a0a))) (q (q (w 0x78c09a85c90da9 0xcfc0f1c445096a 0x6b427d805300d2 0x1a61aa876b036e) (w 0x7f427d87450131 0x444054406980d2 0x7f41fa81eb01b6 0x18bc1a381e28133)) (q (w 0x13ec029835503d6 0x7bc32041e38ed6 0x14c0bd81e303cb 0x1dac06a809909f6) (w 0x26402b80688133 0x1a609c81ad036e 0x19a04cc16f0c81 0x19e0018047808e))))) (q (q (q (q (w 0x5ee29c817b0c81 0x2640bd8057008d 0x13ec29c80dd00a6 0x7bc0ff80e90152) (w 0x6dc03487590d32 0x11e3b58003035a 0x16ac0b681e108b1 0x11c097805d0bb6)) (q (w 0xec35c80e8808f 0xee0d6812f00ba 0x15e0f582a901fd 0x93c067822709c9) (w 0x5bc23a82cf00ce 0x19042228455098a 0x14e406e805703de 0x6b40db80e90152))) (q (q (w 0x13ec02980030272 0xd943ac40538afe 0x1b1c10b405783fe 0x4ac01c82b70ad2) (w 0x15f402b80e900a6 0x6b40db80470076 0x7ac342839a8073 0x6dc07481ff00ae)) (q (w 0x7aa01dc139035a 0x1c542ae80390876 0x6d40db81fd0272 0x68a01cc40101c6) (w 0xe601c854b0802 0x10040fe83d30345 0x104c1f84047836e 0x11c34881510e8a)))) (q (q (q (w 0x8ac07181ad036e 0x146201cc0390802 0x92c28f851b096e 0x18dc01084c106a2) (w 0x124a023c5ad07ae 0xc64125851d0972 0xe1433280470bc6 0x36c2a083f30b5a)) (q (w 0x45c3a2808d0272 0x96c347816f021a 0x7ec2ee808b04ba 0x6dc11780e90202) (w 0x92a023c039035a 0x13ea029c0470a96 0x16d2029c053033a 0x68c0d680e90306))) (q (q (w 0x152c01c8053041e 0xe40d684d3008e 0xe601c80470076 0x2201dc13b0e45) (w 0x127c09a804780fa 0xec07485af0452 0x9c027815e80a7 0x9940e1804d0242)) (q (w 0xc2404a800701b6 0x100c33b83e1045a 0x3cc08687590cf6 0x13ec02980e50222) (w 0x3ac31d83f5019a 0x166401d81e9011a 0x14e0fe80390ee6 0x8bc02bc59d008d)))))) (q (q (q (q (q (w 0x7f40f4863b00a6 0x15c0f440538072 0x68a02bc0390c76 0xec02b822f0a96) (w 0xe40f3859900a6 0x7dc20080e88077 0x1c042a5405783f6 0x5140a5824b0b5a)) (q (w 0xe4375822b0426 0x15c27d80530076 0xc1c30a40398076 0x10a42a280cd0077) (w 0x9c2029c41b0632 0x1c7c0f783d70852 0x15c066859680af 0x106c18c80530e32))) (q (q (w 0x1bfa029c101082e 0x3a40c180ef03f6 0x176120823d00af 0x10a43bd405380a6) (w 0x174418c8545019a 0x1c92033c1f703ce 0x1ec03b81d90822 0x240d781e901b6)) (q (w 0xaac153827880d3 0x59407b80f504ca 0x40407485b300ce 0x36a03bc05300ba) (w 0xe0c2e480370182 0x10641f381d7067e 0x76405b80da806f 0x4ca01bc0370822)))) (q (q (q (w 0xe7c01b81b1067e 0x58403480f700ee 0x62403380f50b42 0x3a42a281f70b66) (w 0xde029805d0202 0x195c20c83d7095d 0xaec18587190522 0x10a401480db056e)) (q (w 0xe641b4871d03de 0x163c0be814b02d2 0x52c07a816900b6 0xdc0be87050eea) (w 0x142c029805d0202 0x17642f484f68053 0xde27d80cd0e36 0xa4285854b0075))) (q (q (w 0xa436c84fb006e 0x113c2b6403789f6 0x8fc1e6403b89be 0xd640fe84bb04c2) (w 0x55c01b405382fa 0x1c4a029c053006f 0x55c194818f0316 0xd5c1e2405b80a6)) (q (w 0x107426d843f097e 0x5bc0c4816106fe 0xcfc014850b0b5a 0x72c0d8872d0e52) (w 0x17040d3877f039a 0x7dc02981eb03d2 0x13041d7876c8053 0x157c3b5850d0a0e))))) (q (q (q (q (w 0xb1432c405d8ed6 0x126a02ec76b00ba 0x14842a182dd063e 0x1760b784ff00ba) (w 0x174319861f0ce9 0x2340fb81570072 0x33401481890316 0x95c01b87c5006e)) (q (w 0xec4397405d83ee 0x9a4026832900b6 0x4fc18480db000e 0x4dc194863d06c6) (w 0xa40728053006e 0x7543ca823b0f36 0x16e0fb805d04b6 0x1761b7855904e9))) (q (q (w 0xd7c18482d702b5 0xd4c1bd805d0c7a 0x1cac010843508d2 0xe404a800705ca) (w 0x7340c5875d01ca 0x62401487550362 0x7dc02d80f705aa 0x9541948036800f)) (q (w 0x98412e879503aa 0x55c0fb8007031e 0x14c02b400780a6 0xe3c0254007800e) (w 0x7f400380e909f6 0xefc00380de8053 0x17b428640298052 0x1c27d824b0846)))) (q (q (q (w 0x118201bc02903fa 0x144075815d0c0e 0x63437984f10e42 0x9041ac816f02a2) (w 0x61c01b876b0a62 0x13ec12583b3019a 0xa40fe8039000e 0xa4369824a8053)) (q (w 0x13d2014c00709f6 0x92c21485330246 0x3340b7819909f6 0xde2a285b3077e) (w 0xdc025c7070495 0xe4014800709f6 0x12e02584fa806f 0xcfc0f3834707dd))) (q (q (w 0x1c441f381cd07da 0x39c11e83bf0082 0xe4003802903ee 0xde00380370096) (w 0x16b43b5823d0f89 0xa601b802903ee 0xfa01bc31f0cb1 0x1d7c33085d10166)) (q (w 0xf7c3264039845e 0x191c2b584428097 0x1c01481a280a7 0xa609c81ea800f) (w 0x8601180210be5 0x115423e85670a0d 0x15e07386e68047 0x7fc014c02903cd))))))) (q (q (q (q (q (q (w 0x159c27d405b81e2 0x19e1df801280bb 0x1dc2034c4250cdd 0x108c0df4077885e) (w 0x11e398804680f7 0xac203ec203071d 0x534119408b81ce 0x2a621083d8812b)) (q (w 0x173a05bc431074d 0x38c03e40c18856 0x33e1b0833c80fb 0xf4206ec4c705f5) (w 0x8bc10a85e305c2 0x3be2eb841881bf 0x140205ec4bd0179 0x1b6419940f1800e))) (q (q (w 0x3fe2e880e881ef 0x4063c281530bfd 0x48e235826d0e6d 0x103c35781410871) (w 0x426128824f0212 0x4be11c874b0df9 0x312099c00709f9 0xf7c30541378626)) (q (w 0x141c14d805c8273 0xd4202ec57f0a02 0x3ce079866b0236 0x150c29f83c90a75) (w 0x114432a80ac8277 0x8a435f413f85ba 0x3a4393870e8283 0xf7c3d441518282)))) (q (q (q (w 0x167c2a7826a82b7 0x58600386d682bb 0x8220b1c05f02c5 0x7b40f58119035a) (w 0x157a08cc007004a 0x1c2bf81610e32 0x5cc08a4165857e 0x5b60e78216822b)) (q (w 0xafc26f857b01ed 0x2f605e855482f7 0x61e27683c909dd 0x85c149809b0c71) (w 0x61c279418f8706 0x13ec2aa84c5097a 0xd042e380990f3e 0x7b42f981ef034e))) (q (q (w 0x3c4003857f03d6 0x144083409982c2 0x5d4003857f08aa 0x3d40c3c4e309f6) (w 0x2660b080f10132 0x52c2c1817b0775 0x18fc11a821302e6 0x7e407485bd0dbe)) (q (w 0x6c00f80150052 0xc003857f0132 0xa200ac05b02c2 0x61c320801f03de) (w 0x6e003857f0bca 0x1e840b581290349 0x6c003805f01ea 0x584078805b002a))))) (q (q (q (q (w 0x17ac31380e8802b 0x171c1a0874b01e6 0x6e001800704ee 0x144069808d020d) (w 0x1154271844f02ea 0x1c2bf84fb09be 0x2660b080f1003f 0x15ec30187030a0d)) (q (w 0x1c2bf84df09c6 0x79438c863b035a 0x5ac0b780070afe 0x5404c805f01ea) (w 0x138a00ac16101e2 0x58c00f405f8ec2 0x560788161002a 0x1b8c166837b04e9))) (q (q (w 0x46c104836d06d2 0x15c4036401f867a 0xedc05580b1016a 0xdec1ba85f70e8e) (w 0x140018007057a 0x86010874b00b2 0xcd4256847d00b9 0x7c01082bf05a2)) (q (w 0xbb40b08719067a 0x1d2c0db81ef0bd6 0x16400280070afe 0xb0c0a1401f802a) (w 0xc6c24786dd016e 0x1854151850b0a0e 0x111425a80f10abe 0x1c640b080070afe)))) (q (q (q (w 0xb1a010c4fb0a06 0x185413782a30636 0x58438c82f90abe 0x140c284814f092a) (w 0x5403080070afe 0x7e00f8021074a 0x53c10e844f02d9 0x1b8c0f34021891e)) (q (w 0x65c34b80e90d06 0xdec0b080210a0e 0x2340b282bd0036 0x3e413b85c70232) (w 0x3c400384fb003e 0x190200dc01500b2 0x5fc07881610882 0x1c2bf816b02de))) (q (q (w 0x16400d80f5030a 0xc9c01f401b802a 0xe5411b8115053e 0xb2c16982bd0736) (w 0x5c19f80590006 0xe6c1f48328803f 0xb4426180488043 0x5c02c801f0042)) (q (w 0x188c3a4874d035a 0x54003874b0052 0x63a00bc01b00b6 0x4ec2a1821d025a) (w 0xcfc0d385670c96 0x115423e814f093a 0x1c2bf8555097a 0xaf200fc4fb036e)))))) (q (q (q (q (q (w 0x9a414f80490032 0xb4416983910986 0x1c0db833f003e 0x58402c800301e2) (w 0x7e407481ef002a 0x6600d805b002e 0x6040a581530425 0x3a400c80230322)) (q (w 0x15fc00b81ef03f2 0x13ec02d80f1000e 0x5e00a801b02c2 0xa41ad81ef0045) (w 0x58400b80f90c56 0x6c07880070afe 0x7e4112401789f6 0x5c07a816b0052))) (q (q (w 0x5600a80590036 0x14da00bc49505f5 0x51a00cc4eb0c06 0x1844176808300fe) (w 0xf6c203401b836e 0x1e2c17f401f86ca 0x8e09882de8043 0xfe3c8865b0065)) (q (w 0x12608b810d06a1 0x16e110863100d1 0x165202ec681042d 0x141a030c31b063a) (w 0x10a4216850b077e 0x1b60f7847e80d3 0x1fe21180690a19 0x20e16d830d0f19)))) (q (q (q (w 0x26c00387630c8d 0xd2c103409980fe 0x26c31240ab8682 0x140c05585b90163) (w 0xb3c25983730672 0xe140908455083a 0x1d4c15286db0a0a 0x1c27e825b0e86)) (q (w 0x2ae0348509045e 0x178c05ac0b301b5 0x62411786b70046 0x5f40c180e90df2) (w 0x26410a40238316 0x334011864d039a 0x60c0be80e90df2 0xab2011c22f0316))) (q (q (w 0x33405540998d3e 0x8e117802304be 0x81c08d82c90779 0x1c06f81d307ca) (w 0x84412d81d10c3a 0x32a055c22f0c12 0x2ac283850b084e 0x96c0e8861d0136)) (q (w 0x13c0038763045e 0x166c0d386188157 0x3340f7804f0156 0x1c117825b04be) (w 0x3a41f380de8157 0x32e302810f0422 0x182406580ab02d5 0x2ae117825b03a2))))) (q (q (q (q (w 0x3a40a083e70ded 0x2ac0c5818302fa 0x1172011c023045e 0x10b41be85290e2e) (w 0x13c30c40ab89f6 0xb2c2c0802b022a 0x142405e80ab01b2 0x1c3b180cd0242)) (q (w 0x32e2168528817b 0x4ac1a480fb0179 0xbfc1eb812d0682 0x11941ff864505e6) (w 0x7bc073814b07e2 0x6f4002859b034e 0x8bc02b814504b6 0x160718023000e))) (q (q (w 0x191a049c0930195 0x26c003876300d2 0x39c17f80cd000a 0x16117800700ae) (w 0x11940a283df0b09 0x16fa02bc22f000e 0x1c12e825f012a 0x1612034c0e7045e)) (q (w 0x1c3228785033e 0x63405a80e3045e 0x1a4011870b0bda 0x25600280570bf2) (w 0x204015804300d5 0xc6412c85810f76 0x2cc06d86f302aa 0x81c1df87850126)))) (q (q (q (w 0x17e404d80e301ce 0x1a4066809503de 0x1402b8213034e 0x542002c007045e) (w 0xab419d81bb06ee 0x8bc00383df0de6 0x1852015c3bf000a 0x1242cd81a70156)) (q (w 0xc2406d82810166 0xc641df84070602 0x44c17980230ec6 0x1c3c0c98121022e) (w 0xbfc066800501d2 0x8bc01580070b6e 0x44c2c9404387d6 0x1402180e90e1e))) (q (q (w 0x15c0e487a880af 0x1e404440578086 0x8040ec406985ea 0x1c3c0c980da80d7) (w 0x2cc034806b01d2 0x15c10a82130042 0x86002822f0086 0xbfc066812100bd)) (q (w 0x13ec11786730b6e 0x1c0118763000e 0x1c3c0c9816f0056 0x14010867301d2) (w 0x1da4300844c8043 0x10f40f781dc8087 0x5e4225825b01da 0x1da402180c902de)))))))) (q (q (q (q (q (q (q (w 0x48421e83928087 0x3b4064815f0896 0xc64228850880af 0x16b42f180df0136) (w 0x22c0e981c90b72 0x8bc003825d0b7e 0x85202fc0210046 0xc6430a40698342)) (q (w 0x16b411780690ba2 0xf9c0d980de80d7 0x1c3b1806a80f3 0x8402f80cd0e32) (w 0x64c036825a80d7 0x8bc0d384fd0086 0x3a42d6805f019a 0x13ec3b1800500d6))) (q (q (w 0x1a400380210046 0x17c066822f0ec6 0x10e00380210b5a 0x3a2034c0070ec5) (w 0x1e1c12d811b0116 0x144271822f0332 0x14117850300ae 0x17c02184fb019a)) (q (w 0x1c27e80690046 0xfcc0e682ac8087 0x10a419a40578e6a 0x12543ce82fc80bf) (w 0x1cd40d381db08d6 0x48c1a740698dde 0x2640d383cb03b6 0x1ae0f78735055a)))) (q (q (q (w 0x76c0d380b10429 0xbf424b82cf08da 0xa941bb834d04da 0x1a403586e10db6) (w 0x96c0f7810f0236 0x1ae003822f0326 0x3a406681a10b71 0xde401c406d8b5a)) (q (w 0x1c2c0328063057a 0x1e4117805700da 0x1ac1b7828301d2 0x4cc06687190ec6) (w 0x8c00280210086 0x16043224039800e 0x1ac06c836f0072 0x4cc06687190ec6))) (q (q (w 0x8c0028021000e 0x26c30740398086 0x105c18c81cd042a 0x3ea031c22f0c8a) (w 0x8c003866106ee 0x16b438c80630342 0x84074807900ae 0x10c1178023000a)) (q (w 0x1c643b1806b0072 0x840218133019a 0xe600280070046 0xe40cc808b04b5) (w 0x1c643b1806b01d2 0x840028023045e 0x3340998043000e 0x1a84028873c8073))))) (q (q (q (q (w 0x33401184fb09c6 0x142401087190072 0x43c034405180f2 0x6541ae825b03de) (w 0x8c117805101d2 0x1c640218133000a 0x1600387630042 0x1d8c2d6845f09c5)) (q (w 0x8400280cd09f6 0x1601c8023000e 0x97c0b786d109f5 0x44c02185ad0cbe) (w 0x5cc1bb808b0242 0x16e401e825f0046 0x1c2df845b0dc6 0x8bc002825d0042))) (q (q (w 0x8603f857e800b 0x5a011c04b0a11 0x15cc284401785b2 0xf619d86928073) (w 0x56a021c07307c5 0xae01580ef040a 0x3342ec808301a9 0x14601084de8097)) (q (w 0x13c02bc02109cd 0xc8c1c484d080c7 0xf4428440658042 0x1ae010825280d3) (w 0xcc2036c0210669 0xf7c28440738042 0x1fe01083f880f3 0xeb2040c02107f5)))) (q (q (q (w 0x841d440838042 0x22e010840a8113 0xcca049c0210755 0x8420640958042) (w 0x2ae1f085088133 0x93a058c1b90a11 0xf0419f40b38042 0x2f60108614816b)) (q (w 0x129a065c02108fd 0x18cc28440d38042 0x37e010849881b3 0x12ba076c0210889) (w 0x8422a40ef8042 0x3d601084da81e7 0x83207cc0210aa9 0x8432340fb8042))) (q (q (w 0x43601081c6820f 0x1422089c6750a11 0x842af41158d66 0x48601083448233) (w 0xf0a091c3c10d59 0x842ad41298042 0x4c63a585088257 0xfc2099c7470a11)) (q (w 0x1d6c284413b8782 0x50e34685088283 0x14220a3c0210885 0x14220a5c0210c86) (w 0x1e14284414f8ede 0x54e19d850882a3 0x13320aac0210cb1 0x84353415b8042)))))) (q (q (q (q (q (w 0x586010849282bf 0x27a0b1c4dd0a11 0x2fc284409f8042 0x5963368508817f) (w 0x16320b5c3c107ed 0x843d9416d8782 0x5ce37e850882df 0x14220bac0210c2d)) (q (w 0x8400741798e4e 0x5ee0108450801f 0x14220bec6cb0a11 0x344284417f87aa) (w 0x606010829a81a3 0xda0c1c021072d 0x8407b40378042 0x14e010805281ef))) (q (q (w 0x2b2023c0470a11 0x40428440ad8042 0x616010864a8203 0x142201dc0210075) (w 0x4bc28441398272 0x4260108108825f 0x142209fc021027d 0x84043415d82ba)) (q (w 0x6e00d8508810f 0x1422010c02100b5 0x10c284403d807a 0xae01585088087) (w 0x2f202dc3d70131 0xff417340998dda 0x1a8423380f4830f 0x31c01886388313)))) (q (q (q (w 0x9ec03084330146 0x23c04886a3017a 0x14424e844f0312 0x6360d380688317) (w 0x39e07382370275 0x5d209dc2dd0159 0x1427f82dd014a 0x24a0bac3190dae)) (q (w 0x1dc0bb8479087e 0x24e1eb818c80ef 0x18422b82dd0021 0x140404385068023) (w 0x2a428640878dae 0x14a054c5050a0e 0x1bc028405383de 0x63607684a280df))) (q (q (w 0x114a0c7c6650995 0x2b4065818907ae 0x1c3407385cc815b 0xfe1c686ef007e) (w 0x39e09a812d0aa5 0x38c0a4816901f9 0x352026c04d0d6a 0x80c13080fd8326)) (q (w 0x151a09ac6d7019a 0x1b423980bd058a 0x1d8a036c0ed0946 0x13fa0a4c08d03d6) (w 0x36e06d822d02de 0xe0402c82b90049 0x183410780b10012 0x39417b80970492))))) (q (q (q (q (w 0x2612d800701c6 0x474004876301b5 0xbc4201832900d2 0x96c130813505d2) (w 0xe8c0ae80070406 0x2603e868901c6 0x36c17b804d004d 0x40c00e80030ec6)) (q (w 0xc24145828d023e 0x4d4344815d0012 0x96c1308157000e 0x1a9428a40038406) (w 0x3b408384cf013a 0x4d406d821d05ee 0x182c1eb87630406 0x80c130825b0006))) (q (q (w 0x13040364003800e 0xc08b81930013 0xe03e8203026a 0x11bc01c81a70415) (w 0x26418480f905d2 0x90c1808367043a 0x5043e1803d0e16 0x4d4001813900f2)) (q (w 0xe03e8203000e 0x13ec20a837702cd 0x54c0b2803d0f52 0x80c0038079017e) (w 0x18c022401d80fa 0x940888008804b 0x39412482f70ec6 0x1f4101813501c6)))) (q (q (q (w 0xc00e84fb0e82 0x8b41e6401d800e 0x1b243a0801d053a 0x41a001c00309f6) (w 0x963b1801d8ac2 0x1c101813505ee 0x1c09a8024804f 0x96c08b8008804b)) (q (w 0x80c09a8025045a 0x1de2004c02700fa 0x9603e80ed0946 0x940c982f70b89) (w 0x4d407180e50012 0x1ea42f740098406 0x2409c80790d12 0xe101807d0006))) (q (q (w 0x2605f80cf0281 0xbbc32982b50901 0x1a241a882730612 0x43c08d80790272) (w 0x4540be40098012 0x94004833c804b 0x21c27d40098272 0xb9c00181ef0dca)) (q (w 0x242fe83770d12 0x141a013c139004a 0x4d4280835500ee 0x54410e83850006) (w 0x59c27d814105de 0x5740bc802702ca 0x17f41bb868905ce 0x9e09c8009004a))))))) (q (q (q (q (q (q (w 0x76c16c81a70071 0x1d8c24880af05f6 0x14042b3847509fa 0x2cc00c40398a0e) (w 0x1c407684750946 0x87412380bb0172 0x1bec1bb8417082a 0x7fc01c84fb0dca)) (q (w 0xa2c146814103de 0x5e40138309050a 0x9400482e702ba 0x4e403c83010d12) (w 0xc09a80e301ca 0x24180853c8013 0x242864019826a 0x9e2bb808a804b))) (q (q (w 0x1924111806505d5 0x4142808507017a 0xe618f860b07ae 0xee407b8385004d) (w 0xc7c01c801f057e 0x6430580ab07ae 0x9409a80030012 0xc7418d83dc8007)) (q (w 0x3243d380c48013 0x284006848a8033 0x41c0378305005a 0x7e16e818900ae) (w 0xb0407c85910219 0xc0218507070e 0xc1c38c82bf04fa 0x1cc04a83010a0a)))) (q (q (q (w 0xc7c07880d7031a 0x164423e8020804b 0x13fc28080f901e6 0xc04003833d0036) (w 0x26c0a5401b8e32 0x168c0a786df043a 0x164423e802109fe 0x3a418f80f901e6)) (q (w 0x1c6418081130006 0x1c00d85010043 0x14c0c2401b863e 0x19ec0888028804f) (w 0x5c427d402983fe 0x1fa01cc06b0302 0x9fc004403d8aae 0x204039807b0382))) (q (q (w 0x111c2a684a300fe 0x31406984d70896 0x3bc04980ca8013 0x4c402381e88087) (w 0xa8c03a40458b46 0x23c34e404784f6 0x31c18e82eb0122 0x113c095811900ae)) (q (w 0x53410b404d80a2 0x26c36f4053828a 0x18e18c80c080b3 0x3ca014c0290739) (w 0x2007c177001e 0x2840834065801a 0x2c006812080d3 0x33412e86d68017))))) (q (q (q (q (w 0x13fc0d3805880d7 0xcac0aa813b02f6 0x5d40954059865e 0x1c6403c80590632) (w 0x161c36b406d87ae 0x42c0444071819a 0x4a425a83390106 0x141420d838501da)) (q (w 0x98c33c82450962 0x4ac190831d09f2 0xc14181830705ba 0xf5c38c807900b2) (w 0x166286806d00e2 0x141c18080670e31 0x13fa02cc50d00b2 0x13f409d813f0352))) (q (q (w 0x1b60d4813a80cf 0x1d8c11c8561026d 0x13fc00286d700ce 0x1c6401484fd00da) (w 0x192033c2dd0602 0x1a4083806f005a 0xcac1758763009a 0xb74033831d065a)) (q (w 0x3a418087190052 0xf5c03c83eb00b2 0x1af2014c50d0e32 0x17420b404d85ba) (w 0x13427f85d70b72 0x5ec028809b093a 0xa430584050a1a 0x194418c83010e32)))) (q (q (q (w 0xc0438c850d0052 0x194418c8154809b 0x1c64180850d0052 0x17c4011405989fe) (w 0x5fc1df84c904be 0x8e30580cd0dae 0x1760fc86810265 0xac2dc82e10285)) (q (w 0xae2eb841700ba 0x134015802300b1 0xc04202860b0ca2 0x8e38c850d0052) (w 0x30c00f800b052d 0xd405084e10002 0xa841758595091a 0xc0c00386d70906))) (q (q (w 0x5ec16e8311060a 0x8c028844f063e 0x87402d84888003 0x13fc0d382150436) (w 0x13f43b180a5015a 0x3b404d84cf0002 0xc7c38c830102f6 0x6a000c2dd0046)) (q (w 0x1c2808021004a 0x6e2dc82308017 0x4b405480190389 0xeec27d84ab03be) (w 0x15a437481a7042e 0x4f436f823500a6 0x11b415f801b01d2 0x120c04d804f089e)))))) (q (q (q (q (q (w 0x7402b805101e6 0x2c27e8763020e 0x1024180803709fe 0x40018023063e) (w 0x12c38c40018e32 0x2f2000c0010dae 0xc6406e400b80c6 0xe0200cc2dd02c2)) (q (w 0xb4402483b50336 0x11dc15a82b70566 0x15d200dc03f071a 0x6c23b80b50566) (w 0x8e40b9401b871a 0x14400b8042803b 0x8e400a818e802f 0x31428b809b09fe))) (q (q (w 0x1a843d58497059e 0x57c27c850b0032 0x5400e40198002 0x76c1eb803c803b) (w 0x15e410b81a702c6 0x13f429280090136 0x5bc27f8239003a 0x13e4280850b0032)) (q (w 0x1eaa004c00102be 0xe410e81ef008a 0x13fc21986b10212 0xbf405180a1001a) (w 0x107c06280c90a2e 0x11f416784910b22 0x58425684a3094a 0x24286831f00f6)))) (q (q (q (w 0x26280850b0002 0x3c21b80e1091d 0x5b402084fb0a0e 0xc6433c80ff02d6) (w 0x29404f80df09f2 0x3e16e800109fe 0x1a1431080e70431 0x3c0918015036a)) (q (w 0x7d40f9814903d2 0x23c046850b03de 0xc943c1400f8ec6 0xafc16484f90aa2) (w 0xe3427f8477013e 0x3c05b85070036 0x1404285800105ba 0xbc0ac8126801f))) (q (q (w 0x3ec231824d043e 0x29407981470076 0x3ac0d385a309fe 0x7d40f9814903d2) (w 0x1d8c046850b03de 0x2ca00ac091011e 0xcc256821d08fa 0x11dc15f82cd00be)) (q (w 0x5405b8507071a 0xdc42858001001e 0x35c004853d0a02 0x5ba004c5010002) (w 0x1427f80070ec6 0x62400b40058012 0x176406a80a703de 0x142c00080050ec6))))) (q (q (w 0x16004800709fa 0x1c00087630311 0x15200ac009001f 0x1ac13082f70476) (w 0x7bc00b4019819a 0x5423980d50032 0x14343b1815b09f2 0x2400384fd000a)) (w 0x2c50b0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,89),(1,16711491698),(2,2031851),(3,1581239),(5,9334597485234819104800),(7,1581171),(8,12618090916455815774280),(9,1139547611097399488),(11,4464625524577501896726),(19,6751801097942783492122),(21,626472924513679936069746098290),(35,28110587830386968389304326),(37,16711688225),(40,428),(43,2147663886),(48,26039001160),(60,139104933027954),(66,116010826260627),(94,6174736416),(104,115461405974642),(108,1121511768218574962),(121,432),(122,420),(124,416),(125,32438948806682),(126,106114751733793),(128,1139547609687761010),(131,2147696662),(137,1121515066753458290),(140,5906235424),(151,9334894775594703364210),(170,6174498848),(193,5906153494),(195,76473745654670720235151568),(196,7718240278),(197,544998782736588832),(213,34456378341592113233592338),(330,190222692925451),(359,3547423),(380,188024206590022),(537,213856219643910),(540,213308745809960),(551,3514655),(563,3449175),(569,8389328928),(586,3514711),(651,157234122457110),(670,16912154656),(709,188022394601527),(723,3416411),(781,235852962398278),(861,14564352146),(864,3506241),(875,1572897),(945,1490967),(980,136905574031544),(981,136351656190009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2048711,get4 s2048711 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2048711 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x35c360818b0c35 0x26280850b0002 0x10e407d81250865 0x23c048821f0356) (w 0x13fc0528517004e 0x113c19084f9025e 0x7c43d581f503e6 0x2c36080bd03de)) (q (w 0x24282850b0002 0x16002850101ae 0x14286800108e5 0x2600780058dae) (w 0x12542c5830f0179 0x13f40008051020e 0x2e00280070ec6 0x53406880fd01d1))) (q (q (w 0x162c130825d05b2 0x14400b849503de 0x2427e850b0002 0x1c3b1800b019a) (w 0x11c08c4005800a 0x15c016800d017a 0x14424a82fb020e 0x21435d40098306)) (q (w 0x1408980d903f2 0xbe413d80108017 0x14405e8119092a 0x361a186d70002) (w 0x141403082950865 0x4c17c818704de 0x169c2338319057e 0x46404780910a1a)))) (q (q (q (w 0x11cc07c80f5017a 0xb7436b80050312 0x3600685030002 0x28c18b8031018d) (w 0xb3c16180610866 0x46404780910b4e 0x62407c80f3017a 0x416e800d0a0e)) (q (w 0x55427f400d8dae 0x40418c87a90056 0x3400186d700f2 0x1b5c000853d000a) (w 0x1b5c004400f81d2 0x3400587630002 0x140068003001e 0x1c3b180088007))) (w 0x400180050096 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h31 h39 h55 h59 h61 h76 h79 h95 h111 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u103 := (R (R (R Z3928 u12 12) u39 39) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have good : Claims4 f s2048711 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1433,(R (R Z3118 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),Z3632,(R u65 Z449 65)⟩,⟨(R Z967 u81 81),Z2223,(R (R Z3925 u12 12) u76 76),(R Z967 u81 81)⟩,⟨Z1212,(R (R Z2750 u119 119) u125 125),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z129 65),Z1504,(R u63 Z3266 63),(R u65 Z129 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1906 34),Z3756,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1023,(R u48 (R u45 Z2333 45) 48),Z4033,Z1023⟩,⟨Z1232,(R Z2804 u114 114),Z1232,Z1232⟩⟩,⟨⟨(R u65 Z239 65),Z1541,Z3337,(R u65 Z239 65)⟩,⟨Z722,(R u48 Z2025 48),Z3840,Z722⟩,⟨(R u18 Z1089 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4160,(R u18 Z1089 18)⟩,⟨(R u18 Z1297 18),Z2912,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z353,(R (R Z1657 u95 95) u128 128),Z3542,Z353⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3886,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,Z2682,Z1156,Z1156⟩,⟨Z1369,Z2994,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1446 u76 76),Z3177,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z507 u66 66) u76 76),(R u98 Z1838 98),Z3642,(R (R Z507 u66 66) u76 76)⟩,⟨(R u18 Z981 18),(R (R (R Z2271 u76 76) u107 107) u112 112),(R (R Z3937 u12 12) u76 76),(R u18 Z981 18)⟩,⟨Z1216,Z2767,Z1216,Z1216⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1527,(R u63 (R u48 Z3270 48) 63),(R (R Z188 u66 66) u76 76)⟩,⟨Z652,(R u98 Z1942 98),Z3762,Z652⟩,⟨Z1051,(R (R Z2377 u109 109) u112 112),Z4046,Z1051⟩,⟨Z1248,(R Z2880 u55 55),Z1248,Z1248⟩⟩,⟨⟨Z287,Z1551,Z3462,Z287⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u103 Z2040 103),Z3860,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1108 82),(R (R Z2641 u119 119) u123 123),Z4166,(R u82 Z1108 82)⟩,⟨(R u82 Z1316 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z401,(R u98 Z1739 98),Z3575,Z401⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z3902,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2695 u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3003,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1490,Z3220,(R u1 Z103 1)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1850,Z3716,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u82 Z1000 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3946,(R u82 Z1000 82)⟩,⟨Z1224,Z2783,Z1224,Z1224⟩⟩,⟨⟨(R u1 Z207 1),Z1532,(R u63 (R u48 Z3274 48) 63),(R u1 Z207 1)⟩,⟨Z700,Z1955,Z3799,Z700⟩,⟨Z1064,(R u48 (R Z2458 u47 47) 48),Z4061,Z1064⟩,⟨Z1265,Z2897,Z1265,Z1265⟩⟩,⟨⟨(R u15 Z308 15),(R Z1630 u31 31),Z3467,(R u15 Z308 15)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u103 Z2047 103),Z3874,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1115 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u82 Z1328 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z405,(R (R Z1769 u33 33) u39 39),Z3596,Z405⟩,⟨Z951,(R u98 Z2157 98),Z3914,Z951⟩,⟨Z1184,Z2700,Z1184,Z1184⟩,⟨Z1401,(R Z3013 u114 114),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1498 u125 125),(R (R Z3226 u125 125) u128 128),(R u65 Z118 65)⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u103 Z1881 103),Z3733,(R (R (R Z563 u76 76) u79 79) u107 107)⟩,⟨(R u82 Z1010 82),Z2329,Z4028,(R u82 Z1010 82)⟩,⟨Z1228,Z2794,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z231 65),Z1536,Z3327,(R u65 Z231 65)⟩,⟨Z713,(R u111 (R u103 Z1995 103) 111),Z3829,Z713⟩,⟨(R Z1072 u81 81),Z2499,Z4153,(R Z1072 u81 81)⟩,⟨Z1280,(R (R Z2907 u119 119) u128 128),Z1280,Z1280⟩⟩,⟨⟨(R u103 Z333 103),Z1649,Z3496,(R u103 Z333 103)⟩,⟨Z817,Z2064,Z3882,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2671 u50 50),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1337,Z2966,Z1337,Z1337⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1796 u97 97) u107 107),Z3617,(R u65 Z437 65)⟩,⟨Z963,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3918 u12 12) u76 76),Z963⟩,⟨Z1192,Z2736,Z1192,Z1192⟩,⟨Z1424,(R Z3094 u59 59),Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1438,(R (R Z3119 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),Z3635,(R u65 Z450 65)⟩,⟨(R Z969 u81 81),(R u48 (R u43 Z2224 43) 48),(R (R Z3934 u12 12) u76 76),(R Z969 u81 81)⟩,⟨Z1213,(R (R Z2752 u119 119) u125 125),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z130 65),Z1513,(R u63 (R u48 Z3267 48) 63),(R u65 Z130 65)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1916 34),Z3758,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1038,(R u45 Z2337 45),Z4034,Z1038⟩,⟨Z1233,(R Z2805 u114 114),Z1233,Z1233⟩⟩,⟨⟨Z244,Z1542,Z3339,Z244⟩,⟨(R u15 Z735 15),(R u48 Z2028 48),Z3848,(R u15 Z735 15)⟩,⟨(R u18 Z1094 18),Z2594,Z4162,(R u18 Z1094 18)⟩,⟨(R u18 Z1299 18),(R (R Z2933 u59 59) u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z387,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3543,Z387⟩,⟨(R u82 Z906 82),Z2117,(R (R Z3895 u12 12) u76 76),(R u82 Z906 82)⟩,⟨Z1158,Z2690,Z1158,Z1158⟩,⟨Z1370,Z2995,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1470 u31 31) u61 61),(R Z3198 u61 61),(R u1 Z100 1)⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1839 98),Z3651,(R (R Z509 u66 66) u76 76)⟩,⟨(R u18 Z983 18),(R (R (R Z2272 u76 76) u107 107) u112 112),(R (R Z3938 u12 12) u76 76),(R u18 Z983 18)⟩,⟨Z1217,Z2768,Z1217,Z1217⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1528,(R u63 Z3271 63),(R (R Z191 u66 66) u76 76)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1943 98),Z3763,(R (R Z666 u79 79) u109 109)⟩,⟨Z1057,(R u48 Z2446 48),Z4050,Z1057⟩,⟨(R Z1259 u17 17),(R Z2881 u55 55),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R Z296 u66 66),Z1606,Z3463,(R Z296 u66 66)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u103 Z2041 103),Z3861,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R (R Z2642 u119 119) u123 123),Z4167,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),Z2947,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z402,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3578,Z402⟩,⟨Z917,(R u98 Z2148 98),Z3903,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2696 u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3004,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1495 u95 95) u125 125),Z3221,(R u65 Z115 65)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1852,Z3719,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u82 Z1007 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3957,(R u82 Z1007 82)⟩,⟨Z1225,Z2787,Z1225,Z1225⟩⟩,⟨⟨(R u1 Z211 1),Z1533,Z3317,(R u1 Z211 1)⟩,⟨Z701,(R u111 (R u103 Z1986 103) 111),Z3806,Z701⟩,⟨Z1065,(R u48 (R Z2459 u47 47) 48),Z4063,Z1065⟩,⟨Z1268,Z2898,Z1268,Z1268⟩⟩,⟨⟨(R u15 Z314 15),(R Z1631 u31 31),Z3488,(R u15 Z314 15)⟩,⟨(R u15 Z785 15),Z2053,Z3875,(R u15 Z785 15)⟩,⟨(R u82 Z1120 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u82 Z1329 82),(R Z2962 u123 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u103 Z1778 103),Z3613,(R u1 Z417 1)⟩,⟨Z952,(R u98 Z2160 98),Z3915,Z952⟩,⟨Z1187,(R (R Z2722 u55 55) u61 61),Z1187,Z1187⟩,⟨Z1407,(R Z3015 u114 114),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R u65 Z125 65)⟩,⟨Z618,(R u103 Z1882 103),Z3735,Z618⟩,⟨(R u82 Z1011 82),(R u48 (R u45 Z2330 45) 48),Z4030,(R u82 Z1011 82)⟩,⟨Z1229,Z2795,Z1229,Z1229⟩⟩,⟨⟨(R u65 Z232 65),Z1538,Z3328,(R u65 Z232 65)⟩,⟨Z717,(R u111 (R u103 Z2002 103) 111),Z3830,Z717⟩,⟨(R Z1074 u81 81),Z2525,Z4154,(R Z1074 u81 81)⟩,⟨(R Z1282 u81 81),(R (R Z2909 u119 119) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1654 u95 95) u128 128),Z3521,(R u103 Z336 103)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u45 (R u43 Z2065 43) 45),Z3883,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2678,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2989 u50 50),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1800 34),Z3618,(R u65 Z443 65)⟩,⟨(R Z964 u81 81),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3922 u12 12) u76 76),(R Z964 u81 81)⟩,⟨Z1202,Z2745,Z1202,Z1202⟩,⟨Z1425,(R Z3096 u59 59),Z1425,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1441 u76 76),(R (R Z3120 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1836 98),Z3639,(R u65 Z452 65)⟩,⟨Z970,(R u48 (R u43 Z2228 43) 48),(R (R Z3935 u12 12) u76 76),Z970⟩,⟨Z1214,Z2753,Z1214,Z1214⟩⟩,⟨⟨Z139,Z1515,(R u63 Z3268 63),Z139⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1936 98),Z3759,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1043,Z2374,Z4035,Z1043⟩,⟨Z1234,Z2859,Z1234,Z1234⟩⟩,⟨⟨Z275,Z1546,Z3341,Z275⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u48 Z2031 48),Z3854,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R (R Z2620 u55 55) u59 59),Z4163,(R u82 Z1103 82)⟩,⟨(R u18 Z1303 18),(R (R Z2934 u59 59) u61 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z399,(R u98 Z1735 98),Z3553,Z399⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3896,(R u82 Z907 82)⟩,⟨Z1161,Z2691,Z1161,Z1161⟩,⟨Z1381,Z2997,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1473 u31 31) u61 61),(R Z3200 u61 61),(R u1 Z101 1)⟩,⟨Z512,(R u98 Z1840 98),Z3661,Z512⟩,⟨(R u82 Z997 82),(R (R (R Z2274 u76 76) u107 107) u112 112),(R (R Z3939 u12 12) u76 76),(R u82 Z997 82)⟩,⟨Z1222,Z2781,Z1222,Z1222⟩⟩,⟨⟨(R u1 Z205 1),Z1529,(R u63 (R u48 Z3272 48) 63),(R u1 Z205 1)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1948 98),Z3764,(R (R Z667 u79 79) u109 109)⟩,⟨Z1058,(R u48 Z2448 48),Z4059,Z1058⟩,⟨Z1262,(R Z2883 u55 55),Z1262,Z1262⟩⟩,⟨⟨(R Z298 u66 66),Z1617,Z3464,(R Z298 u66 66)⟩,⟨Z777,(R u103 Z2043 103),Z3866,Z777⟩,⟨(R u82 Z1113 82),(R Z2643 u119 119),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z403,Z1746,Z3579,Z403⟩,⟨Z935,(R u98 Z2151 98),Z3912,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2697 u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3010,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R u65 Z116 65)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u45 Z1872 45),Z3722,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R u82 Z1008 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3960,(R u82 Z1008 82)⟩,⟨Z1226,Z2788,Z1226,Z1226⟩⟩,⟨⟨(R u1 Z212 1),Z1534,Z3318,(R u1 Z212 1)⟩,⟨Z705,(R u111 (R u103 Z1989 103) 111),Z3826,Z705⟩,⟨Z1069,(R u48 (R Z2460 u47 47) 48),Z4074,Z1069⟩,⟨Z1273,Z2901,Z1273,Z1273⟩⟩,⟨⟨(R u15 Z317 15),Z1643,Z3491,(R u15 Z317 15)⟩,⟨(R u48 (R u15 Z786 15) 48),Z2056,Z3880,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1121 82),Z2647,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u82 Z1332 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u103 Z1779 103),Z3614,(R u1 Z424 1)⟩,⟨Z960,(R u98 Z2161 98),Z3916,Z960⟩,⟨Z1190,Z2732,Z1190,Z1190⟩,⟨Z1412,(R Z3016 u114 114),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1500,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z126 65)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u103 Z1894 103),Z3739,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z1012 82),(R u48 (R u45 Z2331 45) 48),Z4031,(R u82 Z1012 82)⟩,⟨Z1230,Z2799,Z1230,Z1230⟩⟩,⟨⟨(R u65 Z237 65),Z1539,Z3333,(R u65 Z237 65)⟩,⟨Z718,(R (R u103 Z2007 103) u119 119),Z3835,Z718⟩,⟨Z1076,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4157,Z1076⟩,⟨(R Z1285 u81 81),(R (R Z2910 u119 119) u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1655 u95 95) u128 128),Z3539,(R u103 Z342 103)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u45 (R u43 Z2076 43) 45),Z3884,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2680,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2990 u50 50),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1810 34),Z3619,(R u65 Z446 65)⟩,⟨(R Z965 u81 81),(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R Z3923 u12 12) u76 76),(R Z965 u81 81)⟩,⟨Z1210,(R (R Z2747 u119 119) u125 125),Z1210,Z1210⟩,⟨Z1427,Z3111,Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1444 u76 76),(R (R Z3122 u123 123) u128 128),(R u65 Z28 65)⟩,⟨Z455,(R u98 Z1837 98),Z3641,Z455⟩,⟨(R u18 Z972 18),(R u48 (R u43 Z2229 43) 48),(R (R Z3936 u12 12) u76 76),(R u18 Z972 18)⟩,⟨Z1215,Z2755,Z1215,Z1215⟩⟩,⟨⟨Z186,Z1516,(R u63 Z3269 63),Z186⟩,⟨Z650,(R u98 Z1937 98),Z3760,Z650⟩,⟨(R Z1046 u17 17),Z2375,Z4045,(R Z1046 u17 17)⟩,⟨Z1235,Z2878,Z1235,Z1235⟩⟩,⟨⟨Z276,Z1547,Z3460,Z276⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z2034 u39 39),Z3858,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2624,Z4164,(R u82 Z1107 82)⟩,⟨(R u18 Z1306 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z400,(R u98 Z1736 98),Z3572,Z400⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3900,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2693,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2998,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1478,(R Z3201 u61 61),(R u1 Z102 1)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1841 98),Z3691,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u82 Z998 82),(R u45 Z2283 45),Z3945,(R u82 Z998 82)⟩,⟨Z1223,Z2782,Z1223,Z1223⟩⟩,⟨⟨(R u1 Z206 1),Z1530,(R u63 Z3273 63),(R u1 Z206 1)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1950 98),Z3789,(R (R Z668 u79 79) u109 109)⟩,⟨Z1063,(R u48 Z2453 48),Z4060,Z1063⟩,⟨Z1264,(R Z2884 u55 55),Z1264,Z1264⟩⟩,⟨⟨Z300,(R Z1629 u31 31),Z3465,Z300⟩,⟨(R u15 Z779 15),(R u103 Z2044 103),Z3873,(R u15 Z779 15)⟩,⟨(R u82 Z1114 82),(R Z2644 u123 123),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u82 Z1325 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z404,(R u43 Z1754 43),Z3591,Z404⟩,⟨Z948,(R u98 Z2154 98),Z3913,Z948⟩,⟨Z1182,(R Z2699 u114 114),Z1182,Z1182⟩,⟨Z1394,(R Z3012 u114 114),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R u65 Z117 65)⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R (R Z1875 u33 33) u39 39),Z3724,(R (R (R Z561 u76 76) u79 79) u107 107)⟩,⟨(R u82 Z1009 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z4019,(R u82 Z1009 82)⟩,⟨Z1227,Z2793,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z227 65),Z1535,Z3325,(R u65 Z227 65)⟩,⟨Z710,(R u111 (R u103 Z1993 103) 111),Z3828,Z710⟩,⟨(R Z1070 u81 81),Z2488,Z4075,(R Z1070 u81 81)⟩,⟨Z1274,(R (R Z2906 u119 119) u128 128),Z1274,Z1274⟩⟩,⟨⟨(R u103 Z330 103),Z1646,Z3495,(R u103 Z330 103)⟩,⟨(R u48 (R u15 Z787 15) 48),(R Z2063 u112 112),Z3881,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1129,Z2652,Z1129,Z1129⟩,⟨(R u82 Z1334 82),Z2965,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u103 Z1791 103),Z3616,(R u65 Z434 65)⟩,⟨Z961,(R u43 Z2174 43),Z3917,Z961⟩,⟨Z1191,Z2733,Z1191,Z1191⟩,⟨Z1421,(R Z3092 u59 59),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1502,(R u63 Z3265 63),(R u65 Z128 65)⟩,⟨(R u45 Z628 45),(R (R Z1903 u97 97) u109 109),Z3741,(R u45 Z628 45)⟩,⟨Z1021,(R u48 (R u45 Z2332 45) 48),Z4032,Z1021⟩,⟨Z1231,(R Z2802 u114 114),Z1231,Z1231⟩⟩,⟨⟨(R u65 Z238 65),Z1540,Z3335,(R u65 Z238 65)⟩,⟨Z721,Z2011,Z3837,Z721⟩,⟨(R u18 Z1081 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4158,(R u18 Z1081 18)⟩,⟨(R Z1286 u81 81),(R Z2911 u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1656 u95 95) u128 128),Z3540,(R u103 Z345 103)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u45 (R u43 Z2077 43) 45),Z3885,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2681,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2992,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1811 34),Z3620,(R u65 Z447 65)⟩,⟨(R Z966 u81 81),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3924 u12 12) u76 76),(R Z966 u81 81)⟩,⟨Z1211,(R (R Z2748 u119 119) u125 125),Z1211,Z1211⟩,⟨Z1429,Z3112,Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
