import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573021 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443220149) (lf 121510733389981) (lf 3342691)) (node (lf 7674638247921714299016) (lf 1548449) (lf 15906726091) (lf 102264782405656)) (node (lf 121506840682651) (lf 15906513101) (lf 68727597867061) (lf 136354072559706)) (node (lf 15906218155) (lf 14832803989) (lf 3195173) (lf 15906218155))) (node (node (lf 11208417415) (lf 2039989) (lf 6241853521) (lf 3441009)) (node (lf 29139004497941) (lf 12027736550504451858438) (lf 139104127639757) (lf 138548935098396)) (node (lf 88521156264080) (lf 13893198023) (lf 1693423836756607064) (lf 138555109113976)) (node (lf 11879702699) (lf 5973401685) (lf 3473719) (lf 11879702699))) (node (node (lf 10403045515) (lf 103366643826858) (lf 1892455) (lf 3424633)) (node (lf 10330573015638421454868) (lf 14564270279) (lf 1892527) (lf 126455514972206)) (node (lf 1035927981531660455) (lf 132505178579089) (lf 139104597409980) (lf 1035927981531660455)) (node (lf 132503030833297) (lf 136903762043033) (lf 3211591) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 16980091067) (lf 13282196222757367775272) (lf 3506559)) (node (lf 102814874558603) (lf 120410416455883) (lf 1666395641519685682) (lf 133053390143546)) (node (lf 58827831894059) (lf 133605092909203) (lf 3187075) (lf 58827831894059)) (node (lf 102816619585683) (lf 1810525) (lf 3539287) (lf 102816619585683)))) (node (node (node (lf 9799024774) (lf 1396149973036613654) (lf 1135028616763703500) (lf 3457383)) (node (lf 5570224147) (lf 696397) (lf 15772442795) (lf 128653061865496)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 139104664576213) (lf 133056342933606)) (node (lf 12684992653) (lf 12617996333166656897046) (lf 3326247) (lf 12684992653))) (node (node (lf 13745036271623) (lf 16711491737) (lf 12986931216839938277408) (lf 3539313)) (node (lf 954862087519248530) (lf 127007083520135) (lf 139104396091565) (lf 1687630)) (node (lf 1482925) (lf 5436465225) (lf 136905574121688) (lf 1482925)) (node (lf 62125695688749) (lf 66526426882073) (lf 3473723) (lf 62125695688749))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 1612345298024710182) (lf 3539321)) (node (lf 14563877013) (lf 15638077641) (lf 62129722695761) (lf 113261912113206)) (node (lf 3288670247) (lf 47834460741651) (lf 1139544861982818492) (lf 3288670247)) (node (lf 16174686353) (lf 1794139) (lf 3244363) (lf 16174686353))) (node (node (lf 96216999387275) (lf 139100906021037) (lf 136905372803273) (lf 1179664)) (node (lf 120409073868939) (lf 120410416439435) (lf 134706483585203) (lf 119860592590926)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 3449251) (lf 102816082665643)) (node (lf 837769598330101906) (lf 6241869853) (lf 3539291) (lf 837769598330101906)))) (node (node (node (lf 2617434119) (lf 100617260679318) (lf 1135028616360984732) (lf 3441003)) (node (lf 12013707411) (lf 1745101) (lf 68727060930667) (lf 138548666662936)) (node (lf 18143888220177) (lf 43435743043599) (lf 1135043461982863540) (lf 133056611369066)) (node (lf 1433647) (lf 119311441748119) (lf 3440943) (lf 1433647))) (node (node (lf 900812294652502150) (lf 11584834534455804051498) (lf 12987084339227268874272) (lf 3473779)) (node (lf 47832446984199) (lf 1035941177416278150) (lf 1974507) (lf 1917034)) (node (lf 56628003282983) (lf 7583965261) (lf 68727329235005) (lf 56628003282983)) (node (lf 62125695639569) (lf 8120901705) (lf 3350935) (lf 62125695639569))) (node (node (lf 95118293049483) (lf 68723570860077) (lf 1908841) (lf 3391869)) (node (lf 1269787) (lf 8560262142083443769480) (lf 13577380161132188991536) (lf 136351656640566)) (node (lf 1450153) (lf 12470404365078758055954) (lf 210015311609918) (lf 1450153)) (node (lf 63225475784723) (lf 121510733439179) (lf 3457359) (lf 63225475784723))) (node (node (lf 113811198713999) (lf 12684992669) (lf 1925227) (lf 119856431841296)) (node (lf 981886983818403978) (lf 6241755211) (lf 134156727763122) (lf 138552290541646)) (node (lf 129205167055019) (lf 7852499029) (lf 3383707) (lf 129205167055019)) (node (lf 7852236853) (lf 6241755165) (lf 3408225) (lf 7852236853)))) (node (node (node (lf 13355786375) (lf 1499289) (lf 6376087639) (lf 3244397)) (node (lf 12013756563) (lf 47834057990151) (lf 68727060930637) (lf 119857237147676)) (node (lf 88521223381137) (lf 12322848423038629232654) (lf 2039929) (lf 136355548954736)) (node (lf 11142112670088899674150) (lf 972895731106496662) (lf 3211569) (lf 11142112670088899674150))) (node (node (lf 5033287691) (lf 103916399648939) (lf 133606435250403) (lf 3342709)) (node (lf 118209782145159) (lf 7047028807) (lf 1925351) (lf 2064508)) (node (lf 56628540137479) (lf 132505178595533) (lf 14020102025498287898684) (lf 56628540137479)) (node (lf 11879702673) (lf 136903762043093) (lf 3227973) (lf 11879702673))) (node (node (lf 918828892453707914) (lf 11658617006051033448476) (lf 66527500755017) (lf 3383707)) (node (lf 50031738707987) (lf 50033081278475) (lf 1990771) (lf 119859250413626)) (node (lf 1400875) (lf 133605092925651) (lf 8658034801) (lf 1400875)) (node (lf 63225878437907) (lf 120960977617098) (lf 3359063) (lf 63225878437907))) (node (node (lf 44533509398543) (lf 139100905906333) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 51129505521691) (lf 14832738507) (lf 66528306159701) (lf 138552827412566)) (node (lf 4094042157) (lf 14295916693) (lf 3490067) (lf 4094042157)) (node (lf 16443154611) (lf 105181121517887267174711324) (lf 3514795) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 139103053766813) (lf 3359079)) (node (lf 7674638256168252850316) (lf 1450145) (lf 15906726059) (lf 113259898847256)) (node (lf 121508719730843) (lf 15906611405) (lf 13724918087124272185396) (lf 138553095848026)) (node (lf 12685025453) (lf 1761367) (lf 3227941) (lf 12685025453))) (node (node (lf 13355901063) (lf 1384601) (lf 6241853473) (lf 3457393)) (node (lf 86321931657363) (lf 118211393167559) (lf 139104127639725) (lf 1425454)) (node (lf 160532187676712) (lf 936862535504150670) (lf 1693423836756508760) (lf 160532187676712)) (node (lf 792729753094504590) (lf 5973401673) (lf 3506487) (lf 792729753094504590))) (node (node (lf 11476885643) (lf 103366643826842) (lf 1612345848116297798) (lf 3449251)) (node (lf 10330573015638421454856) (lf 15638012103) (lf 1695919) (lf 131953073193006)) (node (lf 1035923583082487942) (lf 132505178546321) (lf 139104597278908) (lf 1035923583082487942)) (node (lf 11879653521) (lf 136903761928345) (lf 3342663) (lf 11879653521))) (node (node (lf 43433863536651) (lf 103916399665309) (lf 13282196226605859799080) (lf 3539327)) (node (lf 120407060603019) (lf 129207314784459) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 58827026554891) (lf 133605361344659) (lf 3227907) (lf 58827026554891)) (node (lf 133603213631667) (lf 6241869909) (lf 3359067) (lf 133603213631667)))) (node (node (node (lf 1543626759) (lf 11437260579116744491030) (lf 995415378645057692) (lf 3342697)) (node (lf 5570256915) (lf 178126521466952) (lf 15772246187) (lf 131951596797976)) (node (lf 8117414155484147122316) (lf 1695823) (lf 139104664576181) (lf 136354877866086)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 3162411) (lf 15906349229))) (node (node (lf 110510650499207) (lf 1116992775226982552) (lf 12987084340327049003040) (lf 3359091)) (node (lf 1237015) (lf 127008023109831) (lf 139104127393965) (lf 1753174)) (node (lf 12081004712) (lf 7583965263) (lf 2072701) (lf 12081004712)) (node (lf 26941189333009) (lf 8120901717) (lf 3506491) (lf 26941189333009))) (node (node (lf 1155085) (lf 33539064504349) (lf 128108608643271) (lf 3187075)) (node (lf 14563942553) (lf 15638143177) (lf 62129722695729) (lf 119858981978166)) (node (lf 7046832169) (lf 63227623530515) (lf 1056863) (lf 7046832169)) (node (lf 1466419) (lf 12765570287955625001034) (lf 3342667) (lf 1466419))) (node (node (lf 113809185431691) (lf 139100906021021) (lf 136904835670185) (lf 100065222246416)) (node (lf 837755303000948874) (lf 129207314768011) (lf 133605898215603) (lf 126457662455886)) (node (lf 102815948431499) (lf 5973385299) (lf 3482023) (lf 102815948431499)) (node (lf 1089971177462849682) (lf 68725718605853) (lf 3244381) (lf 1089971177462849682)))) (node (node (node (lf 4765048839) (lf 1499317) (lf 778331) (lf 3457387)) (node (lf 10403111059) (lf 14228750536) (lf 62129722712141) (lf 1277980)) (node (lf 2214830105) (lf 12322848423588720623686) (lf 1117027414004367540) (lf 136355146301546)) (node (lf 34637904994347) (lf 118761685926086) (lf 3457327) (lf 34637904994347))) (node (node (lf 900812294652559497) (lf 11584834534455804051482) (lf 1859683) (lf 3506547)) (node (lf 118207768879251) (lf 1035945575462789254) (lf 1974503) (lf 1966192)) (node (lf 56628540153895) (lf 62127843418129) (lf 14020102025498824900700) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 5973286937) (lf 3547567) (lf 11215841098488869093392))) (node (node (lf 95118293082253) (lf 68723570860061) (lf 66528037642343) (lf 3416479)) (node (lf 32437539397651) (lf 1663051) (lf 13577380161132188794928) (lf 138550679928886)) (node (lf 1384585) (lf 12470512451469814947858) (lf 8658067577) (lf 1384585)) (node (lf 32439284424723) (lf 121510733439131) (lf 3490127) (lf 32439284424723))) (node (node (lf 113811198697611) (lf 16980091053) (lf 59930565173291) (lf 126453501706256)) (node (lf 981886983751221386) (lf 7315497035) (lf 133605831098546) (lf 126458199326806)) (node (lf 129205167022219) (lf 14564368595) (lf 3244303) (lf 129205167022219)) (node (lf 1482931) (lf 8389369885) (lf 3440993) (lf 1482931)))) (node (node (node (lf 10134610055) (lf 2039991) (lf 6376087631) (lf 3342701)) (node (lf 14161240211) (lf 56630151012359) (lf 68727060930605) (lf 126454307012636)) (node (lf 10805813401) (lf 114912858300615) (lf 66528306077785) (lf 138554572243056)) (node (lf 11142112670088899674126) (lf 118761685827734) (lf 3359031) (lf 11142112670088899674126))) (node (node (lf 5033517067) (lf 103916399648923) (lf 15705358563) (lf 3252619)) (node (lf 819738705199775878) (lf 5973352521) (lf 1925327) (lf 102266258800686)) (node (lf 10847144907794660253702) (lf 114912858316945) (lf 139104664395965) (lf 10847144907794660253702)) (node (lf 16174686383) (lf 119311441764505) (lf 3293509) (lf 16174686383))) (node (node (lf 1171471) (lf 12685107381) (lf 66527500754985) (lf 3408255)) (node (lf 10404224881745549475850) (lf 58829174300683) (lf 64329148424243) (lf 126456320278586)) (node (lf 58827026571307) (lf 133605361361107) (lf 1056889) (lf 58827026571307)) (node (lf 102816619602099) (lf 120960977617050) (lf 3424599) (lf 102816619602099))) (node (node (lf 82209907429036952849072140) (lf 4228341815) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 51131384569883) (lf 15906480331) (lf 66528306159669) (lf 126458467762266)) (node (lf 7315267629) (lf 14832836821) (lf 3522841) (lf 7315267629)) (node (lf 1548469) (lf 139103053766869) (lf 3539297) (lf 1548469))))) (node (node (node (node (lf 1204359) (lf 1396149973036711974) (lf 139103053717661) (lf 3408231)) (node (lf 7674638256168252833928) (lf 12617908384) (lf 130307900137643) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 139104933028083) (lf 128658296356966)) (node (lf 11879686285) (lf 48934106587159) (lf 3309861) (lf 11879686285))) (node (node (lf 13356032135) (lf 2039977) (lf 5973352481) (lf 3482023)) (node (lf 99516339658901) (lf 127008023060679) (lf 130307900154029) (lf 1490998)) (node (lf 1417385) (lf 1712209) (lf 16712114409) (lf 1417385)) (node (lf 1450033) (lf 8120901719) (lf 3522871) (lf 1450033))) (node (node (lf 13624369291) (lf 103366643761306) (lf 1612345848116297766) (lf 3473785)) (node (lf 10268893333) (lf 13490512009) (lf 1080992568866095278) (lf 136351119769646)) (node (lf 1035927981128999046) (lf 1728595) (lf 139104060407996) (lf 1035927981128999046)) (node (lf 16174686377) (lf 977398781112287384) (lf 3162443) (lf 16174686377))) (node (node (lf 43433863536647) (lf 139100906021045) (lf 136904835915977) (lf 83572547584016)) (node (lf 120409073885339) (lf 120410282221707) (lf 134706483716307) (lf 138550948364346)) (node (lf 58827831861259) (lf 981902380739747986) (lf 3326211) (lf 58827831861259)) (node (lf 133602945163411) (lf 6241869901) (lf 3391835) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 12282388647) (lf 1135028616763703452) (lf 3359083)) (node (lf 5570453523) (lf 1679561) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 8117414157133615890572) (lf 44535523139655) (lf 139104933028053) (lf 138553901154406)) (node (lf 15906218125) (lf 12617996332616565440534) (lf 3359023) (lf 15906218125))) (node (node (lf 110511187370119) (lf 1531963) (lf 12987084340327048937504) (lf 3391859)) (node (lf 47832447000599) (lf 118211393151111) (lf 1135039063399416012) (lf 1785946)) (node (lf 1368103) (lf 5436465169) (lf 68727329366109) (lf 1368103)) (node (lf 62125695688745) (lf 5973385241) (lf 3522875) (lf 62125695688745))) (node (node (lf 86321394720907) (lf 68723570860085) (lf 15504007367) (lf 3219847)) (node (lf 14563877001) (lf 14564270217) (lf 62129454063665) (lf 126456051843126)) (node (lf 7046766601) (lf 63228026216531) (lf 1056831) (lf 7046766601)) (node (lf 32439284441139) (lf 12765570287955625000986) (lf 3359055) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 12685058205) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 981870491076804746) (lf 1053955576194228362) (lf 134156727894226) (lf 131955220676686)) (node (lf 129205167038635) (lf 6241853525) (lf 3514795) (lf 129205167038635)) (node (lf 4094074931) (lf 8389369941) (lf 3318163) (lf 4094074931)))) (node (node (node (lf 9597689991) (lf 16711606453) (lf 778327) (lf 3506539)) (node (lf 12013723795) (lf 1630279) (lf 62129722712109) (lf 102265050841116)) (node (lf 2214830097) (lf 12322848423588720623630) (lf 1135041812513849524) (lf 138554169589866)) (node (lf 26941189349391) (lf 972895731106496662) (lf 3506479) (lf 26941189349391))) (node (node (lf 1138699) (lf 11584834534455803985946) (lf 63229100089443) (lf 3539315)) (node (lf 118207768879239) (lf 1646665) (lf 1974479) (lf 1982578)) (node (lf 30239724199943) (lf 7583965257) (lf 14020102025498824900668) (lf 30239724199943)) (node (lf 11879702701) (lf 8120901657) (lf 3178821) (lf 11879702701))) (node (node (lf 112711552966797) (lf 68723570810909) (lf 62129454243913) (lf 3506557)) (node (lf 32437539397643) (lf 50033081294923) (lf 13577380161131920359472) (lf 113262180548666)) (node (lf 1908905) (lf 12470512453668838203410) (lf 8658067569) (lf 1908905)) (node (lf 63225878470707) (lf 121510733373595) (lf 3162451) (lf 63225878470707))) (node (node (lf 783705509597364358) (lf 16980091037) (lf 58830516477995) (lf 128652524994576)) (node (lf 1286173) (lf 6241787981) (lf 2007157) (lf 128657222615126)) (node (lf 1053937981860438154) (lf 14832804051) (lf 3490065) (lf 1053937981860438154)) (node (lf 12685058227) (lf 68725718556701) (lf 3473761) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 16711606441) (lf 6376054863) (lf 3375473)) (node (lf 14161436819) (lf 56630687883271) (lf 13429788191944845393964) (lf 131951865233436)) (node (lf 10805813393) (lf 14027448519) (lf 13872528070710125199448) (lf 136355683172466)) (node (lf 11142112670088899641358) (lf 118211594469526) (lf 3408183) (lf 11142112670088899641358))) (node (node (lf 10403029131) (lf 102816351084699) (lf 16242229475) (lf 3375481)) (node (lf 963870385950048390) (lf 7047159881) (lf 1925295) (lf 113261375242286)) (node (lf 100616656707719) (lf 132505178595529) (lf 139104127525053) (lf 100616656707719)) (node (lf 11879686289) (lf 136903762043081) (lf 3342661) (lf 11879686289))) (node (node (lf 25839664226311) (lf 12685107373) (lf 66528037642313) (lf 3441023)) (node (lf 102814874558611) (lf 12175256455500821782538) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 58827831877675) (lf 133605361377491) (lf 1056881) (lf 58827831877675)) (node (lf 133602945179827) (lf 120960977551514) (lf 3473751) (lf 133602945179827))) (node (node (lf 82209907429036952849072136) (lf 4228341807) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 51131384602653) (lf 13758980237) (lf 68727329415221) (lf 128657491050586)) (node (lf 11879686315) (lf 16443449557) (lf 3244315) (lf 11879686315)) (node (lf 1482901) (lf 121510733455517) (lf 3162467) (lf 1482901))))) (node (node (node (node (lf 1204363) (lf 1396149973036711958) (lf 139103053652125) (lf 3424615)) (node (lf 1812127763) (lf 696393) (lf 15772442827) (lf 126454038577176)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 136905641320629) (lf 131956831289446)) (node (lf 15906250925) (lf 12617996333166656897094) (lf 3326245) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 2039961) (lf 12987084340327049003088) (lf 3506545)) (node (lf 954862087250813074) (lf 118210990497927) (lf 139104396091597) (lf 1523770)) (node (lf 1482921) (lf 5436465229) (lf 16712114393) (lf 1482921)) (node (lf 26941189365777) (lf 5973401625) (lf 3359035) (lf 26941189365777))) (node (node (lf 13624500363) (lf 102816283967642) (lf 1612345848116068390) (lf 3506553)) (node (lf 10805780631) (lf 14564335817) (lf 1974385) (lf 102266795671606)) (node (lf 1384489) (lf 63227757764691) (lf 1139544861982818492) (lf 1384489)) (node (lf 132503030800529) (lf 1117012018828214424) (lf 3195211) (lf 132503030800529))) (node (node (lf 9961593089371192508422) (lf 103916399599773) (lf 136904835915945) (lf 85771570872336)) (node (lf 120409073868947) (lf 129207314800843) (lf 134706483716275) (lf 117661569302606)) (node (lf 10994520702001000833034) (lf 1089988771796639890) (lf 3350935) (lf 10994520702001000833034)) (node (lf 133603213598867) (lf 8389369947) (lf 3490139) (lf 133603213598867)))) (node (node (node (lf 4764852231) (lf 12282388631) (lf 1135028616763637916) (lf 3391851)) (node (lf 82814444134824463330082835) (lf 1745097) (lf 1941613) (lf 136349643374616)) (node (lf 1318945) (lf 44535523106831) (lf 139104933028021) (lf 131957099724906)) (node (lf 8707709976289488486540) (lf 119311441748167) (lf 3408175) (lf 8707709976289488486540))) (node (node (lf 900812294115631238) (lf 33539064422427) (lf 12987084340326780502048) (lf 3424627)) (node (lf 47832446984211) (lf 127008023044231) (lf 1080994218401956012) (lf 1884262)) (node (lf 30239724216359) (lf 62127843434513) (lf 68727329366077) (lf 30239724216359)) (node (lf 62125695688721) (lf 66526426865689) (lf 3244349) (lf 62125695688721))) (node (node (lf 112709673787531) (lf 33539064438813) (lf 1044962122311188646) (lf 3375485)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 13577380161132188991568) (lf 131953610063926)) (node (lf 1384615) (lf 63227757748243) (lf 778303) (lf 1384615)) (node (lf 63225610018867) (lf 12765570287955624935450) (lf 3408207) (lf 63225610018867))) (node (node (lf 113809185431687) (lf 16980091061) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 981886983818403986) (lf 1679437) (lf 134156727894194) (lf 136353267253326)) (node (lf 102816082649227) (lf 7852466261) (lf 3547567) (lf 102816082649227)) (node (lf 7852171315) (lf 8389369933) (lf 3375457) (lf 7852171315)))) (node (node (node (lf 10134560903) (lf 1499305) (lf 778319) (lf 3178861)) (node (lf 14161207443) (lf 56630687948871) (lf 68726792478765) (lf 113260167282716)) (node (lf 2214797329) (lf 12322848423588720590862) (lf 1135043461982617780) (lf 133057014022256)) (node (lf 34637770711055) (lf 118761685926038) (lf 3522863) (lf 34637770711055))) (node (node (lf 1812062219) (lf 11584834533905444192282) (lf 194621209362531) (lf 3309941)) (node (lf 118209782145171) (lf 5973286983) (lf 1974447) (lf 2031736)) (node (lf 56628540203047) (lf 7583965201) (lf 14020102025498824769596) (lf 56628540203047)) (node (lf 11879702697) (lf 66526426767385) (lf 3195205) (lf 11879702697))) (node (node (lf 918828891648401546) (lf 68723570745373) (lf 62129454243881) (lf 3359103)) (node (lf 50031738724379) (lf 58829979639883) (lf 1085497268139327664) (lf 117660227125306)) (node (lf 15637749897) (lf 120410953392339) (lf 1056893) (lf 15637749897)) (node (lf 63225610002451) (lf 120410684874907) (lf 3342675) (lf 63225610002451))) (node (node (lf 1187857) (lf 139100905971869) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 33537319477275) (lf 7315628109) (lf 68727597867123) (lf 136353804124246)) (node (lf 1417261) (lf 16443416787) (lf 3522833) (lf 1417261)) (node (lf 12148170901) (lf 68725718491165) (lf 3490145) (lf 12148170901)))) (node (node (node (lf 13355835527) (lf 1482905) (lf 6376071249) (lf 3408241)) (node (lf 46731190509587) (lf 12027664488512367419398) (lf 13429788193594314162220) (lf 136349911810076)) (node (lf 10805780625) (lf 14027448463) (lf 1693423836756607080) (lf 138554706460786)) (node (lf 11142112669538808283150) (lf 1777753) (lf 3424567) (lf 11142112669538808283150))) (node (node (lf 13624254603) (lf 846779546229620890) (lf 16242262243) (lf 3408249)) (node (lf 1253401) (lf 14027399367) (lf 1892559) (lf 119858445107246)) (node (lf 127005875298439) (lf 114912858284177) (lf 139104597410012) (lf 127005875298439)) (node (lf 16174686381) (lf 119311441666201) (lf 3162439) (lf 16174686381))) (node (node (lf 43431850270727) (lf 12685107357) (lf 66528037642281) (lf 3473791)) (node (lf 120407060603027) (lf 12175328519691929477130) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 32438747488267) (lf 120410953375891) (lf 3162371) (lf 32438747488267)) (node (lf 133603213615283) (lf 120410617757850) (lf 3490135) (lf 133603213615283))) (node (node (lf 7674566190327676371080) (lf 4228309039) (lf 15906726115) (lf 1245208)) (node (lf 88521223397517) (lf 14832771277) (lf 68727597867093) (lf 131956025983066)) (node (lf 12684992683) (lf 16443482325) (lf 3178789) (lf 12684992683)) (node (lf 2007221) (lf 139103053766861) (lf 3309923) (lf 2007221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a391c35d0725 0x1c9e1958725882e 0x180a394c2c70525 0x114c357472b8cb2) (w 0x1cbe1da86868e5b 0x1cc638c83b50d15 0x19fa0b9c1730011 0x1c2a399c6b7076a)) (q (w 0x190c320472f8e5e 0x190432186208e6b 0x1ce616383c68e6f 0x163239dc3bf0525) (w 0x190c2f9458d8cb2 0x1cf621786418c82 0x114c28e473f8a42 0x15c432b85508e83))) (q (q (w 0x1d1632c863c8e87 0x195a3a3c6590bdd 0x15442f787498cb2 0x18f23a6c42f0e97) (w 0x114c3a084430e56 0x169e32c85a68e9f 0x1d4638383370ce5 0x1d4e35983370cd1)) (q (w 0x48c2dd85ed0b09 0x15ac30447558516 0x18f23acc4490eaf 0x1d042a887498e92) (w 0x1d163a2859a8eb7 0x195c3aec6590c39 0xcec19f82928ebf 0x4ac0bb81228ec3)))) (q (q (q (w 0x190429047638b0a 0x16e431d86188ecb 0x15d224ec28b093a 0x4dc0cc45758bf2) (w 0x1da62c6861c8ecf 0x1dae37f83e90d39 0xe6a330c6610aa1 0x104c356476d816a)) (q (w 0x1a9c0b0819a8edf 0x79c00447718d46 0x1dd60ff85168ee7 0x154c280824d0a69) (w 0x6b422f84d08eef 0xafc163839a8ef3 0x180e3ae86028ef7 0xafc15883390525))) (q (q (w 0x1d760f981e88673 0x1df60bf81810a81 0x4aa3bfc50509e1 0x194c2f84781843e) (w 0x9d435c47838ca2 0x1e1e2fc85f68f0b 0x174a2e8c6250ba1 0x15a42cf45d38bf2)) (q (w 0x1e2e13d86a68f13 0x1e3606f80e30011 0x3743c7c0e10011 0x178e32c85e28f23) (w 0x15b42d547938bde 0x178c32745ab8bce 0xa2c2b385bc8f2b 0x19742a847978b0e))))) (q (q (q (q (w 0x15140c382848cbb 0x88c3c0479984e6 0xffc17083dc8f37 0xeee1dd873a8f3b) (w 0x3ba39dc56b0b25 0x1aaa077c0f1000e 0x166a078c6a9083a 0x1d14104479f8cb2)) (q (w 0x1e8e0e582328f43 0x176a3d2c56d0b45 0x19642ec45db8c86 0x164c312865e8bb3) (w 0x1e9e0ce85938aa2 0xa122cbc56f0b2d 0x1eae13987a9836a 0x17ba3d6c3ff0525))) (q (q (w 0x194c32847af8bb2 0x15b42fb842c8f63 0x1ece0da812a8adb 0x4aa3dac5b50515) (w 0x9fc35247b78446 0x161a3ddc6a30f73 0x1eca2b3c1230ace 0x9841214587836e)) (q (w 0x1efe3c184308f7b 0x17323e0c50509dd 0x1f0e2f785cd8cb2 0x14a22f2c6530bc9) (w 0x156c35b47c58a0a 0x1f260df82848f8f 0x9f435347cb84e6 0xba41ec47cd8d46)))) (q (q (q (w 0x1f4622984468f9f 0x1ac23e9c4150d55 0x1f5e35a87d5886a 0x1f662ae855b0e31) (w 0x1f6e12d81db0481 0x1832311c56b0c45 0x1f7631e860d8cb2 0x1cde26787370a45)) (q (w 0x1f7e12981610469 0x1f8609281290455 0x904122809903d5 0x1f96321862e8fc7) (w 0xe52315c6590c55 0x53c0a0465986ae 0x9e15680268283 0x1f9e037806b0011))) (q (q (w 0x16723f4c62b0c39 0x148a2cec62d0ca6 0x114c39b47eb8c7a 0x90a39bc54b0922) (w 0x18fa3f6c1f303f6 0x54409547ef8f62 0x91c0bf81748fe3 0x192c2af417f8486)) (q (w 0x48c000857f0fe7 0x58e0ad81630feb 0x1ada3fbc3b50a41 0x194c31647f989ee) (w 0x137c315863c8c5b 0x1ff60b0819e8ff7 0x23fcc7f90d71 0x148a2afc5610abe)))))) (q (q (q (q (q (w 0x10422b0c2090e8a 0x584362474586ea 0x4dc10447ff8dc6 0x200e24886b29003) (w 0x16b2402c0930011 0x4dc224456f8ade 0x169e2d3864e8893 0x16822d6c3f30a65)) (q (w 0x190429148078ad6 0x1352405c4311013 0x152c406c337035e 0x20462298522901f) (w 0xb9c409c4170d51 0x13d429f42e78ede 0x13d41248542902b 0x1eb61fd87ac902f))) (q (q (w 0xd7c1ef481987b2 0xdf4289481b81ce 0xeec0598394903b 0x13742478814872b) (w 0x20861e98244903f 0xf84411c4f50a85 0x184e3128612904b 0x201c30445a98b52)) (q (w 0x14fc10085128c4b 0x58423d48078a8a 0x183e329860e904f 0x16a611a85a908f1) (w 0x1842414c48f0a89 0x137423e862f0c86 0x20ae2b782308c5f 0x66a416c623101d)))) (q (q (q (w 0x4dc10247698ed2 0x20c61bf8544905f 0x16d42eac64b0ba9 0xcdc229880a9067) (w 0x171632585c49017 0x204241ac2610a85 0x124429c48118a96 0x20e61ae83de906f)) (q (w 0x181a41dc49109a5 0xa8c14946078c86 0x84012839c8c87 0x20f61bd82928043) (w 0x20fe17f877b072e 0x7600e80250645 0x664222847309a1 0xdf4166829288e7))) (q (q (w 0x210e156839c9083 0xa4a422c1cb0421 0x7fc28a484786ea 0x153c2d448498a52) (w 0x212e0e582468b53 0x11ca40fc81f08ed 0x15ac30e85910c12 0x167c2d085710ad2)) (q (w 0x152c22982090b36 0x11b2239c1370a9e 0x11ca2b4c52902aa 0x184c23d4473835e) (w 0x50e0a781428ad7 0xa1218ec31d0725 0x1fcc2da457183f6 0x10ea2c8c28b0002))))) (q (q (q (q (w 0x1fd22cdc4c1097a 0x4122cfc1cd03a6 0x8aa2d0c05104e2 0x16a2304c28502a2) (w 0x78c10847f382c2 0x21360f182468423 0x14fa427c25d0489 0xa44207485186fa)) (q (w 0xcdc217440d881a 0x189e2fc8626881f 0x1db2429c35d072d 0xdfc276476d8776) (w 0x215e1ad83db10ab 0x11ae23583bd0a51 0xe5a42cc1550a51 0x2242dc39d0582))) (q (q (w 0xf6a42ec0b70172 0x13ca42fc3df05f2 0x84c2c3486183c6 0x15443a4852090c7) (w 0x10aa432c4f70e93 0x179432d48678e96 0x21ae2a883cb10d3 0x21b6209855707ce)) (q (w 0xb5616a82d90b21 0xf6c1ec804505d9 0x7e4274851285b3 0x21c6248847690df) (w 0x21ce1c587af085d 0x114c1da873d0a45 0x20c00a80308e7b 0xf9c1e74015810a)))) (q (q (q (w 0xf343c9842a8107 0x17de31385f690eb 0x133a313c1e309dd 0x1e5a43bc455066a) (w 0x177a3cbc12306de 0x4aa3d2c2070f4a 0xcac2674879844a 0x21f6194842e90f7)) (q (w 0x154243fc3b50855 0xac41cc48818cb6 0x22161f988669107 0x196a443c3e710cd) (w 0x19462a886510ca6 0x16f414546538a66 0x196e32785348b7b 0x195e32b8747084d))) (q (q (w 0x1d1e26786030885 0x198a2efc5f90bbd 0x154411b88898ade 0x16962d985a49117) (w 0x22362a882070cc6 0x8e1c98023072d 0x223e26785f7084d 0x224601182b10725)) (q (w 0x1542449c6070885 0x192c2da475f8ebe 0x4aa2dac28b0bfa 0x9843e6421d843a) (w 0x225622984428bfb 0x225e2f985db0711 0x7a22dcc5b90515 0x141429f48998472))))))) (q (q (q (q (q (q (w 0xe2c3d784269137 0x16ee2dd828a8f5f 0x13b244ec2e307b1 0x7e428b489f8866) (w 0x1272450c4ed09e6 0x190428e449d82f6 0x195e32b85509147 0x1f0e18a87c30859)) (q (w 0x179a419c8330515 0x3a41ef45e78bf2 0x22264448550914b 0x8ca35dc27b0d75) (w 0x6fc09548899112 0x154443483cc914f 0x22a612f824290d3 0x1a8a455c2970625))) (q (q (w 0x15643a048ad84fe 0x22be2ad87f68e83 0x1de2041c4130105 0x15643a747798ab2) (w 0x103e2ae840e8e9f 0x21ca3b8c7cd0ee1 0x104c4434873882a 0x1ebe20a87ae910f)) (q (w 0x21d2447c55d111d 0x156c39e48758826 0x202e2ae880a8e7b 0x22b2c5650001) (w 0x15e404740018ac6 0x158e2bf8122811f 0x48a2bcc5810245 0x1614091457f8b06)))) (q (q (q (w 0xa2e2db828a8247 0x15422c0c6630aa1 0x17e404745518cbe 0x15de2d98576811f) (w 0x16fa2bdc5b30af5 0x192c2c545838c96 0x162e32685c68b0b 0xa2a2bcc64d0af1)) (q (w 0x18ec000428b8c9a 0x15fe31d857e8003 0x16ea2d9c63b0b71 0x16c42c445b78bda) (w 0x15962d885648b13 0x1f7a2d8c37710dd 0x155c443427d84fa 0x16ee16b88aa8b73))) (q (q (w 0x16fe22c845b0ea9 0x3b22e3c04302e9 0x5fa2f6c2430086 0x134a2fcc0070136) (w 0x714095463b8ebe 0x1694103464b837e 0x197e1ba88548c9b 0xdde277837709e5)) (q (w 0x198e2a1818b095d 0xa123cac795079d 0x11743aa47df84e2 0xd1444f485588be) (w 0x221e04e836490df 0x72c44fc34509e1 0x22c613085449157 0x1d231dc4910c75))))) (q (q (q (q (w 0xd141ed40758082 0xabc1ce48b381a2 0x22de2478532916b 0xe2245cc22110f1) (w 0x13d426e48bb815a 0x1d043ee8870917b 0x20123eec4f7086a 0x4aa45fc3970046)) (q (w 0x12643aa426d84da 0x125c3aa44998936 0x6fc12e82849183 0x1d7e3af84ce9187) (w 0x14fa462c491099d 0x14fa331c50d0cc6 0x7c1ce450d8a1a 0xd4e4198352918f))) (q (q (w 0x23261a282d70795 0x21aa465c50b0255 0x3c150486b85ae 0x195e1958656919b) (w 0x233e20284070525 0x214230dc5670c35 0x704095485186f6 0x214440341c1838e)) (q (w 0x201e2488532838f 0xe6c1c9809706d1 0x23460e4828490a3 0x233618a88cd0625) (w 0x234e284835909d9 0xc4a46ac50b09dd 0x159246bc2f505e2 0xc5c18980390016)))) (q (q (q (w 0xe2c044835491b3 0x23642eb48db870e 0xe1c1c5808906aa 0x236617d82ec8baf) (w 0xfe62d985eb07f1 0x137c26e808d06a1 0xc4c01c82de811b 0xbdc24e4351862e)) (q (w 0x17ae22984cf09aa 0x11da46ec2950735 0x182a46fc2f705e2 0xa941c9460b8ace) (w 0x238e27b880691c3 0x10aa472c2610489 0x3941214897912e 0x23a6157839a91cf))) (q (q (w 0x91c12281f503d5 0x2d4059800891d7 0x13c406887a291db 0xd1445047a387b6) (w 0x17e604e85f891df 0x23c6121817d0b8d 0x23ce12e816d0489 0x10b247ac2690255)) (q (w 0xff414948f787e6 0x17143da43fd8802 0x15b4330440186a2 0x10b43c185388adb) (w 0x207a2e2c3f304a6 0xf6c1ee834505a6 0xef41dc82928f07 0xfb41d08426903f)))))) (q (q (q (q (q (w 0xdec17f872891f3 0xa3c23488488e53 0x37e06f83da91f7 0x123c47ec2750a89) (w 0x128c134854491ff 0x10f625c843c9203 0x240e14782c91091 0x59a2e5c5650b95)) (q (w 0x14520b3c5630b0a 0x4aa093c46d024e 0x149c277451583b6 0x241642c812a8b0b) (w 0x150a483c7ad1135 0xbec1ec49098316 0xffc44d490b8606 0x16d62da8436921b))) (q (q (w 0x1852136c27104d9 0x242c40f46158f0e 0x78c121490b86ba 0x231619588c4921f) (w 0x242e40f890b1219 0xa241a485cb05bd 0x175c1c380390016 0x17342ec8727062e)) (q (w 0xcac21387af0bde 0x1504135840a8513 0x150216fc5051136 0x221c27743498952) (w 0xf5424645cb89da 0x1c9e00180ba8baf 0x15022bcc5790b31 0xe9c45d45998946)))) (q (q (q (w 0x198e33182928f5f 0x14363d6850d0525 0x137a443c5f709a5 0x151a45dc4fd039e) (w 0x13dc29b45478b62 0x244618d83d8921b 0xa7a320c6410855 0x111414580130b82)) (q (w 0x9cc137812a9227 0x245e147840a922b 0x4ce22d81330889 0xdbc2db86370a05) (w 0x2dc1cb463783e2 0x18dc29940b786c2 0x17dc21746378a72 0xe942174919899e))) (q (q (w 0x5960b2847c9237 0x10ba06fc36301bd 0xa4425743639146 0x2476138812a9147) (w 0x14a22d5c5ab0469 0x150a48fc53f0e52 0x15bc11a49218a16 0x249625488b89247)) (q (w 0x1502493c1210509 0x96c0954929830e 0xcdc443840e9257 0x70c0de812a910f) (w 0x15e17e8056925b 0x16e217ec0d70799 0x94c29c492f876a 0x117422f84989263))))) (q (q (q (q (w 0x190e321839a8933 0x13b2499c0e50489 0x10e449ac37d06e6 0xdce1b983648873) (w 0x90249bc5d90fd5 0x6f43ef493983be 0x24f60f382429277 0x2140ab82cf0029)) (q (w 0x77c28384ee802b 0x55e28d8532810b 0x24aa437c86f10e1 0x264120492b84ba) (w 0x130c351493f848a 0x250e25a86b29283 0x251635b86b90fba 0x184439a88111285))) (q (q (w 0x25140e3848f08ee 0xb4c1cf84d9086a 0x1adc17386b107aa 0x1dbc40982e1103e) (w 0x2ac32641c78fa6 0x2445788430c92 0x13b40e5809909ea 0x10ec0e386b509e6)) (q (w 0xba4173854f0882 0x19fc40f86b707ae 0x1dbc40982e10776 0x12fc35741c78fa6) (w 0x71e40981c707ab 0x1a92324c4bf1025 0x54c019464d908a 0xab41cd8027019a)))) (q (q (q (w 0xce409831f0fa6 0x204c25f84c30281 0x1ae4311883a819b 0x8ec27185450c62) (w 0x9020a0c54b0396 0x33409e81411256 0x6640ac81610d4e 0x153c2cb8033025a)) (q (w 0x1f5c35886b5068a 0x1dbc421835d0976 0x1ca419284bf0d5e 0x6bc3e982ad0736) (w 0x1acc26186a30cd2 0x1ae2019c813096a 0x18d441d84dd102a 0x6bc01980cd8c52))) (q (q (w 0xcec18083dd0cd2 0xe6c2a583250e52 0x1acc35a8345055a 0x1ac426186a3096a) (w 0x210c1ae84bb0fae 0x12fc35787d30ede 0x332019c28d1026 0x45434940cd8a96)) (q (w 0x1dc403d80e5027b 0x12c06685970aee 0x1932025c3370612 0x18ac0ce84e3026e) (w 0x153c314861d0b2e 0x1eb4025879c80f7 0x20ec26986b9091e 0x19a419b81af00f6)))))))) (q (q (q (q (q (q (q (w 0xc8c00e805b00de 0xab42a5828d0066 0x12d435986b5068a 0x1f5c35884c30d46) (w 0x1dbc421835d0976 0x204c25f86af0fa6 0x6bc03d880e8067 0x7402d806f0cd2)) (q (w 0x1adc39c84530646 0x1f5c019881f0776 0x12ec35986af0d46 0xe6c25a84bf0986) (w 0x1ad41ab8345055a 0x1dbc409884306ba 0x92411a401d8fa6 0x153c06685450ade))) (q (q (w 0xe7441f89108067 0xf641bd831c8097 0x204c3b7829306ae 0x2e435240cd8fa6) (w 0xf6c04981c70012 0xba418d83930e52 0xd5c409804b019a 0xcfc3b787d30526)) (q (w 0x1d1a025c8130676 0x10d43fc874f083e 0x33635b84530a96 0x5061ef806b1009) (w 0x1dba0a9c4bb0d61 0x94c3f9423587b2 0x210c00d83228637 0x1f5c18d431d855a)))) (q (q (q (w 0x39c04c86a709e6 0xc7e23880d10ede 0x94c13e85a7106d 0xc7c00480e90d4e) (w 0x152c23884910876 0x9f606886af0ede 0xff434983df02a6 0x130c351823507c2)) (q (w 0x12fc3b788190d72 0x204c025831d0d66 0x50419142358fa6 0xc7411a82a3073a) (w 0x12c3b788130fa6 0x150c3f288bc8283 0x11e435c82490c22 0x123c0b0831b0b52))) (q (q (w 0x38c18486a70d26 0xd1406883d301d2 0x18442288892846b 0x124406684791092) (w 0x1243ce81590d72 0x1ac43eb804f046a 0x130c25d82930d46 0xc8c14a82a3071e)) (q (w 0x204c25f86af00d6 0x1ad41ab86b30096 0x1f4c3b7814106ba 0xab403783228093) (w 0xd7c25a8140809f 0x3363e988130ede 0x33400484b50091 0x12c40987d3009e))))) (q (q (q (q (w 0x13e25a88128093 0x1ad2066c12d0339 0x1e84408414189e6 0x130c35786a3026e) (w 0x1acc409854f097e 0xe74055839f009e 0x1f4c1c9881f0d6e 0x1dbc409804905c2)) (q (w 0xc6e42e87d28613 0xe7418d83090d49 0xa8c3b7804905d2 0x1e0a184c7d31026) (w 0x1ada18fc60f0c5a 0x114422982d1103e 0xcee18d86a485a3 0x11140968137004e))) (q (q (w 0x1f5c18f860505a2 0x12fc26186af0d46 0x2435a806f0056 0xd7c1eb835d07a2) (w 0x12c3e982a30612 0x204c3b782e905c2 0x1acc02482e70d62 0x71c19d4027809e)) (q (w 0xba43e98393073a 0x2042015c8130ede 0x114c221872b0c7a 0x110421d88d30fae) (w 0x1f4c1ab8397073e 0xaac357406f8ede 0xe5c1dc86b700de 0xa5415680090126)))) (q (q (q (w 0x1eb41ab83db0056 0xb9c3e980270526 0x1dbc02482e905c2 0x9e02786b31026) (w 0xc2602483211025 0x25435b87dd0281 0xe4c1ce839f103e 0x215c450414186be)) (q (w 0xed43ee86b506ba 0x111219dc6b90d6e 0x21c409b86110c0e 0x1f5c14986a505a2) (w 0x1c8c1ab831b002e 0xcec40f83930736 0x1db433f84c30d46 0x110421d81410012))) (q (q (w 0xb84169804b0fa6 0x1ac4409876f05d2 0x13c359804905ce 0x9e18480270d72) (w 0x1abc01383d70055 0x1dbc02483090c92 0x250c19b8736804f 0x1ae401386691026)) (q (w 0x207c35b839f0d62 0x1d2024c7d30726 0xf7c3948323063a 0xb841c984c307b2) (w 0x1dbc40987d30092 0x1efc41b4049804e 0x9f4349404b866e 0x1acc35183e107fa)))))) (q (q (q (q (q (w 0x12d426183d907be 0x1ac435c84410ede 0x204c02482a3055a 0x204c02483210fa6) (w 0x212409385688093 0x13743f484ce80eb 0x152c35b87f908a6 0xa4c40f8902824f)) (q (w 0x94c1f9804a8283 0x3a407186a70d26 0x7433f8009022e 0x1d41cf83910782) (w 0xa3417082ff07ba 0x19a4409854b0282 0xd5c1af86b9004e 0x1acc3e9876f06ba))) (q (q (w 0x1ec2cb80cc8283 0xe440d7883b0c52 0x130c02d80750d46 0x152c14682e10646) (w 0xd1422088130a9e 0x1dbc3e9835706ba 0x4c40ad856680f7 0xa7c2e184c30d46)) (q (w 0x11e426e801309fa 0x1cac306862b088a 0x152c3a384cf0c3a 0xcdc409830b082a) (w 0x4e24880270cd2 0xad400984511091 0x50403d8293103e 0xcdc09383570882)))) (q (q (q (w 0x1ae424880270cd2 0x1f5c02786b30d62 0x1f4c3b7835d0d6a 0x1d2009c049068a) (w 0x49c00982a3071e 0x13c35983370922 0xd741ab86b50fae 0x1f4c3588049068a)) (q (w 0x9c334876f1026 0x204c25d86b90882 0x12625d88128027 0x1e5a03dc1f903d5) (w 0x124c24a81ef029a 0x138c03e8431101e 0x1e1c30e847909ba 0x1634307862d0aea))) (q (q (w 0x152c3b8858f0b2a 0x1a9c0b081af066e 0x34c0ec808e819b 0x172400085b3013e) (w 0x1374317863305ba 0x124c35b891f09ea 0x152c40784d308a6 0x23e0b081af066e)) (q (w 0xb740f7857f0b91 0x138c0988493092a 0x66423c847d09ba 0x18742cb860d0c56) (w 0x1dea04fc54f0c52 0x27c164808f0156 0x33402d805d0646 0x6bc18586a702c2))))) (q (q (q (q (w 0x7aa02ec115056a 0x14ec2878243041e 0x1adc40f85290736 0x138a047c45108a6) (w 0x27c31581591096 0x1ad4047880f0c3a 0x27c269408f835e 0x1740b0809f891e)) (q (w 0x100c349808f0d4e 0xf841e987ad07fe 0xd141e4830b0a96 0xcdc1ae86b506be) (w 0x27c019405d835e 0x34407486a702c2 0x152c01a805d07ba 0x1ad41a283c90616))) (q (q (w 0x1760d7833706ba 0x13d426e859d0411 0x180c222408f8a52 0x1adc0478451101e) (w 0xe44352813708e6 0x2400e80b90156 0x130c35986a300ba 0x19a4409854f096a)) (q (w 0xd7c1a286b1004e 0x1dbc1ae87d70d6a 0x7600980490fa6 0xc0435981af0065) (w 0xd1411a83250672 0x1a9c0b0803d01a2 0x9c33483dd01d2 0xd743eb86b50d62)))) (q (q (q (w 0xab400484410092 0xa4c00987ad06be 0xd5c409801d0546 0x204c4a0876f0fa6) (w 0xce2618812803b 0x18bc0b082610d4d 0x123c29f854509ea 0x152c19b81af09a6)) (q (w 0x1a8c18f861f1286 0xb4c1eb83d10066 0xd7435a87d7003a 0x19a440987d3068a) (w 0x124358876f004e 0x20141cb401d8026 0xac0e382ad0067 0x1f4c3e783d907b6))) (q (q (w 0x1ada02ec76f1026 0xc6c331829300de 0xac35282950546 0xf641ed805d05c2) (w 0x1dbc40987d30f9e 0x1acc00e80130092 0xb4441685f48057 0xe7c39482cd0862)) (q (w 0xa8c3498393022a 0xf843d683ff0806 0x13c35983370056 0x1dbc40987d30a96) (w 0x7400980270cd2 0x204c1ea88131282 0x762cb819a8027 0x9e41d81610ed1))))))) (q (q (q (q (q (q (w 0x13cc27681f903d1 0x12624b85348057 0xe5c027c2c10561 0xd74279405d873a) (w 0x13b40fc84f280df 0x7a4279408f86ba 0x10c204fc35d011e 0x102a066c83b0bee)) (q (w 0x49e2a185410606 0x19b2098c4ef0476 0x7542704141835e 0x76631684e0838f) (w 0x8120f7c5970331 0xb0c1cd423583aa 0x7c027427d8596 0x2372027c39d072e))) (q (q (w 0x16c42a0429f873e 0xac612282430906 0x14d2166c3c7072d 0xdd41b342d18fde) (w 0x734126823085bb 0xb0c15941cd84f6 0x9ee16082b2849b 0x189a173c43509bd)) (q (w 0x226424643018a0a 0x14fc2a082f903ea 0x8e424641f58942 0xc2629f854107a2) (w 0xf7218dc53d1041 0x120c18d85430476 0x172c3ae83090902 0x13b404e81f5103e)))) (q (q (q (w 0x7d649a850509de 0x4ac25182690a81 0x7d442c875d03e6 0x141427784ed013a) (w 0x8ee030866883eb 0xa5c18b43098d52 0xc76195866e8637 0x246218fc32f09a9)) (q (w 0x1232190c55d0656 0x8a409584a502da 0x7cc14682e3078a 0x8a604e875d0526) (w 0x9fc05687a50f5d 0x1b04366868705c7 0xb8c35e43398de6 0x1b9c25d84bd0d06))) (q (q (w 0x20bc35142e38d92 0xfbc200433b915a 0x1574195828911f2 0x17bc19d86cf0da6) (w 0x17742ec85a50ba2 0xe7c14b83870bc2 0x12ec19c82e30d56 0x8a415a83c3097a)) (q (w 0x136423883c906ba 0x24d41a281cb03ea 0x8a627784ed0026 0xa2635683e70d71) (w 0xcfe2ae832b084e 0x1c6c13f85570cb9 0x19721b3c33f0d86 0x1bb435e855d04fe))))) (q (q (q (q (w 0x168c3c4878706ce 0x21e21b3c39f0676 0x3441c8c1f311e6 0xcfc2f785e3079a) (w 0x1b3c36983c587ce 0xf463ae86c90d96 0x1bec38383c50e19 0x12f41e883670dd6)) (q (w 0x1d7400982290976 0x2741a281cb03ea 0x8a61cf84ef09da 0x8a21b3c3f30855) (w 0x133a114c4b10972 0x155444643c58aaa 0x4c35986a50d72 0x7d40e587bb0156))) (q (q (w 0x12e42b4827d097a 0x8a429484ef0962 0x12341eb824483eb 0x6260b6818d0312) (w 0xe421e8c32b0629 0xe4604e875d07ae 0x1aaa1eac55d10f5 0x18742e68317052e)) (q (w 0xb8c359832b07aa 0x3c607882270672 0x3c402d80810611 0x123424781870d46) (w 0x7d42e581890722 0x15a414782cf0592 0x12c425e84bb0972 0x7cc228812b02da)))) (q (q (q (w 0x8a442c85290eba 0x13b404e83450396 0x20ac2c040f189de 0x111c0cb87428313) (w 0xa5c2e6872b062e 0x7d63c586a4832f 0x21d2114c27f0d75 0x4c435c42c9874a)) (q (w 0x23142d8835d06b2 0x17d43558623072e 0x1534405842d074a 0x1adc229832b0a9e) (w 0x16c425582d88263 0x1ab435c85430a8a 0x4c41f083e907e6 0x1aa435786b303d6))) (q (q (w 0x166c49f82410d62 0x12f426184c1096e 0x5a43498669048a 0xb3e26182d88263) (w 0x47c08d80cb0261 0x974142810f018e 0x89c10f82190256 0x8643dd40c78446)) (q (w 0xb8e49582848263 0x8640fa80c70261 0x88c10f87b2818f 0x31e10c87bb018e) (w 0x4c61e9837506d1 0xce62a0837f0a25 0x1e5441b43598a8a 0xe462a7854d05ae)))))) (q (q (q (q (q (w 0x1fe41ebc7fb0a3d 0x72c0f186b50fae 0x147a20fc6b70a9a 0x1ad2168c54d05a2) (w 0x13d43fc843189de 0x107c120824905a2 0x114c35886b90922 0x114c168441f8d6e)) (q (w 0xddc3ba42d18922 0xf9c1c8447389de 0x120632085208723 0x153419682d70f85) (w 0x7ec12044938a9e 0x128c19c8900894b 0xd34164433984d2 0x9a43f142c98a9a))) (q (q (w 0x143e418851289bb 0x12ba29ec02d019d 0x15040ba8303096e 0x14fa2a5c77d0a86) (w 0x7cc25245779212 0x5440a781a2894b 0x143e28785108b1b 0x144619683370dd9)) (q (w 0x163e1f383e90d41 0x1534207831d085d 0xed433e431d8a9e 0xcdc39e45958d3e) (w 0x10da2d3c1170b3b 0xc4a2d4c5670c02 0x217c176431385ae 0x88409542ed87be)))) (q (q (q (w 0xa441b482cc8b87 0x9fc36542cd851a 0x84c09543698d7e 0x1c0a2e5c2170b93) (w 0x163e2c7869907e6 0x12022ecc4f70e21 0x10ea2eec54f0a9a 0x15022f0c4b10966)) (q (w 0x68425245f78a0a 0x180e18184ae8c03 0x18162a1854102e2 0x19fa308c1ff094a) (w 0x13d444f461f818e 0x44c3fc85dc8c53 0x1adc34986b5076a 0x143b984728c5f))) (q (q (w 0xb443584631800e 0x130425e86b30d5e 0x1ae435a87f9096e 0x166c31846338d6e) (w 0x98412487bb0c66 0x97412d812b044a 0x18040954631850a 0x18c4300c1b5036e)) (q (w 0x180c2a146318f76 0xfcc34946038a82 0xed408b88868c6b 0x180630087ba8c83) (w 0x19261cb80230175 0x1a603680690011 0x1abc326c4b90d61 0xed41f9859d0096))))) (q (q (q (q (w 0x9242a7854d0222 0x1632025c6b70d72 0x166c239823900d2 0x12dc359804b0cd2) (w 0x4ac34982250c66 0x97412f826104b6 0x18c430082850492 0x1ad2025c7bb0c3e)) (q (w 0x60409541119136 0xbfc3d6840a8473 0x10b22c6c37f119e 0x114c268459d8656) (w 0x18c613589328c03 0x16362a0858d0a89 0xe4c35a834d0d55 0xf2c3e383450bee))) (q (q (w 0x173c2e885e50aa2 0x1ac418482d7062a 0xc9425b84b10d46 0x4c1a182bf058e) (w 0x15141f0833d0d52 0x89c49345cf8952 0x454009856d0f8e 0x100c0df86690d26)) (q (w 0x15141f085cf0d5a 0x9cc1a183250952 0x48420186ac822b 0xf8408780c70926) (w 0x1ac41848545050a 0x12dc25886a30bfa 0x4540df86690d52 0x456254833d0686)))) (q (q (q (w 0x3aa19ec4b70d45 0x9cc2c64045808a 0x11ba075c4a9022a 0x150208ac4d70966) (w 0xb5c356446f84de 0x173e16b83ce8927 0x1aa21a1c3430525 0x12f435145fd8976)) (q (w 0x1554248875e8c67 0x1a1e13b85428cc7 0x11e21b9c81f06e5 0x156c390469982c2) (w 0x1d642a846a18aae 0x8b40fa46bb886a 0xe941d3868e8d7b 0x1a161da86848d83))) (q (q (w 0x1b0e35e821b0e65 0x1a1636086850ded 0x1b4e1da821b0d6d 0x1aba267c61d099d) (w 0x130c35446e78982 0xe4c16188908de7 0x1b0e06386c28e23 0x19a4349833711ed)) (q (w 0x1cde087811f0236 0x4c239cc2c5005d 0xfc02b41318136 0x15e2aa883a807f) (w 0x20da3a3c5531219 0x106c2dd474f8aaa 0xc8620b83208b77 0xce22cec55d0b39))))))))) (q (q (q (q (q (q (q (q (w 0x157446243398252 0xb3e25e82ce8eb3 0x21923adc5590eb5 0x157432b475f8aa6) (w 0x1da62ae88868caf 0xd8a066c5550199 0x156c32043638ab6 0x1cde2ae87368c83)) (q (w 0x21da19fc417067d 0x105c1e8476f8aba 0x167620b859c87a3 0x195a3bdc55911c5) (w 0x106c4354657882e 0x17162ab85c48f07 0x65a013c555004d 0x15642f54197883a))) (q (q (w 0xddc28b84ee8bd7 0x1e2e00d88c686ef 0x10aa3cac4350889 0x1e5e32383f30f0e) (w 0x1e76378832d0cf5 0x1e86333832d0d2d 0x1e9611684b70f99 0x1d3a3d7c297088d)) (q (w 0x8b43e647b38f62 0xc7428886768f7f 0xc762a7854d085e 0xe2a3e1c21b0d79) (w 0x153414b8453126e 0x1cf433f47d38a9e 0x43c2a78669023e 0x202418e47dd8656)))) (q (q (q (w 0x1dc08786c30a9a 0x114c26186a90fba 0x1e9435987c30d6e 0x1ae218ec4c10d5e) (w 0x9cc31187598eb2 0x85c291812b0c8a 0x114c18e82850ae2 0x1adc35786b10d52)) (q (w 0x130425e84c30d66 0x1e9435e86c30a9a 0x12f4358431d8f86 0x1c823d2c4910d87) (w 0x1f323e1c70d08a6 0x1f218ec22d063a 0x182c230407d80be 0x1efc431831c88c3))) (q (q (w 0x114c373431d8d7a 0x1c24229871c8d7b 0x1efe1da85dc8e13 0x2ea3eec8c30b95) (w 0x86c3dd40938126 0x171c12147e9896e 0x96c09487db0b8f 0x12dc10987ba8fdf)) (q (w 0xed41f385dc8fe7 0x19fc35b86ad0ff2 0x1fee3f486b50d72 0x1f32402c2170255) (w 0x1f7625b87bb0fba 0x202625b85cb0f75 0x1aa2239c1e308e5 0x34443a480b896a))))) (q (q (q (q (w 0x78c2788243068a 0x177427a83490ff6 0x12dc3dd87cd0a9a 0x15123fdc7dd021e) (w 0xf9c35c880f8952 0xed435687fb07c2 0x202433f87e90d6e 0x1fee3ee80c70502)) (q (w 0x1512408c4b30d5d 0x1784239886107a6 0x78c12182410302 0x205608e86929027) (w 0x177419683f30cd2 0x153435c87f90e7e 0x19fc35b83b50a9e 0x202440986b5018e))) (q (q (w 0x1f7408787fb0502 0x12dc3e687bb0fd2 0x12a428783488bbb 0x143c2ee880a8a1f) (w 0x1f343fd87f31026 0x1eec40487dd0502 0x21522eec7e9096e 0x13441fa83f704aa)) (q (w 0xfd62a685330a6a 0xfde0d1820d0481 0x1f7638d84f70e2d 0x9662bf85af04b1) (w 0x19042bfc8b90d6d 0x1acc2a7867f0cd2 0x12c08d811d0bba 0x126c12b869303ea)))) (q (q (q (w 0x1774359817702f2 0x6c40f8825884af 0x153424880570a66 0x188c3d886c3063a) (w 0x153421685f50be2 0x95c08787bb0a9e 0x1a4c08e8669066e 0x177435981f50096)) (q (w 0xa441bc82ce8363 0x42c0fb8091014e 0x90c0b483dd007e 0xf9c35680e5048a) (w 0x47408d81b107c2 0x7d402587bb0d26 0x42e1f9803f8492 0x1eea0d8c4bd0f75))) (q (q (w 0xdfc03a41f18986 0x96619586b280eb 0x5a43f142cf8bba 0xde63dd81f50256) (w 0x1f4a24dc4530a3d 0x1adc35580ad0752 0x1774359867f0d4a 0x52c2bc81b28b5f)) (q (w 0xcac2a683d509a6 0x95c3dc87bb0f4a 0x17d4311803f04aa 0x7d4025810f0b3a) (w 0x42e2ee86b30216 0x177435987a50f75 0x1dc06381208367 0x3d40fa804b0216)))))) (q (q (q (q (q (w 0x7c4354403f807e 0x26c279403f807e 0x3941c886ac8217 0x7d412f824501a2) (w 0x1ac401f85dd0d66 0x95e0f886a90362 0x1d3c32a87870b39 0x7d4025810f0723)) (q (w 0x1ac401f85dd0d66 0x6c60f886a90362 0x8a0f8c35d09d9 0xfcc0d8457986ba) (w 0xf720d8c2570d26 0xf9c356825781ca 0x19561f083f30d26 0x7d4025854f0e6d))) (q (q (w 0x1bca361c5dd0d66 0x12c08787bb0b3a 0x1e962ee86b303ea 0x19a420783b50afd) (w 0x12c087854f023a 0x6c40b485dd0d66 0x22e23dcc1f50f76 0x13d40f847d382d2)) (q (w 0x1a4c1f987a48fd3 0xb4c32a47a58f72 0x18343d8847b0e9e 0x1acc3d285ef0be2) (w 0x5640d9803f0bba 0x7d40d881710d62 0xfcc3d941b38f76 0x46c36186930be2)))) (q (q (q (w 0x5c435881b30cfe 0x1774359803f0362 0xfe0fa87bb0096 0x22920d8c4f10d69) (w 0x10f424641b385d6 0x394356808305a6 0x1ac4247824501a2 0x178c311805709a6)) (q (w 0x45c21685ef0bea 0x153c2a681af066e 0x97c2ee86b30d46 0x1452041c31d0d4e) (w 0x63a0fac1bd0386 0x7d402987b1116e 0xed429086690c7e 0x1fe413685150106))) (q (q (w 0x86c10b862f0d6e 0x14ac2a681e30d6a 0x187c18e86a7007e 0x96c12e880480a7) (w 0xc74353803f0482 0x78c120405380a6 0x7d608e82848107 0x8fe12f80dd047d)) (q (w 0x1dec21984730d69 0x17c430687b108f2 0x1a9c01f852b0bde 0x10f624886b7063a) (w 0x1456095817d0509 0x43c01f8213042e 0x1a9c089869304be 0x10f4358462f863a))))) (q (q (q (q (w 0x4ac1da816d0856 0x84c10d82170d6e 0x1acc02981590c5e 0xfc2a7854d0bba) (w 0x14e30f831d0d4e 0x1dea1ebc54d07ad 0x1acc31f87b107ce 0x43c3df443d8bba)) (q (w 0x5ac2a5828509ea 0x1adc063867f02fa 0xc74353825d0436 0x16c409885428c3f) (w 0xe74160883c8b63 0xaa4227462f872e 0x114422986af0526 0x3a41fd85230012))) (q (q (w 0xb242f986ad0e6a 0x18bc35583a90856 0x19fc2a7854d0a86 0x1adc2ee86b3018e) (w 0x34421f86b5127e 0x43c255820f041a 0x16c41ac8187050a 0x187c041884f0482)) (q (w 0x1a9c109812b04ba 0x1efa106c21b063a 0xa14087820d09ea 0x187c0418359030e) (w 0x86c35b80c70cfe 0x1a9c109812b04ba 0x20c19c420d863a 0xb62154c25d02da)))) (q (q (q (w 0x1f5c35686af097e 0x18ac27084df069a 0x1aac1d485210c7a 0x72c10785b1072e) (w 0x213c12086b5103a 0x12ac0c084f50106 0x8341f088b10a86 0x31c33f854d0552)) (q (w 0x4ac12e821b0d6e 0x83618e86a70426 0xfd4169819308f5 0x3941a2869307b2) (w 0x1ec431186ad09c2 0x191421e860d0c56 0xc74353863d0c7e 0x1fdc2ee86b30922))) (q (q (w 0x107c35784c10d46 0x19fc2a686b1087e 0x1adc2ee86b3018e 0x72c42786b902ee) (w 0x20c35a87f90482 0x86c18e86a704ba 0xcfc07286928327 0xc74353839f07e6)) (q (w 0xb2635c85dd0d66 0xe5c355832b032d 0x1e1c27083450592 0x147c31e86470c56) (w 0x1a8c35786a908a6 0x64c25e84b90976 0x1774359854d07c2 0x83c0e5884f0d6e))))))) (q (q (q (q (q (q (w 0x20c35a87f90482 0x86c18e86a704ba 0x64c25e8052832f 0x1ab20c9c1970d72) (w 0x10cc24786b10bae 0x137c299877b069a 0x18fc31587b109c2 0x15341d485210c7a)) (q (w 0xf1a164c0c70cfe 0xe741bd83398582 0xb24355833f872e 0x1fe40cb81930262) (w 0x90435a81cb041e 0x1acc0638083109e 0x97410d86b70bba 0x4c635c831d0d4e))) (q (q (w 0x18d2029c0530d71 0x12fc3544193823a 0x19a40d78640832f 0x1ac424880530326) (w 0x5f40b686a3050a 0x83435c813102d2 0x1acc35b812b04ba 0x153c2ee821b0426)) (q (w 0x31c33f831d0d4e 0x16bc3794053842e 0x1b9c02987bb018e 0x1eec0b488b90263) (w 0x64e18e86a700a6 0x13b432f83d306c9 0x8ac282859b0a86 0x8341128130841b)))) (q (q (q (w 0x914120893f03d6 0x1eec0638193094a 0xfc35c804b0502 0x4c618e86a700a6) (w 0x1abc35482cf0e79 0x1acc2a784c10986 0x12c08787bb096e 0xd6445185128327)) (q (w 0x64c33f420d8c06 0x1adc18e86a7018e 0x7fc106419380a6 0x10408080ec8593) (w 0x24fc0d1854303e2 0x5a442785050b36 0x89411088b906f2 0xa0414187bb0326))) (q (q (w 0x14c01f86b90096 0x64e098831d0d4e 0x514080800301d9 0x130449f854303e2) (w 0x5a442785050b36 0x1eec11088b906f2 0xfc35c804b0502 0x4c418e86a700a6)) (q (w 0x8aa098c193029e 0x53c09887e10c22 0x12dc14086b90326 0x14c3dd804b007e) (w 0xfe18e86a7018e 0xd62025c26511e9 0x19a2029c20d030e 0xb4c1ef4131835e))))) (q (q (q (q (w 0x154c3288746828b 0xf343148536829f 0x19843a185e70c9e 0x44c111867e8327) (w 0x96c095825f0d26 0xa5c354426584ba 0x1adc28081228503 0x13d41b788590b6e)) (q (w 0xe7c29c8537092e 0x219c32782bb064e 0x1aa435887430ada 0xfc13284b50962) (w 0x96c09581470492 0xfcc2ab801304ba 0x97c34982610d72 0x1aa43a78152828f))) (q (q (w 0x15b43a1832b0c9e 0x9241328557007e 0x98435c83f30026 0x51c359825f0d26) (w 0xea40568560828f 0x9960ea820682a7 0x20e210ac2150439 0x24fa10ec043008e)) (q (w 0x4dc36442cf82d2 0x9fc363436f8dd6 0x9841204379863a 0x107e130854087eb) (w 0x135a21ec8470045 0x9cc2a0852501d6 0x3ae49288b9037e 0x1d3221fc55b0ad9)))) (q (q (q (w 0xc7411a44e18ab6 0x144e06b8692846b 0x14961da855b084d 0x153624782d308f5) (w 0xf6a0f7c1ef0b01 0x153e1ae885f0c5e 0xb0e16182cb0e45 0xafe15f82c70e45)) (q (w 0xb1e18e85550aa1 0x23522b0c31d1111 0x5b404145af83be 0x82e0e9820a8baf) (w 0x1c120e3c34d038d 0xc5c18a829705ae 0x184624886988be7 0x20a30fc1b90509))) (q (q (w 0x13c2314c25d02d6 0x2541cb462b83c6 0x18fe0de82848c6b 0x16da2d5c5ab079d) (w 0xfbc2df45b787da 0xfbc1f685bc8b7f 0x191e1d8887c8c83 0x16a22dbc3ef0b6d)) (q (w 0x16d2328c4f70a02 0x4409d45b5866a 0x4ee0ab84268023 0x59a0abc2510acd) (w 0x374004403b8076 0x59e045835281bb 0x10b232ac61308f1 0x195416346c387ce)))))) (q (q (q (q (q (w 0x248c2c046c98922 0x140e31c85028dcf 0x1eda31cc32d0ad9 0x16dc09146f384e2) (w 0x155419b86c28e8f 0x1e960c281048d87 0x1d223d9c3e905f9 0x150a3dcc0130d0a)) (q (w 0x93c2b147bf8a0a 0x1f5e2ac849a849f 0x1fce18e83e90ad9 0x6223fbc3b1084d) (w 0x7a20c4c31d02c2 0xd041a147fb813a 0x8c60b082308687 0x11ba404c4350d91))) (q (q (w 0x77446a446f83fe 0x186e30d849e83bb 0x19e000857300cd 0x18fa2b9c2d7104d) (w 0x1bba409c12b122a 0x10ac21683a5065a 0x209e14b84489043 0x208421583a50cf1)) (q (w 0x1a7c3d0891a9043 0x1c843ce891a8f43 0x1e7641087a107e6 0x1444337832b0ced) (w 0x1e86056867e8a23 0x1e9a410c5051209 0xa5c35d47a7826e 0x171c120482b826e)))) (q (q (q (w 0x203e134880e8b8f 0x11e023848511b1 0x1ad2242c04101d9 0x72c2b0482d8a0a) (w 0xc00280ec905f 0xc00280f281db 0x29413b81069063 0x9de3ff8712814b)) (q (w 0x9e625182790bed 0x1582026c04d00fd 0x15f406d44a383aa 0x1aba000c08b0002) (w 0x36e102808b826e 0x1eba2b0c3290fed 0x77c121457d826e 0xd1e1a385908f5f))) (q (q (w 0x143a2c8c1370f29 0x155c35c450f84e6 0x1ffe1d287488fef 0x1b8a41bc64b0509) (w 0x20ee36d86df0936 0x20f6094826f0c05 0x13ba098c1310d65 0x1dc435842018402)) (q (w 0x15742ab871a8ee3 0x1b7c0b0870e907f 0x4f609e86689087 0x1aca422c0570d71) (w 0x211e35386b9004e 0x19ba0a0c1410dbd 0x1bca424c6ed035e 0xfcc2ce46f3843e))))) (q (q (q (q (w 0x56406882449097 0x215e12e863e90ab 0x44e33f81130d25 0x1bba42ec2970e0d) (w 0x138242fc683076a 0xcac3a648658656 0x1a441da872090d7 0x21de1f9869e90eb)) (q (w 0x21ee34b83f30de1 0x21f638d83f30d39 0x1ada43bc8770e41 0x212c3454887925e) (w 0xcac398467d8cfa 0x212e215842d10be 0x19a442fc1170cfd 0x1ba403086709113))) (q (q (w 0x1bb42d386ea9127 0x19be34186ef0cde 0x4140848381014d 0x6f40df8510814f) (w 0xe0413881f48703 0xcb4349812b0cd2 0xfcc21782130d52 0x1e1c01f866083eb)) (q (w 0x1de43a341f583ea 0x188c19a852d0a02 0x1acc163874d0ffe 0x4ac35b8177096a) (w 0x7d4109821b0d4e 0x24ec09541f5807e 0x44c42f86690426 0x7d605f81f5021e)))) (q (q (q (w 0x1aca3a3c8030d61 0xfc43347ff8966 0x132428e480383ea 0x132632e87350ca6) (w 0x12443a7877902ad 0x14042de84bb0d62 0xcc419a84c909fe 0x188c3d885ef084e)) (q (w 0xb1c44087430d52 0x1adc46886b30cae 0x9b433486a70436 0x200c087811310be) (w 0x1ae405f803f03ea 0x7d608e88d082af 0x11ca264c1290a1d 0x9742eb450f8bc2))) (q (q (w 0x3ac26485c88a3b 0x200e49a88a08b93 0x1dd4147837d1121 0x219c298818886fb) (w 0x1bdc34286f50e92 0x7c2298c6f90dae 0x72c298835d06fa 0x12cc258843b06ee)) (q (w 0x1e921bec21b0426 0x24ea298c2710506 0xa441e346d7823a 0x1be6195887c8deb) (w 0x1e9638d875f0e2d 0x1c4c13b88090e31 0x1b8c390871d0e16 0x76e0ed87ee9013)))))))) (q (q (q (q (q (q (q (w 0x1c62166c2cd0959 0xaac1cd44ad8f4a 0x4041e980ec8557 0x1fae3a187ea8f4b) (w 0xf1a2e4c2170b91 0xe74160844d11a6 0x24a430142c1872e 0x166613985988fdf)) (q (w 0xce61cb83390739 0x19b243ec4530fd5 0x1b8c36d86df0b4e 0x12240ee88048b4f) (w 0x98404184c50a3a 0xa143d2800883bb 0x85c0ab451d9162 0x16e41be86ac82af))) (q (q (w 0x55c35c80bf007e 0x55c3af86b482af 0x1ae401f821b0d6e 0x55c43586b282af) (w 0x133a0abc6a9007e 0x1d6c32b87430a5a 0x4aa1bec32b08a6 0x19a410982170dae)) (q (w 0x55c267c11310be 0xd7435a4157817e 0x12d436981568a5b 0x14cc128865082af) (w 0x1ec430887790e9e 0x17d42f8860d0c46 0x14ce248842b0bde 0xfb427085b50d91)))) (q (q (q (w 0x1ac40b0853307de 0x1ae401f84d90972 0x14ce22086b30d6e 0x1adc1da875f0d71) (w 0x194643e86ae8b6b 0xfc2da86b50a66 0x133c35986b7076a 0x1a9c05f821b02ae)) (q (w 0xed401f84e082af 0x1aa4195821b0d6e 0x133e25986b3097e 0x44c42f86d70cd1) (w 0x85c09584cf09c3 0x1aca267c0bf0426 0x114c27a82730692 0x85c3f587490256))) (q (q (w 0xed426786af0426 0xfc0ab821b0d6e 0x1acc43286a882af 0x1d7c35a850f097e) (w 0x1ae410d86b7007e 0x86c35b83b502ae 0x84c09580bf09c2 0x10ec23940bf842e)) (q (w 0x2fc3af86b50bae 0x4ac35b825d076a 0x1ae4109821b042e 0x1cfa05fc157007e) (w 0x5f427a8285021e 0x98431480830a96 0x1aa419582a90d6e 0x133e25986b3097e))))) (q (q (q (q (w 0x14c142810f0e99 0x1aa4359832b099e 0xaa413084bf0966 0x60404d851c899f) (w 0x20c430824302fa 0x138613081e30c52 0x13842e4887d0d65 0xaa426786af0876)) (q (w 0x85c35b812b076a 0x55c05f82130436 0x114c40640bf807e 0x1c3c3ee82e682af) (w 0x12442ec42a98e2e 0x133e10c867e85cf 0x124432940bf817e 0x143e2d3868089c3))) (q (q (w 0x8ca28ec2710f91 0xc7411b4233863a 0xc6e20e831a846f 0x1eca189c41b0625) (w 0x3ac26445338826 0x169e18e87428993 0x16b22dac4170c8d 0x156430045ad8aae)) (q (w 0x104e20986c28b93 0x55a2b0c55b0ac1 0xc7401341578ab2 0x16ae18e85aa804f) (w 0x222a2ecc27f0f4d 0x156c39f4601863a 0x106620c85f28c53 0x20aa2f9c31d0dcd)))) (q (q (q (w 0x10543ce441d883a 0x191e01f8846882b 0x4ea336c31d0f45 0xc74132413b8ab6) (w 0x16d62ad85b484cb 0x173a20bc4170ac1 0xc74118441b8836 0x15862aa863a8463)) (q (w 0x1c1a20ec27f0839 0x199a154c7190552 0x1d522e7c67107d2 0x11fc21d44f989f2) (w 0xfc3fc87488c77 0x1b0e25c86ae8ccf 0x199e35b86670d69 0x1b2635583a90cfd))) (q (q (w 0x1aba333c6b70cce 0x1b4e25a82818502 0xd6447282170471 0x79402246e784c2) (w 0x79627983db07b2 0x58442181af0ce9 0x213c49f878e8ceb 0x7860f0823e8e2f)) (q (w 0x8fe3f5875f0f85 0x2012333c2190ccd 0x97c499473f84e2 0x1de43bb85a88eb7) (w 0x9a2d4c4910c22 0x14540414027865e 0x1a8a197c21304c2 0xc7435345158982)))))) (q (q (q (q (q (w 0x2403681208ef3 0xfdc12280e901ca 0x1c223c7c169059e 0xcf211fc7eb047e) (w 0x1cfc142479d817e 0x1a8a2b8c8630ae2 0x8fc256473f817e 0x1a8c2cd8472847f)) (q (w 0x148c3cb8694895b 0x1b6c2878453023a 0x1b8c08786e50dbe 0x1d4408e869a8a1f) (w 0x1f0c34ac74d110a 0x1a143f5810f08a6 0x5dc2df88668f2f 0x1c1c095850109fe))) (q (q (w 0x1fac3a487970e36 0x19e227fc685021e 0x219c2078877023a 0x1d0c2f784ff0e32) (w 0x43c342850f063a 0x12b41098219042e 0x1c32256c667017e 0x12b227fc10f0d2a)) (q (w 0x12b605f86a30982 0x117443385b70ec5 0x1ee4291850108be 0x1d0c31e8213042e) (w 0x130c377445d8d0a 0x143e3a6832b0a03 0xfc05f86a308ba 0x21f4386445d8d0a)))) (q (q (q (w 0x1a1401f845d0e42 0x1f7c095445d8d66 0x1a8c2b881128a47 0x117622e84ad017e) (w 0x1172256c2710f51 0x2fc35184c10432 0x1cd428f445d8f3a 0xb9c28f45718c42)) (q (w 0x18f430e872d09a2 0x244c44a42e78e86 0xebc26a831f0666 0x1f0c33d8435076e) (w 0x1c7c38a870d0d22 0x181c3a1861d05ce 0x15c418f42e78cba 0x10ec0ed8376863f))) (q (q (w 0x114c18f41db83c6 0x83c166818e863f 0x213c12080ff01ca 0x5a4142812103c2) (w 0x1c433e868281ff 0x117407f83b5023a 0x5a41fb823f0bde 0x4ac12e8285021e)) (q (w 0x1d0c1098587042e 0x1adc35c873f007e 0x1cfc25e843b08e6 0x1cbc27f40718432) (w 0x6f417386b281ff 0x161c3e6823f0256 0x84c038845d0706 0x63e0d282170432))))) (q (q (q (q (w 0x1c40c788631011 0x17240a4803a831f 0x188c222847708f2 0x19140f6872b0c1a) (w 0x5dc41d83d70c7a 0x114c248843505a2 0x1b7436d812b09ee 0xc7437286e10dbe)) (q (w 0x13dc1da868c8077 0x1d0c31e851f047e 0x5243fc871e8293 0x18f410c84530a3e) (w 0x1cfc0c8803b0e86 0x1cc40388213042e 0x64401d823f0e5e 0x86410980710e7e))) (q (q (w 0x13f43aa403b842e 0x24c429a88df06e2 0x13f4046414984a6 0x16dc3da81230baa) (w 0xcdc1d6856d11be 0x19e4087840f0826 0x1a7c13886d7050a 0x124422b84550292)) (q (w 0x193c2f78177086a 0x18b416386130b4e 0x1402046c31d1102 0x2343318443061a) (w 0x10d43ab861308ee 0x4ac18e82c70922 0x1a3c37187131012 0x1c7439087190e16)))) (q (q (q (w 0x86410b818f0076 0x1c422e83830426 0x14d43f486fa8077 0x236129893107d6) (w 0x52610985870e7d 0x19920c7c0710d4d 0x78608e83b5066e 0x7842c789310b29)) (q (w 0x78618e86630922 0x9243a7891d0b1d 0x13d40f881e1050a 0x21f431e864f0a3e) (w 0x11740c7831d0e86 0x864109803b0876 0x1ac42298149042e 0x3fc291418f8d72))) (q (q (w 0x1d0c327808d0d36 0x1b6c382831d0922 0x10ec22e818f0e1a 0x864109803b00e2) (w 0x1adc3598149042e 0xec25e873e8077 0x1c6260873e8077 0x6bc013403b8076)) (q (w 0x2361ae83d8804f 0xea07fc8e10525 0x6843ed403b8f3a 0x1c020a4c26100a6) (w 0x18a42e686f70832 0x150c21784f50bde 0x484080866f0a22 0x1a14004806d0f1e))))))) (q (q (q (q (q (q (w 0x10402d82cf021e 0x1b9c11c83f70986 0x86410b83590256 0xec13082830426) (w 0x16c402740418e7e 0x8e41fa83f7041e 0x84c10b83590dce 0x12f413084c30292)) (q (w 0xa141098052809f 0x12f4130804f0082 0x2012020c03b0e7e 0x20c21d88d502d2) (w 0x12dc02084bd03c6 0x10601d82610e7e 0x1abc334831f0d51 0x4aa027c6b30d6e))) (q (q (w 0x4c402740538b32 0x1043bc404f89ea 0x1acc32886b680db 0x1b410c86b70d92) (w 0x5263d585ca80db 0x1cf419584c30da9 0x86434086e30db6 0x63e39f8041063a)) (q (w 0x117c38484fb09f1 0x4ac0bb87eb0e92 0x219c3a682f5066a 0x786087850e8343) (w 0x78410b82130341 0x1acc39f810f031e 0x1b641f088c8831f 0x178c0f8853f09da)))) (q (q (q (w 0xd8c24785ef09ea 0x114c1958321085e 0x1b8c36d86dd0daa 0x1aa20d0c43b063a) (w 0x63c26181a110d6 0x1b439f84bd021e 0x7920d0c03b0082 0x144408e876b06ba)) (q (w 0xc74433874d07c2 0x63c26181a10dbe 0x12f421d8041021e 0x1cfc0a4873f00da) (w 0xed4267403b8076 0x106a01dc6b70076 0x35c1f4859d0f26 0xee3ce803a8083))) (q (q (w 0xea036c2730c7d 0xcac18d403b80e2 0x50e0a1821080e3 0xf741a283e1112d) (w 0x100c1ed414987be 0x1aa43c186b0831f 0x78601f85b88343 0x1aa2085c0990215)) (q (w 0xa240f2c6b10836 0xd3c1a3420f8d5a 0x96012839a8427 0x86616c82e507b1) (w 0xf6a11fc0ab04c9 0x1e8435540338066 0xb3640086a284cb 0xb32168c1a50509))))) (q (q (q (q (w 0x1d42b442cd8986 0x9e030802680eb 0xa46148835b05b1 0x2a606781fd0151) (w 0x7f62ac85530e35 0x6e00f801b0735 0x7e2a985550e31 0xd140d0c1a10d59)) (q (w 0x106c117874e85b3 0x184c2f3864f08f6 0xc7416386610e86 0x8be00984910aaa) (w 0x4c18e882f0325 0xa3414784088327 0x12cc16c8890858f 0x4dc2c9819e85b3))) (q (q (w 0xf8416c42e58026 0x23ba16cc2c7063a 0x12cc21d81a10cbe 0xb62173c31d07c2) (w 0x220a16cc4b10aae 0x5217ac005012a 0x72408e84d7044e 0x56182830305fe)) (q (w 0x13c410d82f50eb9 0x1ae217ac37506fe 0xb5c11742d985b2 0xc6e35986b1045f) (w 0x64e12980d70325 0x1aa2117c22f0d65 0xb6418dc3e10636 0x138428d8662863f)))) (q (q (q (w 0xc86009832b0cae 0x1aca18fc31f0d59 0x4e43e8433385b2 0x7a61b081e88273) (w 0xeac16a829b0271 0x1aa4352837d082e 0xf2c06c86b30d5e 0xec4488345079a)) (q (w 0x22042f282c707c2 0x197430386610f0e 0xb6400f831f0972 0xb5209cc013063a) (w 0x4e435b431f8536 0x112c27641398d5a 0x12e418d43478a52 0x8840f4431b85b2))) (q (q (w 0x7a610d84ed09de 0x6621a7c31d0341 0x181c18884470996 0x21b409b82e50b2e) (w 0x1a942c0865d0ca6 0x4c35786b3017e 0x56425e86a30d52 0xd14272834f091a)) (q (w 0x15a427a831d1122 0xbd4149830305f2 0x8b41f0831b058e 0xcca09cc13905b2) (w 0x1ae435681390aaa 0x7f60fe87208273 0x1c3a16cc55705cd 0x8be18e8657045e)))))) (q (q (q (q (w 0x4e41cf86a905b2 0x15ca16cc6ad07c2 0x222443342e78922 0x4c18e83e1002a) (w 0xe7c1f086a9045e 0x155c1bd8409081a 0x4e416c86ad0782 0xb6632b86b2845f)) (q (w 0x12c416c42f58d52 0xf8418e839f0d52 0x4e635c822f0272 0x1ab4289841b0d61) (w 0x4c18e88810bca 0x1db2117c3e10d52 0x21fc34442a7854e 0x19843c187870e26))) (q (q (w 0x14cc34b42d98026 0x254279431b8dd2 0x792015c3970056 0x144c18e88810bca) (w 0x2cc06743338026 0xa3448b40a38146 0x96612c86a886c7 0x127426a43718ada)) (q (w 0x195c22983ab07aa 0x1a7434d84170656 0x179c17e831b0d3e 0x1d0c33085ef0c3a) (w 0xe6217ec013063a 0x4c1b8431b868e 0xdc63e3803a868f 0x15bc3588161046d)))) (q (q (w 0x4c28983cd0bd2 0x13b40e583450d5a 0x1a8c259843b09de 0x8ba11bc3e1096e) (w 0x10ea117c2370fb2 0xa3427680ff81fe 0x1f1c1a74237851e 0x8dc1a283e106fb)) (w 0x8be1178139119e 0x135a11bc55b0ddd 0xaa0aac11502aa 0xe661c98891089a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(8,10847144907794660253719),(9,95),(10,9187564037727346466961),(13,118761685377159),(14,15975159617400802197518),(15,136355549028477),(16,118211594215559),(17,118761685926023),(18,972895728220422279),(19,37783101309046414865981457),(21,73450582442805770187129014),(25,66499000725604620498452614),(29,136351723815006),(31,63),(32,34156102417216048789192733),(34,914332989407846546),(35,130305953980587),(36,114852675792886373519163437),(37,139100906021032),(38,62870046285209169762017416),(39,614092315047473108941158744111),(41,1139544861915381928),(43,13577366650333239574576),(46,8486470663288824971398),(51,2877773149089082458118),(52,96217066512527),(54,139099832058001),(55,1094498968963571890),(56,12322934004626561294350),(58,623997044361407791259945992392),(61,1103514961828012178),(62,673463562802440916150167601159),(65,1094478076094898346),(66,1121529913046163637),(69,126447528566823),(70,1094495670428688586),(71,1094498968963571893),(73,819740354534367366),(79,73450582456316567458594962),(81,65289927079803932852248712),(82,76472675473257231524511897),(83,465519862336850895076083253388),(84,534854175943384603354314457224),(91,1094493471136735379),(95,100613904646191),(99,1253439),(102,309519165923766793322409361440),(109,11438017187702769074223),(110,842259452384067718),(111,1094495670428213395),(117,16980582641),(118,119857237680263),(119,119859250954395),(120,9187577560622870315190),(127,70730536242161002097557708),(133,133605830647955),(136,1139547610761887858),(137,10470228001),(138,74962293209714411527602344),(145,222104838832168),(147,9335151499467107565724),(152,131951059410991),(153,13208413748962376736809),(156,76171292748756839694975035),(157,7708187196958688130282974318657616),(158,10470162465),(160,8855274904080005603375),(161,73450729886136376067539078),(162,120410617364555),(163,1548475),(164,4442347877523953961508349472407574),(167,37783396492988639789695036),(169,316949223900415307494430392345),(170,9150670557826466250928),(171,13577348635934461386769),(177,32340684347767820887670790),(178,13355924648406880313355),(179,34457559077345613054541851),(185,1058448728246075526),(191,8633918497494601515146),(196,38689574254271261716135983),(199,1139531116342124698),(201,73446966471072129072193565),(203,1892430),(208,70730204155683842242003006),(216,134154512908402),(217,1058466323049701515),(224,132503232192657),(227,111829918476942290041921591),(230,11585118260682304167978),(236,1878064824006098994),(237,623996742166819354150025224366),(238,626471110977417104378448765102),(240,68725584363552),(242,12766200854575686836250),(244,9187577560622266245306),(247,38689094494803559316799526),(248,1099011914909573335),(250,132503768899729),(254,1135043461646393468),(256,1094498966950027442),(261,93694038682141518159069203),(262,626472622208523650349258932396),(263,12766281934770598952986),(264,1094477526070509718),(265,34759827421229969580310534),(266,16711606444),(268,8634067138824709456011),(270,1094495120404078731),(276,102266258841655),(279,41211017378985272475186515465773629499),(280,11585037196439035723823),(281,1414163272303001626),(282,1396179110363324454),(283,136353267327054),(284,130304208887976),(285,79170139185167),(287,1396198905330753591),(294,1049465171377447046),(295,14314948153214964662301),(299,990912328102273181),(300,16107814993),(306,117657945169943),(310,12684951709),(315,9150639005139001606187),(316,9335174031210683146397),(317,1035947225669755014),(318,128107534688406),(320,126457662332999),(324,16913219677),(325,216059672625224),(328,8966171583096624423118),(335,118207567044679),(339,968386083560824967),(340,7505115550093248009750285254524978),(341,1040450275608486038),(344,76473708734147778764562586),(351,1094495120404390089),(352,626472622245376595656147402902),(353,1094502817254269129),(355,138553297944777),(356,626472622319213125292392939692),(358,11437913627451797725206),(359,846779546028318867),(360,12617777201),(362,27506161805062804009533446),(364,41210814329552107514491276442343030816),(366,1089992620221554834),(367,626472924476854018960980017339),(369,102816149733536),(370,38689426536200734379425806),(371,896306371543924372040243961903),(374,8634062630277010899082),(378,1080977166441316414),(382,185597556991171150771366124518105217410064882070028347),(384,9335174031210079281335),(388,113259361722383),(393,12322906976431257542726),(397,616567893005273939377871536278),(398,516155),(399,255043154254593399433229557778),(400,316950433453541338961536475198),(407,9335146978823103643808),(409,70729761208646091844313147),(412,9150553451042148909206),(413,1396211548909133874),(414,1974318),(415,9150580474289180573846),(417,132505379938449),(419,8855364967278741798944),(420,1139544862318100653),(423,70730204155683842242003003),(424,6775141880085588885621298107613254),(425,34457559077345613054541842),(428,9335169527061367193780),(433,121510666248348),(435,106390195055571873393016861),(436,981884786002575423),(439,8486430115490425069607),(440,16644497502),(441,9187460452737296728210),(443,9298276039463032750258),(444,102266795712559),(446,74962034874231479541055547),(448,113261577347153),(456,37783101309053563033845792),(458,7933045819780329840787),(460,601704149019999824456384463030),(477,119311441690777),(482,13577366650333306880080),(488,1504264403250921486),(490,1657386792527921231),(506,139100771729578),(508,37480131907821365445066780),(510,121510733349021),(512,55497418992198156086805039802011418694),(518,138553297944732),(521,12987070839973459787793),(522,7140032177226189398194074075979808),(525,12765628834750780792858),(526,316947410622438421332469669935),(527,139104597409979),(536,134155586650226),(540,1094503917571219669),(542,8154433776310325674119),(543,4464535454785588412448),(548,13208332681418425950255),(560,36271648864101102147436584),(565,1121530462063894697),(567,16980476085),(576,38690090862203211298308128),(578,981870491076804751),(585,119853948723275),(588,37783396483989687744757812),(589,13872528070710125273191),(593,38689869402176441069002778),(594,12550840490),(598,96218878574749),(612,139104463233197),(622,76473487157030168680571050),(624,316950433269073898224575283262),(641,15053083660431359901748),(646,9335174027361318961352),(648,131955220938833),(649,85768014356507),(650,1892398),(654,132502762291357),(658,12987052815129657344025),(662,120410953375858),(664,797232252337733780),(670,65289410570967669760229511),(675,76473708738656327737770163),(677,9335151508261589835914),(678,1630433370859986986),(679,1094495120403939478),(680,233105055793214),(687,213856219643910),(688,37783101309054662612598832),(689,213308745809960),(690,224851335921670),(691,224853617901608),(692,9187577558973267247304),(693,1914089222441615402),(694,4722789871817522135072),(695,3547451),(698,3514641),(699,139104597278893),(700,1094495120471548039),(701,3547417),(702,108202698242195238399959087),(703,1409144),(704,237503102304318),(705,3187015),(706,1121529913046409394),(707,12081045679),(708,3350823),(709,3219787),(710,1139540462124204220),(712,108203104088588605979025455),(715,3547439),(716,139104597401773),(717,1859759),(718,1585329197416046624),(719,17833685210871661313736710),(720,6383294111765882896523),(722,3547447),(723,227057741840443),(724,4237642543515028428393852329292736487647207468),(725,232760536037143348928926007322),(726,1711436585663037469),(727,1139544311555645621),(729,218258695880776),(730,1585333594590093344),(731,222659493994568),(733,100949254004974105169363023),(734,224306009833544),(737,16711516328),(738,37782916783059432370339869),(739,8633923006042299809964),(742,3383631),(743,981870490338172944),(744,3481935),(745,3514703),(746,3187027),(747,8966176069101918019757),(748,38689426680315922522431502),(749,3449175),(750,1974335),(751,3514711),(752,1974499),(753,3383643),(754,3416411),(755,3514715),(757,61147003124512628533347499552801423432),(758,65893393987040003142942866),(761,4722789854223926640666),(763,1139547611231781052),(764,1053958323832209555),(766,1925198),(768,4722789853673566847002),(769,9335151511563211866284),(770,626471413208682846405227020459),(771,3449191),(772,9150431837357522288792),(773,198465338834984),(774,3383659),(775,3416427),(776,109412398870107956040917039),(777,3481963),(778,2974049),(781,37480832969660159670714408),(783,103365838373009),(785,3481969),(786,2941239),(787,1099011914909311159),(788,4464634535077439209504),(789,1099011913835569335),(790,3416435),(791,995413729243398294),(792,1139531114798727325),(793,1925166),(794,972895731106341011),(795,63140926257734053179022696360545189960),(796,38689094629928591574695953),(797,15906685155),(800,224308761436232),(801,7969961830324536705174),(803,623994322211679260863409545230),(804,7969961829223346929810),(805,16174710961),(806,1892458),(809,38690238436163497690366014),(810,1914089222441812010),(811,508957341333971006),(812,8080646800016091431062),(813,15200693646216236204092),(814,230906032537662),(815,133605831188693),(816,235304079048766),(817,37783101309060161110409278),(822,777500098112323837167787278395),(826,594281947880267333963476230187),(834,136353804386393),(835,1139544860908757149),(844,13355929156955920621615),(848,16913465473),(861,316947410622438425180156444710),(862,96215388528745),(864,136349643120727),(865,1925222),(873,132506586898503),(875,11611119761),(889,12684861593),(890,1117012018358452376),(892,9298239962828331688015),(904,8597218685024632193230),(907,6936818039964275286150),(913,1094495120471548102),(914,1504246261309063238),(915,819738705199775883),(916,14832836817),(917,3383655),(921,16644243545),(923,12987232991552560046174),(924,896308694488260742),(925,3481903),(926,36574175471425634928164889),(928,13872496542763753201752),(929,227057741840446),(930,1135028616293875868),(931,131957099831405),(932,4722911482202540408894),(933,194072393007166),(934,4722789869618498879520),(935,14020088508102268911676),(936,1080990364070625361),(937,16107307089),(938,3099395317540793450536),(939,3481959),(940,13577938607485915824207),(941,120409073991837),(942,102266796662930),(943,4612231017210527285310),(944,116562259992721),(946,1589841045327085656),(947,91277699689437103546294314),(948,34156139324219942154534929),(951,1657386792527913033),(952,11142887365099632590862),(953,1094477525801844870),(954,138555110105300),(955,14020088512500382261301),(957,114852565094406983399596124),(958,139104596893867),(959,1139547611231568050),(960,11544101017),(961,38689574245281106435366974),(962,12684861564),(963,3514721),(964,3449143),(965,118211594018951),(966,120407060603014),(968,102814874558598),(970,13208386729564038815782),(972,139102986281120),(973,1409177),(975,3383607),(976,83568722632727),(982,139103053766856),(983,1094478076094881946),(984,3416445),(986,213310893555784),(987,12081004697),(989,12215238719),(990,139100771729562),(991,1139547611231649980),(992,1139547611231699122),(994,1139547611231748312),(995,2031745),(997,139104395567264),(999,990912328639307915),(1000,13208413754460270542886),(1001,136901748449451),(1002,128650578813027),(1003,1693419988130340967),(1004,16644964481),(1006,9298249016208954138736),(1008,136351657074840),(1009,8929070911221921120426),(1010,3449203),(1011,113809252556943),(1013,4722911475605470642238),(1014,12550840474),(1015,9335151511563211866289),(1016,12081045676),(1017,38689094625425541501812765),(1018,1918659564040838266886),(1019,2064513),(1020,138555109056627),(1021,950361788171845811),(1022,91277847263391892178780174),(1023,1892464),(1025,9298276039463033053394),(1027,114852675792886373922201692),(1029,1974350),(1031,1139543211641364653),(1032,1974374),(1033,1139509673046835345),(1034,10805714972),(1035,139102985822269),(1036,1139531116342493384),(1037,986406529451647123),(1038,1117027414004408500),(1039,136903762043084),(1040,9335174031209408135340),(1041,139102986403957),(1042,139100838338653),(1043,108202661326189092844003375),(1044,139102986403949),(1046,139104933027954),(1048,119859250946183),(1049,186372858675272),(1050,139104597278907),(1051,132503769088160),(1052,1094495120404332698),(1054,1139544862251368629),(1055,16913399937),(1056,134704738697353),(1058,13577938607485915627568),(1060,8855364976073895190575),(1061,7140022271288023457899419649409056),(1062,1094477526070542490),(1063,102815948423322),(1064,8929206035155875692742),(1065,1094495120471548054),(1066,103366642720795),(1067,102815948341393),(1068,136905573990569),(1069,118211594494102),(1070,8855473044873370263623),(1071,10200817681),(1075,4722789871818059005984),(1076,38689094629935189986885658),(1077,38689795615215540735819808),(1079,896342341883292443312474710090),(1080,13356005721448725102666),(1081,38688873246482259215908886),(1082,1135043455740772441),(1083,1135043456009175133),(1084,16711581868),(1085,1135020366264770638),(1086,38690090848697360352739390),(1088,228707009282110),(1090,38690238337073308623962141),(1091,9150148060545298989081),(1092,10201727009),(1094,4722789855323169898518),(1095,34156139369259239916372048),(1096,8486475169637500305608),(1097,8043708236831480209423),(1098,13208413754460270772294),(1101,1139547611231781084),(1102,1058466873409683661),(1104,9298276039463033012434),(1107,132503232192680),(1108,102816283861146),(1109,134156726722611),(1111,206716307144729),(1112,139104060407995),(1113,120960976576539),(1114,1040449725516660871),(1116,2039980),(1117,13651153627726985224245),(1119,972895731106144394),(1120,309517956997911143298609086504),(1121,132503701921952),(1125,1139545412208001192),(1126,6775131975356348764950071230414920),(1127,139103053611165),(1128,132503768924305),(1129,1139544311555875029),(1131,12322848430735546228806),(1133,6937420966373282454330931436748870),(1135,1630361895557636173),(1138,139100771664026),(1139,986391685037965469),(1140,1040450275608019079),(1141,8929066404872709161106),(1142,118207768879242),(1144,70729097265498520244568235),(1145,129205167038618),(1149,9298280542513911234761),(1150,139104060407965),(1151,139102986149997),(1152,1139539913106481325),(1155,9335174031210750632136),(1157,9335174031209609765079),(1159,1094478076094898330),(1162,16980091048),(1167,9335174031760506552529),(1168,1139544311153000629),(1174,12081045649),(1176,114852675792881974466011165),(1180,1094478076094881962),(1182,1094478076094660755),(1183,103366643761299),(1184,1695790),(1185,1695856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573021,get4 s2573021 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573021 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641bec34506f9 0xdc41b1822d07c2 0x3fc01543998026 0x8b42ad827681ff) (w 0xf841be80fe84ef 0xe642038509045a 0x135a07fc22f0272 0xdc407f422f837e)) (q (w 0x1f6417e40ff8026 0xdd420582ef0d5a 0xd8c25c8891068a 0x11c429583e10962) (w 0x1aba177c13901fe 0x181c35b86b3112a 0x10cc009831d0cba 0x8b41c9802b052a))) (q (q (w 0x3fc25c84b10fb2 0xeac18f84468057 0x36432b8453026e 0x1adc35986af0d4a) (w 0x179c30383cb079a 0xc7435486610cba 0xd1435680130fb2 0xa4c15a84b90056)) (q (w 0xbbc20384050962 0x3fc25e86a307c2 0x12c43ec402b8272 0x4c07f802b0076) (w 0x43c30f88888057 0x7140df88ca81ff 0x8ce2898232838b 0x112c14983750725)))) (q (q (q (w 0x17dc21d830308ca 0x88409589150b32 0x1414294885903d2 0xae09c822d0056) (w 0x13b20f4c4a9045d 0x4f41a288d10a76 0xf84433810f069e 0x12cc21d839f063a)) (q (w 0x8be00981390056 0x92409381c502a9 0x1c4c06b82d70b56 0x156c13b82370d3e) (w 0x4e41f084b7045e 0x102c18182ff06c6 0x716009802b06f6 0xcca117c51303c9))) (q (q (w 0x7161f081c50fb2 0x43c11bc8d11111 0xe7c18e83e110ce 0xac3e3801304ea) (w 0x101c1dd8139038a 0x71601581c50272 0xf840e2831d05e9 0x109a0e2c02b073e)) (q (w 0x1f64330878704b2 0xc741f084b10026 0x1ab40e2802b073e 0x8cc45583cc838b) (w 0x178c2fd856f0a26 0x10a2119c0130bde 0x3ac089823304b2 0x9241e08505073e))))) (q (q (q (q (w 0xdec09386ad0026 0x7141f081390a0a 0x7141de88cf0056 0x189a015c1390056) (w 0x13d443741398eea 0x220427087830c1e 0xac35341c585ae 0x84401281428467)) (q (w 0x50e00981c4804b 0x19aa00fc01f03f9 0x19220e2c673026e 0x2d447441fd8c6a) (w 0xbbe009856c84ef 0x106c01b805f0001 0x17342f183150796 0xb5c196842d0bde))) (q (q (w 0x635886690026 0x68410783ab02cd 0x5fa02fc5e50d6e 0x17c44041678ee6) (w 0xbbc193832910ce 0x2e4108405f8026 0x10c06e413f827e 0x1e0a06ec083121e)) (q (w 0x197c45083450bba 0x1b8c2a984b30876 0xf8436a86dd0dca 0x21540cd420f8056) (w 0x15442f2873b079a 0x177435183091102 0xc0c0aa81a50392 0xb1c350840905fe)))) (q (q (q (w 0x10ec32f88a1068a 0xf84107825f0966 0x66e009840d096e 0x1aa4000c8890001) (w 0x89c07a83e10fee 0x10ec32f8409002a 0x10340cd802b0966 0x72444985d88337)) (q (w 0xbfc1818155034a 0x76c36582c70812 0x1bec32f84b70d7e 0x1c042a984b30876) (w 0xac0cd86d90e06 0x217c31c41c98026 0x2fc00a83690ce2 0x12dc20486bf0aae))) (q (q (w 0x89c259843b0cbe 0x66c37487030392 0x56009840d07c2 0x17e26c838300bd) (w 0x90412280e10ee5 0x7f4003817e8337 0x1e440b3417f8c92 0x76e0f185848393)) (q (w 0x1b7c35183790285 0x7c36a86dd0dca 0x1fb40b5812a8287 0x5443c88167048a) (w 0x50a0b3c25f050a 0x4c00f86a3017e 0x5fe111817e8287 0x5fc1bd8223078d)))))) (q (q (q (q (q (w 0x5fe12f824309d6 0x59c087811b05b1 0x197c45083450d52 0x1e4400f83e102fe) (w 0x4ac12f80dd0f76 0x77c0e4824502d6 0x50c12f87910486 0xac00a82c70982)) (q (w 0x222206ec40d07c2 0x2d400b805f00fe 0x10f4474801b05fe 0x5e1f0801f058e) (w 0xe741bd80b5078d 0xe043cd401b8046 0xf1c2f78285084e 0xf3400b85e3073e))) (q (q (w 0x1aa412f80d10202 0xc141a283e1003e 0xabc00d83750812 0x8aa00bc013058e) (w 0x5f4142801b8236 0x90c0ba81df024a 0xc12f8017048a 0xac0a1813f0f76)) (q (w 0x5420684c107c2 0xda4190401781ba 0x1c0426086bf017e 0x1ba438186fd0dfe) (w 0x541f0801f002e 0x47400040178026 0x202fc0f507c2 0xa14110883f125a)))) (q (q (q (w 0xf84354883f00be 0x1a9c113825f01ea 0xac00b86ad0003 0x68200bc015081a) (w 0x7c1f0805f807e 0x197c4508345002a 0x15a200bc0170876 0x17200fc89109d2)) (q (w 0x404142407f8176 0x10340158000817f 0x63568017002a 0x12c40004015897a) (w 0xdd41bd8890802f 0x19743c480da81bb 0x12241bb40db8026 0x50e121824704c6))) (q (q (w 0xf341a2877509e1 0x97c1f0824301a2 0x212a0b3c01301ba 0x19843c38609021e) (w 0x1b320b5c0130f76 0x19ac36886cf02ae 0x88c09581bd01b6 0x77c0b5811b050a)) (q (w 0x179430e81670396 0x1a841f088810e86 0x4c3dd86a304be 0x425c8017058e) (w 0x5600a840d0466 0x50c24481030105 0xb1c20680dd0272 0x5e0f180010972))))) (q (q (q (q (w 0x36e1ba837f0c55 0x5611980170029 0x5e44884e50ad1 0x3441248227014d) (w 0x13d428383cd0a6e 0x22442b4834506c2 0xe7c2f287b1021e 0x8a432b88810ada)) (q (w 0x155c25886df0656 0xf8436a86e50d8e 0x1024182840d0056 0x12f416384b901ba) (w 0xae0098001002a 0x141c120816d10f1 0x97c2588569003e 0xe7c3dd82f4803f))) (q (q (w 0x12f401584b1003e 0xb1c00a840d07c2 0x123200fc0010972 0x5c05b80b902e6) (w 0x40c4264017804a 0x5c0ed84890106 0xbe418182c7081a 0x36c20484b1097a)) (q (w 0x400a84b9003e 0x13ca000c6ad0466 0x1d2c425401583fa 0x5bc0768008802f) (w 0xd8427483f50486 0x32c142401f84c2 0x7c44883c70b0e 0x166c06e85af024e)))) (q (q (q (w 0x411982610982 0x9843f08602803f 0xae0098742804b 0x5e00987d9002d) (w 0xbfc181864b02a9 0x37426285af0816 0x5a053c0010876 0x942858609021e)) (q (w 0x1f641a340b784c2 0x32e036879a8173 0x2dc05c810f027a 0xf8400f80a70966) (w 0xfd200fc0010466 0x7a05bc2610bda 0x139c20f401f86c6 0x2e6244847f07ea))) (q (q (w 0x2da06dc01310d1 0xf1a05bc36109d2 0x5b405b88910f36 0x49c18182f9091a) (w 0x2e446983630816 0x8cc130801f0972 0x84227401f8002 0xb040fe80bb0596)) (q (w 0x24f412184e709d2 0x9428586090202 0x8625982a504c2 0xa143cd817d0335) (w 0x101c010811b054e 0x682010c261119e 0x5405bc3450f8e 0x2dc03f40158876))))))) (q (q (q (q (q (q (w 0xb2c0f481750006 0x233c25b80150e52 0x182408088e5127a 0x84130843b0b5e) (w 0xf840008233003e 0xf84304810f002e 0x8421d85af04c2 0x561198001003e)) (q (w 0xa143cd817d0e2d 0x86130811b054e 0x474158804f09d9 0x1f642d786090202) (w 0x12f425880b90d46 0x233c01080150972 0x8cc130801f080e 0x124c35840158002))) (q (q (w 0x5601f8014803f 0xdd418d80ed0175 0x24fc1b181270ad2 0x884113823911ca) (w 0x107c181881f10b2 0x141411980eb04c2 0x2392010c001002a 0x14c11c87ef017e)) (q (w 0x11ac29484690442 0x9ac16f88cf103e 0x14140108407080a 0x560008233002a) (w 0x8648780430105 0x29a021c2690bad 0x1f6425984b706c6 0x4c00a82330076)))) (q (q (q (w 0x13c080832e809f 0x540f18243042e 0x13e000823304c2 0x5c425884b903b9) (w 0x8cc02781e307ea 0x852027c0150002 0x4fc004802104d2 0x86282862b06c2)) (q (w 0x8421d80430429 0x5402782330602 0x4c24040018002 0x860098386802b) (w 0x10aa021c013085d 0x4c1e7404f8026 0x1fe00983cc80a7 0x10b2041c0130795))) (q (q (w 0x4c21340a78026 0x2e6009838a816f 0xe2205fc0130719 0x4c18a40dd8026) (w 0x49e00983168207 0x219a09cc0130631 0x4c3af413f8026 0x556009873c8287)) (q (w 0x223a0b3c0131119 0x4c3a4416b8026 0x5fe009858082e7 0x22020cdc0130cb9) (w 0x4c33041a18026 0x76e00985508393 0x23320eec01306a1 0x4c30041e38026))))) (q (q (q (q (w 0x84600988da841f 0x171210ac01311ad 0x4c20042178026 0x8ce00985a68453) (w 0x1d32131c0130ed1 0x4c33142698026 0xabe00986ba854f 0x1cda158c0130c51)) (q (w 0x4c32942c18026 0x53e009814e858f 0x10fa165c0130a49 0x4c0c442d98026) (w 0xb7e00985608313 0x1fca09dc0130275 0x4c0f742f58026 0xbe600985d883df))) (q (q (w 0x128a17ec0130be5 0x4c43e42ff8026 0xc1600984e08603 0x1faa18ac01306cd) (w 0x4c44243178026 0xee009803a8633 0x52218dc01310d5 0x177c05c40138026)) (q (w 0x99613286a48293 0x1f8a0fdc1fb1041 0xc763e982610442 0xc7e1d683b30b79) (w 0x187405382f709a5 0x11b217bc3310bde 0x5f43f8427d84fa 0x7243c380b6865f)))) (q (q (q (w 0x132199c55b074a 0xfc16f404d80d6 0xd3e0b0820e868f 0xbb21a8c3b5009d) (w 0x1f8a04bc0e7012e 0x1c442944367894a 0x64e1f5819286d3 0x6821b8c5df017d)) (q (w 0x15ac0ed41d983b2 0x1ab402086b086ef 0x1a4c35486a70d66 0xde630981da8083) (w 0x12442aa802b0cb5 0xdf61f3859c86f7 0x29a1bfc09d03d5 0x47c42b4381866e))) (q (q (w 0x17dc1b343878f36 0x10a0bec17d030e 0xfa402943898656 0xe2e2e981c880a7) (w 0xd921bbc2d706ed 0xd961ba83d30136 0x12c42f082010b8d 0x5020efc1df0252)) (q (w 0x5060ce819f0cea 0xa120cec38b0b75 0xfcc1774201865e 0x35c029432f8aae) (w 0xa5c0a481c880a7 0x52627b82c681af 0x11f2163c03f029d 0x754107437986f2)))))) (q (q (q (q (q (w 0x2fc1b58354871b 0x17e417643558172 0x1212073c00701ce 0x7cc10043938132) (w 0x55619581548733 0xeb61ee874507bd 0x1aca16fc32b05bd 0x1d6435943af8aba)) (q (w 0x4fa1dbc6b10d52 0x156c00a43bd874e 0xf0607587f6802b 0xe9c1e3c0ad0171) (w 0xf3628287ee8797 0x86c3ec821b0075 0x13721e7c6a9096a 0xe9402743d38252))) (q (q (w 0xf6613588e687af 0x77a1f5c50509d9 0x155c18a41df896e 0xfde13f8766862b) (w 0xe221c0c55d0701 0x1f3c10c43898aba 0xbde2ae82f68433 0x5f204bc007012d)) (q (w 0x1554182417d8306 0xc662ab8318860b 0xc02190c55b0641 0x9fc17244018ab2) (w 0x5262a9814885cb 0x54a18dc55d0635 0x520a9c13708a6 0x102635b8015874a)))) (q (q (q (w 0xa4c2a183030bed 0x141423384650096 0x12612880488097 0xee35b855b0075) (w 0x1f42137c26f1241 0x1adc35986af0502 0x18433b440b8d56 0xee10d803a881b)) (q (w 0x8210bc491042d 0xd4435b421b8502 0x221c35c43518f8e 0x432207c67f0d5a) (w 0x3be07980ef007a 0x792079c11b0959 0x79c279441781a2 0xfc17741e786c2))) (q (q (w 0x126c35b43618512 0x144c17e44198d5e 0x1bbc18d87188837 0x10a630a859c884f) (w 0x62e3df818b1135 0x103a051c3bb0145 0x142c343440f807e 0x3be07781068857)) (q (w 0xf7a010c2970041 0x222216ec3dd05ba 0x2174376442d843e 0x8c1758032885f) (w 0x8a2019c08d06ba 0x1aaa175c72505e2 0xbc61cf83a50af2 0x44a21ec10f0c3d))))) (q (q (q (q (w 0xea406b443f84be 0x10f2221c6ab04ca 0x88c171443d887e 0xb8e087843d0372) (w 0x10fe33f803f0885 0x1aa2221c7d90d6e 0x17dc35a4445824e 0x40e16b8102888f)) (q (w 0x216216bc4910789 0x58417e43c58a0a 0xec13a860885fb 0x11363ec81728897) (w 0x23ea227c8390001 0x18c172445589b2 0x2bc105406382be 0x57e0fd87be815f))) (q (q (w 0x1adc0fdc3a504d1 0xe94180420b8d56 0x82c3a886b70d66 0xfda105c7d90d56) (w 0x181c413430182c2 0x4e4172819b08ea 0x1e2a09cc2970716 0x62c0af43f786ba)) (q (w 0x117612d87ae82bf 0xcca12dc25b1271 0x45c134446787ce 0x1fe420c4117865a) (w 0xbee17d85448833 0x8a235c5df01b9 0xa9c35940239006 0xa403e42a78d72)))) (q (q (q (w 0x1f612f81f48053 0x95a0fac0e51151 0xe9405c446d8806 0xcac1974473852e) (w 0xf1e1d483c688eb 0x138a23ec52f09bd 0x157c2d981d10696 0x127c30d86170c32)) (q (w 0x3c0bd814b0996 0x67c0f782b90072 0x1d5c0bf85970f2a 0xbcc0d0862d03b6) (w 0x920e8c43506f2 0xd7433640258076 0x94c0a742f38d6a 0xd2e27b837a829f))) (q (q (w 0x1fa1aec38b0625 0x49a03fc423070a 0x20c16a80650532 0xe8c21283a10846) (w 0xf8c1f287b480cb 0x2fc043807e8107 0x8614b802100ca 0x762032c06f0d69)) (q (w 0x1be0ea838d1166 0x108c1d584990275 0x13dc0a1851f084a 0xac327863d0bde) (w 0x1b5c2e1407f8aae 0xb2430140bf844a 0x1abc22186a8824f 0x141426084b70986)))))))) (q (q (q (q (q (q (q (w 0x98425e879b0c06 0xfaa09dc03b096e 0x20d214cc7bf06ca 0x82a164c36509d2) (w 0xa643f080c7070e 0x166c09d8169109e 0x43c01d84c1096e 0x1812063c261050a)) (q (w 0x6d4095825b0a16 0x98406381bb036e 0x5c425b8126818f 0x98401d831d06ce) (w 0x5a41e9413b818e 0x31e01d80c70276 0x1aac1d783bd0cfd 0x80408784c9007e))) (q (q (w 0xd6411388b107c2 0xec1e981290302 0x14143f0413b84c2 0x1ada0b8c03b0efa) (w 0x5f4304420b889a 0x4a4130803b050a 0xe943b280b682fb 0x150427a86b70ea6)) (q (w 0x89c0c383e10fb2 0xa1446188570f32 0x1d4a0c3c2610d56 0xe941f082b1101e) (w 0x47c08786ab0812 0x1aca14cc227030e 0xe94098866904c6 0x13d420f8349091e)))) (q (q (q (w 0x1a8c13086ab0532 0x61c08f810f018e 0xbba0c3c2270d6e 0xe4c0188081064a) (w 0xf84141836301da 0x48401f85f7031a 0x3ac3df83af0202 0x213c09281290456)) (q (w 0x5c4120817d021e 0xec130813b030e 0x2840a684608063 0x30406183d50d26) (w 0x17d42bd86230d66 0x13c33f86a90bf6 0x12c15a8529073e 0xc41fd87ad097e))) (q (q (w 0x123c1f0851902ee 0x40413284410bee 0x14142cc843b075e 0x3ac3df82c907d6) (w 0x213c09281290456 0x5c4120817d021e 0xec130813b030e 0x1aba025c8b90063)) (q (w 0x1acc35b87d902a6 0x1a8c3dd867f0d4a 0xec02580c70d56 0x177c36980b8809f) (w 0xea409b82090b46 0x19fc352857f0d5e 0x1aac35187bb04ca 0x13c01d8031018e))))) (q (q (q (q (w 0x82a050c4b3009f 0x98430184f50d0a 0xfc050804b0062 0xc43cd804f0972) (w 0x12e13988b88063 0x4a4092801b0f95 0x171a00dc0eb0076 0x13242e3404f84c2)) (q (w 0x2e611786ac8143 0x1ad2060c8f107e9 0x142c41e40c3879a 0x3b61e083ae818f) (w 0x1f1a09dc77f0d69 0x10f444440ed81da 0x44c05f8888829b 0x146028810882a7))) (q (q (w 0xdba0b8c0ed0391 0x1bb2030c1c500c2 0x6f41844177881a 0x5cc412813e830f) (w 0x1ad20c6c0ed076a 0x13640f541bd8ee6 0x10e0768042838b 0x14820e4c5090d69)) (q (w 0xd6c35a41eb81da 0x8be27486b48417 0x14e2131c0ed09a5 0x3b4053428381da) (w 0x2de07680b6814f 0x207214cc8390d69 0x3b443942b189b2 0x4fe076813e856b)))) (q (q (q (w 0x21420b3c0ed02cd 0x234c35a42c989b2 0xae076802a85ab 0x5fa0b9c0ed02e5) (w 0x3b40cd417f81da 0x68607681a08337 0x83a0edc0ed03b5 0x197c35a420f81da)) (q (w 0xd260768636863b 0x1ad21adc7230d69 0x3b411943659216 0xdbe21c86b48467) (w 0x1ad206fc0df0d69 0x23c35a409f813e 0x3c607886b4811f 0x1ad2134c0ed04d1))) (q (q (w 0x13644754085810a 0xabe07682ae86f7 0x1ad21c2c7c10d69 0x7c435a43878af2) (w 0xbbe07682ee83e3 0xd621c5c4d90fb9 0x1364106435989b2 0x87610e86b4841b)) (q (w 0x1ad21c6c9070d69 0x153c35a42bf857e 0xb0e16186b48727 0x1ad20c4c0ed0311) (w 0x3b417a43a98f7e 0x7be07681ee85eb 0x105217cc0ed05f1 0x3b420e43af81da)))))) (q (q (q (q (q (w 0xbfe07682fe876b 0xaa21dec4d90991 0x3b418b42a989b2 0xf060768930862f) (w 0x1ad2009c0ed0025 0x435a410b8216 0xb9607682e48003 0x1ad2148c2910d69)) (q (w 0x9e435a408d811a 0x36e07680da84f3 0x64a02fc0ed00bd 0x1d20c9c6b501da) (w 0x13641b3407589b2 0xf3626c87e286cf 0x1ad21f1c3eb0d69 0x136403d43e58f8a))) (q (q (w 0x35e07680d680f7 0xdda1bcc0ed06f1 0x77c35a437781da 0x676076819c83bf) (w 0x7621ebc0ed07ad 0x3b402441d981da 0xf4e26c83d28093 0x1ad216ec4d905b9)) (q (w 0xcc35a418b8316 0xfae22786b48067 0x1ad2137c26f0d69 0x3b421f43fb8856) (w 0xd3e076834e8813 0x1ad2206c0ed100d 0xbc435a43c5878a 0xd86076836085e3)))) (q (q (q (w 0x106a0f3c1e70d69 0x3b4031441581da 0x106e22e86b480c7 0xbf212dc25b0d69) (w 0x3b409c42fd81da 0x106607684188273 0x1ad20afc15f0d69 0x13641bf441d90a6)) (q (w 0x8e01186b486ff 0x1ad208bc0ed022d 0x3b40fd43f787ee 0x74607681d083f7) (w 0x1ba1aec0ed06b9 0x1364093406f81da 0x28626c80a081db 0x502063c0c70d69))) (q (q (w 0x14b417641278612 0x76c21a86548283 0xdde01f837685db 0x98a211c03f02e1) (w 0x1a62212c6b30ea6 0x10ae35786b10faa 0x1bd21a7c1d5069d 0xfcc0a74439851a)) (q (w 0xc1e18384ae829f 0x135a21ec1cb0361 0xf9c177443f891e 0x4e408f83088887) (w 0x1c2c13f87cb0456 0x4a438986ef0d8a 0x12c410186ab024a 0x4e625984b7096a))))) (q (q (q (q (w 0x43c2a084f50029 0x1aac25487cb04e6 0x7a200ac3e10272 0x1eb400a82c3057e) (w 0x541398544802b 0x247c26b40158952 0xffc0c1850d08d2 0x540c5882d088e)) (q (w 0x1f2a00ac3bd0952 0x163408a4139821e 0x12a4092854506c6 0x5413981bf01d6) (w 0x4410240158036 0x1e6c0894011840e 0x9d411b401b8272 0x1e6a00dc10f0036))) (q (q (w 0x18ba00dc01b0272 0x76405586ab068a 0x1fbc27a8167038e 0x9d4203810f050a) (w 0x66c3f281d50d5a 0x6c01d86a5007e 0x1edc07f41158806 0x61a092c10f095a)) (q (w 0x1abc111812b097e 0x4e4061844a8273 0xa140d287710602 0x5fc2cb81250d46) (w 0x43c3538115018e 0x9d401d86a5007e 0x22fa061c6b10036 0xf4c1df80e1045e)))) (q (q (q (w 0x8040be884f0182 0x5440ff812b024a 0x30c01882850fde 0x9d401d801b021e) (w 0x30620284070526 0x1002061c4bb0001 0x9e445c4115874a 0x30c35581150d6e)) (q (w 0x12e43578403007e 0x10b409241398d66 0x9d408786a30c3e 0x54609b8234824b) (w 0x5f601f817f0b4a 0xb241cf8657032d 0xf840be86af054a 0x5f601f86b30526))) (q (q (w 0xd3436180210bf9 0x1ab4353817d0d56 0x5c42f385df0ba6 0x120c2374021807e) (w 0x49401083670402 0x6c08780c10272 0x100c202803b0d4a 0x44c00dc275080e)) (q (w 0x88c409821f0043 0x30609e8021021e 0x19408580950725 0x13d421e409f813e) (w 0x49629382b08217 0x41c0fb80910389 0x16940bf40918486 0x5f61a681d88273))))))) (q (q (q (q (q (q (w 0x60e3a787b10341 0xa120ecc49105d9 0x1d8419141e984be 0xdc40b8406b80d6) (w 0x1acc19b82a683ef 0x1092101c6b10cd2 0x2ac16642078262 0x1a94357817f0b4a)) (q (w 0xbe2115c03f0076 0x1cc3f386a30262 0x12fc115407380b6 0x88c36b87808457) (w 0x46c2d0879a846b 0x31401d80030176 0x8de01d80030176 0x40b381d50d4d))) (q (q (w 0xfc05580c501de 0x38c07086f30236 0x2f405d822b046e 0xec352803b0006) (w 0x2f628e879a8177 0x7bc0bf80610039 0x157c125824e803b 0x75406a80d30312)) (q (w 0x1860978135069e 0x4ea062c0ad0411 0x177c0e580dd068a 0x34e056817102ce) (w 0x3561cf83e102bd 0x68c09681390409 0xb3c12080690396 0xfc0dc88b902d2)))) (q (q (q (w 0x1a60a3803b0d4a 0x394080818b06c1 0x4840b4884f079a 0xec14282211172) (w 0x3760348147029a 0x89406e81b50b85 0x1aa40348669065a 0x1a635382270986)) (q (w 0x12dc35986bd076d 0xfc25e802b0c3a 0x3861c7827a81bb 0x5fa071c22b0555) (w 0xd4433f40ef807e 0x4b619883488203 0x1ada097c03f0335 0xaa09ac03f03f6))) (q (q (w 0xe9c021402b807e 0x20c15b835c8087 0xf32041c03f0842 0x1c3a09cc26702da) (w 0x40c387413b886a 0x4dc06241038dda 0x2cc1cb40c5807e 0x5c601f8198829b)) (q (w 0x8220bfc03f033d 0xfc102418b807e 0x4fe01f813e8333 0x59a0a1c03f0285) (w 0xfc0b94167807e 0x66e01f865682e7 0x76a0cfc03f0341 0xfc13441a1807e))))) (q (q (q (q (w 0x6e601f82ae8347 0xb620edc03f05dd 0xfc0f74205807e 0x82601f840083df) (w 0xc5a11bc03f0609 0xfc18c424b807e 0x99e01f831a849f 0xc8206dc03f01b5)) (q (w 0xfc1994269807e 0x52601f814884e7 0xde206bc03f01ad 0xfc1974279807e) (w 0x67601f819c84ff 0x5a152c03f084d 0xfc0574017807e 0xaae01f8466815f))) (q (q (w 0x45a153c03f054d 0xfc23a4117807e 0xac601f82de855f 0x49a0e8c03f03a1) (w 0xfc0374127807e 0x7ee01f81fa80df 0xd2a03fc03f00fd 0xfc0c642bf807e)) (q (w 0x80e01f8202831b 0x53a00ec03f0039 0xfc08a414f807e 0x76601f81d8822b) (w 0x110a0fbc03f03ed 0xfc0c142c3807e 0xb2601f82ec8307 0x42166c03f0ff9)))) (q (q (q (w 0xfc0694011807e 0xfe01f817c81a7 0x42e0b9810b02cd 0x2ea092c1ff0249) (w 0xec30440bb800e 0x7fe01d875c82fb 0x1f8209cc1290271 0x98405042cf8076)) (q (w 0xb6619283468143 0x1acc21187870701 0x1b0400942df8cd2 0xf94054801384ca) (w 0xdd413d824d058a 0x1aac1ee840307be 0x1ca419142ed85ba 0x55c35b427b84f6))) (q (q (w 0x55e35986690d5e 0xf741f084b505bd 0x1d4c42242ef85d2 0xc1635986b10262) (w 0x4f4201802b0c3a 0x12ec26186a305de 0xbbe17484b507ba 0xf7a0fbc26503ed)) (q (w 0x1dec35b431785d2 0x1acc35880e100ea 0x1eb425f806b0d72 0xba400183e106ea) (w 0x12d4015864f062e 0xba41ee84bb05de 0x1ac15182dc80eb 0xba40038075051e)))))) (q (q (q (q (q (w 0x1341d6407585de 0xacc162828d0ec2 0x1ac25f82990006 0xbbc03a83df0416) (w 0x4640fb404d85d2 0xd1402684110d56 0xa3414a83dd0076 0x12fc14c80030566)) (q (w 0x1d41ef820b00d6 0x4a026c2e905de 0xacc35582ed023e 0x2a408940e18532) (w 0x100c1f280e1021e 0xacc12682c5009a 0x8ac105827b00d6 0xa641ef83dd097e))) (q (q (w 0x1c00182ef00ea 0x55a001c03b05d2 0x1cc357404d8c46 0xec00384b50d4a) (w 0x1ae2001c003097e 0xd52035c69304fe 0x167c2ea829d0016 0x177c0d686ab0ac6)) (q (w 0x27c0f681d302f2 0xbf421182e503de 0x58409b834f041e 0x1ac435786a70d66) (w 0x12d421d83c90d4a 0x1a8c01d80350976 0xc07480d10986 0x14b41ed4003897e)))) (q (q (q (w 0x1ce0f3809e806b 0x1d6104829f0fa1 0x2ac3e886250315 0x2a61ad841d052a) (w 0x59c21184db08d5 0x592056c0ad02e6 0xf1413e40e185b6 0x10fc141411987ca)) (q (w 0x7441644165864a 0x7b622983d483a7 0x7be345842f078d 0x7de1f085450511) (w 0x1a4c13187851051 0xac1f083e90c3a 0x14ac359825903b6 0x83e41181728417))) (q (q (w 0x50c35c87850042 0xfec22540218226 0x84089810f0036 0xa42126c6b70e66) (w 0xce419f86af06de 0x72c0fe80ab0676 0x1a9429681b10216 0x962085c0ef0b4a)) (q (w 0x42c14482cb11a2 0xac0b985ef09ea 0x222408780ff049a 0xec35b87330042) (w 0xa2406e810a81ff 0x1aa40b9819b09ea 0x37635986b70e66 0x42e01d84b70215))))) (q (q (q (q (w 0x42c14481650595 0x17bc32784f508a2 0xac0b9824b01ba 0x9d43c2826d0386) (w 0x1ccc01080ff0492 0xec44481130d6e 0x1abc10489428043 0x8435b8733097e)) (q (w 0x3763c4812e8043 0x8633f81530041 0x8205dc0bb0011 0xe7c05440ff846a) (w 0x2a60c982090d5a 0xfcc03f8255058d 0x1abc09b80a880ff 0x1fc12981830c9a))) (q (q (w 0x2ac0c5407f87e6 0x1d609b80750153 0x1784351807f0d65 0x64c356809f0b36) (w 0x53c34986a70d4a 0x1b442b86b90d4e 0x88c113812b0d6e 0x1a4c010803b021e)) (q (w 0x1b6010821f01fe 0x8203fc0b30175 0x1fc01040b3843e 0x4f203fc06d027a) (w 0x6140f440bb8de6 0xe5207fc79b1062 0x4ac02a80a30e72 0x3fc004809b0446)))) (q (q (q (w 0x43c083810d007a 0x2cc036813d0042 0x84036813d0de6 0x26e3c6813c807b) (w 0x28e03680bb0041 0xb400c86590525 0x1e6c02a83bb019e 0x41c086809b016a)) (q (w 0x84087803d0146 0x14f200cc06d027a 0x1e6a016c3bf016a 0x26c05d82850a62) (w 0x8408783fd005a 0xf600c806d027a 0x1561df82c50735 0x8402a8223005d))) (q (q (w 0xa12017c07f00da 0x43c010806d0176 0x17bc3a880b680ab 0xf8425f802b0412) (w 0x50c0cd86f08137 0x229c359809b0002 0xefc35b88cf00aa 0x33c1118227073e)) (q (w 0x84087807f005e 0xf84059806d027a 0x1d1a017c03d0032 0x4f400081490272) (w 0x36c37d409b87c2 0xe7c06883e10412 0xd1405a82ad0736 0x2d415684bf073a))))))))) (q (q (q (q (q (q (q (q (w 0x89c35986b70136 0x6140df81051062 0x1e6c138803d0076 0x43c01688cf0d72) (w 0xbc036813d0032 0x1e6c13882850042 0x1b4010810f027a 0x2cc32580548033)) (q (w 0xbe1138020805b 0xf601080b500fd 0x15628883090889 0x174c02a80e302ad) (w 0xa5401584230c3a 0x32401e802f0736 0x4ac07986a3005a 0x2cc01080190446))) (q (q (w 0x1ae200cc06d027a 0xa4a010c6b1057e 0xbf4358402d90b6 0x72c0b3402f8d4e) (w 0x1562508110807b 0x6e2036c3a50495 0x1a8a006c00d001e 0x11943d6400f82d2)) (q (w 0x1aba03fc15f07ca 0x84204dc6a901ae 0x8541f683291066 0x4fc0d185db0ba2) (w 0x21c2051c12f0342 0x99c38340b38622 0xcd40d140b78dd6 0x1c4c195819c8177)))) (q (q (q (w 0x1bbc38087190e16 0x33e12c806a8193 0x35e19383ef014d 0x37c06dc2190011) (w 0x10c206fc52d0806 0x125c27a84790866 0x17aa071c15d0092 0x3ce30e83ab0762)) (q (w 0x16741cf83e10065 0xeec32140ff8712 0x99c0798204820b 0xb5c0ee40f38056) (w 0x162c14582b7057a 0x15440f815e820f 0x42e1b2807e80ab 0x4361ab83b91121))) (q (q (w 0xe7c1f0838701b5 0x14b4133859d01fe 0x20b41b2836881b7 0x100c06041398a5a) (w 0x54e20188fc8183 0x100c0a9854d07b9 0x57609b818a82af 0x1aaa05dc3b10175)) (q (w 0x4120b2c019022a 0x2c03341058456 0x62c01b80870017 0x1a8c0b0813705ca) (w 0xc2c03b86a70986 0x3bc2d286af0d62 0x1d1a01bc4bf0976 0xc02033c6b90966))))) (q (q (q (q (w 0x7da03bc6af05a2 0x12fc03b4087891e 0x165c35382fd0492 0xdc4a086b101de) (w 0x1e40ed40378976 0x18407d82cd02e2 0x58411881570d26 0x3bc2b785971282)) (q (w 0x344334819f0c1e 0x11f203bc6a703aa 0x5a6357842b086a 0x5c62598067040d) (w 0x1ae44a0823102d2 0x3bc2b781d500ee 0x4bc3f2802b0c3a 0x1ac4353819f0c1e))) (q (q (w 0x540fd857e80ef 0x27c09880790d56 0x1abc21d830105ca 0x1a9c0b086690076) (w 0x3bc2cb8941097e 0x19020c1c4bb02e7 0x159c0ed81a30746 0x69c0d580790d56)) (q (w 0x10ec18082e5013e 0x7342cb803b0d5e 0x3bc2b786a702c2 0x1ae44a084bf0327) (w 0x1ac433480770306 0x1cca03bc0370976 0x22e409581a3043e 0x6ec0da81b70ea6)))) (q (q (q (w 0xbfc3518249050a 0x5c40c94183869e 0x60c0b986b91282 0x19a425d86b100ee) (w 0xdc015861d0d4e 0x1a4c1f088fe80ef 0x4c417a81db04c6 0xac30e87530d66)) (q (w 0x4dc0e8844882e3 0x181c357842b086a 0x5840cf860f025e 0x1a9c25a817082e7) (w 0x1e417241838d5a 0xb7c40881610602 0x60c35c82890586 0x19a425d86b11282))) (q (q (w 0x3bc2cb86a70d5a 0x7fa01bc077006e 0x1de1c283e3013a 0x19a435984130d71) (w 0xdc35240798d5a 0x54435140378076 0x3bc2d286a7097a 0xa5c175409d8d5e)) (q (w 0xe8c1d0832b0b3a 0x1a4c05e867e82a3 0x1adc3fc814f115e 0x2f635c82330c7a) (w 0x4d204ec4b90139 0xd820a7c6ab04b2 0xd7c0a6419384b2 0x66e113867e829b)))))) (q (q (q (q (q (w 0x12542b3419d874e 0xdb41ea85bd09f6 0x2ec09988df09be 0x1f54133859d08a6) (w 0x1abc35986b703aa 0x108c3c386a70d52 0x1f94303802b0c3a 0x69e0cf860f025e)) (q (w 0x6ae04e80370d62 0x1c41d1800d0425 0x13d41a283690d56 0x38446f84df09c6) (w 0x99c2ce87d5073e 0x1aa435786b303aa 0x108c3c385d30d4e 0x67c307812f0fca))) (q (q (w 0xdc35881ab00e3 0x1c40d340e1813a 0x1a4c028879a834f 0xd3c12480fb01a2) (w 0x2426086a30462 0x754077856f029a 0x78a028c27707c2 0x1ab400f80830b06)) (q (w 0x144041c4230ba6 0x167405d839f0e66 0x1acc12c86b704ce 0x110421187870d52) (w 0x1ac407086a70706 0xdc0a78037013a 0x55c0c3864680a3 0xa1434981a51172)))) (q (q (q (w 0xd3c12480fb01a2 0x1304351823102c2 0x183c077856f0d62 0x96435381d5033e) (w 0x108c3c386b30b3a 0xadc18940bb8d52 0x167405d86ad0106 0x1aa4359825904ce)) (q (w 0x108c3c385d30d62 0x67413340bb8882 0x14435486b30176 0x146070809d006e) (w 0x2f429581730679 0x8c205dc6b10d4e 0x75425b86a302d2 0x2ec07586a70d72))) (q (q (w 0x67c2b787e50c1e 0x12cc35880ef025e 0x5ca028c051013a 0x1f940ea818902d2) (w 0x2760cf860f025e 0x3fc35640bb8966 0x7ec3c383e70d56 0x1abc21181db01e6)) (q (w 0x1acc35484710c9a 0x54435540bd84b2 0x1ae40c982c301fe 0x1e1c1cf83e102be) (w 0x108c13381db0ba6 0x1acc12c80bd0d6e 0x1abc01b80bd8d52 0x12c402884710c9a))))) (q (q (q (q (w 0x18ec025844681c3 0x534022404b80ee 0x1aac01a808d01be 0xe7c39982f107c2) (w 0x1adc13381db03f6 0x1aac069867e806b 0x1fc0858227073e 0x1acc12c80350096)) (q (w 0x14407080370d52 0xa140d2820a808b 0x114356804104ea 0x48a022c0e1006e) (w 0x146c2db87770092 0x16d42ce849108be 0x1adc35c83b704ce 0x1e1c35386a90d66))) (q (q (w 0xac327861d0846 0x11401b86b10093 0x12b445c404b81c2 0x2fc33480270d46) (w 0x96435c82170d26 0x12c35386a90d66 0x38402286b1006e 0x1abc3cd8408804f)) (q (w 0x3ac01d86a90d6e 0x5401d809f008b 0x20da025c4b30876 0x4349826f04ea) (w 0x1ab400f804500a6 0x179c25986a70d52 0x12e00a804b0846 0xe9433f82270d6d)))) (q (q (q (w 0x1aac14080a30796 0xf24259843b013e 0x108c2ef86a90076 0x2fc1eb86b680a7) (w 0xdac06c866906a6 0x17c0f282bb065a 0xa2416181e10172 0x1e1c06b80530d5a)) (q (w 0x1aa435c84230bce 0x384013804b0d4e 0x2f2013c051006e 0xde25c86af08e2) (w 0xd413380d503b5 0x6a40e68754806b 0xfbc1b682bd035a 0x76c15382b10ade))) (q (q (w 0x1acc0b080ef04ce 0x1a9c01a804b8d72 0x21c1bb40358d66 0x1aa413a86ad03b6) (w 0xa2421482e680a3 0x1ab402080510d72 0x1aa43598259006a 0xd635386b102c2)) (q (w 0xa5c2ff843704f1 0xf5c05185b7061a 0x1e1c2da81fb074a 0x9c35240518846) (w 0x12fc0b940278076 0x14ac35386b11282 0xfcc1e040538976 0x1094098894080bf))))))) (q (q (q (q (q (q (w 0x1d1c02f8693023a 0x187432780530d72 0x12ec01386a70056 0x1de248805e80a7) (w 0x1acc35b80f30d85 0x14ac23882590d52 0x4c417b4087844e 0x1acc07a811d07f2)) (q (w 0xa5411f839a8147 0x28c34983f10452 0x108c2e9839f0056 0x76c1b680ef0b4a) (w 0x5c2051c6b304ce 0x1a8c05182f5102a 0xe9c1d986ab097a 0x96429580870cfe))) (q (q (w 0x1aa435982670d4e 0xbe4150408788e2 0x1a8c098823b0052 0xecc25e85c10452) (w 0x19fc0838669074e 0xb0416183ef023a 0x11c404386b900d6 0x1e1c2e98575004e)) (q (w 0xdb4015861d0846 0x1acc133825903b6 0x49a014c0530d52 0x46c349851500c2) (w 0x165c3538027023e 0xa435881a701de 0x13d4037406180a6 0x4ac351857702c2)))) (q (q (q (w 0x88411280830982 0x19fc39983a70766 0x1a9c0d3844100c2 0xf8435486b304ce) (w 0x1ac4029825903b6 0x162400840618052 0x1c433f831f0882 0xac416083ef0296)) (q (w 0x1ae41db80490096 0x187401486b100c2 0xac0ed87870b4a 0x754133842301de) (w 0x1a9c35486b304b2 0x1ba008c053004e 0x1a8c0b08189102e 0x21d2014c1d50982))) (q (q (w 0xda024c1a304fe 0x250201bc0110976 0x47c08d80410306 0x8243558733013e) (w 0x44013803b022a 0x1adc01b86b30876 0x1dc40a40418d5e 0x193c02086b90406)) (q (w 0x1adc357802b08a6 0x1ac401386a70d66 0x12fc01a4041806e 0x13043518037006b) (w 0xf8a020c0110082 0x1a8a025c3850ff6 0x12c21d84c1006a 0x10401b803b018e))))) (q (q (q (q (w 0x27c35540358022 0x1e4021c0430083 0x1a4c33f811d0ea6 0x1acc35c80770582) (w 0x193c029c03b0d4e 0x10ec211802b0f0e 0x10cc308851480c3 0x1e1c327860f00a6)) (q (w 0x1a9c211802b033e 0x140a029c6b90d66 0x14c030406f850e 0x1ac40088027006a) (w 0xd62588011806e 0x9e201bc4b50021 0x1f942718345028a 0x2ec19e4053825e))) (q (q (w 0xbd435586ad013e 0x19a4349832d026a 0x9c01d811f0236 0xd4353843b0d62) (w 0x4407580370d52 0x1ab405d82f280c3 0x6341f486a30492 0x19a408e8693096e)) (q (w 0x22bc08b83e109ea 0x19fc39981010812 0x54075857f00c2 0x1ac400880270076) (w 0x1e1c35486af0d4e 0x18f4077856f0846 0x18601a80370056 0x46c334832d00d5)))) (q (q (q (w 0x27419e4071823e 0xec021836080ef 0xe9c02080b88087 0x474349824f07e6) (w 0x1dc021832d0cd2 0x18435c80710cfe 0x1aa421185e70f0e 0x44013803b0d4e)) (q (w 0xd401b843b0d62 0x7ba008c0110966 0x114c34540278fa2 0x6440ba4035818a) (w 0x1060b786a2806f 0x171a021c1910989 0x64407340618322 0x1de17186a280e3))) (q (q (w 0x13a041c1910141 0x1a4351404f8322 0x21e00c86aa80d3 0x18cc09b84bb0815) (w 0x1abc00c812f0c0e 0x1fe40e3409f8022 0x27e258809e8143 0x28e14083cb0335)) (q (w 0x21c09785db0976 0x1aca04fc09f0022 0x21c05cc6af022a 0x2f635b80110177) (w 0x6400a84b50089 0x2f2022c011017a 0x190414140d3896a 0x1fd42b2817b04a2)))))) (q (q (q (q (q (w 0x18c0e6845908b6 0xcf40b083010afa 0x86c23980890162 0x11435c80d30d52) (w 0xac32786b10d5e 0x176c077856f0b2e 0x1a9c04f812f0c0e 0x4404386b7074a)) (q (w 0x31c0254045817a 0x2c0ae404b8076 0x1ae4248847b0072 0xb3405781af0096) (w 0x4dc0b08301013a 0x1ac4357830b1282 0x3bc2d285970876 0x1a9c04f819f0c1e))) (q (q (w 0x1acc0228011010e 0x21c09785db0146 0x28c25a80450022 0x21c09785db008a) (w 0x594377400b8022 0x9c34740458dda 0x176c30382970796 0x9e043812f008a)) (q (w 0x2a022c5150015 0x50c35c40638972 0x183c0b081570113 0x1a4c06886b7033e) (w 0x192c0c28306813b 0x2940848549050a 0x28401f801b09ea 0x3dc349809d0d5a)))) (q (q (q (w 0x624068867f0492 0x43c0ea834f015a 0xe9409787e50d62 0x83a01fc0870d6e) (w 0x1adc1d287850036 0x2762958011010e 0xbe07e80f9005d 0xbc13984b304b1)) (q (w 0x21c04e8693097e 0x11403186b70016 0x72c0c4402f8022 0x1ffa04ec25101c6) (w 0xbc35c809d0b52 0x193c30e86b10882 0x1adc0cf860f0056 0x1143538063007e))) (q (q (w 0x65a017c00b0022 0x304014403f86ee 0x54c1e181128053 0x10cc34c848f071a) (w 0x3ac014804b00fe 0x183c35886a70016 0xc12014c011033e 0x17c34984b3017e)) (q (w 0x1a9c01486b900ce 0x114015864f0c3a 0xa6005802f00c6 0x7540b382270f41) (w 0x92420a405f810e 0x123c08884470036 0x17c02584330d32 0x1a9c358816101d6))))) (q (q (q (q (w 0x18c022819f0c1e 0xa4356802f0022 0x44033803e8023 0x1ac40b080290d5a) (w 0x11400586a700c6 0xe72005c03b0d4a 0x62c22482950156 0x4609b879f0e56)) (q (w 0x6e02a81390001 0x207c22a810d0525 0xbe09d87068053 0xfe37f81770205) (w 0x2a022c60b08c5 0x3c076404b845a 0x180a02ac00b04c2 0xfd449f805f80f6))) (q (q (w 0x2c130805507a6 0x63c023854680ab 0x9ac23683d90806 0x152023c00b01ca) (w 0xb4c12b40638c66 0x12440a4847b07c2 0x14c21a870b0e1a 0x3940fa81cb0552)) (q (w 0x4bc3f281a10c26 0x1dc09e40538016 0x1ee0ec86b880ef 0x1fe38682af0dd5) (w 0x1a4c03b86b300f6 0x25040ac86b100a6 0x1d6c00540538016 0x187422983b6813b)))) (q (q (q (w 0x2a03fc07f0056 0xeac460407780ee 0xc5409981cf0b5a 0xaa41c580d70b6a) (w 0x1bb4383871b005e 0x193c2f7807f0d9e 0x1f940d087570056 0x21dc2ce402f825e)) (q (w 0x1dc01786ef0e32 0x1ac44a0809d0d26 0x18c029802b0bde 0xbe02580690c66) (w 0x1ac4359807b0d5d 0x18e0b6800a80a7 0x2a03bc1bd0015 0x394005407b81d2))) (q (q (w 0x27e11e800a80ff 0x2a050c25f0015 0x91400540a38482 0x2b6121800a814b) (w 0x2a057c2470015 0x104005400f801e 0x2c6130800a8083 0x2a05ec25d0015)) (q (w 0x23cc00540c1909e 0x346480800a818f 0x2a069c93f0015 0x21400540d59162) (w 0x35e472800a810b 0x2a06cc6310015 0x6cc00540df8fda 0x38e20f800a81c3)))))))) (q (q (q (q (q (q (q (w 0x2a072c1470015 0x215c00540e787ea 0x96012800a81d3 0x2a076c2570015) (w 0x20d400540f3879a 0x25e04b800a81eb 0x2a07bc8a90015 0x1c4005406180c2)) (q (w 0x3e60ef800a80e3 0x2a07dc37b0015 0x79c00540fd87a6 0x1f603e800a8203) (w 0x2a081c41b0015 0x1ef4005410784b6 0x4360fa800a8213 0x2a088c80f0015))) (q (q (w 0x20c00540318062 0x13e027800a8107 0x2a048c0910015 0x12c034411583d2) (w 0x2e40d800a8097 0x1a616983e101d9 0x502067c07f019d 0xc404fc065013e)) (q (w 0x10ec01780411282 0x14435841178c66 0xf2435486b70d72 0x10404f86ab02b2) (w 0xbc4a081170876 0x21443c40418c66 0x18cc020843b001e 0x8c004400f805e)))) (q (q (q (w 0x1bba011c52d00e6 0x18f406d86eb0fae 0x4e427a802b0bde 0x10ec359807303e2) (w 0x250401786330062 0x1eb417d8818805f 0x862020c85b005a 0x14b40118517063a)) (q (w 0x292011c08f03e2 0x250401780cf01ca 0x2e435b400f801e 0xec025800f010e) (w 0x1540c9400f867a 0xbe00789410c66 0x146069805f0145 0x1acc35481ed0d5d))) (q (q (w 0x354247802b0c3a 0xbc00780310002 0x3c0c986b71282 0x2ec064402f9282) (w 0x250401780870c66 0xec19e804b001e 0xbe0f981c4801f 0x1ada025c0c110f1)) (q (w 0x3a010c2490042 0x4c400e400f8a2a 0x12ec092854a803b 0x14003839700ba) (w 0x2c40e2837f012a 0x80202ac1090062 0x1be443d405f823a 0x17a00bc0170092))))) (q (q (q (q (w 0x760ac801d0142 0x3dc3498113002d 0x15425d8223038a 0x1aaa00bc0630256) (w 0x44c207800b0026 0x4ac1118017003a 0x3c03184bb0916 0x1540ac805300aa)) (q (w 0x2c03188788017 0x2e0ac805500a6 0x88c13286850135 0x2bc04a805d0d56) (w 0xdfc25d80fb000a 0x2c06380af0256 0xaa401080f2800b 0x4bc3f280d70396))) (q (q (w 0x12c00580af000a 0x22c0cc40058016 0x832005c12f0f12 0xda009c3590302) (w 0xef40e284b1000e 0x12003c0d70212 0x1c00240178962 0x73c0cc4007801e)) (q (w 0x125c01c87f4803b 0xb941648279001a 0x58c14d880a801b 0x137c00e81d7001a) (w 0x1f5409b81330892 0x1fe435b86b10d72 0x1e240d087570d5e 0x1a94007812f0fca)))) (q (q (q (w 0x360038005002e 0xb940a5815b0089 0xa41b0401d85f2 0x11dc24784d70682) (w 0x704188830f0d56 0x12d418486a90502 0x114415c88bb003a 0x1ae43ea85910892)) (q (w 0x184c3f286af0d62 0x5c0d0812f0eae 0x146400384c7001e 0x1e3528005001a) (w 0x12c435883b51015 0x1c04386a50d5e 0x1606f8005001e 0x4a402781f91079))) (q (q (w 0x1acc1108418800f 0x36258802b0c7a 0x106200bc0e90255 0x1acc031812b044a) (w 0x3ca010c02b0c7a 0x12c4006802101ca 0x8608f80ca801b 0x5fc0ac802f01cd)) (q (w 0xa40ac80d28053 0xa6058813705ca 0x88411280d10255 0x6342ce86b707c2) (w 0x8433f84b10d66 0xa425d83090d52 0x108c0d087870e76 0x34058800f0d5e)))))) (q (q (q (q (q (w 0x75c0b1400d8d4a 0x7427b813309be 0x4bc3f288bb05ca 0x164409b81b90572) (w 0x29a00ec1a10eae 0x1e1c17c84cd0b6e 0x4dc0dc82b90846 0x22ec029815b0246)) (q (w 0x4bc3f286b90faa 0x1ac42c886b308ae 0x1abc00681a10eae 0xb641914029801e) (w 0xb4c014805b032a 0x12d4359805310e2 0x1ae43ea81a10c26 0x3435881b9052a))) (q (q (w 0xe600786af026e 0xc3c03e827f0d25 0xa6c263801d0476 0x7600781370372) (w 0x7435980b30051 0x68430980390d52 0x1ac40dc86b90faa 0x3c3578137001a)) (q (w 0x20c04c802e803b 0xe60e981b88053 0xa405880fd00a1 0x1ac409b803902b2) (w 0x1400e852b0d5e 0x16352800d001e 0x8e406a400d8966 0x4c2ce822507c2)))) (q (q (q (w 0x1aa4058800701e6 0x1acc007802b0bde 0x12e400284bf001a 0x12e40024007800a) (w 0x4ac05e80ac801b 0x4e0388221005e 0x1a4a00ec01f07a1 0x64c009807f055e)) (q (w 0x1ae435486b3044a 0x3b2009c00f000e 0x9641e8806b05a6 0x1acc21185d3003a) (w 0x1fe411b83e10d52 0x3435886b30026 0x1425980070d72 0x47403f8090801b))) (q (q (w 0x64c03583e10142 0x1acc35482590b3a 0xc2400384230f0e 0x14259800f001a) (w 0x362002c005097e 0xec0024007808e 0x43c00b813c800b 0x2740508398801b)) (q (w 0x10b43254013821a 0x5943804017822a 0x32014c6fb0dfe 0x2222006c221044a) (w 0x3600680bf044e 0xe9400c80310111 0x14043800d0d6e 0xbe1d382b4800b))))) (q (q (q (q (w 0x1c9a01cc0050215 0x1161c98141012e 0x11e23d819500ad 0x8bc0b380ab0059) (w 0x150c03084a70396 0x3c00a82d50a8a 0x1ca4046402d800a 0xab41fb82e10646)) (q (w 0x1943248077103e 0xc2c1e7852d0202 0x312001c003000a 0x11fc0f8404981ba) (w 0xce2025c03101c6 0x1abc0e481370152 0x3c29686a50096 0xc400d80ef0b4a))) (q (q (w 0x12e002803b0972 0xe7c05b87410549 0x13d4073822f03fa 0x406a80f50906) (w 0x6c015863d0096 0xec25884b90d66 0x200dc0050062 0xe600283a90072)) (q (w 0x18f435b88af0cfd 0xe401284f50056 0x6c01880b10966 0x1641fb8080804b) (w 0x1dc1a184391082 0x48432480150382 0x1a940f8806500f6 0xec02280070a5a)))) (q (q (q (w 0x5f401882d50202 0x1407c80b101d6 0x2c0f586d0800f 0x72c11781fd073e) (w 0x44431e84f5009e 0x1c000802b01ea 0x94021843b01d6 0x14018803b001e)) (q (w 0x121c08040078036 0xcc324809307d6 0x14b401d841d070e 0x10cc0784015800a) (w 0x3fc2f785270022 0x1acc357803b0d52 0x5400784b90962 0x1c0c980050a5a))) (q (q (w 0x4601d86a50962 0x1aa435781550d6d 0x12c435984b90cfe 0x96401740118022) (w 0x1aac258867f0502 0x12e401d801104ca 0x159c037840c8023 0x9540d687b108c2)) (q (w 0xe4406685f102f2 0xe7c1f9838902d6 0x14b403f86490d26 0x3c01d8071008a) (w 0x1ae435880050a32 0x1aa41958011000e 0x188c023801c802b 0x17bc2fa85cd0c1a))))))) (q (q (q (q (w 0x54356801f06fa 0x1c35c86b1001e 0x56354832b0022 0x5435583a704cd) (w 0x19c35986a90cfe 0x12cc2208011000e 0x1ab41448416802b 0x72c1328065015a)) (q (w 0x14072800b0316 0x4bc3c481370876 0x1a94357819f0bca 0x1c00a800f0076) (w 0x1ccc1c440158022 0x1aa4359802b0bde 0x103a00dc0150966 0x1abc35b84090046))) (q (q (w 0x5400d843b0d52 0xec00280070022 0x462008c4bf000f 0xf8c181822b06e6) (w 0x2c41d484470006 0x12ec21d8101096a 0x13a00ac0050062 0x3a00dc00f059e)) (q (w 0x5400d81cb0016 0x1a9400384bb0022 0x4b409f40158076 0x994001828906c2) (w 0x4dc3a3876f0316 0x1e2435786b90d66 0xac097861d0c9e 0x146400a803b001e)))) (w 0x1425d843b096a 0xec3528011000e 0x7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,16711352352),(2,115),(3,13825671200),(5,126447528591407),(6,2039841),(7,46),(8,15503392800),(9,14698152093),(11,1085455481663782945),(12,1761313),(16,16979796113),(17,623996741834741925980799418482),(19,5030631862445306618674187679875105),(20,9150666050928974184481),(21,413),(22,626470506293128361479297794103),(24,2072790),(26,6288141234294520544311937390272559),(27,1053936882281431087),(29,183),(30,12012937238),(31,6774919089568719059822973186342959),(32,76472638732920062295376022),(33,1080992568866095151),(36,463918594066341913),(38,15680849487317538308143),(43,13577366650333239574576),(48,1053945678844493871),(49,15772000427),(50,1017933926738837618),(52,120407060095051),(54,8121024599),(56,1053962723153567791),(58,886458767811997359968151330863),(59,98415552807026),(60,12987642866953647947808),(61,14698111115),(62,16174522513),(67,704545),(80,1548445),(81,12617924778),(88,2072765),(94,1548461),(97,1058467423098429554),(104,139103993299117),(106,16980476124),(107,16979935386),(112,129207314825355),(116,11611144337),(129,12147966066),(130,968390482010407065),(131,12148097138),(137,10470228001),(151,420),(154,136345280970784),(158,10470162465),(201,1135039062124118048),(208,424),(237,6174670880),(268,1053963273782313099),(270,986406527370879090),(305,1657386792527724592),(306,117659959230487),(308,4612231016111888105551),(313,66526628208720),(341,563016479982411856),(359,16644415640),(362,1139534964968824946),(367,131951059763232),(388,113259361722383),(419,563012083009585200),(432,138553095487520),(448,1585329197415661585),(471,871585959134056323021737222176),(477,119311441690777),(488,1504264403250921486),(526,986407080079573106),(529,428),(648,131955220938833),(662,120410953375858),(743,981870490338172944),(745,3514703),(771,3449191),(785,3481969),(960,11544101017),(963,3514721),(964,3449143),(972,139102986281120),(973,1409177),(1060,8855364976073895190575),(1092,10201727009),(1102,1058466873409683661),(1114,1040449725516660871),(1142,118207768879242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573021 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1aca00ac1070255 0x181c35584b500ea 0x1adc09780490f12 0x1c007867f0d5e) (w 0xec35280110006 0x1e058802c8007 0x1c0c33881af068d 0x1abc09b80268023)) (q (w 0xec352800f0972 0x44c444800d00fa 0xf4030401b8006 0x994352800f0036) (w 0xb3c050803b0032 0x6e0018113001a 0x4bc3c4803500d9 0x21c00784bf0d5e))) (q (q (w 0x222403e803b0d4a 0xc00686b70226 0x23b420e40038036 0x1429680e10006) (w 0xeec1ff889c8037 0xc002852d0036 0x1ec10e80d68037 0x22d200ec031000a)) (q (w 0x74004801f816a 0xc00780710a5a 0x9601880050972 0x9e00187990f35) (w 0x98c0d785cf03b5 0x9c08d81a10c46 0x9400080d5091e 0x3c25985110d66)))) (q (q (q (w 0x6400280030042 0x3443cd40258062 0xc4002801b0186 0x2d403b401b8006) (w 0x14b400e80650082 0x1416a80b10006 0x1c352401d8062 0x10ec021801d0002)) (q (w 0xec00780250036 0x1e6a000c0050062 0xc416a81050956 0x425d84bf0876) (w 0x19a2003c003000a 0x1c06a83e10702 0x1acc00c80030042 0x12d401585ef0062))) (q (q (w 0x89c00140018002 0x1ec081812a800f 0xdc00a401b800a 0x3c11180e90036) (w 0x56001811f000a 0xf840ed401b8972 0x14b400f80090432 0x12e403880030032)) (q (w 0x12cc00d8511001e 0x144409a4009800a 0x1a41e840198d56 0x174c35986a904e6) (w 0x6435b813d0846 0x144400380090d56 0x3c259801b0612 0x28c0e5800a8013))))) (q (q (q (q (w 0x1a9400780bd00c6 0x24001879b0076 0x4a00ac0150017 0xebc00180198236) (w 0x1aac00a802b0bde 0x2421d80070046 0xec000800b000a 0x43c009813c800b)) (q (w 0x1e02002c015000a 0xc08f822301d2 0x140008192800f 0x400681928013) (w 0xaac014400b800a 0x2404386b90d6e 0x428884b90016 0x262588007000a))) (q (q (w 0x19a4354832d06c1 0x2e0038001000a 0x4442483e704d1 0x1adc288803f00ae) (w 0x1c35c802b0c3a 0x3421185d30d62 0x14004800f0016 0x43c09e80170002)) (q (w 0x12fc002c0070016 0xb7c1f986b88013 0x6400380010d26 0x108c3c380790006) (w 0x682000c001000e 0x40068009009a 0x12000c00f000e 0x1096a)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h92 h95 h96 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573021 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1332 82),Z2364,Z3774⟩,⟨Z402,(R u96 (R u92 Z1644 92) 96),(R u119 Z2729 119),Z3924⟩,⟨Z701,(R u98 Z1943 98),Z2978,Z4131⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3489,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u92 Z1433 92) 96),(R u48 Z2446 48),Z3828⟩,⟨Z471,(R Z1770 u33 33),Z2787,Z3960⟩,⟨(R (R Z825 u79 79) u112 112),(R u119 Z1996 119),(R (R Z3094 u28 28) u59 59),Z4167⟩,⟨(R u119 Z1159 119),(R u48 Z2224 48),Z3577,(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),Z2594,Z3860⟩,⟨(R Z588 u28 28),(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),Z4028⟩,⟨(R Z965 u81 81),Z2053,(R (R Z3225 u125 125) u128 128),(R Z965 u81 81)⟩,⟨Z1224,Z2259,Z3644,Z1224⟩⟩,⟨⟨Z310,(R u96 Z1530 96),(R Z2671 u50 50),Z3885⟩,⟨Z652,Z1880,(R (R Z2935 u59 59) u61 61),Z4062⟩,⟨Z1038,Z2106,Z3318,Z1038⟩,⟨Z1273,Z2329,Z3724,Z1273⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u28 28) u59 59),(R Z2376 u112 112),Z3789⟩,⟨(R u1 Z421 1),(R u34 Z1723 34),(R u119 Z2739 119),Z3935⟩,⟨Z721,Z1955,Z2997,Z4155⟩,⟨(R u82 Z1119 82),(R Z2193 u59 59),Z3506,(R u82 Z1119 82)⟩⟩,⟨⟨Z146,(R u92 Z1440 92),(R u48 Z2457 48),Z3832⟩,⟨(R Z510 u66 66),Z1782,Z2794,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z910 82),(R u48 Z2016 48),(R (R Z3118 u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1186,Z2233,Z3594,Z1186⟩⟩,⟨⟨Z244,Z1500,(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u92 Z607 92),(R u98 Z1837 98),Z2871,Z4038⟩,⟨(R u18 Z971 18),Z2068,(R Z3229 u128 128),(R u18 Z971 18)⟩,⟨(R u96 Z1228 96),Z2276,Z3665,(R u96 Z1228 96)⟩⟩,⟨⟨Z329,Z1535,Z2690,(R (R Z3897 u15 15) u79 79)⟩,⟨Z664,Z1893,Z2948,Z4104⟩,⟨Z1051,(R Z2115 u97 97),Z3333,Z1051⟩,⟨(R Z1282 u81 81),(R u48 Z2333 48),Z3741,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1393 u95 95) u123 123),(R Z2381 u112 112),Z3805⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2755,Z3939⟩,⟨Z788,Z1971,(R Z3013 u114 114),Z4159⟩,⟨Z1129,Z2200,Z3539,Z1129⟩⟩,⟨⟨(R Z191 u66 66),(R Z1469 u61 61),(R u48 Z2461 48),Z3839⟩,⟨Z532,(R Z1795 u97 97),(R u127 (R u119 Z2834 119) 127),(R (R Z3976 u15 15) u79 79)⟩,⟨Z924,(R u48 Z2025 48),Z3196,Z924⟩,⟨Z1201,(R u48 Z2240 48),Z3613,Z1201⟩⟩,⟨⟨Z281,Z1509,Z2647,Z3874⟩,⟨Z618,Z1850,(R Z2881 u55 55),Z4048⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2086 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1245,Z2307,Z3684,Z1245⟩⟩,⟨⟨Z336,(R u96 Z1540 96),Z2700,Z3908⟩,⟨(R Z668 u79 79),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),Z4113⟩,⟨Z1064,(R u34 Z2134 34),Z3341,Z1064⟩,⟨(R u18 Z1306 18),(R u48 Z2344 48),Z3759,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1426 92) 96),(R u63 Z2394 63),Z3813⟩,⟨(R u65 Z449 65),Z1764,Z2767,Z3951⟩,⟨Z814,(R Z1984 u55 55),Z3071,Z4163⟩,⟨(R Z1151 u55 55),(R Z2220 u123 123),Z3546,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1478,Z2525,Z3849⟩,⟨Z558,(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),(R (R Z3980 u15 15) u79 79)⟩,⟨Z937,Z2040,(R Z3201 u61 61),Z937⟩,⟨(R u96 Z1216 96),Z2252,Z3635,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1521 u32 32),Z2655,Z3881⟩,⟨Z637,Z1867,Z2912,Z4055⟩,⟨Z1023,Z2093,(R u63 Z3269 63),Z1023⟩,⟨Z1254,(R (R Z2323 u111 111) u125 125),Z3716,Z1254⟩⟩,⟨⟨Z363,Z1546,(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨Z675,(R u98 Z1936 98),Z2968,Z4123⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3408,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),Z2354,Z3763,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,Z2365,Z3784⟩,⟨Z403,(R u96 (R u92 Z1649 92) 96),(R u119 Z2730 119),Z3928⟩,⟨Z707,(R u98 Z1948 98),(R Z2989 u50 50),Z4132⟩,⟨(R u82 Z1113 82),Z2170,Z3491,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1437 92) 96),(R u48 Z2448 48),Z3829⟩,⟨Z486,Z1777,Z2788,(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2006 u111 111),(R (R Z3096 u28 28) u59 59),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R u48 Z2228 48),Z3578,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R Z590 u28 28),(R u98 Z1828 98),(R u127 (R u119 Z2852 119) 127),Z4030⟩,⟨(R Z966 u81 81),Z2056,(R (R Z3226 u125 125) u128 128),(R Z966 u81 81)⟩,⟨(R u96 Z1225 96),Z2269,Z3651,(R u96 Z1225 96)⟩⟩,⟨⟨Z316,Z1532,(R Z2673 u50 50),Z3886⟩,⟨Z653,Z1886,(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨Z1039,Z2109,Z3321,Z1039⟩,⟨Z1274,(R u48 Z2330 48),Z3733,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1367 u59 59),(R Z2377 u112 112),Z3800⟩,⟨(R u1 Z424 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2742 119),Z3936⟩,⟨Z722,Z1958,Z2998,Z4156⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3517,(R u82 Z1120 82)⟩⟩,⟨⟨Z174,(R u92 Z1444 92),(R u48 Z2458 48),Z3833⟩,⟨Z512,Z1789,Z2799,(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2019 48),Z3177,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1188,(R u48 Z2235 48),Z3595,Z1188⟩⟩,⟨⟨Z247,Z1506,Z2623,Z3866⟩,⟨(R u92 Z610 92),(R u98 Z1839 98),Z2872,Z4040⟩,⟨(R u18 Z983 18),Z2074,(R u63 Z3235 63),(R u18 Z983 18)⟩,⟨Z1235,(R Z2297 u61 61),Z3670,Z1235⟩⟩,⟨⟨Z330,Z1536,Z2693,Z3901⟩,⟨(R Z665 u79 79),Z1898,Z2958,Z4108⟩,⟨Z1057,(R u34 Z2119 34),Z3335,Z1057⟩,⟨(R Z1285 u81 81),Z2339,Z3745,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1421 92) 96),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨(R u65 Z443 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u48 Z790 48),(R Z1979 u55 55),(R Z3015 u114 114),Z4160⟩,⟨Z1131,(R (R Z2217 u111 111) u123 123),Z3540,Z1131⟩⟩,⟨⟨(R Z193 u66 66),(R Z1470 u61 61),Z2488,Z3840⟩,⟨Z542,(R Z1796 u97 97),(R u127 (R u119 Z2837 119) 127),(R (R Z3977 u15 15) u79 79)⟩,⟨Z926,Z2027,(R Z3198 u61 61),Z926⟩,⟨(R Z1203 u32 32),(R u48 Z2241 48),Z3620,(R Z1203 u32 32)⟩⟩,⟨⟨Z287,Z1510,Z2652,Z3875⟩,⟨Z624,Z1852,(R Z2883 u55 55),Z4049⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2088 u33 33),(R u63 Z3265 63),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1247,Z2309,Z3686,Z1247⟩⟩,⟨⟨Z342,(R u96 Z1541 96),Z2707,Z3912⟩,⟨(R Z670 u79 79),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z4118⟩,⟨Z1069,(R u98 Z2145 98),Z3385,Z1069⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u48 Z2345 48),Z3760,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1427 92) 96),(R u63 Z2396 63),Z3817⟩,⟨(R u65 Z450 65),Z1765,Z2768,Z3955⟩,⟨(R u96 Z815 96),Z1985,Z3085,Z4164⟩,⟨(R Z1153 u55 55),(R (R Z2221 u111 111) u123 123),Z3572,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z213 1),Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩,⟨(R Z559 u79 79),(R u34 Z1810 34),(R u127 (R u119 Z2846 119) 127),Z4018⟩,⟨(R Z940 u17 17),Z2041,Z3222,(R Z940 u17 17)⟩,⟨(R u96 Z1217 96),Z2253,Z3639,(R u96 Z1217 96)⟩⟩,⟨⟨Z300,(R u96 Z1527 96),Z2656,Z3882⟩,⟨(R Z639 u15 15),Z1868,Z2922,Z4059⟩,⟨Z1027,Z2096,(R u63 (R u48 Z3270 48) 63),Z1027⟩,⟨Z1262,(R (R Z2325 u111 111) u125 125),Z3719,Z1262⟩⟩,⟨⟨Z377,(R u63 Z1566 63),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨Z681,(R u98 Z1937 98),Z2969,Z4127⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3439,(R u18 Z1089 18)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2361,Z3764,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u28 28) u59 59),Z2374,Z3786⟩,⟨Z405,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2736,Z3929⟩,⟨Z718,(R u98 Z1949 98),Z2992,Z4153⟩,⟨(R u82 Z1114 82),Z2174,Z3495,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1438 92) 96),(R u48 Z2453 48),Z3830⟩,⟨Z497,Z1780,Z2789,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z906 82),Z2011,(R u92 Z3112 92),(R u82 Z906 82)⟩,⟨Z1182,(R u48 Z2229 48),Z3579,Z1182⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R u92 Z594 92),(R u98 Z1829 98),(R u119 Z2855 119),Z4032⟩,⟨(R Z967 u81 81),Z2064,(R (R Z3227 u125 125) u128 128),(R Z967 u81 81)⟩,⟨(R u96 Z1226 96),(R Z2271 u112 112),Z3661,(R u96 Z1226 96)⟩⟩,⟨⟨Z319,Z1533,Z2681,Z3895⟩,⟨Z654,Z1887,Z2946,Z4064⟩,⟨Z1043,(R Z2112 u97 97),Z3327,Z1043⟩,⟨Z1277,(R u48 Z2331 48),Z3735,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z1369 92),(R Z2378 u112 112),Z3801⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),(R Z2751 u125 125),Z3937⟩,⟨Z723,Z1959,Z3003,Z4157⟩,⟨(R u82 Z1121 82),(R Z2196 u59 59),Z3536,(R u82 Z1121 82)⟩⟩,⟨⟨Z176,Z1447,(R u48 Z2459 48),Z3835⟩,⟨Z522,Z1790,(R Z2800 u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z917,(R u48 Z2020 48),Z3194,Z917⟩,⟨Z1189,(R u48 Z2236 48),Z3596,Z1189⟩⟩,⟨⟨Z275,Z1507,(R u119 Z2632 119),Z3868⟩,⟨(R u92 Z611 92),(R u98 Z1840 98),Z2878,Z4044⟩,⟨(R u18 Z986 18),Z2076,(R u63 Z3236 63),(R u18 Z986 18)⟩,⟨Z1236,(R Z2299 u61 61),Z3680,Z1236⟩⟩,⟨⟨Z332,(R u96 Z1538 96),(R Z2696 u114 114),Z3902⟩,⟨(R Z666 u79 79),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4110⟩,⟨Z1058,(R u34 Z2128 34),Z3337,Z1058⟩,⟨(R u18 Z1293 18),(R u48 Z2341 48),Z3756,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u92 Z1424 92),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨(R u65 Z446 65),Z1746,Z2757,Z3945⟩,⟨(R u48 Z792 48),(R Z1982 u55 55),(R Z3016 u114 114),Z4161⟩,⟨Z1132,(R Z2218 u111 111),Z3542,Z1132⟩⟩,⟨⟨Z194,(R Z1471 u61 61),Z2499,Z3841⟩,⟨Z547,Z1799,(R u127 (R u119 Z2840 119) 127),(R (R Z3978 u15 15) u79 79)⟩,⟨Z934,(R u48 Z2028 48),(R Z3199 u61 61),Z934⟩,⟨(R u96 Z1210 96),(R u48 Z2242 48),Z3632,(R u96 Z1210 96)⟩⟩,⟨⟨Z293,Z1519,Z2653,Z3878⟩,⟨Z626,Z1854,(R Z2884 u55 55),Z4053⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2089 u33 33),(R u63 Z3266 63),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1248,Z2311,Z3697,Z1248⟩⟩,⟨⟨(R Z347 u79 79),(R u96 Z1542 96),Z2719,Z3913⟩,⟨Z671,(R u34 Z1916 34),Z2965,Z4119⟩,⟨(R Z1072 u81 81),(R u98 Z2148 98),Z3397,(R Z1072 u81 81)⟩,⟨(R u82 Z1319 82),Z2348,Z3761,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1429 92),(R u63 Z2399 63),Z3826⟩,⟨(R u65 Z452 65),Z1766,(R Z2778 u50 50),Z3957⟩,⟨(R u96 Z817 96),(R u119 Z1990 119),(R Z3092 u59 59),Z4165⟩,⟨(R Z1154 u55 55),(R (R Z2222 u111 111) u123 123),Z3574,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1490,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨(R Z564 u79 79),(R u34 Z1813 34),(R u127 (R u119 Z2847 119) 127),Z4022⟩,⟨Z951,Z2043,Z3223,Z951⟩,⟨(R u96 Z1222 96),Z2257,Z3641,(R u96 Z1222 96)⟩⟩,⟨⟨Z306,(R u96 Z1528 96),Z2664,Z3883⟩,⟨Z650,(R Z1874 u33 33),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨Z1032,Z2102,(R u63 (R u48 Z3272 48) 63),Z1032⟩,⟨Z1265,(R (R Z2326 u111 111) u125 125),Z3721,Z1265⟩⟩,⟨⟨Z378,(R u63 Z1568 63),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨Z687,(R u98 Z1938 98),Z2972,Z4128⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3445,(R u82 Z1103 82)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2362,Z3765,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u28 28) u59 59),Z2375,Z3787⟩,⟨(R u1 Z417 1),(R u34 Z1720 34),(R u119 Z2738 119),Z3934⟩,⟨Z720,(R u98 Z1950 98),Z2995,Z4154⟩,⟨(R u82 Z1115 82),(R Z2191 u59 59),Z3496,(R u82 Z1115 82)⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1439 92) 96),(R u48 Z2456 48),Z3831⟩,⟨(R Z509 u66 66),Z1781,Z2793,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u48 Z2013 48),(R u92 Z3113 92),(R u82 Z907 82)⟩,⟨Z1185,(R u48 Z2230 48),Z3589,Z1185⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R u92 Z597 92),(R u98 Z1836 98),Z2859,Z4034⟩,⟨Z970,Z2067,(R Z3228 u125 125),Z970⟩,⟨Z1227,(R Z2275 u112 112),Z3663,Z1227⟩⟩,⟨⟨(R Z322 u15 15),Z1534,Z2682,Z3896⟩,⟨Z663,Z1892,Z2947,Z4103⟩,⟨(R Z1044 u17 17),(R Z2114 u97 97),Z3328,(R Z1044 u17 17)⟩,⟨Z1280,(R u48 Z2332 48),Z3739,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 Z1370 92),(R Z2379 u112 112),Z3803⟩,⟨Z429,(R u98 Z1736 98),Z2753,Z3938⟩,⟨Z777,Z1965,Z3004,Z4158⟩,⟨Z1126,Z2198,Z3538,Z1126⟩⟩,⟨⟨(R Z190 u66 66),Z1455,(R u48 Z2460 48),Z3837⟩,⟨Z528,Z1792,(R Z2802 u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨Z922,Z2021,Z3195,Z922⟩,⟨Z1192,Z2239,Z3601,Z1192⟩⟩,⟨⟨Z277,Z1508,(R Z2644 u123 123),Z3873⟩,⟨Z613,(R u98 Z1841 98),(R Z2880 u55 55),Z4046⟩,⟨(R u92 (R u82 Z998 82) 92),Z2080,(R u63 Z3246 63),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1239,(R Z2300 u61 61),Z3682,Z1239⟩⟩,⟨⟨Z333,(R u96 Z1539 96),(R Z2697 u114 114),Z3906⟩,⟨(R Z667 u79 79),Z1905,(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨Z1063,(R u34 Z2131 34),Z3339,Z1063⟩,⟨(R u18 Z1297 18),(R u48 Z2343 48),Z3758,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1425 92) 96),(R u63 (R u48 Z2390 48) 63),Z3810⟩,⟨(R u65 Z447 65),Z1763,Z2762,Z3949⟩,⟨(R u48 Z795 48),(R Z1983 u55 55),(R Z3017 u114 114),Z4162⟩,⟨Z1146,(R (R Z2219 u111 111) u123 123),Z3543,Z1146⟩⟩,⟨⟨(R u1 Z205 1),(R Z1473 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3848⟩,⟨Z554,(R u34 Z1801 34),(R u127 (R u119 Z2841 119) 127),(R (R Z3979 u15 15) u79 79)⟩,⟨Z935,(R u48 Z2031 48),(R Z3200 u61 61),Z935⟩,⟨(R u96 Z1213 96),Z2243,Z3633,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1520,Z2654,Z3880⟩,⟨Z628,Z1866,(R Z2911 u128 128),Z4054⟩,⟨(R u82 Z1012 82),Z2091,(R u63 (R u48 Z3267 48) 63),(R u82 Z1012 82)⟩,⟨Z1251,Z2320,Z3706,Z1251⟩⟩,⟨⟨Z353,Z1545,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z674,(R u34 Z1922 34),Z2966,Z4122⟩,⟨Z1076,(R u98 Z2151 98),Z3399,Z1076⟩,⟨(R u82 Z1322 82),Z2349,Z3762,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1432 92) 96),(R u48 Z2440 48),Z3827⟩,⟨Z466,(R Z1768 u33 33),(R Z2779 u50 50),Z3959⟩,⟨(R u96 Z820 96),(R u119 Z1994 119),(R (R Z3093 u28 28) u59 59),Z4166⟩,⟨(R Z1155 u55 55),Z2223,Z3575,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3859⟩,⟨Z565,(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),Z4024⟩,⟨Z963,Z2044,(R (R Z3224 u125 125) u128 128),Z963⟩,⟨(R u96 Z1223 96),Z2258,Z3642,(R u96 Z1223 96)⟩⟩,⟨⟨Z307,(R u96 Z1529 96),Z2665,Z3884⟩,⟨Z651,(R Z1877 u33 33),(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨Z1037,Z2103,Z3317,Z1037⟩,⟨Z1268,(R (R Z2328 u111 111) u125 125),Z3722,Z1268⟩⟩,⟨⟨Z401,(R u63 Z1571 63),(R u119 Z2727 119),(R (R Z3919 u15 15) u79 79)⟩,⟨Z699,(R u98 Z1942 98),Z2977,Z4129⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3488,(R u82 Z1107 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2363,Z3773,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
