import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677728814) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 25841409253391) (lf 132505178546321) (lf 14020102025498824769596)) (node (node (lf 11745239183) (lf 16241279062) (lf 11745239183) (lf 11745239183)) (lf 7852204085) (lf 139103053717661) (lf 3277117)) (node (lf 101715094462613) (lf 11584834534455803985946) (lf 136904835915945) (lf 3285391)) (node (lf 127005338443943) (lf 1876173) (lf 64329148555347) (lf 10201251864))) (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 26941189365777) (lf 6241853525) (lf 8657969249)) (node (node (lf 936845489248256136) (lf 16107044960) (lf 936845489248256136) (lf 936845489248256136)) (lf 34638307680279) (lf 1859683) (lf 3457359)) (node (lf 10537361547) (lf 68723570860061) (lf 129207851638955) (lf 3375481)) (node (lf 11879653543) (lf 4899528713) (lf 133605831098546) (lf 10469531676))) (node (node (node (lf 900812294115631238) (lf 131953878499386) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653521) (lf 1540279456911376406) (lf 3293463)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 1941733) (lf 3539291)) (node (lf 1269911) (lf 16980091053) (lf 110016824881924623227781164) (lf 3441023)) (node (lf 58827026554891) (lf 129206375243915) (lf 134706483601589) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 15705071722) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 51133398278219) (lf 3522863)) (node (lf 10256632912558071889926) (lf 12416622745) (lf 1908841) (lf 3457383)) (node (lf 1417379) (lf 581699) (lf 62129722695761) (lf 9664503824)) (node (lf 4094009387) (lf 5436399631) (lf 136905641238745) (lf 15704342563)))) (node (node (node (node (lf 1597575) (lf 128654538260526) (lf 1597575) (lf 1597575)) (lf 11142112670088899641358) (lf 50033618231379) (lf 139104597410012)) (node (node (lf 1187857) (lf 827482) (lf 1187857) (lf 1187857)) (lf 12148170901) (lf 138553297830044) (lf 3178821)) (node (lf 972861642219094152) (lf 103916399583387) (lf 9150666052579048063176) (lf 3457393)) (node (lf 100617059360903) (lf 5839069255) (lf 1666395641519816754) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 16443416787) (lf 3293443)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 11437233557518980268054) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 12550627475) (lf 11658900734476825231388) (lf 1062978719843958954) (lf 3473785)) (node (lf 12416589993) (lf 14564270279) (lf 66528306159669) (lf 10469769244))) (node (node (node (lf 5033271307) (lf 704579) (lf 5033271307) (lf 5033271307)) (lf 8855234388183685070992) (lf 53332287348809) (lf 3178789)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 57731273252903) (lf 3440993)) (node (lf 18143888220177) (lf 9298010295745849426076) (lf 139104127639757) (lf 83572547584016)) (node (lf 96218878664843) (lf 6241787981) (lf 139104664330421) (lf 1597603))) (node (node (node (lf 86321394720907) (lf 16241942642) (lf 86321394720907) (lf 86321394720907)) (lf 133602945163411) (lf 1558296054712647706) (lf 3408183)) (node (lf 10268893319) (lf 16711622825) (lf 66527500755017) (lf 3309929)) (node (lf 1876137) (lf 1630403) (lf 13577380161132188794928) (lf 131951059927056)) (node (lf 7315365933) (lf 183623811121166) (lf 136905574121688) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 50033618214931) (lf 1139544861982818492)) (node (node (lf 82209907429036952849072140) (lf 16107044954) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058197) (lf 70925010280529) (lf 3293509)) (node (lf 1269787) (lf 103366643826842) (lf 1925227) (lf 3359091)) (node (lf 6715398561535624495238) (lf 5839052807) (lf 134706483716307) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 13087752250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702697) (lf 14564368533) (lf 3482023)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 101717107957911) (lf 8929278099347788546210) (lf 3473751)) (node (lf 33537319477275) (lf 16980091067) (lf 62129722712141) (lf 3375485)) (node (lf 15637881001) (lf 15638143177) (lf 112434528969722038816768052) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 786499) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 66526963769429) (lf 3309861)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 1612345298024710182) (lf 3539297)) (node (lf 352291) (lf 12685090993) (lf 139104396091565) (lf 95667175669776)) (node (lf 102816082649227) (lf 14832738507) (lf 9298276040562678857908) (lf 1335386))) (node (node (node (lf 1140973579) (lf 16913031292) (lf 1140973579) (lf 1140973579)) (lf 8929043885775664726162) (lf 53332555817045) (lf 3522871)) (node (lf 12282159239) (lf 1531963) (lf 62129453998121) (lf 3457387)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 132507057660081) (lf 85772107743256)) (node (lf 15906218155) (lf 6510223433) (lf 1121530463204868280) (lf 16912449571)))) (node (node (node (node (lf 1543626759) (lf 12214517814) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 102158438020455122562727954) (lf 8658067569)) (node (node (lf 114910844559497) (lf 827488) (lf 114910844559497) (lf 114910844559497)) (lf 34638441930803) (lf 12987084341976316444704) (lf 3375433)) (node (lf 50031738724379) (lf 33539064504349) (lf 1630362445917274154) (lf 3277173)) (node (lf 3825606697) (lf 109964519030918) (lf 134156727894226) (lf 10940022812))) (node (node (node (lf 92919001325703) (lf 12483076154) (lf 92919001325703) (lf 92919001325703)) (lf 16174686383) (lf 48934106587207) (lf 3522833)) (node (node (lf 12013707411) (lf 16644874360) (lf 12013707411) (lf 12013707411)) (lf 101167352135846) (lf 893029) (lf 3391835)) (node (lf 121506572230805) (lf 139100906021021) (lf 68727060930637) (lf 3473789)) (node (lf 32438747504683) (lf 6107537483) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3408175)) (node (node (lf 47830433718279) (lf 138554706460786) (lf 47830433718279) (lf 47830433718279)) (lf 16711622839) (lf 1044962122311188646) (lf 3342691)) (node (lf 1400995) (lf 1540272) (lf 9298226494919463764140) (lf 13087408144)) (node (lf 6862972516324592599178) (lf 15906611405) (lf 13872528070710125199448) (lf 1335397))) (node (node (node (lf 3154239495) (lf 1876054) (lf 3154239495) (lf 3154239495)) (lf 4094074931) (lf 68725718605853) (lf 3440955)) (node (lf 48930482233367) (lf 33539064422427) (lf 136905372803303) (lf 3244397)) (node (lf 30239724199943) (lf 1679561) (lf 132506990543024) (lf 100065759117336)) (node (lf 12684992653) (lf 62128917192781) (lf 68727329366077) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 11677769774) (lf 1138823) (lf 1138823)) (lf 34637770711055) (lf 131955422757064) (lf 14020102025498287898684)) (node (node (lf 11745222795) (lf 16643981398) (lf 11745222795) (lf 11745222795)) (lf 7852236853) (lf 139103053652125) (lf 3326269)) (node (lf 101715094462601) (lf 11584834533905444192282) (lf 136905372803273) (lf 3375473)) (node (lf 100616656707719) (lf 1876181) (lf 64329148424243) (lf 10201284632))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 62125695688749) (lf 7852499029) (lf 3162371)) (node (node (lf 936845489248239752) (lf 16241279072) (lf 936845489248239752) (lf 936845489248239752)) (lf 34638307581975) (lf 63229100089443) (lf 3490127)) (node (lf 12550643867) (lf 68723570810909) (lf 129758144512202) (lf 3408249)) (node (lf 12416524455) (lf 7047094345) (lf 2007157) (lf 13087506460))) (node (node (node (lf 900812294652502150) (lf 133053390143546) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686377) (lf 1540278906820018198) (lf 3522841)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 31339772813337) (lf 2007269) (lf 3318163)) (node (lf 1269903) (lf 16980091037) (lf 139104396091627) (lf 3473791)) (node (lf 58827831861259) (lf 112163810721930) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 51133398278171) (lf 3244337)) (node (lf 10256777027746147745798) (lf 16711622837) (lf 66528037642343) (lf 3506535)) (node (lf 1482915) (lf 614467) (lf 62129722695729) (lf 15369109520)) (node (lf 7315234859) (lf 5033746447) (lf 136905641238713) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 11142112669538808283150) (lf 63228026200147) (lf 139104597409980)) (node (node (lf 18143082831881) (lf 1876058) (lf 18143082831881) (lf 18143082831881)) (lf 16443154611) (lf 53332555800657) (lf 3195205)) (node (lf 972878684850667668) (lf 102816351084699) (lf 8855486620552901755048) (lf 3482023)) (node (lf 127005875364007) (lf 6912811079) (lf 1666395641519685682) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 11879702701) (lf 14295916693) (lf 3326211)) (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 11437260579666835849238) (lf 133606435250403) (lf 3359063)) (node (lf 12550627467) (lf 12685107381) (lf 129207784521898) (lf 3506553)) (node (lf 11879653513) (lf 15638012103) (lf 68727329415221) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 1597526) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 66526963769431) (lf 3195173)) (node (node (lf 10182981059645284720658) (lf 133056611369066) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524279021593) (lf 1612345848116297798) (lf 3473761)) (node (lf 53328528777241) (lf 4228341815) (lf 139104127639725) (lf 85771570872336)) (node (lf 129204361732267) (lf 7315529805) (lf 9298276040563618513076) (lf 704547))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 133603213598867) (lf 1558296054712582170) (lf 3424567)) (node (lf 12282175639) (lf 16711622809) (lf 66527500754985) (lf 3342697)) (node (lf 1482925) (lf 1663171) (lf 13577380161131920359472) (lf 133050571571216)) (node (lf 7315234829) (lf 183623408467982) (lf 136905574121656) (lf 16241680498)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 96218744414351) (lf 63228026183699) (lf 1056831)) (node (node (lf 82209907429036952849072136) (lf 16241279066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443220149) (lf 53332287299617) (lf 3342661)) (node (lf 32437539397651) (lf 103366643761306) (lf 59930564976683) (lf 3391859)) (node (lf 8486285992611741450374) (lf 6912794631) (lf 134706483716275) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 12482953274) (lf 13745036271623) (lf 13745036271623)) (lf 97318524493969) (lf 16443482325) (lf 3514795)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 101717107859607) (lf 1876069) (lf 3490135)) (node (lf 51129505521691) (lf 103916399665309) (lf 62129722712109) (lf 3391869)) (node (lf 15637749897) (lf 14564270217) (lf 112434676543674628493180980) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 1597536) (lf 5033385995) (lf 5033385995)) (lf 63225878470707) (lf 66526963769417) (lf 3326245)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614297269) (lf 128108608643239) (lf 3162467)) (node (lf 417827) (lf 12617973936) (lf 132507057627309) (lf 100065222246416)) (node (lf 129205167055019) (lf 15906480331) (lf 2039929) (lf 786467))) (node (node (node (lf 1140973575) (lf 737366) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 53332555817037) (lf 3211577)) (node (lf 819738705199775878) (lf 34638710399027) (lf 108807456308923179341512744) (lf 3506539)) (node (lf 1368103) (lf 1646787) (lf 132506990739664) (lf 10200834072)) (node (lf 12685025453) (lf 7584096337) (lf 2072701) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 12214550582) (lf 2617368583) (lf 2617368583)) (lf 96768768655502) (lf 116562394103954) (lf 8658067553)) (node (node (lf 792713258540826760) (lf 1876064) (lf 792713258540826760) (lf 792713258540826760)) (lf 31339772796967) (lf 12987084341976316379168) (lf 3359055)) (node (lf 50031738707987) (lf 68723570860085) (lf 1630361895557480490) (lf 3309941)) (node (lf 7046832169) (lf 1646665) (lf 134156727894194) (lf 95667980976156))) (node (node (node (lf 92919001391241) (lf 15369453626) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 48934106587159) (lf 3277077)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 101167352135830) (lf 958565) (lf 3440987)) (node (lf 846763051944411276) (lf 12685058205) (lf 68727060930605) (lf 3359103)) (node (lf 58827026571307) (lf 7181393995) (lf 136905641320629) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 136903761928345) (lf 3440943)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 1044962122311188646) (lf 3359079)) (node (lf 1466531) (lf 1507504) (lf 9298240007367613317292) (lf 9664380944)) (node (lf 8633859947400709554314) (lf 15906480269) (lf 13872528070710125199416) (lf 1876131))) (node (node (node (lf 9731956875) (lf 15435874390) (lf 9731956875) (lf 9731956875)) (lf 7852171315) (lf 68725987057749) (lf 3473723)) (node (lf 48932092911641) (lf 32439015923739) (lf 132506789404873) (lf 3260781)) (node (lf 56628540203047) (lf 1745097) (lf 132506722107568) (lf 102264782405656)) (node (lf 15906349229) (lf 62128917192777) (lf 68726792364093) (lf 13087653934))))) (node (node (node (node (node (lf 1204359) (lf 15369355310) (lf 1204359) (lf 1204359)) (lf 11142112670088899674150) (lf 114912656949392) (lf 139104664527069)) (node (node (lf 11745222791) (lf 16912449622) (lf 11745222791) (lf 11745222791)) (lf 12416622771) (lf 121510263619740) (lf 3350935)) (node (lf 119309428007061) (lf 103916399648939) (lf 136905372803241) (lf 3408241)) (node (lf 127005875314855) (lf 1026937276964864194) (lf 63228563054643) (lf 10201333784))) (node (node (node (lf 10134610055) (lf 128655075131446) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 14564368595) (lf 3187075)) (node (node (lf 1204243) (lf 16643981408) (lf 1204243) (lf 1204243)) (lf 11437260579666835947558) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 102814874558611) (lf 68723570745373) (lf 129758144512170) (lf 3424633)) (node (lf 11342766217) (lf 99135754527527676485877768) (lf 68727597867123) (lf 10469687324))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030800529) (lf 1777753) (lf 3391773)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 66524279136309) (lf 1892455) (lf 3375457)) (node (lf 1237135) (lf 139100905971869) (lf 132507057873101) (lf 3506559)) (node (lf 90067113590792198824411146) (lf 1679437) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (lf 102816619585683) (lf 50033349713947) (lf 3162419)) (node (lf 10268893331) (lf 136901614280857) (lf 62129454243913) (lf 3539303)) (node (lf 1417385) (lf 680003) (lf 13577380161132188991568) (lf 126453501706256)) (node (lf 4094042157) (lf 183623811153990) (lf 136905641107641) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 63227623530515) (lf 139104597278908)) (node (node (lf 26940249612303) (lf 15435874394) (lf 26940249612303) (lf 26940249612303)) (lf 12685090997) (lf 53332555800609) (lf 3227973)) (node (lf 972878684850667656) (lf 846779546229620890) (lf 9150634525732254580904) (lf 3506545)) (node (lf 127005338427527) (lf 56630687899719) (lf 13651113095330339110962) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 14832836821) (lf 3350935)) (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 8634112179769926238370) (lf 3408215)) (node (lf 837755303000948874) (lf 12685107373) (lf 1941613) (lf 3187075)) (node (lf 15637815465) (lf 14564335817) (lf 68727597867093) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 737347) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 53332287348761) (lf 3227941)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 11511308765289616048152) (lf 1612345848116297766) (lf 3490145)) (node (lf 53328528777233) (lf 4228341807) (lf 130307900154029) (lf 9663963152)) (node (lf 129205167038635) (lf 7315628109) (lf 9150688575524852891828) (lf 1335382))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3473719)) (node (lf 100615582834823) (lf 136901614182553) (lf 66528037642313) (lf 3359083)) (node (lf 1876141) (lf 1728707) (lf 132507057856721) (lf 136349106503696)) (node (lf 11879686315) (lf 1712209) (lf 136905573990584) (lf 16643981347)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 792729753094504590) (lf 102157552558725185994768402) (lf 25636634686)) (node (node (lf 97316511015049) (lf 16643981402) (lf 97316511015049) (lf 97316511015049)) (lf 9002857885867424759956) (lf 12987084341976316444752) (lf 3211591)) (node (lf 32437539397643) (lf 102816283967642) (lf 1630362445917470794) (lf 3424627)) (node (lf 8486322021408760414342) (lf 56630687883271) (lf 134706483585203) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 12482986042) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 14832803989) (lf 3547567)) (node (node (lf 10134659219) (lf 16242221170) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 827491) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 68726792478797) (lf 3416479)) (node (lf 8560118009301034123400) (lf 15638012041) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 63225610002451) (lf 66526963769369) (lf 3309867)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 12416639145) (lf 127558852821190) (lf 3260771)) (node (lf 811043) (lf 12617973936) (lf 139104127393965) (lf 102264245534736)) (node (lf 129204361715851) (lf 14832771277) (lf 66528306077753) (lf 1335392))) (node (node (node (lf 3154255887) (lf 786518) (lf 3154255887) (lf 3154255887)) (lf 1482805) (lf 68725987057755) (lf 3277113)) (node (lf 1253401) (lf 33539064487979) (lf 108807751456828358694338600) (lf 3539307)) (node (lf 30239724216359) (lf 1679555) (lf 132506990739632) (lf 10939990040)) (node (lf 11879686285) (lf 6510223377) (lf 70926889558125) (lf 100067235512366)))) (node (node (node (node (lf 4764852231) (lf 12214599734) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 1744981) (lf 8658034801)) (node (node (lf 936828446616682632) (lf 15435874400) (lf 936828446616682632) (lf 936828446616682632)) (lf 31339772796951) (lf 12987084341976047943712) (lf 3408207)) (node (lf 50031738707979) (lf 33539064438813) (lf 130307900334283) (lf 3342709)) (node (lf 7046897705) (lf 5973286983) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 11879686289) (lf 1540279456911474758) (lf 3162391)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 101167352037526) (lf 1876195) (lf 3473755)) (node (lf 990895282651873428) (lf 16980091061) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 32438747488267) (lf 6107521035) (lf 139104664576213) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 15436636262) (lf 13624270987) (lf 13624270987)) (lf 100617462112403) (lf 136354006204616) (lf 3457327)) (node (lf 47832446984211) (lf 136901614297257) (lf 127558852591782) (lf 3408231)) (node (lf 1859747) (lf 12617973936) (lf 1974385) (lf 9664413712)) (node (lf 8633913990596238000266) (lf 5436432455) (lf 13872528070710125068344) (lf 15435874339))) (node (node (node (lf 96216999387275) (lf 15704342614) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 68725987057741) (lf 3506491)) (node (lf 84628054252200188107210772) (lf 11584834534455804051498) (lf 132506789404841) (lf 3309933)) (node (lf 100617059377319) (lf 1876169) (lf 1085497268139327664) (lf 10201096216)) (node (lf 1433647) (lf 62128917192721) (lf 14020102025498824900700) (lf 11677646894))))) (node (node (node (node (node (lf 1335431) (lf 126455514972206) (lf 1335431) (lf 1335431)) (lf 11142112670088899674126) (lf 1728595) (lf 139104664527037)) (node (node (lf 783705509597364358) (lf 786522) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685058227) (lf 138553297895580) (lf 3547567)) (node (lf 828746454143238280) (lf 103916399648923) (lf 136904835670185) (lf 3441009)) (node (lf 127004935774343) (lf 1630279) (lf 1666395641519816786) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 14832804051) (lf 3260675)) (node (node (lf 5570207763) (lf 16912449632) (lf 5570207763) (lf 5570207763)) (lf 11437260579666835947542) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 102814874558603) (lf 11658617006051033448476) (lf 129758144315562) (lf 3449251)) (node (lf 15637749927) (lf 14027399367) (lf 66528306159701) (lf 10469720092))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 16174686353) (lf 53332287348821) (lf 3522845)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 66524279136297) (lf 57731273482279) (lf 3408225)) (node (lf 10335993998) (lf 139100905906333) (lf 132507057873069) (lf 3539327)) (node (lf 102816082665643) (lf 7315497035) (lf 136905641074869) (lf 1335363))) (node (node (node (lf 24740957921293) (lf 16241279043) (lf 24740957921293) (lf 24740957921293)) (lf 133603213631667) (lf 1558296054712647754) (lf 3326259)) (node (lf 100615582834835) (lf 12416524441) (lf 62129454243881) (lf 3211625)) (node (lf 1482921) (lf 811075) (lf 13577380161132188991536) (lf 128652524994576)) (node (lf 7315267629) (lf 183623811153934) (lf 136904835801273) (lf 16107462768)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 63228026216531) (lf 139104060407996)) (node (node (lf 44532435656719) (lf 15704342618) (lf 44532435656719) (lf 44532435656719)) (lf 16443187381) (lf 53332555735073) (lf 3260741)) (node (lf 972878684850651272) (lf 103366643826858) (lf 9150666052578913616040) (lf 3539313)) (node (lf 127005875298439) (lf 6912925767) (lf 1666395090623021106) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 16443449557) (lf 3449251)) (node (node (lf 3422773267) (lf 16107044965) (lf 3422773267) (lf 3422773267)) (lf 101717107957927) (lf 8929260084949279064226) (lf 3424599)) (node (lf 1286173) (lf 12685107357) (lf 68727060930667) (lf 3219847)) (node (lf 12416524425) (lf 15638077641) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 1597530) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 66526426882073) (lf 3260709)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 12416639157) (lf 1612345848116068390) (lf 3514795)) (node (lf 53328528744465) (lf 4228309039) (lf 139104396091597) (lf 10939924496)) (node (lf 129204227498123) (lf 14027432139) (lf 9298262528114529304756) (lf 737315))) (node (node (node (lf 25839664226315) (lf 16912449603) (lf 25839664226315) (lf 25839664226315)) (lf 8929061901273753084066) (lf 1810525) (lf 3506487)) (node (lf 12282159251) (lf 9150418326558640242840) (lf 66528037642281) (lf 3391851)) (node (lf 1876149) (lf 1859779) (lf 132507057856689) (lf 138548129792016)) (node (lf 12684992683) (lf 6510223437) (lf 136904768684216) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 102158438002440724053245970) (lf 8658067577)) (node (node (lf 97316510998665) (lf 16912449626) (lf 97316510998665) (lf 97316510998665)) (lf 1499191) (lf 12986944727638820388896) (lf 3342663)) (node (lf 50029725442059) (lf 1548349) (lf 1630362445917470762) (lf 3506547)) (node (lf 1384489) (lf 98531217821732469624815622) (lf 133605898215603) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 12483035194) (lf 84122371432583) (lf 84122371432583)) (lf 11879702673) (lf 16443416725) (lf 3383707)) (node (node (lf 10403094675) (lf 16643981413) (lf 10403094675) (lf 10403094675)) (lf 828762948696850582) (lf 860261) (lf 3359067)) (node (lf 103914386186389) (lf 139100906021037) (lf 68726792478765) (lf 3441021)) (node (lf 1400875) (lf 1663051) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 11476770955) (lf 1597541) (lf 11476770955) (lf 11476770955)) (lf 92484965266054652776169490) (lf 66526426767385) (lf 3359023)) (node (node (lf 30238247673875) (lf 136355683172466) (lf 30238247673875) (lf 30238247673875)) (lf 12416639129) (lf 127558852821158) (lf 3309923)) (node (lf 1368227) (lf 1540280) (lf 8855504637150434525356) (lf 9664225296)) (node (lf 129205167022219) (lf 15906513101) (lf 66527500640313) (lf 1876003))) (node (node (node (lf 3154239499) (lf 827478) (lf 3154239499) (lf 3154239499)) (lf 3825639475) (lf 53332555816989) (lf 3391803)) (node (lf 31338296188951) (lf 33539064487963) (lf 108807751488355205353373736) (lf 3178861)) (node (lf 56628540153895) (lf 1745091) (lf 1085497268139327664) (lf 95667712540696)) (node (lf 15906250925) (lf 7583965201) (lf 68727329366109) (lf 102266258800686)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 7852433491) (lf 8658034785)) (node (node (lf 936845489248256140) (lf 15704342624) (lf 936845489248256140) (lf 936845489248256140)) (lf 34638441930775) (lf 106390194929469984315408416) (lf 3440975)) (node (lf 10537361555) (lf 68723570860077) (lf 130307900334251) (lf 3252619)) (node (lf 7046766601) (lf 7047028807) (lf 1099011914909499570) (lf 102265050841116))) (node (node (node (lf 900803498022609030) (lf 128655343566906) (lf 900803498022609030) (lf 900803498022609030)) (lf 16174686381) (lf 1540279456911474710) (lf 3277079)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 100617260679318) (lf 1908965) (lf 3490139)) (node (lf 990895282651824268) (lf 12684992669) (lf 110016824868412175078228012) (lf 3408255)) (node (lf 58827831894059) (lf 7181262859) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 119311240331416) (lf 3506479)) (node (lf 47832446984199) (lf 136901614297241) (lf 127008761233574) (lf 3424615)) (node (lf 10773348927599370633250) (lf 1597507) (lf 70926084186217) (lf 9664462864)) (node (lf 1417261) (lf 5436432399) (lf 13872528070709319761976) (lf 15436374118))) (node (node (node (lf 9731956871) (lf 16107044950) (lf 9731956871) (lf 9731956871)) (lf 3825639445) (lf 68725987057693) (lf 3522875)) (node (lf 84628054252200188107210760) (lf 11584834534455804051482) (lf 136904835915977) (lf 3342701)) (node (lf 96218610196615) (lf 1745101) (lf 1990771) (lf 13087473688)) (node (lf 26941189349415) (lf 132505178579089) (lf 14020102025498824900668) (lf 11677679662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23763af82271001 0xf9246fc4b90a7d 0xeb41c248e187e6 0x239639e86da91c7) (w 0x1b7c32dc7270cb5 0x227427188a491cf 0x228422a878e91d3 0x1c9c39248eb91a6)) (q (w 0x1c94393870691db 0x23c625584d491df 0x1b2232bc73d0cad 0x23d639288f38e4e) (w 0x23e62ee88f7893a 0x185247dc4e30bb1 0x1b1247ec6370e76 0x1cf439d48ff8e7a))) (q (q (w 0x240e30a86c51203 0x23943904905893a 0x138c47d84cb120f 0x242e31886e09213) (w 0x2404390490d89a2 0x143a487c6151203 0x1cf43814911834e 0x1caa48ac73b1227)) (q (w 0x1c7c37c49178c66 0x24661b8853f0d1a 0x81248dc1d30439 0x195c381491d82f6) (w 0x224423b87b28caf 0x24863a28614923f 0x248e30a86350e8d 0x24961b5836f0a45)))) (q (q (q (w 0x249e1fe814f0939 0x52494c1bf040d 0x1992495c15b04d6 0xa3c2e846658e5a) (w 0x16bc18d85fe925b 0x13bc2b3492f8c2e 0x244c36d4225844a 0x24ce02e85269263)) (q (w 0x15ca49ac28504d9 0x62c26b49378a86 0x24ee2db859c9273 0x5c249ec5430a45) (w 0x1cd4363493f85c2 0x1f3400a49418e66 0x20c00a49439096 0x1fd440b87c1128b))) (q (q (w 0x21c44a28810928f 0x18dc39849458fe6 0x252636786cc8c6f 0xd6a4a5c70b0d41) (w 0x1b3c351494d8486 0x19aa4a7c65f0d47 0x1cf435b49518c5e 0x19f24aac6c512a7)) (q (w 0x1cd433b49578c66 0x255e4ab86be92b3 0x1f4642787d10029 0x126a4adc9530e61) (w 0x21c400a495d8d8e 0x214c00a495f8fe6 0x1f1400a49618faa 0x7cc1a449639062))))) (q (q (q (q (w 0x259e1ab896586b6 0x194c1b8862d0d25 0x25ae3a0861492d3 0xd62491c9230ce1) (w 0xd04307896d83ee 0x24fe173893e92df 0x524b8c6310cb9 0x25ce1c287db8fb6)) (q (w 0x19ba48bc9170bb9 0x130c30446338c66 0x1c9c35749758982 0x25e639e86aa92ef) (w 0x18d4387497b8e42 0x1f0400a497d8ad6 0x1c2c3a1497f902e 0x197610486150cba))) (q (q (w 0x1aca4c0c6350cc1 0x25dc34f4917922e 0x26161f484411307 0xd620e4c1c90431) (w 0x26261a089878456 0x207440c844b1055 0x26364bc86c49317 0x192a4c7c7350e65)) (q (w 0x192e0af86730e5e 0x19ce195823102e1 0x204c41087c10fea 0x19cc3fe499183e6) (w 0x7cc41988790f9a 0x22f43f9893e8ce7 0x5c24c9c32d0662 0x1fcc40889958456)))) (q (q (q (w 0xcb449f4997917a 0x1f0640988210f82 0x24fc1a7822b0fed 0x26663e2883b1026) (w 0x265e4cb82311021 0x1f3643c87cd02e1 0xc3a4cdc68906e1 0x182a4cec15902b6)) (q (w 0x24fc4cfc4c10986 0x1fcc0b8499d933a 0xb9c4ce87f3917a 0xd041ac49a185c2) (w 0x266442381711347 0xb8417387c51076 0x20b41a789968f8b 0x269e095892a934b))) (q (q (w 0x205c4d349a98ff6 0x194a40bc9a9069e 0x1102316c15f0c5a 0x16dc2f646538d56) (w 0x26561188994934f 0xcb41aa81ed061d 0x26ae261859a9353 0xcc418849ad897a)) (q (w 0xc4402f830e935f 0x26ce19883569363 0x1f424dac44b1089 0x524dbc12b0252) (w 0xd524dcc12b0252 0x256433449bb8472 0x26fe15682ff137b 0x166a4e0c941093d)))))) (q (q (q (q (q (w 0x18dc34d49c38b6e 0x271e2558524938b 0x1b144e4c73d0d35 0x126c4e6c3e91397) (w 0x274639a86b8939f 0x13e446a49d38d5a 0x8e446a49d5918e 0x13e443d49d79022)) (q (w 0x185c45249d990fe 0x188445249db8c36 0x13f426e49dd8c3a 0x187c41549df8302) (w 0x26544d149e1903a 0x226c453880102e2 0x196c33547d58faa 0xa4c0d681708cb7))) (q (q (w 0x19ae0f985ed0bde 0xd044d1c23f06b1 0x55c0ad82b893c7 0x265414382b893cb) (w 0x22324cac9e50316 0x137a4f2c8c3081e 0x133a4f3c36906de 0x1fec00a49e989c6)) (q (w 0x4e406949eb8f7a 0x34a09cc0b7086a 0x187c46244358512 0x130c2cc49ed913a) (w 0x55c0c949ef897a 0x15d41d7850c8327 0x8c410d49f18af2 0x1b3c3a249f382fa)))) (q (q (q (w 0x228430f88d293eb 0x130c2f549f793ba 0xe0c22e49f9897e 0x99415d49fb86fa) (w 0xec42bd40e781ce 0x18c438449fd875a 0x18429384b08c63 0x112c4074709801e)) (q (w 0x11e444349ff8ffa 0x149a500c7a9114e 0x1bb2501c1ef03f6 0x23bc2ef4a058e7a) (w 0xc840df8300940f 0x5940b582ee9413 0x1c5639387149417 0x244c3764a0d8cf2))) (q (q (w 0x283e39e87108ddb 0x15ec2ba83d70ab1 0x19a2508c1690362 0x18dc3884a138e6a) (w 0x1c4647a849e8c6f 0x177a50ac28d0691 0x1bb428c4a178e42 0x18bc39b46ed8ad2)) (q (w 0x1562317c7250c02 0xa3418845598982 0x6a43e64737850a 0x286e39686229433) (w 0x28760af80010c92 0x176a0ddc1bb0382 0x11542ee41c189c2 0x288639a8712943f))))) (q (q (q (q (w 0x1b72511ca0f0e41 0x163c26887130e6a 0x289e18b85fe944b 0x102514c43101a5) (w 0x42c0d583b38766 0x188c0004a2b820e 0x3bc00a46238c4a 0x87c102462581e2)) (q (w 0x28be4c78704945b 0x162a518c5a30bfd 0x7b40ee4a338b4a 0x28de39a8658946b) (w 0xd241aa4a398cee 0x21140df880e9477 0x18d631a867e947b 0x1c4433fc2c9143d))) (q (q (w 0x5ec268471188aa 0x57425e84ae943f 0x94c18a8836895f 0x1842954a3f8496) (w 0xebc2024a4180be 0x14aa521c5750af2 0x1492522c05b00ba 0x244c34d4a478a86)) (q (w 0x292621984849227 0xa92503ca070ad5 0x150c30449bd937a 0x293603682069497) (w 0x1c4a527c2530b1d 0x168c3064713946e 0x1c2c3784a5188de 0x183c14986088de3)))) (q (q (q (w 0x7bc0f9821894a7 0x295e0d0821894ab 0x146252cc25305fd 0x1cd43774a5b837e) (w 0x183a52fc66914bb 0x298e18b8a618a5a 0x15ca532c63505f9 0x195c1034a6789f6)) (q (w 0x29a60b984d88caf 0x15ca377ca370ddd 0x10cc3074a378a5a 0x1a9639686a494d7) (w 0x180a536c3310c19 0x25e43814a6f8a5e 0x29ce297856894e3 0xe1253ac7270dbd))) (q (q (w 0x6b42864a77885a 0x81253cc5730af2 0x284c35c465b8cb6 0x17bc14785ce8d73) (w 0x1cd43564a138bd2 0x29f622785dc94f7 0x17ba53fc24b0629 0x6c42854a8189c2)) (q (w 0x17ba541c5e90bda 0x75410e4a85835a 0x2a263788518950f 0x2a2e33d8971040d) (w 0x52330c97d0cc1 0xd6a3bac77f0eea 0xa341ac477f843e 0x1c1c2b5497d86b6))))))) (q (q (q (q (q (q (w 0x904021809c951b 0x1a22547c07b013e 0x1a261b880011436 0x9b450dc28706ad) (w 0x94450e4a91926a 0x6a40b84a93849a 0xd5c0d482ee952b 0x7cc1ad4a9786b2)) (q (w 0x2a6e13382be9533 0xc5254ec4e10bd5 0xb541ab4a9f84ce 0x2a8e19683129543) (w 0xd5a4b4c96902bd 0x7cc1ab466b8cd6 0x1822553c35b154b 0x4643d24aa98b6e))) (q (q (w 0x12f42564aab90e6 0x2ab61d48398895b 0x121e243837f0911 0x1c32244c3fd0939) (w 0x10cc2cc4aaf8d9e 0x17a40d885ec9563 0x2ad630688109567 0xaea55bc2670b41)) (q (w 0x24042ee4ab984ba 0x2aee2d289018c2a 0x1cfa55ec9030931 0x18542338abf93a2) (w 0x2b0e30d84751583 0xd601a82cb01fd 0x94c23486b9054d 0x1a22165c34b081e)))) (q (q (q (w 0x137235cc3b9077a 0x1662562c3af074e 0x7ec0b84ac78956 0x17b45598609051a) (w 0x206c20788189593 0x2b3612185749597 0xf9c567c9cb0929 0x14bc28a4ad187e6)) (q (w 0x2b5627c857a95a7 0x2b5e220898d0939 0x17bc50985bb1529 0x10243444a958bd2) (w 0x13842bd4ad98822 0xa2c149830e95b7 0x115447b85de95bb 0x11d423548f789c6))) (q (q (w 0x295e52b821c95bf 0x2b8623489550931 0x1afc2c386cf0e2d 0x2abe55786cc95c7) (w 0x15a2572c2670b35 0xfcc24d4ae787e6 0x15ec303855a95d3 0x9b40b281a10626)) (q (w 0x1742575c28b0322 0x5c42f78aed8a96 0xa2c5758185055e 0x106c26b85990b42) (w 0x2ab41bd83ab074e 0x2bae25585250732 0x5c4577c5470a1d 0x2bba578c5c10b72))))) (q (q (q (q (w 0x97c15781710bda 0x2bc42cc859b084a 0x106a577c1a7070a 0x2bb40b84af38ff6) (w 0x2bcc2cc85a10516 0x644577837b09fe 0x1ef426a84df034e 0x2bac25587fb100a)) (q (w 0x14ac29283c100c2 0x12ac3fd88050f7a 0x17041364aeb8016 0x2bac2cc85a103ae) (w 0x2bb600587bd0956 0x156a577c24b0b39 0x280c1238171067a 0xa9a579c35706b6))) (q (q (w 0x2bde1258af59246 0x51a01dc03b15e5 0x3cc01f8af980f6 0x272c1f24afb8016) (w 0x1aca57fc49d15fb 0x1ef401d46338c66 0xd6a580c37f100a 0x2c040208b038356)) (q (w 0x1d0c30a4afb95f6 0x2c1e350870b160b 0x24fe49f8a0312d9 0x1ef457d81af0086) (w 0x1b40a34afb900a 0x1c9c34f83eb1613 0x113c06d84410d5e 0x1ddc3fe80f3071e)))) (q (q (q (w 0x1fd457688070016 0x2742b884029617 0x344083409d8136 0x2bfc0a6879b127e) (w 0x1ef457c875107ea 0x282586c801100a 0x202c3a88b0f848e 0xf9447083ed07ea)) (q (w 0x110435787270d3e 0x27fc58680d5028a 0x2c2c3fe8801071e 0x174c576880715f6) (w 0x1fdc18b831295f7 0x20441a584750c06 0x147c1258543054e 0x138c2cc859d1016))) (q (q (w 0x19bc33f85df0b46 0x1cf436787210e62 0x36c22086ab0d66 0x1ff4400838f089e) (w 0x201c29687770592 0x2042585c7f515da 0x40c5804b0d8a86 0x6bc5814b0195f2)) (q (w 0x1ffc5858b010082 0xfb4587880a9603 0x1b8c265849509c6 0x1b3c25084770d8a) (w 0x1acc295879b0e7a 0x110402b80690d56 0x2be403d80d5013a 0xfa202bc801071e)))))) (q (q (q (q (q (w 0x1a7c1d2849d0116 0x1cf439386990d8a 0x12a426586db0dbe 0x18a427486c30dae) (w 0x37406f80010d72 0x2042045c3f5071e 0x12541a183a588ea 0x1e6c362893f06ae)) (q (w 0x2b5c355814d0e7a 0x1d441fa808b0882 0x20044ff8b0100ae 0x2bec58587fd071e) (w 0x1ef43dd87f90ba6 0x14442bf88051006 0x1fd4023841d06fe 0x15e3ff8aed100e))) (q (q (w 0xa14045c54702e1 0x1a662f68ab31506 0x280c57dc2e902e1 0x17ac14289350626) (w 0x1b3c37184cb09c2 0x20143de84410d66 0x116406d87769603 0x11143fe838f1602)) (q (w 0x1674250851f0d32 0x20143de85b90b32 0x202a580c8070fea 0x187430b8b03961a) (w 0x1abc47984989617 0x203c585805691e7 0x15e576800b1602 0x10c0d981af0bd5)))) (q (q (q (w 0x188430d8b02961b 0x2c461f98564961f 0x24fe04e893f0075 0xb0449a8817054d) (w 0x1b8c26584e10bd6 0x110435986cf0cde 0x111422c877701b6 0x16e42ce824b0d32)) (q (w 0x1fd440388050f7a 0xd2c23b8abc902f 0x4843ff87f70f36 0x2c4e3fd87bd1372) (w 0x1e6c0a6893f0ea1 0x1ef406d87770242 0x24fe02c8055100a 0x2c560a581210f35))) (q (q (w 0x26e43fb834b0c29 0x110435986cf0e8a 0x1ef44ff8b13127e 0x205c40087fd0ff6) (w 0x2c1bf87fd071e 0x17c29584a10fea 0x1d16576880700ae 0x203c3fe838f102d)) (q (w 0x14ac25087451616 0x2bb4403805700be 0x13f426b40578016 0x5c42ad81850e8b) (w 0x16640e785c10b7a 0x20143de84ab15d6 0x115424c41cf86fe 0x24fe120835a902f))))) (q (q (q (q (w 0x36456c4aed95e6 0x110421e847307e2 0x1b143588499093a 0x1b6c370873d0e16) (w 0xb642f584e10996 0xe3c40187bb0ff2 0x1ec034809c95e7 0x53c0a587510f36)) (q (w 0x1ddc58687ff15e6 0x1a6422284591002 0x16e42cc859d0942 0x11c1bf88050f7a) (w 0x15c0e787fd100e 0x1a6c58483e8961b 0xfd424e86c50e7a 0xe3c06a8af90ea2))) (q (q (w 0x150c1d284989627 0xfcc39e880b0d8a 0x2c4c2208ad70d56 0x1ffc1d2c7fd071e) (w 0x64a589c80113fe 0xd6c15e8b178342 0x1d440a7877705ae 0x2641ad4b1995f2)) (q (w 0x2745478043035e 0x52c3a8879b00d2 0x3ac0a28777029e 0x2661bf80439632) (w 0x2a3e36b84a90995 0x2c3458980991001 0x26602b81cf100e 0x1ffa586c34306ad)))) (q (q (q (w 0x20043bb8b1515e6 0x167434c844508b2 0x11c40287bd0b72 0x1ae2589c1cf100e) (w 0x1104235801f09d2 0x1aac35b84d10996 0x1044367873d0dc6 0x126457086cd0d8a)) (q (w 0x4843ff879b08ee 0x200c3dd87f913fe 0x203c3fe838f0222 0x14ac250841d1002) (w 0x73e0e7880700be 0x1d4404e82d70075 0x1ddc090879b029a 0x15440287bd162a))) (q (q (w 0x2c4c0e7880100b2 0x26402f852b0942 0xee02b837f0ffa 0xec02acb0f1001) (w 0x177414f84408077 0x1ff4400838f13fe 0x1c8c39f86ad0c2a 0xc5c2ff87330e6a)) (q (w 0x1ef43fa826d0626 0x10c1d24057901e 0x2c2c403837f13fe 0x2c2c02b8801101e) (w 0x16e42de880f1022 0x168440385a30b82 0x14743ff8aeb0b32 0x2c01d806300c2)))))))) (q (q (q (q (q (q (q (w 0x27d4359403b8a5a 0xe3c22080438c2a 0xd2c3bb80db00af 0x201c3fb844508b2) (w 0x1ff4255892b0d32 0x20142dc85990b3a 0x2663de87fb0076 0x24ac2d0851f0629)) (q (w 0xfac1f886b8813b 0x37c0a3806d07d2 0x1abc350844101aa 0x1d043a187270e16) (w 0x27fc3ff834b0c2a 0x107440187bb0ff2 0x1fdc1c788010ffa 0x1fec00a80a5013a))) (q (q (w 0x2763fe88070f7a 0xd2c0e7c73f0c29 0x26e439987f70e6a 0x1fec3de84750bfa) (w 0x1a8623f8abc874b 0x204440083a50ffd 0x3042ce85a30b7a 0xec00a852d013a)) (q (w 0x26604c87bd0ff6 0x14ac49581f103b1 0x2c5c2bd409d8b42 0x202c27083ed0572) (w 0x23ec2ec84950582 0x1cd439186c70bba 0x201c23a85fd0e66 0x200440789ff0ffe)))) (q (q (q (w 0x168c2dc85bd1022 0x2643fa82690b3a 0x14b404e84ab00aa 0x1ef43fd803b002a) (w 0x2763fd83c28133 0xee01d837f0132 0x11dc40883390f35 0x1cf4329409988ea)) (q (w 0x11d404c8ab4874b 0x8c2b780a08ca7 0x17ac4058751004e 0xfb41f983f5057a) (w 0x2bcc1de8aff05b2 0x1ef40018625071e 0xb6457647438ff6 0x20143de814f0ea2))) (q (q (w 0x20043a187fc9373 0x166425089b90ffe 0x25b40b847439002 0xa1449a830705d2) (w 0x1b8c26584e10bd6 0x36c22086b30d9e 0xe3c3a187f51602 0x1a6422284590eee)) (q (w 0x16642ce87fd0942 0xdfc40287bd0b72 0x1a66403803b000a 0xb6e0c182db0579) (w 0x194a3a1c4751579 0xcbc1ab465388de 0x1ccc39a873e92db 0x27d62fe89b98c2a))))) (q (q (q (q (w 0x1dda349c69306e1 0x110416080f70216 0x1b1c35685dd0932 0x17f439987350e46) (w 0x16f421b881108ea 0x5c255ac5a3085e 0x202c15e854705aa 0x132c26884e302e6)) (q (w 0x2c0a575c8050f7a 0x126424e847507e6 0xf94247846a95db 0x13a40a386b90222) (w 0x3dc3a885df00fe 0x200c3dd87f9029e 0x280c1ab40f7802e 0x1ddc16d82d702e2))) (q (q (w 0x11042088aed01ee 0x1ac435e869f087a 0x1c2c39386c50e42 0x1b6c37086df0e7a) (w 0x1674250825f15d6 0x1ffc3128ab50b32 0x14b43fd88050f7a 0x1ff41c78003083a)) (q (w 0x29ec22040f78fea 0x2ad42fe80d50e66 0x168c2de881108ea 0x284122817085b7) (w 0x1d442a3807f006e 0xfcc1fa87771016 0x110424a80db07da 0x248436786b30d9a)))) (q (q (q (w 0x18961c788050f7a 0x1aac26882a30881 0x1b14367873d0dc6 0x6bc1ad46e18d9a) (w 0x91c03f81710142 0xfd440587510a8e 0x1b8424a83ed07e6 0x1ef432982630c4a)) (q (w 0x14b41c782db100a 0x16642ce84a11522 0x14b43de87ff05b6 0xa5c3fe838f000a) (w 0x28640789ff01ee 0x200207bc7310bfd 0x201c01d86990142 0x2841bf809c8143))) (q (q (w 0x1d12050c03b0006 0x61e0b8855b030e 0x13540d7c02f09ad 0x16f40c3816515e2) (w 0xdfc25585990b82 0x61c02a80a0830f 0xee40287bd0076 0x156559808b1505)) (q (w 0x22e39d88ff0929 0x2862b289310995 0x1aca0c3c4e307e6 0x75c49546258d9e) (w 0x9b400581d88d33 0x1c2e1f683e48d67 0x185418186350e8d 0x23ec47785648e8b)))))) (q (q (q (q (q (w 0x23be403880b09c6 0x2bd2338c6870ce1 0xbfa47fc0db0592 0xfcc47749318642) (w 0x2abc24a48ef9016 0xd6a548c56514f7 0x6c41ad4ab58582 0x2bc633882ac95d7)) (q (w 0x2002579c6211001 0x2c0e4088b018c36 0x125427084450bdd 0x1d42587c3f30aca) (w 0x1b4046821f013e 0x2c4e16e85ee811b 0xc141aa821f15cd 0x18541a587f705d2))) (q (q (w 0x1ccc39a873f0e0a 0xa2c2fe85d102e2 0x1ef42cc852b0b46 0x1fd44088619100a) (w 0x17ac1428afa8e7f 0x2a0c2228a9109c2 0x2c5640588050f7a 0x203c27189ff1521)) (q (w 0x164c1f98b151633 0x201c40586190e7e 0x2c3a39fc81108ea 0x1ccc39a86c70e0a) (w 0x168c2e885fd05ba 0x5c440886190b32 0x2a42587c8050f7a 0xb742f5844509c2)))) (q (q (q (w 0x164c1f98b191506 0x1cfc12f8171161e 0x15341e9852d0f7a 0x1514403880b0c32) (w 0xe142a4881108ea 0x1cfe40287fb0076 0x203c2dd8afb0bdd 0x159422284e109c6)) (q (w 0x1b1c38283f3092a 0x168c2fe87330e6a 0x1ef423a873f0b3a 0x202c30c854d0a5a) (w 0x15244088545100e 0x20143fd803b070a 0x1cfe48788fa8e0b 0xae415d802b0325))) (q (q (w 0x1c163828800921f 0x1ffa050c4e10141 0x1a6435947058e0a 0x135426b802f030a) (w 0xa2c0b885d10a02 0x12ac2cc85a10a56 0xf4c2a4854d0e0a 0x20143de803b070a)) (q (w 0x111424a403b8ff6 0x1ace4aa849a8d33 0xe3c2b28a710879 0x152382c62107e6) (w 0x1ef402ac5ed05c6 0x4c409e879a92ab 0x180c23483170222 0x1b1439886bb15da))))) (q (q (q (q (w 0x1aac357873d0e4e 0x29c64ff838f087a 0x203c4ff84e30e09 0x2bb61c7843c8e0b) (w 0x12742b4808d07d1 0x1c9c36287030d3e 0x10f435586af0e7a 0x12a4050408d87e6)) (q (w 0x1b0c17686d70bde 0xdc42dd869102e2 0x11342238a830eee 0x245430a40a18892) (w 0x111405089fe922b 0xf6c1f9838f011a 0x1fe41e283d70a9a 0x201440187bd0f76))) (q (q (w 0x101c29685110afe 0x202c31088070076 0x2a0c382408d8ffa 0x2341c284250852) (w 0x14b43fd88050ffa 0x202c403803b080e 0x10944aa408d9002 0x2342a283850852)) (q (w 0x28601d88050ff6 0x1c163648977087d 0x14b423a80a114e1 0x1ffc213842b080e) (w 0xe143fe85431022 0x20143fd808d0a8a 0xae2050c8070076 0x284400495585aa)))) (q (q (q (w 0x2c2c02a880e8143 0xe1421284290142 0x20143de808d0a8a 0x17ba02ac03b0ff6) (w 0x23628084d70346 0x16ec1c2854d02e1 0x2342f680a18852 0xa140b8454d8956)) (q (w 0x2bee0ec852a94e3 0x2c3e2dd825f0b35 0x10942138ac90c19 0x2b262a485b7070a) (w 0x12541fe80a30ea1 0x17f439987350d8e 0xfcc24a4b1588ea 0x1adc39e86c51633))) (q (q (w 0x7c429583b708ce 0xdc235bc37f0ab6 0x68458a468d8d1a 0xf5c1ed84d7034a) (w 0x10a405083850a02 0x154255852d0b46 0x1fec01d8ac91022 0x106a050c7bd100a)) (q (w 0x2842cd80c50d6e 0x202c02a84ab080e 0xec564881108ea 0x2863de88050ff6) (w 0x11341edc2eb0eed 0x153458ac7fd0d6f 0xec02a80a1088a 0x20043de88050ff6))))))) (q (q (q (q (q (q (w 0x1b1c58c40a18ffe 0xe622a6c7330e6a 0x2c6e26a84d7005e 0x244626a891109bd) (w 0x2c6c1f984e10ac9 0x10f4355873d0e06 0x14b43fd87fd13fe 0xe1c405803b080e)) (q (w 0x15425580a11222 0x1cd40e740a1900a 0x244618086778cee 0x17a2050c0a11001) (w 0xf0c57d4b1d89f2 0xe640c884de95f7 0x97c1318afb0006 0x12ac58d84fd02e2))) (q (q (w 0x15141c284290b36 0x20143de80a10a8e 0x154255803b0ff6 0x203c5648b0280ab) (w 0x20143de80551616 0x149a01dc03b0ff6 0x126a02ac1b7076e 0x6b428540a18d8a)) (q (w 0x1ddc17585ef06b6 0x1b0c5474ac9889a 0x2b6431484e5151f 0xef420880190002) (w 0x23841f4843d0882 0x1cf4371869b0d56 0x125436686c50d9e 0x142a272c3f3071e)))) (q (q (q (w 0x2c0e2f78afb834e 0x2c2e2dd825f0b39 0x11143ff84e51001 0x16dc5548a8308de) (w 0x11145644b1f9022 0x1fe4400847509ca 0x201c40288030f76 0x15fc564c7fd1016)) (q (w 0x1fec1c283c50a22 0x2c864058af3100a 0x1104591c98d0929 0x2c7c59087fe964b) (w 0x1eec3fc8af30ffa 0xec288857f1006 0x1fec1c283c5100e 0xdc2579c80b100a))) (q (q (w 0x1b0c1c58b1f8d22 0x57c25086510996 0x16b42d781990b32 0x23ec2ef856b0b46) (w 0x1b3c39586e30e1a 0x2a4424a853b0d9a 0xe2e1f984e30c3a 0x1742590c4a10b31)) (q (w 0x2c9e2cc85a10516 0x2a32594c4750715 0x1c9429f872703ce 0x1cb42ec88ef0dee) (w 0x12a42cc86d30b46 0x200c3dd87f90942 0x138c30e85110afe 0x14fe40583f3100e))))) (q (q (q (q (w 0x1b1424a846f0c11 0x242436d85a30e7a 0x201c271861d0996 0x14fc36dc80b07e6) (w 0x79c48c453f871e 0x1eec3fc8b288def 0x203c1e288071006 0x1c9429f88108e4b)) (q (w 0x202c1e2880713fe 0x2bcc40087fd101e 0xec40287fb070a 0xffc2bc453f8ffe) (w 0x22e04586148e4b 0x280c2b9850502e1 0x182c1e883d5050e 0x23be2db8aa90b3a))) (q (q (w 0x24661f389cb0935 0xdc42708a8f0d21 0xfb41f884090ae6 0x1abc36f8495087a) (w 0x1d0439e87270d8a 0xaf2357c38f0e76 0xa8c2cc87f50bc6 0x1104250817301aa)) (q (w 0x1b8c35584cb099e 0x1b3436286cf0e7a 0x91c3a842a389c2 0x15e4151849507ea) (w 0xaf2546c38f0ae6 0x5cc22f817105da 0x1fd42688a951616 0x15d437086e303da)))) (q (q (q (w 0x1b3415184a10d9e 0x1254291852701aa 0x2a341f683cf164a 0x1eec3fc86af0c2a) (w 0xf14288857f1006 0x204440084750c36 0xec3fd838511de 0x1ff41c787bd100a)) (q (w 0xd6c175866a8d5f 0x1114226877705d6 0x201c40087fd0d5e 0x19ae3de88050a7e) (w 0x7c20884090d71 0x13441f2843d09d2 0x1b8c34d86ab0996 0x1b3436286cf0e7a))) (q (q (w 0xe3c30f8495164a 0x1aae1a1860e8d37 0x11dc40886af8f36 0x1ff44ff869b08ea) (w 0xf5429188010942 0x203c53c83ed079e 0x200c3dd87f90cd6 0x1fec1c288070076)) (q (w 0x127229fc53f100a 0x14fc3ff466b939a 0x1afe36786be8a7f 0xfcc1dc8acf11c1) (w 0x2a0c2228ac9071e 0x201c2bf88051016 0x1b3623a87fd0b72 0x15cc2f483ed0d31)))))) (q (q (q (q (q (w 0x1b1436f84cb09c2 0x1cec3a0873d0e4e 0x9140f68a708d9f 0x125415185750bd6) (w 0x1ef454683ed080a 0xa8e1c7859d100a 0x111422683db0bd9 0x1b3c30a82a307b7)) (q (w 0x201c2cc84a1071e 0x2bf424a42a388ea 0xf6c1c78a8d07da 0xedc1c786cf0c2a) (w 0x144436682a30a4e 0x1664250837f0076 0x201c3fe853f0b72 0x5c2151c80108ea))) (q (q (w 0x10b41438ab30682 0xf6e4088aa90c16 0xec40287bd0546 0xa8e29f85b90b3a) (w 0x20143de8b0107b5 0x1ffa1edc5b90b3a 0x14fc01d83db0546 0xf6e39f880a8547)) (q (w 0x139623a853909c9 0x2a421edc3db100d 0xd2c3fb46cd8a72 0x148c03183c28d9f) (w 0x1c8c2ec46df8a4a 0x1ccc2bb873509c2 0x7a40b88601048a 0x1b0c37e853d03be)))) (q (q (q (w 0xfd41b887510d22 0x1a6c1f683f107de 0x1b7c27284a11016 0x200c3de87bb0ff2) (w 0x11d428887fb100a 0x139633b82fe848b 0x138c1c583f30d99 0x61c2fb89088717)) (q (w 0x20020c3c38f0716 0x1b6c408438b8c3e 0x1eec3fc880b030e 0x1664250838b1006) (w 0x20420c3c807071e 0x14f623784750c12 0x200c3dd87f90d36 0x29e41f687ff0aef))) (q (q (w 0x201440089ff030e 0x12843fe880f100e 0x61e01d82a30b32 0xdfc2bf824505b5) (w 0x17042d1838b083a 0x1ffc1c785bd1022 0x61c40089ff100e 0xec29f880f0ffa)) (q (w 0x240c24d41878546 0x185455f8468848b 0x48c19783108547 0xe2e237849485b7) (w 0x238229fc38f07c9 0x7bc0ec4691871e 0x13842ec469b860a 0x203c3fd8b1b13fe))))) (q (q (q (q (w 0xdfc031809c8d9b 0xec2558523138e 0x7b41aa409d830e 0x1ef428085e302e2) (w 0x2c9c58d828b100a 0x18c34d85990c1e 0xf443de89c70b42 0x20143fd809d070a)) (q (w 0x61c01d84ab0a46 0x61e27c8572813b 0x1fd234dc12b0629 0xac15c46db85b2) (w 0xc043fb47238576 0x1cce16c85ec8e4f 0x10d2257c36f095d 0x57425644358172))) (q (q (w 0x9ce0ad8272895b 0x106a0c8c1570321 0x130c2e6441b86da 0x173e26185ce8b9b) (w 0xe62258c15d0961 0x56c138439986d2 0x7660ac81d884e3 0x76a0eec15903b9)) (q (w 0xdac1e141db82b2 0x6560ab81948787 0x9ba2e5c4c30b95 0x56c136426f82b6) (w 0x1cee261892c84db 0x155a2e8c4c30ba1 0x12fc28445578982 0x142e25f850a8a13)))) (q (q (q (w 0x156a287c4bf0a1d 0x12fc286455b8982 0x1cf60ad89348a1b 0x2ab23a0c1591469) (w 0x187447d47bd86d2 0x13ce25b84f291df 0xe5a2d9c4bb0b65 0x12dc27a439786c2)) (q (w 0x13de25b84f689eb 0x16c22dac4bb0b69 0x54c12c45b18976 0x95e0a9825684b3) (w 0x10622a0c4b90a81 0xd9420a441986ca 0x105e1b28416882b 0x129a0e2c1510389))) (q (q (w 0x55425244a782aa 0x12a60aa84a8894b 0x19fa3e0c2d70f81 0x20c543467f8c3e) (w 0x2426310892691f7 0x2682112c61d0449 0xb5c4cc49279326 0x12263108488925b)) (q (w 0x2b4249ac3511329 0xb5c3e249938c42 0x1c260ae87088f8b 0x1c424cac34b137d) (w 0x5440dd47118c3e 0x1ae61b186b88377 0x2a424ccc36515b1 0x187c47b49a18c42))))))))) (q (q (q (q (q (q (q (q (w 0x18a6314800091ef 0x2315c62b0001 0x19240af40018c4e 0x1926326815e8c4f) (w 0x57a326c64f02bd 0x1a2c1b8415f8ca2 0xdc634783708c9f 0x191230ac7470c29)) (q (w 0x1a1c31c46458e6a 0x190e34386428c73 0x1b4a323c6870c8d 0x1cb431e46518e5a) (w 0x193e397864e8c7b 0x1a32324c71f0c91 0x1c0436a46878e3e 0x1a3638086fa8d17))) (q (q (w 0x1932000c7010001 0x1c041b8464d8e02 0x1906361864086e3 0x18a2347c6c30d4d) (w 0x1b0c58f46298d86 0x199e34286668d4f 0x18aa341c6850d05 0x55c00a462b8d0a)) (q (w 0x58e0b1801482af 0x520aec15d0029 0x56c00a415982b2 0x5860b0801482b7) (w 0x52342c7c70029 0x1f7c00a46c38fb2 0x1b563f580148da7 0x5237dc7e70029)))) (q (q (q (w 0x1fbc00a47018f32 0x1cb63f180148e3f 0x5c200ac74f0029 0x340b84007800e) (w 0x460088170801b 0x129a0b8c7c902e1 0xd9c25244a786ce 0x12a61b384a8894b)) (q (w 0x1292253c4b5094d 0x12d425444a5896a 0x1cbe42c87da8953 0x12c239ac36f0959) (w 0xdbc0ae44b1897a 0x1a161af868482bb 0x5c2361c8570d85 0x2174369417190b2))) (q (q (w 0x1b5643486d48da7 0x1c0237dc8650df5 0x21b438f47018f46 0x1cb6430872c8e3f) (w 0x267200ac7590029 0xd3450447478662 0x1c2602f87088e9f 0x14fa3a1c61b0e85)) (q (w 0x274434e47998776 0x1f261a586da8f8f 0x166a3ecc1191261 0x1c0ad47db818a) (w 0x1f6c20d47df801a 0x27440e747db8b32 0x1f9e1dd8ac08fc7 0x15a23f5c05f03b5))))) (q (q (q (q (w 0x25ec21f47ef922a 0x12c4cc48578bba 0x21862138ab090bb 0x10a62cd84290b41) (w 0x15620e2c11b0389 0x21a62b9857b03ee 0x188a498c6f11609 0x1a9c4cd8655038a)) (q (w 0xe441c481e3079a 0x146c233846d009a 0x1afc1f383e50a2a 0x2c14490894b0de2) (w 0xeec3dd87f91006 0x19560fd8556838b 0x256c235497b8c1a 0xc8423c81190c06))) (q (q (w 0xe441c48688933b 0x273619f8358937f 0x1b62504c0bf0835 0xf9a51ac4a70c56) (w 0x28bc2ff4a71960e 0x1c4f54a838ad2 0x8fc543c00d0022 0xd5c1ac82e705c2)) (q (w 0x101c2ce4a8d900a 0x2a461c48998951f 0x11aa54ac0050259 0x3bc15d47e38fc6) (w 0x183a558c269155b 0x14bc3f74abf8662 0x2b2618b83588fdf 0x104c35c4ad1843e)))) (q (q (q (w 0x2bce3e3846695b3 0x1b7257ec38707c9 0x274c21f4b01931e 0x26e43004b0b88d2) (w 0x215e06d8856963f 0x1c32594c2c106ad 0xba45434b2b8d7e 0x2ad2596c80505c6)) (q (w 0x1f243fb4b2f843e 0x1f642c184688f93 0x3bc4f54b318c02 0xb041aa4b3381e2) (w 0x2cde06d843e966b 0x11b259cc02702ad 0x215a59dc3e70096 0x18bc2ee48578592))) (q (q (w 0x2cf61c486b88c5f 0x168c2c34b3f8722 0x1ba635386e89683 0x25a25a1c5a51021) (w 0x15aa5a2c53b0a72 0xb042ea835b043e 0xd5c0f98248968f 0x2d1c2ef4b4986b6)) (q (w 0x1c842ec87030e42 0x2d2e18b8356968f 0x8fc5a6c32d06b1 0x2d462978564969f) (w 0x170c4bdc97b0c11 0x2d562a3857496a7 0x2cc623c81191661 0x17325abc2930c1d)))))) (q (q (q (q (q (w 0x2b8c2334b598526 0x9c4195831295c7 0x2d7616b835696b7 0x18025afc21f06b1) (w 0x2d643074b619696 0xec32a4b598c12 0x16f4237853d0c1a 0x22c3fd8805070a)) (q (w 0x195640583f3101a 0xf9c1c8804d1331 0xeec0e2851b11c2 0x29741f987bb1006) (w 0x71649086a3039e 0x71440484ab0d99 0x11c435386d7094e 0x25242ec849509da))) (q (q (w 0x1ff44b5892111da 0x203440787f91006 0x203c1ed84c507e6 0x1ffc32a83c51016) (w 0x18341a1879a878b 0x12541edc46f08ee 0x202c1f989211292 0x2d8e1e885228cab)) (q (w 0x1ffc1e285a30ca9 0x11bc23b86ae878b 0x1abe2a787ff0cab 0x1abc24a83ed0ae5) (w 0x1abe49089490a9e 0x1b9c25684c509e5 0xfbc203864f0b32 0xf6c24a84670746)))) (q (q (q (w 0x1abc1c2841d0b7a 0x25242ec84e1033a 0x248448088ed13a2 0x20241dd896b039e) (w 0x1fe440188050ff6 0xf6e2ae880d0ffe 0x2641a381d90a49 0x14f4307879b0b22)) (q (w 0x2b02357c46f08ee 0xfb42bb4ac1876e 0x12ac2c8880714f2 0xec40788050942) (w 0x1abc5604577813a 0x15dc36f85230782 0xf6c01d809d080e 0x20343ff880f0ff6))) (q (q (w 0x46c4df43c18ffa 0x92c20382ff087a 0x70c25084290b32 0xc5c28c8515070a) (w 0x1834296854f0fee 0x11cc211853d0ca6 0x200c40287fb08de 0xeec2d187bb0ff2)) (q (w 0x14540f1854087b7 0x128437c853d8a36 0xfc41f785990d0e 0x119c24a84070812) (w 0x274452e894907b6 0x73c490863512ee 0x200c1dd861512d6 0x168c2ae88110ff2))))) (q (q (q (q (w 0x292c5b186de87b7 0xf6c404803b0aee 0x1fec3fe83c10b46 0xf0640688110ffe) (w 0xcf42bbc805150d 0x20441e083c48ca7 0x11bc04c860e8783 0x144054862a8133)) (q (w 0xf161dd851908da 0x2ac35c8b3b0c55 0x14b41e284a50b1e 0x1a4c3cd86d70d56) (w 0x11cc23884770d4e 0xe3c1c4839108de 0x252421e843f092a 0x1c544e88a5d0d46))) (q (q (w 0x25ac0e7892112ee 0x1fe4401880b07e6 0x2ae3fe840f0f76 0xe4423983c50d25) (w 0x10f421f84670712 0x73c4bb89d114ba 0x202420e83bb12d6 0x14b42a78543070a)) (q (w 0x1fe440188050ff6 0x200420786550f76 0x119c1ee8494883b 0x25dc4e88949087a) (w 0x1abe4b581cf1242 0x1ff420780ab083a 0x741cb40ab9002 0xfcc1f388e1072f)))) (q (q (q (w 0x29e61f9808a883b 0x24042ec819d09e5 0x25ac47684a30b02 0x1a1c37386f90a7a) (w 0xeec3f3840b0c9e 0x2042279c1cf14ba 0x128c28a40ab8156 0x14b42a188090776)) (q (w 0x160620786ae8a7b 0x1ffc40080ab0781 0x7431586968157 0xf9c20e84130096) (w 0xfcc233846b11c2 0x120424183848783 0x1206250858e883b 0x1a1e29183b708cd))) (q (q (w 0x1a5e04e84ab080e 0x2ae40089ff0155 0x1ff2373c62d0dfd 0x15e237cc7e7081e) (w 0xfb41fa8751048e 0x2a1e4908949092a 0x73c52e8b210a29 0x1a541cb4ac18776)) (q (w 0x122c32783e707ca 0xfbc279439788a6 0x176a279c49507e2 0x193e277856b0332) (w 0x16242ed84e30949 0x193c0af827904fa 0x14ec29c86a70dae 0x114c22885fd0c02))))))) (q (q (q (q (q (q (w 0x1c54476898f0c62 0x25ac0e78b0514f2 0x17f234ac3f30b4a 0x169434a8b218a5e) (w 0x1a560e7898f08ea 0x1fe43dd880f0156 0x27fc53c4b3b9006 0x2d9e1a1835896cb)) (q (w 0x2d642968569043e 0xdec58286310afe 0x1e6c23783f31676 0x1a544088b6508ee) (w 0x200c3fc87bb101e 0x20442a18a868d2b 0x17f42708a36950f 0x23b454385a50bb2))) (q (q (w 0xfb40e7898f12d6 0x2a1e4908949092a 0x9f40ce853702bd 0x1a9c2ec85fd0c02) (w 0x13cc20585a51576 0xfbc54388090fce 0x263c4ff849507e2 0x25ac0e7894911da)) (q (w 0x1eec3fc88031242 0x13ce34a880b101e 0xe5a543c24706b1 0x150c29e88090776) (w 0x11c423987f91006 0xe5e22584751022 0xe5c23a86551021 0x24840e786a314ba)))) (q (q (q (w 0x1a5440584f3101e 0x2ac1bd8b58872f 0x150c1e288088157 0x2ac3dd87f90a5a) (w 0x10f41c883890d26 0x29743fe840f087e 0x24840e786250d7e 0x11bc2bf87f91006)) (q (w 0x11d4408847108e6 0xe5c34a880b09e6 0xe5e1bc86de8157 0xf162bc83af0ae9) (w 0x1fec25583970d2d 0x13ce123857a872f 0xfaa29ec4ab164d 0x1ae4311846b0096))) (q (q (w 0x12a422084d1003e 0xfbc353899b0dae 0x27443518949092a 0x73c490897714ea) (w 0x1abc204841112d6 0x1a564038655871e 0xec1bd839b0a7a 0x200c40285110a86)) (q (w 0x2ac40687bb0ff2 0x1abc2038b651016 0xfaa34bc9ff0ffa 0x2cee1c884410032) (w 0x1441f883ef1332 0x25242358519092a 0x25dc4e88a5d0d46 0xeec4b581cf1242))))) (q (q (q (q (w 0x200c29686971012 0x27fc3fe86af0f76 0x195425588068d2f 0x2741bc839b0dbe) (w 0x1fe440187fb0a22 0x1abc203880d0f76 0x146c1c784a68cab 0x12c0288b5987d6)) (q (w 0x266c36b8b3b0c46 0x12541f883ef0d4e 0x2974351894908d6 0x73c490897713a2) (w 0x195440483bb12d6 0x1abc20884090d2e 0x1eec3fc88030ffa 0x202232ac9ff0156))) (q (q (w 0x12ac291469791e2 0x177c14085b296cb 0x11844704b698bb2 0x71434b4b6b887a) (w 0x1b5c4068807094e 0xe3c3fc88030d4e 0xdc438c8b6909c2 0x1a8c5b583870712)) (q (w 0x25ac490897711da 0x11d423987f91006 0xf6c36641c588e2 0x129c36b86a70736) (w 0x20241dd85150942 0x1fe4401852d0a86 0x11d4408847108e6 0x7144058807101a)))) (q (q (q (w 0x2ac32a89ff0ffa 0x29744b588ed101e 0x1e6c23786ab039e 0x195423a881108ee) (w 0x150c28c880887b7 0xc5c39346978a5a 0x13434b860f0132 0xf941f583f11332)) (q (w 0x10f423084631676 0x18d44bb8a5d0d46 0x18544b581cf1242 0x71440583db071e) (w 0x203c3dd88030ffa 0x11d4408847308de 0x2ae4ff80ab0caa 0x2d2a0e2c5bf0b35))) (q (q (w 0x6431543db8582 0x118e1f483e5009e 0x110405684190d52 0x7942ff4419887a) (w 0xd142bb46558ad2 0x1aa61608b0c8d2f 0x16242c380b30829 0x1c9e123835a8d9b)) (q (w 0x15942b583cd0ded 0x2ae05587fe879b 0x1bde30089410931 0x135a590c5a51641) (w 0xc4a1d5c4df0756 0x1c1424c4b6d8662 0x2d941e886de8e0b 0xa1c1384b6f8956)))))) (q (q (q (q (q (w 0x2d6e5ad831496e3 0x176a5b9c0c10575 0x14b42be4b758ac6 0x2dde203843c8afb) (w 0x1faa5bcc38f0881 0x129a5bdc31103da 0x23c44034b7d8ca2 0x148c0e6855a96ff)) (q (w 0x7341894b818a56 0x99c15c4b83865a 0x2ae0558800970b 0x43408780b501a5) (w 0x34e2d185ea816b 0xd525c3c6e909e9 0x25043014b8985b2 0x11fc190849b1717))) (q (q (w 0x13540178190971b 0x11142f6402f89ae 0x2e462818384971f 0x2e4e23d84470929) (w 0x2e5626a83a91635 0x2e5e22d84590709 0x238a5ccc2eb06b5 0x284a471c42d07aa)) (q (w 0x15da509c37b0a06 0x17142f781f30352 0x292c27c860f0aea 0xbb42bb4b9b8a86) (w 0x13842f485ef0b8a 0x11342248777079a 0x200c24d849d0842 0x17ba5cec5f30ff2)))) (q (q (q (w 0x8fc2bb4b9f85d6 0x2e1a5d0c3c50352 0xb4c2f54ba38336 0xcdc3074ba58b8a) (w 0x3041384ba78a96 0x2eae1878ba98626 0x110a5d6c4e109a9 0x202c1c883f308c6)) (q (w 0x168c0578b1d0d72 0x131425285870b1e 0x1b5c349840f0f76 0x1fe440183b90d4e) (w 0x17a427084ce975f 0x17f435c85a3003e 0x148c221852d0152 0x2ebc40384af071e))) (q (q (w 0x29d438a83b708d2 0x1cc435186250d7e 0x23f4490896b1586 0x103c2c08449088e) (w 0x203405587bb1006 0x1ffc40884750a22 0xa4c2e74bb19002 0x2ec65d887fc9767)) (q (w 0x183a5dac08d0aed 0x2b8a5dbc54b068e 0x7b42508527076e 0x6a41ea85770dbe) (w 0x17bc49b85a30b8a 0x13e458e857508de 0x103c3fd85431736 0x17a42528b4095c7))))) (q (q (q (q (w 0xf3435384e10dae 0x2e742468b6b0712 0x11c423b879b176e 0x1fe4401846f08e6) (w 0x103c26285f30a22 0xf36571880b07e6 0x119c2248447175d 0x1c541e6858108d2)) (q (w 0x1c0c35186250d7e 0x23f4490896b0d8a 0x20343ff80ab081e 0xf365d888010a22) (w 0x12363068ab30d2d 0x17ba1e6c3cd0ff9 0x150c28285750352 0x2b8e17485ee8d2f))) (q (q (w 0x202c296856509c2 0x202c1f986ab0d2e 0x12342e285770d2e 0x11bc23b879b176e) (w 0x1c0c5d880ab1002 0x24da246c7ff11fa 0xfcc267880b09c2 0x1ae4231801f07da)) (q (w 0x111c05483b90d26 0x11a423384430892 0x200c207838f0b02 0x189435187bb0ff2) (w 0x25ac53a89210d7e 0x15da34bc80d0ffe 0x1a5c3fe4b1d8b8a 0x2ec41e68807091a)))) (q (q (q (w 0x1be440643cd9002 0x1ffc23a848d9012 0x1a5e1e688011022 0x1be61a283470aed) (w 0x11bc23b879b0c1e 0x103c1ce83c09683 0x14b45a087e714f2 0x202c1f988e10aca)) (q (w 0x1fe426284f90a02 0x20041dd80ab0f76 0x23f438184e10d2e 0x202449086bf0d46) (w 0xe7640687ff079a 0x128c265838f0ff9 0x25ac53a839d100e 0x13841e68809101a))) (q (q (w 0xf062a88bb4873b 0x15a42b2839f1745 0xf0440583f311c2 0x174c3fc88030a5a) (w 0xfb457e43c1898a 0x136a57ec57309aa 0x23841c38b410346 0x17141e08afd1016)) (q (w 0x11c423985e90bde 0x162412986da8783 0x1fdc2f485ef0b46 0x128c28a852d0132) (w 0x1c5452e83c1100e 0x25ac0e787030d46 0x12c440688fd1242 0xf3440483bb0ff6)))))))) (q (q (q (q (q (q (q (w 0x2ac34b88010ffe 0xf34246439d873a 0x2b621cec39d0ffe 0x16043fe43c18816) (w 0x11d41ce8445101a 0x2edc3cd43cd8ffe 0x1842205c46f08ee 0x11dc296879b0df2)) (q (w 0xfcc53c856508de 0x140447e880b0e06 0x1ffc27085e109f2 0xf34408839d088a) (w 0x24dc405448d8156 0x1ef234bc3ed07e6 0x137415e86db805a 0x102c2bb82dd030a))) (q (q (w 0x20343ff87fd0b02 0x12345d2839d088a 0x102e05583cd1022 0x102c56cc4b11729) (w 0x102e246839d0ff6 0x35457ec111028d 0x10fc2368b4180da 0x1a8c31286bf07ce)) (q (w 0x150c3554b9b9242 0x1aae23b879b08de 0xe441c480dd0d71 0x1a8c3128b6b087e) (w 0x1aac40589211736 0x1ff4207858108e2 0x1ffc3dd88030d2e 0x20441ce8445101a)))) (q (q (q (w 0x102c3fa848d079a 0xe743fd848d15b2 0x103c57643cd9002 0x248431287fd0817) (w 0x1ffc22283cd100e 0x102a1cec39d101a 0x12ac5ca40438086 0x23401743cd8ff6)) (q (w 0xec5b78aa8891b 0x268201dc7fb09fe 0x1e6a2c0c3f30a5e 0x11bc23b860d0df2) (w 0x1aae0fd860c8d2f 0x182a37cc2d90bdd 0xd042bb49a18a5a 0x99c1884ad9851a))) (q (q (w 0xfc41f7885c96df 0x125459d8adf07d6 0x189435f838f0776 0x201c40486c50d46) (w 0x13e404e88fd1242 0x2ac3dd88030762 0x101c53c880b073a 0x200423a87fd0d5e)) (q (w 0xe6c34a485d888a 0x200c288809d079a 0xe742bf87bb0ff2 0x111440086af080e) (w 0x12c36b8b588d2b 0xfbc4cc86a700a2 0x125459d8adf07e2 0x1a8c31286bf14ba))))) (q (q (q (q (w 0x23f449081cf0d8a 0x217434a88090776 0x11d43fe86af0812 0x15fc3dd87f91006) (w 0x1462228801073a 0x1662357c3f316a1 0x201c256838f16ee 0x16ec131859c895b)) (q (w 0x204402887fe90bb 0x2d460a58abc80a3 0x1ac4250890b0995 0xe3c062843d0b36) (w 0x201c20384250836 0x13841d8803b013a 0xee3fe85b7088a 0x1a54351862516d5))) (q (q (w 0xe3c22288011242 0x14401d83cd100e 0x1ac63fe839d0156 0x1ac42378a4b1015) (w 0x2ac2db803b0d2a 0x1ffc3fe839d00a2 0x202c34b8a788077 0x111440084f90a02)) (q (w 0xe7402880ab0b6e 0x202c51b8ac08d2b 0x125453c840707da 0x16dc22288010fce) (w 0x1b141ce80510156 0x1a5401d880911fa 0x1ac417486968d63 0x16dc40086950bd6)))) (q (q (q (w 0x12b41ce80510156 0x1fec49086250ffa 0x14405585b7088a 0x17aa01dc03b073a) (w 0xec3ff4051965a 0x17f41f68a368077 0x11d43628731092a 0x20242968396895b)) (q (w 0x1afc1f986af0aca 0x23f4490880b0e06 0xe7405584e109f2 0xd721cbc80108ea) (w 0xfcc2b5835d843e 0x16443434695862e 0x2e8404ec09d080e 0xe7405585bb08ea))) (q (q (w 0x111c1dc86a68b23 0x101c21e84670892 0x144425485990dae 0x1a22343c4a10afe) (w 0xfc41f7804b0036 0x2b7c1f584090822 0x11d41dd87e70f32 0xe3c49086bf0d46)) (q (w 0x276281809c8037 0x14b404e86951015 0x168c2f185fd0c02 0x133c00d88090d0e) (w 0x1afc53a838f0996 0x201c38187310c4a 0xe5c47e892112d6 0x1eec3fc880309c2)))))) (q (q (q (q (q (w 0x200423a80ab073a 0xec2f480aa8037 0x202c35b8a78813b 0xec05585ef0b22) (w 0x2742d185fd0a5a 0x11d447e87310036 0xe5e49086bf1002 0x12b42b984390e15)) (q (w 0x11d439885fd0a5a 0xeec3f3852f1016 0x168c2fe83971012 0x248439886a3013a) (w 0x6c400847511fa 0x2dfa00dc8110ffa 0x1ffa04ec387071e 0x2b644d0401b8036))) (q (q (w 0xfcc47e87030aca 0x13842f68ab31002 0xe7401d85b70bd2 0x182a1cbc0ab0036) (w 0x2cb456c84ad8aa2 0x17b455983971016 0xe7401d801b0b6e 0xcb41aa401b8156)) (q (w 0x2ae133890e8077 0x142a1cbc3211661 0x15141c2439d835a 0x1a1e0a787768b23) (w 0xe122e3c5c70bd9 0x152c30545c38b86 0x1a562268b368d13 0x12362f782df0919)))) (q (q (q (w 0xe1234bc2eb0bd9 0x53424d46af96a6 0x2abc2b446b187fa 0x1c2e0a687508d6f) (w 0x12624d0c5a50c01 0xd0432948f591ea 0x13ac0bb84cc8ca7 0x28de329860c82ef)) (q (w 0x16c2560c2d906ad 0xd5a56cc6a70e36 0xb041524b3185d6 0x2d4e212845e966f) (w 0x9b25acc2430aed 0xa4c1ab4b6b850e 0x2dfe2e8873b16ef 0x8fc2bc81fb06b1))) (q (q (w 0x2e7607582ba9737 0xc525d0c4fd1599 0x13e42464ba384d6 0x2ec6225849c975f) (w 0x1c5a5dac7210bb1 0xbb42f74bb78c4a 0xdfc2ab4bb98a02 0x2ef6557856a9777)) (q (w 0x10fa5dfc3fd0912 0x103c21e4bc1881e 0x169420788569787 0x2f1e4ab8300978b) (w 0xd5a5e4c24b0571 0x17142f64bcb8ca6 0x14142f08a36979b 0x194c2e2860c946f))))) (q (q (q (q (w 0x15ec2a882430aee 0x182a51bca370ae6 0x17841c2865307b2 0x20143fd83b10a0a) (w 0x15440284bcf885a 0x28dc5e785730c0a 0x1884405861f101e 0x170a028c61b1022)) (q (w 0x194c307860d0a9e 0x20143fd85030a0a 0x15dc2e285f08b87 0x15ec2a88243165a) (w 0x8fc58e46058ae6 0x28de32985790c16 0x15442b78b2d06a9 0x18142828653146e))) (q (q (w 0x202c30f880f00a2 0x14630d88110c42 0x18163078acd0ca5 0xe14596842f0bd5) (w 0x170c302854f0aa2 0x20143fd83ad11c6 0x1884405861f101e 0xeb6028861b1022)) (q (w 0xf5430584330709 0x15b428285c30ca6 0xebe40287fb075e 0x15dc2e1c5c50c15) (w 0x15d4566823f0ca6 0x17c430383548c0b 0x18142b88551165a 0x203c02883ad075e)))) (q (q (q (w 0x2044310880b0c3e 0x17aa028c8010c36 0x90c59685770b8a 0x16fc30643ad847e) (w 0x18162df860a875f 0x2d62471c6a30de5 0x36c1654a37847e 0x6e028801a8597)) (q (w 0x182a028c28f06ad 0xa3c3054b1d83ee 0x11fc5c5849896b3 0xfcc53d856a9717) (w 0x15dc19d879b08fe 0xd5c10f81ad03e6 0x138400d861306b6 0x204440584450bce))) (q (q (w 0x6b45754a7b9002 0x29ee53d83b10a1e 0x17ac5e7c42f0b9d 0xff435b848897a3) (w 0x1ade14985ea8913 0xae415e80ef04e5 0x1bda5e9c7f504e7 0x53c56b4bd588fe)) (q (w 0x3ac3fe8777013a 0xd2c3fa82bd01aa 0x53437b4bd78c26 0x184c5414bd988fe) (w 0x2f5c19787f69507 0x1d441fe8bd90f36 0x7cc2bb81a10482 0xc5c35b85cf06b6))))))) (q (q (q (q (w 0x202c00d861306ae 0x10bc2d184451022 0x9043a84bd78bd6 0x7cc541857707fa) (w 0xc5c35b835b043e 0x2f5c404852f06ae 0x202c00d85eb0b46 0x2bbc4064a839022)) (q (w 0x5cc203840f0552 0x19c44bc84dd0d2a 0xe3c36886c5100e 0xfcc5928495070e) (w 0x1ffc3fe847501b6 0xb6417587f50eee 0x184c54182c10bca 0x2004408880b0036))) (q (q (w 0x2f4a154ca7b088a 0x1fdc2bb834b0342 0x2a0e0f9832f0676 0x1e6c23f854d0c01) (w 0x184c40685a51506 0x1ffa2a6c3170036 0x252424a8a8388ea 0xfcc271856b0e1a)) (q (w 0x184c2a683cd100e 0x6c1ad821f088a 0x3ac3438488879b 0x9043fa82bd0ea2) (w 0x1fdc2bb834b0342 0x6c309832f0676 0x2b9a2a6c1f3043e 0x11fc30187390c62)))) (q (q (q (w 0x2024297854d0f36 0x184c1ad821f079a 0xd5c18b84450036 0x95a1e6c80f1002) (w 0x161c2c4840d0532 0x189c36c8665094a 0x202a12bcb450c5a 0xb6c3fb43cd879a)) (q (w 0xb3c14287f50696 0x11bc082813e881b 0xff448484950eee 0x15dc11e81f50ea2) (w 0x6a42228613081a 0x15aa082c01b06b2 0xb543fa440d87e6 0xcfc3fb85770696))) (q (w 0x18ba2a6c28d065e 0x2b9a332c6130b4a 0x13b42d785ad168a 0x23b42ef85dd09de) (w 0x200c36586c90c62 0x6c30987bb0ff2 0xb0422281050d0f 0x4161ac821f1016)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,11677450286),(23,8560329705972183711912),(26,693282995252667918627511648273),(29,102816686669997),(33,38689869442725882091987006),(40,16443211957),(42,129758143275051),(43,4722830402015614976022),(69,4722803382616941264958),(70,1121523315976634537),(76,626468993401625645455355109422),(78,73450914556234142753284142),(80,15200693630821462573088),(85,73450729886136926427529384),(90,65289816507438526236926088),(105,136904768422005),(115,842274297670213779),(123,15200693646216236204092),(130,39881241621952842610230439843359105070),(156,121508115734677),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873793445264703622),(177,873797843311214726),(184,107214464712872),(187,13208413748962376736809),(195,1121528814205984976),(200,819750800968704134),(201,1035923583082487942),(202,1035927981128999046),(215,1044962122311196807),(221,2170465435547780508135207559380998),(224,13873000952519625441336),(226,1139544311555596466),(228,792729753295634571),(231,27918336062),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(274,13577348635934796931113),(290,4722803382616404246560),(299,1246948961198988821146401239675453616588068125487267328846431703597090),(300,11289920813158069854226),(310,837769598330101906),(311,1089973376620331187),(312,1089971177462849682),(313,8929061902373466046630),(337,4722780864068645797914),(340,9298280541412788650030),(357,2332704912893443004169322554933273),(365,12550815901),(430,12617973809),(440,14794739153262386675778),(453,12987503193784427675728),(459,63145348290971402350547984298977746973),(460,13423403142),(462,1080992019110232241),(466,1860035030454681622),(469,127008761258150),(470,76473745654669068081676334),(471,1139544311153000629),(473,977373487780929670),(480,284756435538809090376894529542),(481,13691871370),(482,132506990485680),(486,614090803594992126587567054894),(493,499769),(517,12618090917005437370455),(518,13577380161131920498736),(522,12470404365078758055954),(523,12470512451469814947858),(524,465561775529085388878530137027915274534946),(525,14228807826),(526,9335079443521531822237),(532,133605831123122),(538,116560246309013),(561,1012735900393173226457181380626),(576,1666456664415027250),(579,16913244316),(580,316946806196395081115212447761),(582,75264192600716640590872729),(594,194620672491619),(595,194621209362531),(596,194621209395299),(598,1139544862318100653),(599,16242229475),(600,133056612294850),(626,4722645739035850850330),(633,132506722107537),(634,13282196222757367775272),(635,13282196226605859799080),(644,1117024664621465800),(645,1080992019110232232),(646,1117020816129196200),(647,1117024664621220008),(670,623996742166823858302160109778),(671,1504258906229702730),(672,13429788193594314162220),(678,6973702521461322276910),(683,1080994218401956012),(684,1135037413930401964),(685,1135039063399170220),(699,810743601982406702),(702,1085495067505197165),(704,37783101309060161311834200),(712,72846525446943617089863874),(728,13724918087124272185396),(729,13724936101522781667380),(730,13724936103172250435636),(737,1139547610761625781),(739,1121515068766748853),(741,1135043461982863540),(742,1117027414004367540),(743,1135041812513849524),(744,1135043461982617780),(770,1139544312226742453),(778,28992077886),(785,14351864145614343323654),(786,3514711),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,316950433453554841513812787256),(792,3481969),(793,2810167),(794,3547451),(795,3121523),(796,3547409),(798,3186967),(800,3318039),(801,3547417),(802,3416349),(803,3547421),(804,14647165183078376472610),(805,11548112178695171801122),(806,14794739135668052885538),(807,931042135440921994812029796393),(808,3187043),(809,1139514621251878958),(810,7708226811946787237148528652976173),(811,13613976375965979590670),(813,11474154063415671603238),(814,4722645732437975678990),(816,11179303431549678649392),(818,309521584070553927758970847288),(819,3350835),(821,38689205292379185615208462),(824,3547447),(825,851277642123919406),(827,21140340798),(831,13872496542762679066649),(833,3350845),(834,80273610948675),(835,58655714762802032279323722818393604142),(836,1139544861915447469),(837,3285347),(838,3285357),(839,3318099),(840,12322934004627232448586),(841,15052993570294320398402),(842,12618009843415447429145),(843,136905573990553),(844,12987485179385918226512),(845,102816283967627),(848,38690238350584107506073629),(849,3514703),(850,3187027),(851,14942313105852063088706),(852,16979828793),(853,1139544862049927341),(855,5132066196407620016681475903127746),(856,106390195001530327400423441),(857,12802616901239220863008),(859,1121523863249158325),(860,247615514018863101733507317766),(863,3514715),(865,80273610948709),(870,916177787583101432530488442964),(871,837765192430837806),(873,1035908187906162790),(874,1089951383434608754),(877,14564253847),(879,1062978719843975362),(880,874016801191291753827765051447),(883,13466573562360965169186),(884,13318999627365622546498),(886,316946806196440112715184603178),(887,2973999),(888,3481963),(891,316950433269001832383797231648),(892,136904768684215),(893,1080944184179867760),(896,702641815480746012),(898,316941969902780279295687524374),(900,8929287106547042967691),(901,6420115509326666539037),(904,299616551934913576221182001177),(905,3039535),(906,3449203),(911,1116972981198831736),(913,101167352135815),(914,1085497266327126161),(915,16174743697),(918,1053922586415644778),(919,125903880405126),(921,136905573990583),(922,15705358563),(923,102816753819802),(925,1135043461982617785),(926,837771247731761298),(927,38690090862213657396969534),(928,1053944579265749130),(929,4612122917624927993888),(930,4722645738485490991130),(931,1139513522478481561),(935,94905289007684416478355482),(954,684627416971264024),(959,1507377),(972,12322906983029065572432),(990,14564253830),(992,851282044666724406),(994,6863022045471978283066),(995,2842959),(996,9187316319954550644782),(998,98967590600790),(1000,80273610948698),(1002,810740300225708078),(1004,94905288935628472513347613),(1005,134156727894228),(1007,68915929865480813025755282),(1009,4722780864068108927002),(1011,4722848418613416312894),(1013,1053937981860438171),(1015,38690238422652148112670768),(1017,1135006073687965820),(1035,106390195037559124419411993),(1067,316949224343141682608794427417),(1070,1121529911972421813),(1072,133605831188693),(1076,9298244509318241714380),(1134,783705507583754289),(1135,13429788191944845393964),(1136,1504264404458881094),(1137,2974031),(1138,3383655),(1139,2941231),(1140,1117019159009239136),(1141,1117024659184681049),(1142,3449209),(1143,13872496542763753201752),(1144,1094503917638443206),(1145,12655042948649544515616),(1146,13909421545661794025504),(1147,299615645461932312132019552281),(1148,316949224343182215555062366240),(1149,129204361674891),(1150,27717009470),(1151,38690090731581227435180057),(1152,4722911482202137542712),(1153,23690477630),(1154,4722803380417380991008),(1155,3088743),(1156,12987016787981636935697),(1157,3481959),(1158,1914086473058533414),(1159,8486331036855090659496),(1160,4722645739035850784794),(1161,3023183),(1162,24764219454),(1163,12655042961845294661688),(1164,38689205310393584393125902),(1165,1058448728514674830),(1166,91277699689437103546294314),(1167,1080949679992873053),(1168,28723642430),(1169,20871905342),(1170,15839617219),(1171,842274846687830140),(1172,91277847263391892245962766),(1173,8965991420966902775942),(1174,6863022058668063973434),(1175,14020088512500382261301),(1176,24361566270),(1177,1062978716085379211),(1178,8523422686684984516783),(1179,1139543212648366288),(1180,1044962122311065775),(1181,1139547611231568050),(1182,1139543212648317130),(1183,12349415569),(1184,3121505),(1185,80273610948694),(1186,9297816617319285096494),(1187,6715272446999947296814),(1188,3514721),(1189,3481935),(1190,16174743721),(1191,2744623),(1192,3449143),(1193,3383643),(1194,100617260703910),(1195,2842939),(1196,3416379),(1197,3121499),(1198,15348267583411138986016),(1199,1134987379708313724),(1200,80273610948704),(1201,837749804301860922),(1202,9298010295746117927068),(1203,1135009373028253852),(1204,2028448957264014187371642338213922),(1205,28186771518),(1206,12550865053),(1207,16980345005),(1208,3481903),(1209,64080595611984007657504902),(1210,16980418780),(1211,3449175),(1212,3383639),(1213,9335151511563212128460),(1214,1482928),(1215,819735405792378934),(1216,3547439),(1217,2810191),(1218,3247018814125625229326),(1219,12617900205),(1220,16979976365),(1221,136351656386614),(1222,2892119),(1223,3416445),(1224,6973689012305063755822),(1225,4169401060405654667278),(1226,18136064257745605194104854),(1227,1135006074023149614),(1228,2028466291749516060052333485178886),(1229,14315123807345938333762),(1230,38690238400125353480118301),(1231,16980418748),(1232,114852675792889122835365948),(1233,16174776493),(1234,9297978767249721229375),(1235,1139547611231617208),(1236,102816686686381),(1237,133606032556210),(1238,16309330098),(1239,139100771729562),(1240,103366643826827),(1241,16980074680),(1242,9150422783422915862586),(1243,102814740168794),(1244,25569525822),(1245,132503769120943),(1246,11621728020403931463718),(1247,2028456387322249135360833805762570),(1248,115154907121676045832028192),(1249,1139547611231699122),(1250,3121487),(1251,1094504467595583658),(1252,3383631),(1253,2892111),(1254,11812577437),(1255,38689205310393584124690446),(1256,3416411),(1257,2842967),(1258,9298280537558256320614),(1259,1135004421198839854),(1260,1121524407836917846),(1261,16644055165),(1262,16644055153),(1263,1085494517078286505),(1264,136351656714294),(1265,16980517037),(1266,1089997560506671187),(1267,15503745190),(1268,13208413754460270542886),(1269,783706608773414958),(1270,136354877939814),(1271,16309330130),(1272,74962293209726508034556072),(1273,100617059377294),(1274,4722929496601989447742),(1275,16644964481),(1276,16711983288),(1277,16644874457),(1278,132505715417264),(1279,1116988371609788462),(1280,138548934869085),(1281,129206173802669),(1282,3383659),(1283,316949224232533276310196650032),(1284,14228807831),(1285,1116994424628682904),(1286,3039547),(1287,3383667),(1288,76171219020309195453202601),(1289,76171514204273961640591561),(1290,9298010295746184970396),(1291,15200693644016407478328),(1292,833264898989719638),(1293,12349513907),(1294,2028404384168011861222355525255174),(1295,13208332681418425950255),(1296,3416435),(1297,3088755),(1298,34760417784597621097512998),(1299,14020376746725965987948),(1300,977380085656101010),(1301,55617118538808251510816902),(1302,11142630591742628675622),(1303,3121521),(1304,14020628948305098670140),(1305,13651153631026661179442),(1306,282281160218219458583758716934),(1307,1085466478122483758),(1308,2580783),(1309,76169189653278357254930588),(1310,9150422825756194070571),(1311,6272586602632224104499),(1312,129207784136843),(1313,1085497266260017296),(1314,129207784038539),(1315,1139543212648317098),(1316,134705007132828),(1317,1139544862318485724),(1318,11142477469355365228586),(1319,13651108582383788974135),(1320,139100838338653),(1321,139104060407989),(1322,103915594293390),(1323,96218677321870),(1324,94904919870141509616984090),(1325,13355929156954310008879),(1326,3416427),(1327,2974007),(1328,139102986403949),(1329,139102985756733),(1330,15975159623998677336106),(1331,1085497268072218825),(1332,1044962122311188519),(1333,1139545411738575036),(1334,139104597278907),(1335,114852675792884724251983932),(1336,576504737735098382),(1337,111225898334040836727767088),(1338,3449191),(1339,8412710712439907877058),(1340,4722875442960026763326),(1341,9298240005167851618350),(1342,113643749955257344492765209),(1343,102815746965555),(1344,136903694680169),(1345,783695061149524014),(1346,1121515066820534441),(1347,16174776465),(1348,1914089222441615402),(1349,11621728016005348016142),(1350,1085470875967496238),(1351,134156727500883),(1352,2028466291749516060051783729364998),(1353,16616688732438838669006218255830958086),(1354,837755303000883335),(1355,1116996073896181912),(1356,12685082797),(1357,1094477526070509718),(1358,136905573728361),(1359,1094477526070542490),(1360,12617965737),(1361,102815948423322),(1362,12349481133),(1363,1507501),(1364,1139547611231781084),(1365,85767678812187),(1366,101167352135827),(1367,3023201),(1368,133603012305043),(1369,136905573990569),(1370,1441849),(1371,1094498968359362743),(1372,828762948898046099),(1373,38690238458685343715016760),(1374,4722803382616941117472),(1375,139104060407995),(1376,16711647415),(1377,4612122917624525439038),(1378,127007620407462),(1379,1099011915513651410),(1380,1441853),(1381,100063276326966),(1382,132506990739625),(1383,12359895043470191689808),(1384,499761),(1385,13356005721448725102666),(1386,1121528813870252208),(1387,316941969755201819257287737366),(1388,2434178864865468816033824912195636),(1389,132505111232617),(1390,134702725243050),(1391,12765709902292852490266),(1392,316941969902793790644325449754),(1393,136904768684201),(1394,1099011914909311159),(1396,12987084350772745044000),(1397,15637807273),(1398,1540287703315832914),(1400,15975159621249294188566),(1401,1508756458811572298),(1402,4722645736836559159318),(1403,6604510873228941910038),(1404,84672462856331),(1405,8855486620552901755047),(1406,10067492891),(1407,38689205292379185883955232),(1408,3121511),(1409,616566683599825468032359530663),(1410,28455206974),(1411,22482518078),(1412,10335993871),(1413,27808651554922487624187926),(1414,16980050077),(1415,1121529913046130869),(1416,13577380161132188991585),(1417,1121523865061089449),(1418,9187311810302442151982),(1419,1035925232752582790),(1420,12987084350772745044056),(1421,1044962122311205058),(1422,1139544858761240749),(1423,4722929496600915460156),(1424,940873120095347694268727517276),(1425,12655042948649544515664),(1426,316941969902780279295553617942),(1427,76171477315282266889027794),(1428,1540153),(1429,3023195),(1430,1121498023719174190),(1431,466993),(1432,16711647385),(1433,824254399454986286),(1434,12617908281),(1435,11437814525719537401894),(1436,873790146729861258),(1437,12619077197077225750535),(1438,2028466291749552949036331521163270),(1439,247615514129584100224161562642),(1440,1812127759),(1441,9297942706013082640430),(1442,20771479616325677961960456857401491490),(1443,124524082331787358938792016),(1444,1080965077316993168),(1445,1507389),(1446,12550799533),(1447,16174768301),(1448,38689205310397981634306073),(1449,119311173222552),(1450,1085496718383251629),(1451,1139545411738632373),(1452,1139540460714795189),(1453,8929066404872709161106),(1454,12617965721),(1455,1540145),(1456,14020354228727829135452),(1457,1062978719844114637),(1458,1094504467595583690),(1459,16979984541),(1460,7627107077052457967525339046019156),(1461,851282596369686674),(1462,139100771664026),(1463,1094478076094898330),(1464,1089975025887764626),(1465,828762947153215635),(1466,930969599633468180381940777009),(1467,16443179189),(1468,1540287703315832854),(1469,70729097265498520244568235),(1470,213862662848611),(1471,138555110105300),(1472,76171182131347189529133243),(1473,129205167038618),(1474,1094477526137757862),(1475,2434149150677748508063339809095720),(1476,136901815623856),(1477,316950432973853925003541872669),(1478,316950432973853920605428252701),(1479,136905573728345),(1480,75264524651118265860980930),(1481,106390195055573522593783888),(1482,1044962122311344322),(1483,9187505488733100589209),(1484,16711549081),(1485,16174940333),(1486,101167352135833),(1487,136904768684185),(1488,132506990731433),(1489,1094477525197996179),(1490,1139547610493149365),(1491,1139539913106481325),(1492,73146948904729977818603690),(1493,8929070911221921120426),(1494,127008761233513),(1495,75264524642109967362801817),(1496,106390195037559124084260896),(1497,1135041812513849533),(1498,15200693644017212915800),(1499,3039575),(1500,1121523315305160857),(1501,1080994218402029740),(1502,13023977838920633810992),(1503,316946806048821128525536034833),(1504,12618090910408166268950),(1505,12618090910408166268998),(1506,2596457950851484363689409118658585),(1507,12802319643320634392602),(1508,101167352037427),(1509,1139511872472809518),(1510,1139547609419415733),(1511,1135041812513890484),(1512,76171514204269013099806900),(1514,316950433269001830182894698525),(1516,316950433269001830182894673937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce600d86131631 0x4143cd847f0d0e 0xb042228359043e 0x158c2ef41059016) (w 0x263c47686870c06 0x1ce639c86c70d92 0xc5c2a6879b08fe 0x414160801b0c26)) (q (w 0x29ec154880f079a 0x111440088111016 0x16bc2d68b44820b 0x13bc27682568553) (w 0x23bc19283230642 0x2c842fe85dd0bb2 0x283c30985a50c02 0x23b4363898f0d8a))) (q (q (w 0x184c20642578d92 0x184c27785df0332 0xfec276856a8647 0xc8c15443cd8c26) (w 0x168c2f6880f079a 0x263c47686010c06 0x1b2c36386c90c62 0x184c3dd87f91006)) (q (w 0xd5c18b835b043e 0x6c3098b190036 0xa4c54285768647 0xd5c1ad81f30bda) (w 0x202c541832313fe 0xf36540856a8647 0x20421fdc11908d1 0xc8e08288010646)))) (q (q (q (w 0xedc2f485930a51 0x4a43ff827108d6 0x2e0c270830f0222 0x254c31888090ad6) (w 0x122436286cb0a5e 0x1d440a783fd1212 0x7dc11e81ed0eee 0xb6459682e305d6)) (q (w 0x87c00d86130f92 0x203c3438b188a53 0x184c1ac821f0a52 0x2cb2294c2c10036) (w 0x203a2a6c7c9065a 0x14a418b854d0e72 0x2a0c160801b0c26 0x11343fe45299016))) (q (q (w 0x14a458a89fe8a9b 0x41440088110646 0xac05f8156820b 0x20b419c879c8647) (w 0xc4a294c47508ee 0x5343ce468783a2 0x23be0e983148e73 0x14aa53dc9c907d1)) (q (w 0xc2c2d04a818956 0x2b9e1dd846a9507 0x2d12577c3f50935 0x206258ac4ed09de) (w 0x3943bc8b19889a 0x2f4e22a8abc9643 0x2084008800d12fd 0x2f6e2d2858697af))))) (q (q (q (q (w 0x85a5eec3f50ea5 0x11dc5704bdf8472 0x2f8e0038bd697c3 0x2f9621784250b31) (w 0xc4a5f3c4a109a9 0x8bc10c4be983a6 0x2fb6212841a97d7 0x1d0610d87410439)) (q (w 0x28225f7c23b0435 0xeec28d4a09884a 0x2fce4bc8a1697e3 0x2fd623689d30879) (w 0x2fde095812912fd 0x14ac29283d30785 0x272e4e583e697f3 0xd6a5f1c82117c5))) (q (q (w 0x2ff61208bfb85ce 0x2f5e19f833b17ad 0xcec5ffc2e106ad 0x300e11e89cc9803) (w 0xd5a602c26b0621 0xcec5f14c078676 0x241c2674c09867e 0x69c0ca49078bbe)) (q (w 0x98c2dd859a9817 0x303e0c08216981b 0x3046196832b17c5 0x304e18980c1061d) (w 0x2f763fa808117b9 0x1d4a3a7c1190e9d 0x1a5a60ac82707ee 0xb9c5f146978b46)))) (q (q (q (w 0xd041ad8c1785c2 0x2bc0dd4c1986b2 0xff44e08a6e815f 0x306e12985889383) (w 0x27c260ec28b04e1 0x82260fc165045e 0x6fc32b46618cc2 0xf3c202465794e6)) (q (w 0x308e15a83149843 0x9b2612c0bd02b5 0x309e2d085990516 0x1d0610e805f0e81) (w 0x2d6a0f0c1e11439 0x62c15e4b5b83a2 0x5640ab821c9853 0x137c0d381909857))) (q (q (w 0x6fc44f4c2d89aa 0x26f417f4c2f906e 0x28e651c82fc937b 0x127a618c3b109b9) (w 0x121224fca73155e 0x94c2c54aaf87b2 0x29fe0db8a7e9867 0x17a261ac9f91171)) (q (w 0x162a61bc5a3088a 0x26041024c399442 0x30f612982a49877 0x30fe1b384b51439) (w 0x822620c23f0075 0x7ec2ad4c4380ea 0x28e651c820a988b 0x311e013802909bd)))))) (q (q (q (q (q (w 0x2102624c4e10acd 0x2c0794c4b8af2 0x6dc5264c4d8006 0xbf40b98bc8949b) (w 0x2f264c08635040a 0xaf415c80f11849 0x31460bd889c989f 0x28ea629c4f909ad)) (q (w 0x64c0b381650342 0x64e15d82b901e2 0xbf251dc3ed15b5 0x2b6e1a5824d0636) (w 0x16422aac5550c1d 0x19c50e459193fa 0x16dc3ed406580ca 0xcc4305406797ca))) (q (q (w 0x152c19b860a98ab 0x1cf414284bf0fbe 0x19c2f68ab30bd2 0x166c2cc836d018a) (w 0xf4c29540678b6e 0xe3c1f443d38a4a 0x31661fb856a98af 0x207232ec17b0cb9)) (q (w 0xfdc3af4c5198a2 0x31765f287da98b7 0x149262fc47f0931 0x1841e14c618a8e) (w 0x14940fd852b0626 0xa143ef81cd07a6 0x3142f6873d1566 0x17a425f836d0b36)))) (q (q (q (w 0xf9a030c59918ba 0xe3c1f54c5d87e6 0x18845884c639182 0x149462283129623) (w 0x299430a4c4587a6 0x11dc359846a94cb 0x8dc3b546b38c26 0x3400386d498cb)) (q (w 0x8ac0034c67916a 0x8ac3ef4c698462 0x1c4b14c6b8462 0x258a636c83b001a) (w 0x206a4b1c97f0696 0x1b3a637c8350696 0xd343fa46cf869e 0x1b3e16b86cf0f82))) (q (q (w 0x1f1e23587c707cd 0x312e1f683f71895 0x1c0ac8157042d 0x862638c171001a) (w 0x862639c1d10106 0x3a41ac81470612 0x1cbc6384c75810a 0x264a63acc7518e6)) (q (w 0x22b4458844b0776 0x15d43e6888b08ee 0xcbc03687ad0dbe 0x3940948359028e) (w 0x12fc26088b91136 0x31d400884bd0702 0x112c5704c7582e2 0x85c02c8b3898ef))))) (q (q (q (q (w 0x103c57040598432 0xb845a68c749673 0x15da5a6c2e705d6 0x31d6608832d069e) (w 0xb8416b8b4d06b2 0x1b3c1ac4b4d85ce 0x271c41246cf969a 0x46435988290776)) (q (w 0x31bc0a681950cca 0x2f743a982171316 0x7f400282190102 0x2f7640e847f1056) (w 0x2f7452a8085128d 0x7ec0f7831703fa 0x30243ce8c19105a 0x1b3c1ac87c1182e))) (q (q (w 0xb5c17582e7169a 0x2140ab49478582 0x7bc52a82170106 0xf9c1dd883e97bb) (w 0x1b1442189c9138e 0x654225849b0cca 0x20cc637814d1896 0x1b40408755042e)) (q (w 0x11fc5ee80050432 0xcfc0f781fb0f3e 0x20c41ac83170c26 0x30660088c6c97bb) (w 0x20dc3e2884517ba 0x1b3c4a3834b1076 0xb8416b82c1169a 0x1fd2367c2e705d6)))) (q (q (q (w 0xd2c1a68c170456 0x83c60947c585ae 0x251e0728129028e 0x2d3626183830fb5) (w 0x1f7c1388bdd897a 0x251c625c1710622 0x5640ad830e98f3 0xeec3594c7b8256)) (q (w 0x226c45683fd029a 0x22c444587ad0dbe 0x12f41c084c10ec6 0x4440918c7b18d2) (w 0x8dc11c894718f2 0xb8416b822b02e2 0x1f14496835105ce 0x27fc2ee46df8d9e))) (q (q (w 0x126c2d186c911da 0x2641fe814d0c16 0x1ffc3cd8801020a 0x203c30983130246) (w 0x8f43a88a8d1016 0x2662bb81ed03ee 0x11bc23c860f1059 0xeec2938824928f)) (q (w 0xd3c03a87c7076e 0x206c3ce894707ee 0x1d4c18981110246 0x7dc5a7823d104e) (w 0x2641a78c1703da 0xd443e2892d0dbe 0xb8416b82c10d9e 0x16204cc2e705d6))))))) (q (q (q (q (q (q (w 0x4463846cf9826 0x1b3e36783128dbf 0xeec539891307cd 0x10cc2e647c587ee) (w 0x184c3e247c78c16 0x166c214873a8f8b 0x15ec1eb8558925b 0xfd435949478aea)) (q (w 0x2140b149ff8776 0x2140ac41638106 0x31c608c89fe951b 0x27fa47ac8f50bb9) (w 0xeec48c4c79829a 0xe6248cc61307ea 0x12ac26f4c7b8756 0x31fe25584d698fb))) (q (q (w 0x1672640c28d061d 0x68c10b4c838186 0x1f1c5d34c858352 0x137a3e3c3370a96) (w 0x103c63b4ba7870e 0xcdc5d54c778c26 0x3226213841a990f 0x1822535ca6b0b99)) (q (w 0x11dc48c46ab8d56 0x32362a585249917 0x29541894c8f8396 0xa146404c91838e) (w 0x172e53585ca9903 0x29ae23a84770f71 0x1dda649c157057d 0x2f8264ac79b0296)))) (q (q (q (w 0xdfc2024c978c26 0x1edc22a87709933 0x225422a87829937 0x327e4ff8808993b) (w 0x19aa47bc3f711ed 0x133a335c61307ea 0x53c47b4ca19216 0x21404189629947)) (q (w 0x31b41a58be2994b 0x207448c8752994f 0x11dc3cf4ca9904a 0xd2c41d4cab906e) (w 0x15d2656c01117c6 0x68c0ca4caf8a86 0x32c610c8217010a 0x18b4659c6d9094d))) (q (q (w 0x32de1dd83e4996b 0x5265cc30906b1 0x32ee04280810106 0x32f64e486b907cd) (w 0x20b440e847f1951 0x226a654c79d1036 0x1a65fc7ad13fe 0x1eda660c2e305d2)) (q (w 0x1ea43d7877111ee 0x330447b88949987 0x1e0c443888d1122 0x2bfa47bc2c11116) (w 0x184c1fa89ff1936 0xfd424e4aff8776 0x331623a882c9937 0xb645f1834f1659))))) (q (q (q (q (w 0x2002663c2e905c6 0x1d443ff879b193e 0x33261388310993f 0x3322579caf307d5) (w 0xd3c40d4cc98e6e 0xd3c4bf4ccb8ffe 0xd3c40e497f93d6 0x11fc44b4ccd9002)) (q (w 0x23d2667ca6b0f4e 0x184c5e24cd18c26 0xd3c4054bc5889e 0xd3c3fe4cd3904e) (w 0x16dc58e4cd59032 0x6a40f6857699af 0x16dc3054cd986b2 0xfdc03a898499b7))) (q (q (w 0xe3c56b4985871e 0x23ce4798bc099bb 0x334a66fc38f1045 0x177c2968b15159a) (w 0x1b244c788ed0c06 0x16b40a584990d8e 0xcbc317879d0b5e 0x6c40d48359062e)) (q (w 0xb0430982ef1056 0x113440f87bf102a 0x335404c8779199a 0xd640f683128c5f) (w 0xba46638c1119c3 0x14a4317882c9823 0xbbc0d483590662 0x333404c87371822)))) (q (q (q (w 0x2a0c29545299036 0x80c26888230956 0xe2436c83e90952 0x1ae4412862b07e2) (w 0x11ac1db83bb077a 0x20a44e4895311ca 0x1044204840f0d8a 0x11dc64b8499080e)) (q (w 0x48c00b879d0296 0x1134294811117ee 0x1efc40f8ccd1036 0x184c3bc87f5102a) (w 0x1ae2101ccd50132 0x3fc220846b0742 0x1b14321897912a6 0x126420884090da2))) (q (q (w 0x184c2268c951616 0x36c3dd88030582 0x44466a80990eee 0x27ac00b8ccb0246) (w 0x4a4101834f0256 0x11dc66640ff999a 0x48c665879b01fe 0x2c9207fc203069e)) (q (w 0x156440683ed013a 0x2b345e2857b07ae 0x15dc40781b10352 0x41423a8b4f165a) (w 0x113406d86131022 0x2641a787771002 0xcc466c8b6c813b 0xd3c66a8737013a)))))) (q (q (q (q (q (w 0xd3c3ff80ff0406 0x113c332409d8406 0x184c38240ff8592 0xe861958c748407) (w 0xd6c1ab80870482 0xe4454843d7813a 0x19ac10183c7077a 0x52c03a84891326)) (q (w 0x1e743bc87531642 0x4141a787bf103e 0x90c1208a6b19a6 0xcbc19883a1199a) (w 0xd5c06a80e5043e 0x274309814706b6 0x25fc1eb8cd51996 0xe3c0a689ce87af))) (q (q (w 0x208c3ce875307e6 0x334c08284dd069e 0xe845358243035a 0x333466a832f0662) (w 0x1fc013835b06ae 0x184c0a3806d0052 0x2612294cccb013a 0x208c3a98779089a)) (q (w 0x334c08284dd069e 0xe841218241035a 0xd6c1ab8ccd0662 0xb401580e919aa) (w 0x14a604e852901aa 0x9c42558cdf07d1 0x1b1418a8c451392 0xff4412849b03ae)))) (q (q (q (w 0x1d4c03a87c5029a 0x3354535834f0f3a 0x2c3098ccd020a 0x334c1958331065e) (w 0x19962f5882a8c5f 0x269412182410c5d 0x332c04e835b043e 0xcac198852907ae)) (q (w 0xf5e04e83570742 0x1d40a683fd139d 0xd3c1c3879d0ea6 0x3334082803114d6) (w 0x334c30981430282 0x18be03a87528a53 0x6ac12185291995 0x25fc09183310342))) (q (q (w 0x9041eb812b0252 0xe861d0809d06b6 0xe40868a29020d 0xe841ab403981d2) (w 0x127c3c6409d813a 0xc3c0a683fd03a6 0x8dc131832b0e92 0xe863c4821f18d2)) (q (w 0x8561ac83090429 0x2641ebc32b06ad 0x8ac3c788b1000e 0x14a604e82390462) (w 0x1c161de83b91331 0xe0c4fd80230169 0xcac1848c69043a 0x3a404c814706ae))))) (q (q (q (q (w 0x95c24a497f810a 0x1df41d083f30f22 0x14a44bf87870ee6 0x1dc21d0c09d0c26) (w 0xe8604e83a112fe 0x86c0158cb9028d 0x1e4a294c0850432 0x27429483a112fe)) (q (w 0x27e41958c688743 0x1e24660498586ae 0x261611589850132 0x27466785290742) (w 0xd6c4c2897e8743 0x26963ca85298132 0x25fe04c897f06b5 0x25fc3c9844b0f01))) (q (q (w 0x1e240e38cc092ff 0x26145cc821906b6 0x26941d0808512fe 0x14a43c243a1813a) (w 0x15a21d0c09d0742 0x14bc1fb846b1656 0xf642ab45298776 0x183430581d312ff)) (q (w 0x273e1478c81134b 0x1dc43c28c790f19 0x8dc04c87490f06 0x74c184835906ae) (w 0xa1417749fb8222 0xd5c4c2830f0132 0x8740bf809d0662 0xe8404289fb0432)))) (q (q (q (w 0xa141884985813a 0x1e24198835718d2 0x51c01580e90436 0x27404283a1130a) (w 0x6845ee87de8743 0x324410c821d050e 0x7445ad8313062a 0x261604e800f0256)) (q (w 0xcac4fdc23102e1 0xd5c1ad8c2b065a 0x2a0e04e89851453 0x2a4609480e5028d) (w 0xc52541c0991506 0xd5c195817102b6 0x20c1158231041e 0x2512595c35b1643))) (q (q (w 0x2fe439687c51366 0x87c11c820f0df6 0x57459589b706b6 0x1b404c81fd1976) (w 0x28aa3e2c09d0106 0xd6c10783150172 0x1f14094894581ca 0x27404c8a830102)) (q (w 0xcac130830c8f8b 0x83c11582310022 0xc360a6891884c3 0xfdc53789c507cd) (w 0x1e0c0a68c8a938b 0xc540e9878d0f0a 0x2043a4812900da 0x446078cb09457)))))))) (q (q (q (q (q (q (q (w 0xa141ac832d060a 0x4a4130835b1456 0x1e2404e80830eea 0x28ae1d087c50ee2) (w 0xd6c541c1a30435 0x324419580110462 0x4a40a380bd0622 0x1f144c287749657)) (q (w 0x28ac5958a2b0742 0x2741d087c50f12 0x8c405e8c4a8743 0xd641888c910e6e) (w 0x1f1604e814706ae 0x20c3ba826106b1 0x48c19787c5010a 0x28ae1d0809d0f12))) (q (q (w 0x2512596c38f0cd5 0xe840918a2b0132 0x251604e8081010a 0x2514590832f06a5) (w 0xe8404e8123010a 0x28a24a2ca2b0132 0x2a440a3898501d2 0x28ac04c89450246)) (q (w 0xc4a1d0c09d0742 0x1f144a2c359041e 0x261604e8123065e 0xc3439681d317f1) (w 0x5744b087d108ee 0x2140418cbb0e02 0xc364c2809d00da 0x112c0a583f5093d)))) (q (q (q (w 0x1d8c45888ad08fe 0x74c3d68c351136 0xd44339899718d2 0x87410f82370472) (w 0xcac079802b0436 0xc340a387c50662 0x2740fe861305e2 0x3ce4c283a101ea)) (q (w 0xc361958c8106ad 0xc3463489ef18cd 0x1f1600480590456 0x1f14184820d06b1) (w 0xa3c2ce47c582fe 0xc241858c6906ae 0x246c10e88ad1196 0x14aa10ac7c5042a))) (q (q (w 0x8540ae872d03a6 0x1b144a9846b076e 0x2b8424c8407081e 0x856088814b089a) (w 0x74c02c830d18d1 0x258444f88530617 0xc2c3d847c59136 0x1e8e3d187ad0e02)) (q (w 0x212c43e830b1285 0x2fe4456430b90f2 0x1641868c69097a 0x11dc10a4a298012) (w 0x223c0e98a28842b 0x1e8c1858215136e 0x85609581430f8a 0x852185c5a3151d))))) (q (q (q (q (w 0x26141d0809d0c26 0x2804294421581e6 0x184c450875f114e 0x1e8e0a589fe8a53) (w 0x14b4297860b112d 0x1941f180908f8b 0x110421f8519014e 0x25e450280fd006a)) (q (w 0x1c3c38186390c86 0xfdc22787c50ad2 0x224444a88730292 0x1f3c42688890eba) (w 0xfdc37640358f4e 0x2282032c6130776 0x19207ec7b30f46 0xf8e294860b0a5a))) (q (q (w 0x1d6c632814b18ed 0x330a321c74b0eda 0x3d4321814f13fe 0x23da376c2c1046e) (w 0x3d43d3875d0292 0x1bb407e86428f47 0x16743d18529199e 0x155c20d84dd0c16)) (q (w 0x1141bc837b076a 0x87c28880f50062 0x8c411c822b046e 0x11606d8ad68063) (w 0x3f607a814f15fd 0x52c22783f30089 0x1d4c3b687690eb6 0x36c01a40458e96)))) (q (q (q (w 0x11201ac81b10e6 0x1d7a022c61301fa 0xd402288a107c6 0x6dc1068031070e) (w 0xa141478141061a 0xcac1ab82c11982 0xe843098c6904ea 0x8540798111130a)) (q (w 0x8dc10f8085002e 0x5e04e82390456 0x222c0a48cbf0ec5 0x8dc00b87ad0ec6) (w 0x3cc08889850742 0x16200bc09d042a 0x2407980171972 0x27fc4294017813a))) (q (q (w 0x540a481431856 0x4441d0809d046e 0x1f444c28701042a 0xc6079812b002e) (w 0xcb41958c850dbd 0xd6c1ac8309006b 0x5c018812b0e5e 0x2c6a00bc09d01e6)) (q (w 0x65425e837d097e 0xcac1ad81a30022 0x86c018c013000a 0x2f4188809d1922) (w 0x11600b8129028e 0x22b4445852f00c9 0x265c59587631162 0x11410f82370472)))))) (q (q (q (q (q (w 0xc440fe83310656 0x2f418a81d3036e 0x27400b8129028e 0x2db41078358808b) (w 0x4a44a240658662 0x3f66678a0081e7 0x1d7c45383bb1389 0x50e036889f1142)) (q (w 0xe3c44889df1119 0x113456b89c1070e 0x52400883f501b6 0x225c3ae881b10e6) (w 0x184c3d3888b111e 0xc260a78918842b 0x1b141c483911979 0x80c24c866b0812))) (q (q (w 0x22ac06d844d07ea 0x32a4184887d0fc2 0xc260528613029e 0x264c0d889470ed1) (w 0x1d6c1dd8011089a 0x85418487670ec6 0x6c44a38142842b 0x85444d88870022)) (q (w 0x20403683a10c26 0xcbc196831700ca 0x4a40e980f30656 0x114107835b002e) (w 0x4a403280fd013a 0x5c02280f3065e 0xc410b4143813a 0x27402280f3065a)))) (q (q (q (w 0x22d2018c0170286 0x265c1308c3501fe 0xc41a886731322 0xcac0a18ba301fa) (w 0x1940798317065e 0xe8404e81fd05e2 0x5e02280170252 0x2ef2018c2e906b5)) (q (w 0x122448485ad162a 0x1160a483fd17b2 0x1832032cc831809 0xd5a04ec60b12fe) (w 0x1222079c32b139e 0x86a07fc455029e 0x86a0a1cc47031a 0x85661280250056))) (q (q (w 0x1212130c2bd0572 0x10cc20e830987aa 0xe860e58c60861b 0x17ac2f683b115f5) (w 0x10bc1bd8b0287ab 0x32621f1c3d50b9e 0x7dc10b452986f6 0x16c0ee45cf83e2)) (q (w 0x59464286438436 0x159a376c1a90346 0xcc41aa47a389c6 0x150c5ab8a4a8f8b) (w 0x182c186860e9113 0x23de27c8574861b 0x1cda4a2c3b71405 0xba43e2497f8fd6))))) (q (q (q (q (w 0x26462a1860a930b 0x2b9a4e0c2e90bd5 0xe124e2c1cf13a2 0xd1430644018802) (w 0x6c41d8850e868b 0x6fc28b49cf8bce 0x27fe28084d693bf 0x215a4a7c94f0411)) (q (w 0x11bc3074857889e 0xd6c27c8a0a9403 0xb6401d4a298aea 0x229c30f88da9457) (w 0xb6415c49db93b6 0x128c4868b04951f 0xd3408c87e2921b 0x2bee04c810a9523))) (q (q (w 0x2bfe422844f0ef5 0x1de41a58b191039 0x8441ad4b038696 0x440ab8c4e9633) (w 0x7cc6348171001a 0x17b41ab835b0526 0x30d2590c2d913f2 0x1e12595c89b0896)) (q (w 0x22925abc44b089e 0x2d6e5ab8793089a 0x2e8e43a84550f01 0x2c845adcb5b1106) (w 0xd6a5decb03088a 0x2f761188bc585aa 0x133a581cb03177a 0x2fde4728bbd871e)))) (q (q (q (w 0x233a602c63118b1 0xa2c15c4c118776 0x15963818564988b 0x1332625c6370bfd) (w 0x11343c64b019602 0x11344514c75913e 0xd041aa4c778f22 0x7ec36f4c798456)) (q (w 0x322e02d82169907 0x2c0c3bb854d1001 0x6ac2bb454d869a 0xd5c1ad81f30522) (w 0x1fd40758afb021a 0x31aa581c099088a 0x2e40b887cd1656 0x3ac57d82bb0512))) (q (q (w 0xd6c1158231088a 0x17b44c540b98132 0x111405c8be30526 0xd6c115823106ae) (w 0xd2c1a68b030132 0x322c10d40b98a9a 0x17ac21785908513 0x163a2a6c5ef128e)) (q (w 0x16462078bc1176e 0x2bee0d681a70435 0x1cb2581c505128d 0x22b4660800d0022) (w 0x1a1a595c2e905c6 0x17bc5ad4c8b8256 0x122c2334c99888a 0x12fc22f85e89953))))))) (q (q (q (q (q (q (w 0xdf42618cb98706 0xd841c48b86997b 0xbac4b64b87896e 0x11bc5308568997f) (w 0xfcc47e8a790e06 0x90c11f8be294c3 0x8f41208be29987 0x332e067810e998f)) (q (w 0x31c12585a30529 0x263c09a82ff0c02 0x31e190864512b2 0x19161bc837f08bd) (w 0xc8a258c36f0961 0xb5c60b432386da 0x2d5e5ab8ba2982f 0x1f7a539c61914e5))) (q (q (w 0x185c4d047df8022 0x29be30c8a6e9343 0x329a5d1c1cb17d5 0x12f43844ca7995a) (w 0x284e1be8a128e13 0x2ba20aac155187d 0x5ac3e34ae98c42 0x2c9e4f78b268f8f)) (q (w 0x3ca56cc4bb15b1 0x27e41ea40f382d6 0x30fe0a68c7087ab 0x2c0a01cc1670071) (w 0xe3c5c34b0382ca 0x1cfe30e873e970f 0x29e255dc6171575 0x18743274a798c42)))) (q (q (q (w 0x2d1625c8b448c9f 0x2c52244c6210911 0x186c5ec4b15896e 0xaa625c82a897b3) (w 0x3fa24fc619093d 0x18745a340ff8c3e 0x2f261a68bc8968f 0x148c29280630785)) (q (w 0x1f7e0b887de98e3 0x1925c9c61b1725 0x5b460f406584d6 0xe60028038983f) (w 0xeb25c6c61b1719 0x186432b43ad8472 0x29863108a608caf 0xe3c1fa807507d1))) (q (q (w 0x33361478354995b 0x166a60cc83b1831 0x245a669c4290ba2 0x2d1a48bcbc30b4a) (w 0x8c45eb4cd989c6 0x1e7404c835b06ae 0x12740a7814d0ef2 0x1d4c04280b90c26)) (q (w 0xd2c1a687f50102 0x206c1a18cc497af 0x1d4c3ce823706b2 0x1ce2662c14f0296) (w 0x8dc11887531812 0x1de404c835b06ae 0x207424a849d198a 0x1fd405c86130d8a))))) (q (q (q (q (w 0x193239cc34b069a 0x32c31d837109e2 0x325c09a80a7083e 0x1efc40a80b90232) (w 0x9d411c8827103e 0x5341158231194e 0x1fd417882370ea6 0x15ac637834b069a)) (q (w 0x1b4436586470c62 0x11fc29d8539093a 0x20b45ec814d171a 0xc5c604833d0f3a) (w 0x184c07a809906ae 0x8dc3a9821f0172 0x8c46538239104e 0xd2c1a687f50456))) (q (q (w 0x11433240a785e2 0xa4c19e879d105a 0x184c18b83511812 0x9d440f87bf102a) (w 0x1de41158231194e 0x8dc3a980b9043e 0xd343fa8239104e 0x20b2022c34b05e2)) (q (w 0x13bc2ee82a90c16 0xa3c171882b09da 0x138402283570582 0x14b431888ed0ad6) (w 0x242424486cb0d92 0x329c0538779029e 0x8ac1188753104e 0x184c10f82370472)))) (q (q (q (w 0x20541a687f50172 0x1161a582f10f7e 0xa345418a55194d 0x1fd4022835b06b2) (w 0x1161a582f1069a 0xe1c0d881a309b9 0xfa440c838f1046 0x32e1a587391392)) (q (w 0x20921b8c40f192d 0x209c5c6852f1406 0xd043ce8a29105a 0x32c6538c0903f6) (w 0x20640a7838f1046 0xd6404c828d0ef2 0x2043a983e906b6 0x1b41f383b70fea))) (q (q (w 0xbc41a687391392 0x32e1a5881d008a 0x67c02481eb1439 0x53c04980910066) (w 0x1de42b4856b04ea 0x8c40538827194e 0x32c10f82390456 0x1b4436586390c62)) (q (w 0x2f5c1f380a50ea6 0x1140368ca50102 0x1fd41788613103a 0x207c3df8815069a) (w 0xce39c89c90696 0xd5a022cb5906ad 0x102435c40498d6e 0x1cc1c883e88123)))))) (q (q (q (q (q (w 0x29e382846a8127 0x23c425581af0731 0x184c08c8b388197 0x128c266419f8172) (w 0x7ae0018a94835f 0x13c611b82391829 0xd2c01983f31039 0x2bec4be8ca68c73)) (q (w 0x15e42bd821903e2 0x1fd42788639104e 0xfb41a582f1069a 0x6c464146398066) (w 0xd644be85790af6 0x1d4c1fb882706b6 0xfb431c808109e2 0xd343fa88210066))) (q (q (w 0x1b7c2bb40338696 0x15ec2bc84bf03f6 0xd644be82d50697 0xfb4019834d06b6) (w 0x18e63098b8a89e3 0x1d2a31dc3f50edd 0xb3c1aa466587ea 0xb3c36f47398dbe)) (q (w 0xde42ac481f85aa 0x28a60778ab88ab3 0x1344541c6d90951 0x25e447284630816) (w 0x125459286c51392 0xf3c1e14a958c26 0x1ebc61f888c9573 0x2ce645f889d0eca)))) (q (q (q (w 0x31c25acc2870575 0x12f45c5c3810982 0x46423b80a6971b 0xb642ef880e814f) (w 0xb3c2bb4bd78582 0x13842ba4c1585aa 0x127436488ed0bbe 0x30540fd8c95101e)) (q (w 0xd64160809905b2 0xcc05c861306b6 0xd34400834d09e2 0xd6419f8c1489e3) (w 0x15d2278c4f106b6 0xd6a641c4bf0982 0x62c2868c9785b2 0x7ec10b8575078a))) (q (q (w 0x25f436f803303de 0xcc5e283591906 0x13c6019834d09e2 0x33160c5817d13e1) (w 0x143266fc0250579 0x184c5ea450d8ab2 0x2f560c583d48ab3 0xafa671c0c30b41)) (q (w 0xca672c0ef04d2 0x11dc0cf4ce7992e 0x20343fe87ff033f 0x33a61a6879b1002) (w 0x33ae006817102ad 0x143a676c05f00b1 0x2a32677c4d70756 0x207c0e584b104d2))))) (q (q (q (q (w 0xafc16a8cef097a 0x279c67384f1057a 0x86c14482170066 0x2a36077815884d3) (w 0x85c1448269004a 0x9a601989e70436 0xd4c0da81ef0fbd 0x2040758509007e)) (q (w 0x97c612872f06e6 0xaf415c8025017a 0xfe14482170436 0xfdc1c78a7b0e41) (w 0x32ec27189430bbe 0x21438f86fb0da6 0x339c27880b90c26 0xfc67282c100da))) (q (q (w 0xa2410d8ce709e2 0xd6201fc03304d2 0x226a0dac21703de 0x22e404087631946) (w 0x207c3c488b11152 0xcc1608099036a 0x86c1348ce709e2 0x9cc143835284d3)) (q (w 0xbc401f82690572 0x2cb43b6403f8066 0x2fcc22042699106 0x1426309838f09c6) (w 0xfcc40fc61319b9 0x2cb6514801094f7 0x2fce46384e311b5 0x1b7c6518cbb14a9)))) (q (q (q (w 0x1b4c38f872f0eea 0x17c0a34c258df6 0xd6461280830432 0x1b7c0418a54984b) (w 0x30941ac889b12c2 0x21d45fb8b46984b 0x2284474889d114a 0x5cc67384f10172)) (q (w 0x2fde019803f0316 0x21cc1a0833f14d5 0x133c24a838f0f9a 0x2d1c39588e51292) (w 0xd6430984e30bbe 0x2ce44a28992968f 0xcfc036808101fa 0x22a436f8a550682))) (q (q (w 0xfc0c5817d0172 0x52c13449458066 0xcfc03680810f6e 0x22e43c986df14aa) (w 0x339c05c8945168e 0xb3c04c82c102e6 0xcc01f817d06b6 0x2a52134c35917ee)) (q (w 0x3f43d98769187e 0x29541a0833f0102 0x21fc44886df071e 0x1f9443188b11182) (w 0x5cc05c835904d2 0xb3c1598c25014a 0x62c1ad82c10132 0xfc019817d0312))))))))) (q (q (q (q (q (q (q (q (w 0x9a65fb84f119ce 0x251646983f31149 0xd62483c613120d 0x1da4040809f03f2) (w 0x22c400888a107ea 0xe3c43a499387da 0x264c271890707e6 0x6240b980b9184a)) (q (w 0x5f44a282cf0582 0xfc1ad82b30316 0x13c467382690066 0x264c1f9889c920f) (w 0xacc04c8c25120e 0x9a41ad82c1059e 0x6240be8ce709e2 0xfe019803f0316))) (q (q (w 0x2a52134c4770eb9 0x30fc23b887f071e 0x218c3f281730172 0x241e019818b1182) (w 0x1b14472838f13d1 0x230c0cf888c928b 0x2e4309849d128a 0x67e019818b02e6)) (q (w 0x29e23b80a707f5 0xd3401f84f10209 0xd0460a44f18be6 0x13c4408835b06b2) (w 0xfe1a6803f0066 0x1494291806303b1 0x18c0f681d889e3 0x2034031c9c716ca)))) (q (q (q (w 0x189c32884a50b12 0x180440482f304fa 0x1eec1788a730a76 0x14b4262834d1006) (w 0x184c01f821f0ad2 0x9fc064896885e7 0x53407581350eee 0x9040d08751057a)) (q (w 0xd5c1a186530f36 0xb043fc88030f76 0x2cec4cc84668193 0x1ff43ff811d0776) (w 0x1eec29885330192 0x1b4432380331006 0xf6c1a6881112f2 0x1754507898f05e6))) (q (q (w 0x18c42b484ef09da 0x254c01f821f0d96 0x125436386c51392 0x2032064c0b90c26) (w 0x11ac20783b716ca 0x2c343cd811907f6 0x32440487fd0ffe 0xb042ea82f31022)) (q (w 0x1b145078953069a 0x15a429686c7131e 0x2e424a86cb0c62 0x13bc309803f043e) (w 0x90404987508193 0x1ff43ff8653014e 0x200c3dd803f0c16 0xd443054135869a))))) (q (q (q (q (w 0x272409a879a84ff 0x168c29686c512a6 0x23b42ee82a91022 0x1b2c31885690d92) (w 0xfc10f80b9092a 0xd343fc87bb0c26 0x4d41a1860a826b 0x17742d182a91022)) (q (w 0x1eec27784ed0192 0x1b24476834d0ff2 0x1b2c31885690a5a 0xfc10f80b9092a) (w 0x6145e540c98c26 0x4145d285b704e6 0x32440787c90bd6 0x1384019834d05e2))) (q (q (w 0x30541ab40c98aba 0x90411e8653026b 0xff43a882f3820a 0x182408246478aba) (w 0x14b41c384db0b26 0x1ddc0a7848915ae 0xae406a80eb0ffa 0x59c0d08273057a)) (q (w 0x2e43098c150492 0xbc4323855d043e 0xd343a88033007e 0x7dc50081048ca7) (w 0x11bc179865303e6 0xfc01986470192 0x20042ae84e1069a 0xe6c06540c9869a)))) (q (q (q (w 0x4640538ce9193e 0x200c3dd879b029a 0x24c4a987ff09c2 0x1d441fa87fd1392) (w 0xfc064880b048e 0x282049c34d1002 0x1e6c049814d08ee 0x20043ff83f5180e)) (q (w 0x90c3a88c150aee 0x3244058247047e 0xd3401f80330c26 0x184c323856a8127) (w 0xd3401f821f0066 0x184c5eb40a18126 0x29e1a680330172 0x252424e82f30e15))) (q (q (w 0x202c32380a10e1a 0xfc01980b90c26 0x200451b80c9869a 0x32e1a6879b007e) (w 0x327a179c34d1795 0x97c2cd81190956 0x5340198ce90ffe 0xfc06482470ea2)) (q (w 0x32c1a688010f36 0x1d441908bd90b46 0x1e6c40080c9048e 0xe6e05c834d007e) (w 0x275a323c4f90bd5 0x3242ae839b05e6 0xd343cd803f1002 0x202a064c0cb02ce)))))) (q (q (q (q (q (w 0x8fc3948751180a 0x32460a80a7047a 0xcc01f821f0c26 0x29a064c34d0126) (w 0x284586870711da 0x3240498801020a 0x15da049c34d1016 0x8fc1218c15180e)) (q (w 0xfc01980c90126 0xa1c0c94093869a 0x24c050cbcb06ae 0x30541218577180e) (w 0xbc4019803f047e 0x301c05040c9869a 0x2662050c167059e 0x2c941e38395071a))) (q (q (w 0x11dc57084890d66 0x87c05c861307fa 0x201c40187bb007e 0x200408c834d0126) (w 0x11c3fe87770292 0xaf462780d501d6 0x1fec12081a10ea2 0xfc06487ff1016)) (q (w 0x32e1a6879b0066 0x2840658aa50aed 0xd34019803f0126 0x2c3408240a185e2) (w 0x2861a680c90142 0x1d440538c050e51 0x3054407823d09c6 0xcc30980a105b2)))) (q (q (q (w 0x24c403803f043e 0x24e1a680c91016 0x286627818902ad 0x24c01f823718b5) (w 0xb3c15b40a787e6 0x17ac14582ba8193 0xbce12f84b08197 0xae21c6c25f0571)) (q (w 0xe5612f85bb17aa 0xe6e29283d30ab5 0x122646184e311ad 0x34329c0111855) (w 0x8ac118817118d2 0x3400886d28d67 0x1b2e118822b18d2 0x87c05c8613140d))) (q (q (w 0x1b2a383c0a7007e 0x42385c8a9059e 0x4438f4729859e 0x1d4645c8007001a) (w 0x6a411582cf05b2 0x1f2663d84de8f77 0x24c01f87bb0065 0x1fee0778b728f77)) (q (w 0x2cb405080090e3d 0x244a148039172 0x30a428580ca900f 0x2c2c23b89608197) (w 0x201c20780cb01aa 0x301c36a87010232 0xdcc0b887d1072a 0x27e459680a10012))))) (q (q (q (q (w 0x157401980b91006 0x24c118822b0f76 0x2f0443a40cb807e 0x200e4518395910e) (w 0x124285893506ad 0x32c11589f9001a 0x15743dd803f0462 0x1ada024c0330126)) (q (w 0x12459083570762 0x1eec01989f9001a 0xfc04982310456 0x167446b40498196) (w 0x11e45858407081e 0xa1c19e811911b6 0x301c1ab87b70526 0x225406a87bb0172))) (q (q (w 0x12445c800d1106 0x24c11880cb0456 0x286c0064049807e 0x8c411588b91013) (w 0xaec04980cb007e 0x202e3dd80330092 0x27e45ea828b0019 0x12415e82bb1016)) (q (w 0x1eec11582310196 0x1574049803f0066 0xb3c50d82ba8093 0x18244cb40cb8066) (w 0x252424a846f08ea 0x138c2b5888b0e1a 0xd343098c291152 0x29c10f80330172)))) (q (q (q (w 0x226c26084c30092 0x8c411580cb001a 0x22a21a6c093007e 0xb0438384e31636) (w 0x12f41be84bf069a 0x12400780cb001a 0xfc04982310456 0x135c25e87de8197)) (q (w 0x138c385818b057e 0xcc160870709c2 0x24c118822b0092 0x1fec0a3434d807e) (w 0xd3415e80a10422 0x8c4115803302e2 0x67a1a6c03f0126 0x543808961029a))) (q (q (w 0x2840c4825f100e 0x28a460382bd0576 0xcc065834d059e 0xfc11b8049014e) (w 0xe9438140cb8126 0x2e406580d5071e 0x1e2c484889c833f 0x8dc075819f0eca)) (q (w 0xcc049803f0316 0x2e4065870d1292 0xd3648488e8833f 0x22321d2c33d06ad) (w 0x1f7442d8b150812 0xe945f947bb89c6 0x1eee13a85d30f76 0x10fc4bc86c50699))))))) (q (q (q (q (q (q (w 0x1e2c45486b30f76 0x15ac2b484e30eca 0x87c05c8613033e 0x35402485d3014e) (w 0x62c108823701d6 0xcc1598093007e 0x242443a419f8196 0x138c2b5870d1292)) (q (w 0x67c3ad878110f6 0x87c05c86130316 0x32c0758049014e 0xfc04982370066) (w 0x22042d28884833f 0xd3650d82b88567 0xcc02487070582 0x2de445447bb833e))) (q (q (w 0x2e43dd87df0f9a 0x8c411580cb01aa 0x15ac38189790126 0x184c053803f043e) (w 0x12438382c10572 0x32053c19f0066 0x28425e88fb05e6 0x157405389e719de)) (q (w 0x8ac06580ef0ba6 0xae401f80930462 0xcc02487070582 0x22a440440a7833e) (w 0x1c2c15c82310456 0x3c4369819f007e 0xcc04980cb01de 0x29e02480a709c6)))) (q (q (q (w 0x23ec167838d0961 0x33bc25e815d001a 0x8ac118819f014e 0x174c06580ef01e2) (w 0xfc019855d0092 0x12c43e440498126 0x3416782b904be 0x29e0c5800311f6)) (q (w 0x1bec05082cf18d1 0x313a065c2391162 0x22c405380cb0e52 0x279c11c822b0462) (w 0x24c01f80330316 0x3540a340a78092 0x2b448388fa833f 0x5345708b251192))) (q (q (w 0x46423b83f5187e 0x301c44888a10f66 0x34167887f071e 0x8ac01980b90c26) (w 0x22c411b87690462 0x24c11c80a71182 0x1bea053c049007e 0xb3c51480cb0012)) (q (w 0x8e445880330d66 0x29c024803f0126 0x4412e80c88013 0x21410886fb01de) (w 0x8ac01980a70012 0x24c11c88b10462 0x1b7a004c049007e 0x220a019c32d0656))))) (q (q (q (q (w 0x231446b88950816 0x1b244bc88ed0bbe 0x28aa01fc6130d8a 0x2ec1884049847e) (w 0x29e3f583108127 0x156205cc543157d 0x147c2ba40c988aa 0x15e42de83088197)) (q (w 0xc26133892c85e7 0xe362a885cb0959 0x3342383c1f1061d 0x17fa385c45508fe) (w 0x184c29784a31602 0x1eee10786b28e53 0x22e445a85a51179 0x257c2d28c668ff7))) (q (q (w 0x1c00680110e3e 0x440ae48078ff6 0x202625e8007001a 0x55a405c25b0fbd) (w 0x8ac01d49078022 0x18de31b858a928b 0x257e3da84791125 0xd524b4c17d0065)) (q (w 0x8c41aa4993841a 0x275e27185da932f 0xdbc1b583751701 0xdd630986b086d7) (w 0x1ac65378a2f14e5 0x27a611e82411015 0xaea500c267061d 0x281e1338b850056)))) (q (q (q (w 0xac0c1880b0575 0x28a62e5860a9437 0x1f1a40bc613102d 0x28ae19681cd1402) (w 0x2745148bbb0b99 0x28de0138cde945f 0x2a5618a80bb0575 0x1ac2552c98f1341)) (q (w 0x138c3944abf87ee 0x7dc51447298b4a 0x7dc2924a2f945e 0x14344a34b018736) (w 0x2c860c582b88a1b 0xaec15e81851015 0x185c4dc89a09673 0xc2e1858600968f))) (q (q (w 0x1afc3988b7388d2 0x26825bcc92111fa 0x1be24a0c4991282 0x2e962828b8197a2) (w 0x13425ddc231181d 0xe3c20c4bcb871e 0x17ac5e785ee8833 0x2f56174850117a3)) (q (w 0xa9a5ddc1d31775 0x312c2c44bd784a6 0x2704171880897b3 0xb7440449c18bd6) (w 0x5c3bd4bf385a6 0x443ba4bf78012 0x1e240038789001a 0x34003872c980b)))))) (q (q (q (q (q (w 0x562612c8ad0022 0x334a615c011000e 0x239c1044c3f9012 0xeec4e584969897) (w 0x243fb449780ea 0x13e401747f78036 0x162438982049397 0x162427080d28e27)) (q (w 0x5ec4858715099a 0x1b4c33d86790946 0x7f40df89cb05fa 0x34e12982970012) (w 0x30940698bdf0aed 0xcc460c8317148e 0x1f7c4e18c6702b2 0x3400381571012))) (q (q (w 0x5c42e98c350022 0x34e1ab833d0682 0x55c06982b917c5 0x343ef8011000e) (w 0xd040b885d3186a 0x17aa069c357067a 0x11dc24b4bdf8b6e 0x1e7c41b88350eaa)) (q (w 0xeec4434497907e 0x241a7881298d3 0x327e121803098f7 0x297c15240d381a6) (w 0x94c52fc17b13be 0xcc46538c190696 0xb645f1852d0582 0x1b4c251856d0ade)))) (q (q (q (w 0x4400386d509f2 0x13043ef89c3001a 0x150c2a88c251012 0xd2e06982e905c6) (w 0xd2e1a5856f06b1 0x55c2bb83ad042d 0x5c4006800702b2 0xb8c26085510022)) (q (w 0xeb61a580d305d2 0x94c1a784a314bd 0x297e198830e8adb 0xbc369856d1832) (w 0x5641a583ad03fa 0x1c61289c30daa 0x5c400687df0022 0x150c2a88be31012))) (q (q (w 0xb8c16084c10a5a 0xd2e06982e905b2 0x13dc1e3841f0dd1 0x163c2c4839f0336) (w 0x81426684d10a36 0x25c425181bf0ada 0x288433686f11216 0x5ec12982a50cd2)) (q (w 0x291c59543ad869e 0x297c60c84f7875a 0x1a1436989c318ce 0x15740ad81590d86) (w 0xb645f182c10ba6 0xb8c17481711012 0x13dc633456d81a6 0xbc439e81d91386))))) (q (q (q (q (w 0x2f8c16085d30aba 0xb8c174880905b2 0x20ea27bc1fd01a6 0x215445484f718aa) (w 0x15b400384c30966 0xd2c06982e905c6 0x2cac13f8cae89ef 0x1cf44e18c67075a)) (q (w 0x21544548c551832 0x3426184b3097e 0xb042e9855d09ee 0x202416c8be30696) (w 0x9fe06982e305d2 0x130c175837d1971 0xb8c174827f0022 0xb640fe89cb01a6))) (q (q (w 0x34c17182e91012 0xd2e64186de84ff 0xb8c13f85770472 0x9fe4f180d305d2) (w 0x2f4a27bc61f0489 0x15b645187910c3e 0x1c044b084770fa1 0x1a160068011000e)) (q (w 0x34008800712c1 0x1c040a680148d87 0x1b560068011000e 0x1ba60a6814b0e91) (w 0x30f265cc61f1209 0x77410c4c3d8012 0x5266ec003004e 0x226c3614cdf801a)))) (q (q (q (w 0x4400386d28d87 0x30f2369c8a9001a 0x446334ce582f6 0x2a2e545830098cf) (w 0x231261dcc3b0c29 0x125a673c82b02f6 0x1e7c3aa814d07ea 0x2430c8b04892f)) (q (w 0x81402681e099d3 0x24272404d8412 0x139632d82a483c3 0x139232dc1cd1919) (w 0x94415644e582f6 0x2b8a646c0090152 0xa3c5bb4cf18a02 0x30ce2078c3299e7))) (q (q (w 0x19c42ed84c71879 0x2447e86150e42 0x16c4333871c898f 0x2e3a12cc27b04b2) (w 0x12fc2f445b18b46 0x5ec45f46678986 0x2e3e1048929104a 0x9b267ac52f13bd)) (q (w 0x8dc1ac4cf78016 0xc3c157821699f3 0xdb41bb8b2699f7 0x8f41ac4b2786de) (w 0x18641fb87ee99fb 0x2f1e5e3846a99ff 0x1b3a680c47b0d4d 0xfcc5394d0383f6)))))))) (q (q (q (q (q (q (w 0x1a4a682c8fd0e06 0x3402683c47d08f6 0xe9c58d4d0188fa 0x78c46f4d0989aa) (w 0x78e2b5856707f2 0xfe626b8afb19dd 0x237e16382c50c59 0x250a685c2b30bb5)) (q (w 0xacc60d4125824a 0x17ec24d4c1b9102 0x75410c45fb8ad2 0x137c62383989a1b) (w 0x1bc428b4d0f8756 0x29bc23f87a49a23 0x18e2689c317065e 0x2447e46398296))) (q (q (w 0x345e1f989049a2b 0x251a4ffc18113fd 0x33a268cc8f703e2 0x1f32688c52f1a22) (w 0x51a68dc235045e 0x106a68ec0e5023e 0xc2a68fc5a10852 0x11d447e8ac30e62)) (q (w 0x11fc1fa82448617 0x180c289846a9a43 0x349611c83589a47 0x349e30d847516f1) (w 0x2dce4c789d116e5 0x1f32694c33f0f99 0xd6c19f8d2b85ce 0x303a696cc0106b2)))) (q (q (q (w 0x85a697c1810c86 0xc46944d3182e6 0x1852699c35912fa 0x295450a4d358c32) (w 0xd646968d3786b6 0x8c411587cc9a73 0x17ea69dcd2d1802 0x24841fe86311292)) (q (w 0x1864004887519d2 0x34a619d8d288bf7 0x285415281ef1a61 0x34c61ac835b0582) (w 0x34f63d28d3b0f01 0xff469fc47f0489 0x2d6c65c4d4190ea 0x2d4a65cc8751106))) (q (q (w 0xb8c2f64b538762 0x18646a04d438b76 0x2460087a51a83 0xb8c6034d459066) (w 0xff43d28cb91a8f 0x246a288751a82 0x8ac3e682370eb6 0x20cc11c887f0462)) (q (w 0x2aac07e8b789a83 0x220c18b861710e6 0x246968b9906b2 0x35164198d410be6) (w 0x25726a4cb5b1579 0x21cc5558b7307ea 0x1e94190847f0c36 0x21d41fa8cb892bb))))) (q (q (q (q (w 0x86c65cc0810eb6 0x2469481a305d2 0x21d26a5c35906b6 0x2954040875b12ba) (w 0x25f42f98d4b0692 0x35044198d4506b2 0x348630d8d2092bb 0x17cc00489231a61)) (q (w 0x34b4419888104a6 0x35165cc88830c2e 0x19a44ac87d910e5 0x246a58d310f4a) (w 0x20cc44082530be6 0x20646a0895d1a8a 0x25760a688748cd3 0x1d6c3348c010f4a))) (q (q (w 0x8c411587cd046e 0x35060a788749a63 0x1d6c3348d310f02 0x25743ad4d31846e) (w 0x34b469c87a50102 0x2046a0875a92bb 0xd6c69481a30436 0x1d6a69cc78106b2)) (q (w 0xd240a48a550102 0x25743c08d390f4a 0x34c44be83590be6 0xa143e646698cd2) (w 0xd641ab82310456 0x30465c814692bb 0x9b41188031017a 0x34ec4ae833b1a52)))) (q (q (q (w 0x32e633488330012 0x20443a8d210eb5 0xd2411581ef0432 0x17cc004895d050e) (w 0x32e43d286691066 0x53c0a68d3c9973 0x51c43a80810eb6 0xa1c13680bd0182)) (q (w 0x19a63348cb912ba 0x154430783c50839 0x7062d181c092bb 0x42c08380230765) (w 0x302a65cc28d0522 0x2d6c4804d21804e 0x2417b8af49a63 0x34f60cd85da9a73))) (q (q (w 0x16d26a0c47707f5 0x4743a245b5883e 0x29660048a589a8b 0x7826a5c5b70c19) (w 0x2455e4d4d84a6 0xcf4028860c9a9f 0x1e040a784f680a3 0x1d6c1fe80091a76)) (q (w 0x53427b4d5188de 0x1442378d510f4a 0x1f34004887507fa 0x8dc3ad822b0462) (w 0x3546441823910fe 0x354e0d88caf0dd9 0xd546aac28f0c19 0x354c1ad4d57867a)))))) (q (q (q (q (q (w 0x22146ab83410f9a 0x18744eb4d598cd2 0x8c402887cc9ab7 0x2d6c53c4d5d8456) (w 0x1e9443f8bfb08ee 0xd041a18d590f9a 0x35746ab88750012 0x20cc4398669110a)) (q (w 0x19a44428d5d06b2 0x1e045ad8b509aaf 0xd0c3e687a517f6 0x187c237833d0682) (w 0x241ac888310ea 0x19a44428d571aa2 0xb8c1ab4b519066 0x1f346abc33d1aa3))) (q (q (w 0x9126acc2310456 0x1f326aec00908ee 0xd6419e83410062 0x19a44428b511ab2) (w 0x2d461a087cc8cd3 0x277a6accd510f99 0x14b45184d5f8942 0x782518c9c700c2)) (q (w 0x18543388251191a 0x12ac5184c8d8012 0x12942d585889463 0x18ac31486d902be) (w 0x2f5c0bc81750152 0x35861298009187a 0x12ac031856f005d 0x3596123875a9ac7)))) (q (q (q (w 0xb1e16381750549 0x12a42664d678c4e 0x5e40ba8a929ad3 0x51a6b5c1b9037a) (w 0x137c1cc8029005a 0xeae08884ab0756 0x189c18b85370c05 0x47408d862306b2)) (q (w 0x21dc424887308ea 0xeac43e861b0f96 0xc026b6c21f10ea 0x5d443d8d6d1592) (w 0x87c0b9817b02f2 0x2b6c00482070416 0x1ae422984949adb 0x92c2d6830b07be))) (q (q (w 0x24844a482fd0c02 0x186c0e7898f12b2 0x359a6b7c4750012 0x188c6b7831f05ee) (w 0x12c43980790236 0x19c43e588771092 0x73c4ac8adb0c2a 0x359e00488750c36)) (q (w 0x5d456f804f1525 0x87c102887302f2 0xc0418b831f06b2 0x21246b68d670606) (w 0x248435f87cb10ee 0x26040e7898f12b2 0x2443a861b0c2a 0x1a9420b84669acf))))) (q (q (q (q (w 0x16bc2938627076e 0x180c300852d0b5a 0xb1c43984750236 0x1f2c43b82fb05f2) (w 0x263c49086bf0afe 0x186c30a8671039e 0x6e40db800910ea 0x21ca20bc1bf10fa)) (q (w 0x186c0f0824b1a4e 0x2c026b6c00910ea 0x5ec43d84ab1ac6 0xd5c10f81a90412) (w 0x20646b6831706b2 0x21d430d86151302 0x21f40db8009110a 0x19a43fe8833037e))) (q (q (w 0x7841258d269adb 0xd5a693c61b0012 0xc5c17a8b37966e 0x35b410088731a4e) (w 0x19c46b384171a4f 0x1ff440c80090c2a 0x21d430d88330cd2 0x38a20bc883110a)) (q (w 0x18f41028af502f2 0xd5c313821f0582 0xbf418b831f06b2 0x26040e7895915b6) (w 0x21ca6b3c0090c2a 0xbe45a38d6d88ea 0x1f2c43b80b11ace 0x186c30a8671058e)))) (w 0x359e004825310ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,516155),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,12550848575),(13,11677450286),(23,8560329705972183711912),(24,16711549097),(25,8412566580757278351528),(26,68915745429568572125208746),(28,828755250638954631),(29,102816686669997),(31,874060630065554597857842421816),(33,38689869442725882091987006),(34,139104060145845),(36,1121528810917257389),(38,27586958531725566733702461551460960173513735553030),(40,16980345013),(42,129758143275051),(43,4722830402015614976022),(44,7158129430352400441490),(48,9187577560622870315190),(49,73450951463264431780536494),(50,1099011912359174291),(51,9335174031210683580598),(69,4722803382616941264958),(70,1121523315976634537),(72,2028466291749516055548733857873926),(73,846779546229465235),(76,12416393279),(78,9335151511563211866284),(80,7158165463547801387146),(83,70729097265498520043225259),(85,73450729886136926427529384),(87,17780452848007418070235588965379039238),(90,65289816507438526236926088),(92,1139543212648267963),(99,4649961296809474806876480130086741615703203866),(100,2535600817008393585954241739202585),(101,8892389116999019921579),(105,139104932995256),(115,842274297670213779),(121,1139542659670909103),(123,15200693646216236204092),(126,16912711773),(127,36574175493945280184918033),(130,138554572652590),(146,6899789433930282745942),(154,846777346937946158),(156,121508115734677),(161,1040455770549117063),(170,29922832695026112912244742),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873793445264703622),(177,873797845257437327),(184,107214464712872),(187,13208413748962376736809),(195,1121528814205984976),(200,819750800968704134),(201,623991299897477058095354331292),(202,1035927981128999046),(207,10335928343),(215,13208386729564038815782),(218,96768768712870),(221,2170465435547780508135207559380998),(224,13873055053439984148536),(226,1139544311555596466),(228,792729753295634571),(231,27918336062),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(240,576493741612089370),(241,61151870920151990288516444850930188331),(245,102265051635847),(257,240188176162233725026115518486),(266,7158142941701373878410),(274,13577348635934796931113),(290,4722803382616404246560),(299,3936251688831021646868733900778557884997058589),(300,36272091640008663909163026),(304,58639691477384140665700490),(308,648571678896660496),(310,837769598330101906),(311,1089973376620331187),(312,1089971177462849682),(313,8929061902373466046630),(319,16980582641),(324,96768768655499),(337,4722780864068645797914),(340,2535600817311215543840439949131810),(345,1135040155125456982),(355,93696215411453015573782569),(357,2332704912893443004169322554933273),(365,12550815901),(377,626471715551056932226150563996),(388,76171477315281164759933111),(389,4929066279031579858982803729793084),(390,76473265980763713637466300),(401,116009685147786),(418,1139544860908757149),(421,8892141388229699272872),(422,101167352160422),(430,12617973809),(437,1135039063264878779),(440,2332717292293872877564855278870554),(442,106389641527147771350720529),(453,12987503193784427675728),(454,76473708765689468830515373),(458,1540294300922478614),(459,63145348290971402350547984298977746973),(460,13423403142),(461,9298240006267967209642),(462,1080992019110232241),(464,1085496717980590253),(466,16980050101),(469,1094503917570801691),(470,163354646046384696539016463816118745096239),(471,1139544311153000629),(473,977373487780929670),(480,284756435538809090376894529542),(481,13691871370),(482,132506990485680),(486,911199132516133065542171492400),(489,129207784546474),(490,9187577558973266985127),(491,12550865077),(493,499769),(497,5111783787408652626005323712725159),(508,74962256293718159898493070),(509,12765561280206010277917),(512,72846193301957052991029393),(517,12618090917005437370455),(518,13577380161131920498736),(522,12470404365078758055954),(523,9298276039460348411990),(524,465561775529117575924051373723523234676770),(525,14228807826),(526,9335079443521531822237),(532,133605831123122),(538,116560246309013),(561,1012735900393173226457181380626),(576,1666456664415027250),(579,16913244316),(580,9150675058121249792105),(582,75264192600716640590872729),(587,579412159192202771585355431983),(591,2535581007247682056356713288040480),(594,194620672491619),(595,194621209362531),(596,194621209395299),(598,1139544862318100653),(599,16242229475),(600,16242262243),(611,2596448045820012860178164420640823),(626,255034388509275425107414999082),(632,8707921672960638042284),(633,132506722107537),(634,13282196222757367775272),(635,4464548965584470523936),(644,299615645461891783584133873686),(645,1080992019110232232),(646,5111781311226231937892171847663784),(647,1117024664621220008),(660,14295900304),(670,623996742166823858302160109778),(671,1504258906229702730),(672,13429788193594314162220),(678,41875732783974895613087122125630079148),(682,1139531665762648237),(683,1080994218401956012),(684,309520072249178594676352221213),(685,1135039063399170220),(690,15200693639618629533776),(694,73145620441881706022551584),(699,810743601982406702),(702,1085495067505197165),(704,37783101309060161311834200),(712,34760233285634986286137366),(728,136901546647641),(729,13724936101522781667380),(730,13724936103172250427444),(737,1139547610761625781),(739,1121515068766748853),(741,9150688575525389566132),(742,1117027414004367540),(743,130303873360038),(744,1135043461982617780),(765,309519165148863914693093490705),(770,1139544312226742453),(778,28992077886),(785,14351864145614343323654),(786,3514711),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,819734300642893839),(792,3481969),(793,2810167),(794,3547451),(795,1715935237420761138),(796,309517654397539365418002784281),(797,1134986279256858705),(798,3186967),(800,3318039),(801,70729023428980979902275750),(802,14564303000),(803,1121530463808970936),(804,14647165183078376472610),(805,11548112178695171801122),(806,14794739135668052885538),(807,113652604392412726822567977),(808,3187043),(809,4624869764775942602002249773301894),(810,7708226811946787237148528652976173),(811,2535581007247054731934273276076046),(813,1139539913509134509),(814,38689426536200734446575630),(816,2596428235151315378489095767769102),(818,702640713217220636),(819,16711983320),(820,102266796630102),(821,29319698067898341047541774),(824,3547447),(825,851277642123919406),(827,21140340798),(831,13872496542762679066649),(833,3350845),(834,8412526040113757782109),(835,846779546028163211),(836,1139544861915447469),(837,3285347),(838,3285357),(839,3318099),(840,12322934004627232448586),(841,15052993570294320398402),(842,12618009843415447429145),(843,136903694426229),(844,12987485179385918226512),(845,102816283967627),(848,38690238350584107506073629),(849,3514703),(850,3187027),(851,14942313105852063088706),(852,16979828793),(853,139104597278893),(855,5132066196407620016681475903127746),(856,37783101309053563100954672),(857,1026919682966675598),(859,1121523863249158325),(860,247615514018863101733507317766),(863,3514715),(865,98967590600800),(869,8486529193589360418918),(870,916177787583101432530488442964),(871,7158183480145401471146),(873,1035926881885814886),(874,564555065922452715531917860897),(877,14564253847),(879,8412526042313250930856),(880,874016801191291753827765051447),(883,13466573562360965169186),(884,684626314707345437),(886,1053944579802652841),(887,2973999),(888,3481963),(891,316950433269001832383797231648),(892,136904768684215),(893,1080944184179867760),(896,702641815480746012),(898,247615514129579596624601300998),(899,1067456478330634413),(900,1090000867430719627),(901,2535600817008393585952042715947033),(904,299616551934913576221182001177),(905,2353044269853599608671035514503206),(906,3449203),(911,1116972981198831736),(913,101167352135815),(914,1085497266327126161),(915,16174743697),(916,2535600816706752625042968336105510),(918,1053922586415644778),(919,125903880405126),(921,136905573990583),(922,15705358563),(923,102816753819802),(924,68915708518061078327165096),(925,1135043461982617785),(926,837771247731761298),(927,4464634545523806371902),(928,8633913992245169840270),(929,4612122917624927993888),(930,4722645738485490991130),(931,1139513522478481561),(935,94905289007702009469853725),(936,1116991675178483832),(954,684627416971264024),(959,1507377),(972,12322906983029065572432),(977,111225898316026438285582384),(989,1026919682966675627),(990,14564253830),(992,851282044666724406),(994,139100771778736),(995,9335169527061300076717),(996,127008760971398),(998,98967590600790),(1000,80273610948698),(1002,810740300225708078),(1004,94905288935628472513347613),(1005,134156727894228),(1007,1026919683100868776),(1009,4722780864068108927002),(1011,4722848418613416312894),(1013,1053937981860438171),(1015,38690238422652148112670768),(1017,1135006073687965820),(1019,12483674158),(1021,1135043461781430389),(1025,1540364119910842390),(1027,76171477310752275358351477),(1028,124806650757288),(1029,8412557571359201657000),(1035,106389936675052950703570969),(1039,255044967790932805511861764118),(1067,38690090862199362336251929),(1070,1121529911972421813),(1072,133605831188693),(1076,9298244509318241714380),(1092,1139543212648267957),(1134,783705507583754289),(1135,123617129618052973334986786),(1136,1504264404458881094),(1137,2974031),(1138,3383655),(1139,2941231),(1140,1117019159009239136),(1141,1117024659184681049),(1142,3449209),(1143,1058448728716075162),(1144,1094503917638443206),(1145,2596433184796295188168745448374294),(1146,316949224343182217754622492704),(1147,1121528814205984944),(1148,316949224343182215555062366240),(1149,129204361674891),(1150,27717009470),(1151,38690090731581227435180057),(1152,4722911482202137542712),(1153,23690477630),(1154,4722803380417380991008),(1155,564559297457987292910505246854),(1156,12987016787981636935697),(1157,3481959),(1158,38689869460746876463071270),(1159,8486331036855090659496),(1160,4722645739035850784794),(1161,3023183),(1162,24764219454),(1163,2596457950851484363689409118781496),(1164,264948488252807805351311319054),(1165,1058448728514674830),(1166,91277699689437103546294314),(1167,1080949679992873053),(1168,28723642430),(1169,20871905342),(1170,15839617219),(1171,842274846687830140),(1172,91277847263391892245962766),(1173,8965991420966902775942),(1174,9298276039463032791218),(1175,14020088512500382261301),(1176,24361566270),(1177,1062978716085379211),(1178,8523422686684984516783),(1179,1139543212648366288),(1180,1044962122311065775),(1181,1139547611231568050),(1182,1139543212648317130),(1183,12349415569),(1184,2596457950851484390713205973286944),(1185,80273610948694),(1186,102816686661805),(1187,9298244509318241452204),(1188,3514721),(1189,3481935),(1190,16174743721),(1191,12359597778953730048014),(1192,3449143),(1193,3383643),(1194,100617260703910),(1195,2842939),(1196,3416379),(1197,3121499),(1198,626470506071623299811903905949),(1199,1089956880120168541),(1200,80273610948704),(1201,6863008530825745580095),(1202,9298010295746117927068),(1203,1135009373028253852),(1204,68915745429567472613580967),(1205,28186771518),(1206,12550865053),(1207,16980345005),(1208,3481903),(1209,64080595611984007657504902),(1210,16980418780),(1211,3449175),(1212,3383639),(1213,9335151511563212128460),(1214,1482928),(1215,70729060363004822636822699),(1216,3547439),(1217,2810191),(1218,1139547607473193129),(1219,12617900205),(1220,16979976365),(1221,136351656386614),(1222,2892119),(1223,3416445),(1224,1139544862318485692),(1225,846777896760860839),(1226,18136064257745605194104854),(1227,103366442475689),(1228,2028466291749516060052333485178886),(1229,14315123807345938333762),(1230,38690238400125353480118301),(1231,16980418748),(1232,14020088512500852293692),(1233,16174776493),(1234,626471413208682846405227020459),(1235,1139547611231617208),(1236,102816686686381),(1237,133606032556210),(1238,16309330098),(1239,139100771729562),(1240,103366643826827),(1241,16980074680),(1242,9150422783422915862586),(1243,102814740168794),(1244,25569525822),(1245,132503769120943),(1246,153522700935649406041897353242),(1247,2028456387322249135360833805762570),(1248,1121530463204958380),(1249,1139547611231699122),(1250,4722848418613416149018),(1251,1094504467595583658),(1252,3383631),(1253,75264524642109965081100456),(1254,11812577437),(1255,131957033476281),(1256,3416411),(1257,2842967),(1258,9298280537558256320614),(1259,113643749955257346237980728),(1260,1121524407836917846),(1261,16913465473),(1262,16644055153),(1263,13355929156955920621615),(1264,136351656714294),(1265,16980517037),(1266,1089997560506671187),(1267,15503745190),(1268,8412557571359201697937),(1269,783706608773414958),(1270,136354877939814),(1271,16309330130),(1272,74962293209726508034556072),(1273,100617059377294),(1274,4722929496601989447742),(1275,16644964481),(1276,16711983288),(1277,878300895263449260),(1278,132505715417264),(1279,1121523315976298665),(1280,1094478076094898346),(1281,129206173802669),(1282,3383659),(1283,1094477526137757831),(1284,14564352151),(1285,1116994424628682904),(1286,3039547),(1287,3383667),(1288,76171219020309195453202601),(1289,9298280542513911234761),(1290,9298010295746184970396),(1291,15200693644016407478328),(1292,833264898989719638),(1293,68915671629080378624761991),(1294,2028404384168011861222355525255174),(1295,13208332681418425950255),(1296,3416435),(1297,3088755),(1298,34760417784597621097512998),(1299,14020376746725965987948),(1300,9335169527061367193780),(1301,9335169523209788121261),(1302,11142630591742628675622),(1303,626472622208523650349258932401),(1304,63143380721484705236679081946948542524),(1305,13651153631026661179442),(1306,282281160218219458583758716934),(1307,101167351849095),(1308,153522700935622380045549748238),(1309,132502963167313),(1310,9150422825756194070571),(1311,6272586602632224104499),(1312,129207784136843),(1313,1085497266260017296),(1314,129207784038539),(1315,1139543212648317098),(1316,134705007132828),(1317,1139544862318485724),(1318,11142603614676092059695),(1319,13651108582383788974135),(1320,139100838338653),(1321,139104060407989),(1322,103915594293390),(1323,96218677321870),(1324,11585073225236054728730),(1325,13355929156954310008879),(1326,3416427),(1327,139100771729578),(1328,76471494575357100204474416),(1329,139102985756733),(1330,4722645739035850850346),(1331,1085497268072218825),(1332,1044962122311188519),(1333,1134992874514653275),(1334,139104597278907),(1335,14020088508102268911676),(1336,576504737735098382),(1337,13577366650333239574576),(1338,3449191),(1339,8412710712439907877058),(1340,508960090381549630),(1341,279805582297415733728296304662),(1342,113643749955257344492765209),(1343,102814672379947),(1344,1094503917571096746),(1345,224308023345251),(1346,1121515066820534441),(1347,16174776465),(1348,1914089222441615402),(1349,153522700935613372846294908942),(1350,7158160953349493571718),(1351,136901480038566),(1352,38689020838445948128845853),(1353,16616688732438838669006218255830958086),(1354,6899911046516069187731),(1355,1116996073896181912),(1356,12685082797),(1357,1094477526070509718),(1358,136905573728361),(1359,1094477526070542490),(1360,12617965737),(1361,102815948423322),(1362,15385147573955359113276),(1363,1507501),(1364,1139547611231781084),(1365,85767678812187),(1366,101167352135827),(1367,130306960687260),(1368,133603012305043),(1369,136905573990569),(1370,1441849),(1371,1094498968359362743),(1372,14027415690),(1373,4612231017210124419128),(1374,4722803382616941117472),(1375,37783101309053561758679057),(1376,16711647415),(1377,4612122917624525439038),(1378,127007620407462),(1379,1099011915513651410),(1380,1441853),(1381,100063276326966),(1382,132506990739625),(1383,12359895043470191689808),(1384,499761),(1385,13356005721448725102666),(1386,1121528813870252208),(1387,316941969755201819257287737366),(1388,297140974714950986839901093940),(1389,11585118260682304167978),(1390,134702725243050),(1391,12765709902292852490266),(1392,316941969902793790644325449754),(1393,136904768684201),(1394,1099011914909311159),(1395,1558304301117038618),(1396,1585329197751697440),(1397,15637807273),(1398,1540287703315832914),(1399,12987084341976315985937),(1400,15975159621249294188566),(1401,3394610782213591580686),(1402,4722645736836559159318),(1403,6604510873228941910038),(1404,84672462856331),(1405,128104850071694),(1406,10067492891),(1407,9150422813659485626426),(1408,9298240006267967250602),(1409,9298280541963685331113),(1410,28455206974),(1411,22482518078),(1412,10335993871),(1413,27808651554922487624187926),(1414,16980050077),(1415,1121529913046130869),(1416,1657386792527921249),(1417,1121523865061089449),(1418,2535600816102142132265419658395682),(1419,1035925232752582790),(1420,101166815174799),(1421,1044962122311205058),(1422,1139544858761240749),(1423,4722929496600915460156),(1424,1040432681274720431),(1425,12655042948649544515664),(1426,316941969902780279295553617942),(1427,138555110088899),(1428,1540153),(1429,1121524962492252266),(1430,8412544060559849750675),(1431,466993),(1432,16711647385),(1433,824254399454986286),(1434,12617908281),(1435,11437828036518419513382),(1436,69823878640316744065187990),(1437,12619077197077225750535),(1438,2028466291749552949036331521163270),(1439,247615514129584100224161562642),(1440,1812127759),(1441,9297942706013082640430),(1442,2535581007851665260734022372622370),(1443,4612231017210392854588),(1444,1080965077316993168),(1445,1507389),(1446,16309330146),(1447,16174768301),(1448,1139514621654532182),(1449,128107668988056),(1450,1085496718383251629),(1451,10201538649),(1452,851281496925184150),(1453,16644243545),(1454,12617965721),(1455,1540145),(1456,14020354228727829135452),(1457,1062978719844114637),(1458,1094504467595583690),(1459,16979984541),(1460,7627107077052457967525339046019156),(1461,851282596369686674),(1462,139100771664026),(1463,1094478076094898330),(1464,1089975025887764626),(1465,8458366497383761163934009743867930),(1466,930969599633468180381940777009),(1467,16443179189),(1468,4929066279031579836464804787617818),(1469,70729097265498520244568235),(1470,213862662848611),(1471,138555110105300),(1472,76171514204269010885206196),(1473,129205167038618),(1474,1094477526137757862),(1475,36271648796553706417479720),(1476,136901815623856),(1477,15772459234),(1478,1925349),(1479,6125867125761139547940346212507662),(1480,75264524651118265860980930),(1481,12987070831177098764368),(1482,1044962122311344322),(1483,9187505488733100589209),(1484,16711549081),(1485,16174940333),(1486,101167352135833),(1487,136904768684185),(1488,132506990731433),(1489,1085496714558021774),(1490,623997044361412269568255492265),(1491,127008760971335),(1492,73146948904729977818603690),(1493,8929070911221921120426),(1494,127008761233513),(1495,75264524642109967362801817),(1496,106390195037559124084260896),(1497,1135041812513849533),(1498,15200693644017212915800),(1499,3039575),(1500,1121523315305160857),(1501,1058472918575866025),(1502,1612345848116207654),(1503,316946806048821128525536034833),(1504,12618090910408166268950),(1505,12618090910408166268998),(1506,12282364073),(1507,227808473021303582470382632986),(1508,1072111691360620170398830813226),(1509,1612345298024849446),(1510,1139547609419415733),(1511,1135041812513890484),(1512,9298280542513306992820),(1513,38690090776633716852916249),(1514,9298280542513239851177),(1515,93695994050526330485137430),(1516,316950433269082905973854011442),(1517,13651153631026661310546),(1518,12282355881),(1519,1139547611231748280),(1520,316941969865886788396133883930),(1521,819754099772031030),(1522,133605831155925),(1523,127558852591715),(1524,1058449279075868826),(1525,1085463729074946190),(1526,14564352146),(1527,1085463728604979342),(1528,1630361895557619754),(1529,1121521114201645228),(1530,27506309415048039130251290),(1531,100065759191064),(1532,129207784259722),(1533,11812544665),(1534,11342651537),(1535,12617949337),(1536,12147990681),(1537,11611119761),(1538,810742502202212376),(1539,12349513885),(1540,851280396406726710),(1541,1049465169229701254),(1542,1121529913046163637),(1543,1040428282691272873),(1544,1135035757280059467),(1545,103366643761299),(1546,833266548055834670),(1547,101716369547318),(1548,837768498281513018),(1549,916151800326586246175534833719),(1550,1103514961828012178),(1551,9150670557827942441133),(1552,114912589840528),(1553,6899906535768877908119),(1554,1053941280395296874),(1555,8966135548799832473746),(1556,1040432681274695830),(1557,68915929865476964667949194),(1558,8523413684433464967302),(1559,1053944573828915243),(1560,1040450824424702118),(1561,111829918476942290041921591),(1562,15369437304),(1563,136904767873113),(1564,1878064824006098994),(1565,4722645732437975711782),(1566,11437499272096421175334),(1567,76171477315255875388407976),(1568,132503702012077),(1569,11142112670088899641361),(1570,1103483076057931942),(1571,127008760782983),(1572,13577853047339735679024),(1573,13245041494491788525582),(1574,100065759912075),(1575,873799495061913738),(1576,1035927976296177703),(1577,1121528813870399654),(1578,139104597409979),(1579,1504258906229702670),(1580,13577380161131920097297),(1581,79172421288017),(1582,1504264404458881038),(1583,106390195055573522660458525),(1584,1085496717980573866),(1585,100954161410866409458188302),(1586,1089968428347703312),(1587,8929251051358054056050),(1588,7181434955),(1589,68915929865480813361356946),(1590,6862999537922155364410),(1591,102266795933759),(1592,129758144512204),(1593,102816149790859),(1594,1053925882802675799),(1595,1089954680358510679),(1596,139100570378413),(1597,102266795712559),(1598,1094503917571063974),(1599,1094503917638443174),(1600,102816753819818),(1601,16175112368),(1602,101716571013289),(1603,76473487157030168680571050),(1604,14832787602),(1605,103366643802251),(1606,4722636731286571761683),(1607,1139539913509036205),(1608,842269349196808334),(1609,58639654561363699512197254),(1610,6420169582762187407393),(1611,16711606448),(1612,127555698098265),(1613,12987084341976047550481),(1614,1116976276981891161),(1615,16712081577),(1616,1914087023149891622),(1617,36574175471427282584936465),(1618,6863008546769201127487),(1619,6863008549519725232191),(1620,104575662474892223126839370),(1621,837755298839748666),(1622,12322888965331752443921),(1623,1139543212648366256),(1624,8486335539904828006570),(1625,224308023312483),(1626,282281160255261575416230772770),(1627,1504261105521393734),(1628,57128423454842468250599568),(1629,96217066496016),(1630,16711983256),(1631,136901748301977),(1632,1121521663957368967),(1633,1085467577835462710),(1634,614091105974070521880817033383),(1635,819754100107386934),(1636,73146948904731627220058258),(1637,7969822201690302128264),(1638,134702792351920),(1639,138548934877277),(1640,299616551934913580619765579808),(1641,9298276039463032750258),(1642,100067235774527),(1643,9335174031207529062573),(1644,15200662114420902264912),(1645,1139547611231781052),(1646,70729023428980979902242951),(1647,564555065922452710034360025104),(1648,103366643785882),(1649,1094498966211616915),(1650,93695994235173915207327791),(1651,9150620988537844391975),(1652,233104854622267),(1653,68915413320611904489668742),(1654,7158129430351393734795),(1655,9150666051479267508390),(1656,136904701575337),(1657,2007221),(1658,109412398870107956040917039),(1659,837769598330101899),(1660,12617900177),(1661,56826413437437686773571754),(1662,12617883793),(1663,4612194984013313998865),(1664,122408351372412926619615298),(1665,71636012991137276994363562),(1666,38690238422652149253521456),(1667,123315045737123898500644930),(1668,1044962122311278786),(1669,931007080798042347317307818040),(1670,1058442681200525451),(1671,127008760971407),(1672,4612194984015730008106),(1673,940891558501511095802221305942),(1674,27717009467),(1675,4722875442959758114848),(1676,623997044324487282614945054891),(1677,1085466478122491990),(1678,86321931640974),(1679,133605830836370),(1680,1049465169229701263),(1681,63145347830456800377835441619514777626),(1682,16174776495),(1683,231992561237742614843182900091904624684153995883012122),(1684,103915124400214),(1685,833264898654019670),(1686,96767560589398),(1687,70730683680984159992774825),(1688,74959009202832697077514296),(1689,136901010104406),(1690,237502901133374),(1691,76169300342747799676485774),(1692,38687876996188294187540502),(1693,96217804775510),(1694,113643749955257342412333097),(1695,38690238350579709459562525),(1696,12765583798204147130397),(1697,136905506881717),(1698,38688983814345164574769163),(1699,16711590045),(1700,74959009202819501327368224),(1701,1139547611231649980),(1702,4722884429816101527578),(1703,4722803382616941092896),(1704,16711647413),(1705,76473450259040070633119913),(1706,1139531664621772981),(1707,16980582581),(1708,1121499672852365398),(1709,13872496542763753201720),(1710,38689205305889983759122461),(1711,13356465085861937504303),(1712,18582121524761859277412751017284279087255094233091331544277002),(1713,4929222291819206602202799395946664),(1714,132503030120464),(1715,20771641890453556369427719541865275416),(1716,108211921663782136115421222),(1717,2028404386284037923464322595741730),(1718,68725987057750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0432884c70949 0xc5c18d83570c4e 0x1d1452c81bf0372 0x162c163867f1ace) (w 0x288433887211836 0x73c30a88fd12b2 0x105c44082b304a6 0x243e588771106)) (q (w 0x20cc33487fd1032 0xc6e44288750c36 0x66c00e81e71525 0x1334268820b040a) (w 0x18443d84a102f6 0xedc2d1852d16ca 0x47418586010c06 0x1f2c43b884908ea))) (q (q (w 0x18544c0898f1032 0xbf4125896b14ea 0x2430d81cf12b2 0x34a46ac41e790e6) (w 0xc2e6998243047e 0x2aac23a8a6f10fe 0x263c0f3887d10e6 0x79e004861b039e)) (q (w 0x5d402580a91439 0x8141038af502f2 0xd641ab821f0582 0x79c18b831f05ee) (w 0x1f2c43b884915b6 0x26040e789591032 0x12e004861b0c2a 0x87c06a8b090411)))) (q (q (q (w 0x2aac0bd8d33055a 0xbec43e8a3110f6 0x12c0db81bf05f2 0x73c4c788190222) (w 0x186c30a86711302 0x1d6a025c00910ea 0x5d411e8a9300de 0x81410387cd02f2)) (q (w 0xd5c10f82e305d2 0xc8418f87a51a66 0x21243a28301062e 0x73c4ac87cb10ee) (w 0x349c00486151302 0x2430a86710096 0x21d430d88331032 0x19a43fe831b110a))) (q (q (w 0x79e23a86008097 0x90c11f89c1005d 0x14b443f89d911ee 0x18043018a6f0b46) (w 0x6fc532441790f6 0x1b40cf44c78012 0x28724ecc209055a 0x16ac4ec817902ea)) (q (w 0x25c44c786710c02 0x21fc67481cf0c2a 0x19dc17e81b90616 0x47408d8d33043e) (w 0x21244398aab08ea 0x186c00487cb10ee 0x21d4440811104a6 0x94c43a861b03c2))))) (q (q (q (q (w 0x53c2fd45ab9102 0x1f343c0823d0eb6 0x87c17182eb05d2 0xc2c1ac835710fe) (w 0x16ac18b83210f4a 0x20cc43a831b0096 0x221433487fd1032 0xc2e00489bc8097)) (q (w 0x2a4c3158a8302ed 0x1944252431b84a2 0x16242fc85688b57 0x25ac47e87150e06) (w 0x92c26345fb8c32 0x19c4e1887d0cef 0x17ac27084cd0942 0x25ac53a817b0b6e))) (q (q (w 0x21fa4dec0091032 0x16d42c74a31995e 0x1c7425285b58b12 0x189c316865114cb) (w 0x2d9625580669507 0x12ac2cd81c109ad 0x18a40de8d448383 0x163c2d380ad082a)) (q (w 0x240e78a210b12 0x47443945a78d1e 0xd045fd87cc8d1f 0x349e1aa8c1b867a) (w 0xaac16082c90f02 0x814105821f1682 0x5ec0048d338602 0x13842718a309a8b)))) (q (q (q (w 0x8410484cf043e 0x87c6574a318032 0x138c00e887f0412 0x12a426684d109c2) (w 0x28c415588df0db2 0x35140de81b90636 0x1f2c43b884910fa 0x34ca18dc17b0012)) (q (w 0x2872699c009037e 0x6f40dc82c51462 0xbf416382a5055a 0x243e588771092) (w 0x94c18d4a3182f6 0x29d4699887d1462 0x32344ac89810ce2 0x5ec0e7861512d6))) (q (q (w 0xcf45a8431b8012 0xaac60d8b349463 0x82c1028b41043e 0x21ca5a8c0090602) (w 0xbec54083b708da 0x19fc3c08b51036e 0x16842cd84070b46 0x23b449086bf0496)) (q (w 0x34cc43e84ab12d6 0x19c40e789591302 0xc6c43d80090c2a 0x87c69342fb8c3e) (w 0xb245a087810412 0xa94540c2ad0582 0x19c44c082fb03c2 0xbee004861f0c2a)))))) (q (q (q (q (q (w 0x21fc20e8ac514cd 0x277c29685330c1e 0x18a454986d7094e 0x21f455583430d1e) (w 0xa6c6b581c10602 0x21dc424824b04a2 0x2442587cb10f2 0x5e40b9887b0afe)) (q (w 0x159c43f453382ea 0x135c523852d09c2 0x7fc533c4ab138e 0x131c17e887d036e) (w 0x21ec17d81730a66 0x73c52e89590636 0x23f4381896b11da 0x30f217dc61f0012))) (q (q (w 0x14ce00482531502 0x57c25285a90b11 0x1aa457a4a818dae 0x18a408980a90f4a) (w 0x6e429981791502 0x131c17e82c7037a 0xbec440825314b2 0x256451089810ce2)) (q (w 0x212418d81cf0c2a 0x20cc00487cb10ee 0x12c33487fd1032 0xbee43a88830c3e) (w 0x138c43f8243195d 0x150c302431b89c2 0xc6c43f8a310f9a 0x1c642d9431b89c6)))) (q (q (q (w 0x177c25484510d16 0x14ce30f84cd0bb6 0xc6c43f823f195d 0x14ca18dc4e109c6) (w 0x1cd2299c8ed14ea 0x92c66d89c30a96 0xba41528a310f9a 0x13144de82c105c6)) (q (w 0x206430a867102f6 0x2d9c55549bd8012 0xab45a08209043e 0x22041298a59158b) (w 0x25644c08671137a 0x240bd81cf0c2a 0x9fc43f86211032 0x2d4628089c0937b))) (q (q (w 0x336a60dc3411462 0x128460d89df0a5a 0x21843574c8d8b6e 0x32343ed837b06fe) (w 0x92c17e867b0de2 0x9fc004884b10f2 0x2d9443e81bf0b6e 0x19a43fe88330096)) (q (w 0x270c4988c8c8d5f 0x245b2887d0d5e 0x21ec13f887f0c42 0x1ff40258875137a) (w 0x1abe17d88330cd2 0x19c44c08ac503c1 0x94c00486210c2a 0x78c27089c0958b))))) (q (q (q (q (w 0x18a430586fd0a96 0x163c2d180b11836 0x1f2c42484a10b12 0x9fc43f86210be6) (w 0x14b462440b190fa 0x7fc058852509ae 0x6f4562817302f2 0x1c0c43e82fd036e)) (q (w 0x131c0f089591442 0x220412981cf11fa 0x244de887b0d5e 0x19a43fe88191066) (w 0xbec13f887f0c42 0x237a058c8750096 0xbd4299820503ca 0x12a436c8009049a))) (q (q (w 0x78e53a817b099a 0x240f281b90409 0x144418d81e285f7 0x15fc2f987cb10ee) (w 0x109c696848483c7 0x1834305859f07b2 0x176c2ef85a316b6 0x14ce43a88830c3e)) (q (w 0x2a4c331806f0451 0x14cc27184eb0c92 0x21dc42482ab0032 0x220c0bd80090f96) (w 0x2cd410f824d0496 0x81410f81e30e6a 0xc5c00482f50416 0x23b443a8883098a)))) (q (q (q (w 0x35a20f1c17b05f6 0x8a62bf85110636 0xc6e3a28b410415 0x1b64114887d037e) (w 0x78c15282ad11be 0x26043388a7505f6 0x220c30f861512d6 0x21d400487cb10ee)) (q (w 0xba43e641e382f6 0x13342708bdf05c6 0x8a6033854b0942 0x5ac275c0c504d9) (w 0x14ce2ab89c30b32 0x25ac53a82290e6a 0x352c43f83d90c42 0x78c13f85b719b6))) (q (q (w 0x21d402588330012 0x5ec26280b1062e 0x78e33487fd1032 0x2430a89810635) (w 0x19c45948c3c8453 0x24441861f0c2a 0x1884206431b862e 0x19d406b82cc8aaf)) (q (w 0x155c273864d009a 0x9f40bd82090032 0x30f415682c106ba 0x2604338870305f6) (w 0x21fc310861511fa 0x94c18d85d304fe 0x21240bd81e31102 0x20cc00487cb10ee))))))) (q (q (q (q (q (q (w 0x12c33487fd1032 0x136058831710ea 0x2a4c439804f08d9 0x168c20385db0336) (w 0x2124255859b0b42 0x248435f87cb10ee 0x814125896b11da 0x206433882ab0032)) (q (w 0x260433487fd0416 0x66e41980090c2a 0x182c54985a31a79 0x277c28d852d009e) (w 0xd7633f80e283c7 0x166c36b85a30c82 0x21f40f184a1094e 0x2cd415580190336))) (q (q (w 0xbd41058205043e 0x2124125825105ee 0x297418b87cb10ee 0x25ac4768671039e) (w 0x187c30a898105f6 0xc6c44080091106 0x21d4058804d10f6 0x20cc40c86690ffa)) (q (w 0xc5c40c8b370096 0x187c30a86710162 0x20cc00488751106 0x277c0278a348337) (w 0x7940f489290a32 0x168c5ba41e38012 0x13c30585411252 0x277c28d852d078e)))) (q (q (q (w 0x18b432886ff094e 0x21f40f18a930c4e 0x94417a829b0382 0x21dc424824b049a) (w 0xc5c2f980090f96 0x5d40bc817310f6 0x158c2a0404f8afe 0x18ac2d186ff0bb6)) (q (w 0x14b41e380530c16 0x32cc2f989df0a36 0x2a449481e30c56 0x1f2c42482a71682) (w 0x14e18b868f0012 0x70634081130651 0xeac43e83db00a5 0x73c52e887b0e8a))) (q (q (w 0x23b430a86711302 0x14e2bf800912d6 0x6fc0ff8a6710f9 0x21ec0278053036e) (w 0x18544c081cf14ba 0x23f4381896b11da 0x13e0bc81730012 0x38c31682830cfd)) (q (w 0x19042d384a50db2 0x2a410381e51502 0x1f2c43b88491682 0x18544c081cf1442) (w 0x94c3a2896b11da 0x34e2029c61f0012 0x1d14288805307b6 0x14e30f800904a6))))) (q (q (q (q (w 0x18fc313828306b9 0x24a4000862303ca 0x21245eb8b410152 0x19c44c087cb10ee) (w 0x187c4b588ed0c2a 0x21f434783db0012 0x2430f874500a6 0x18b2000c88104a6)) (q (w 0x12942c586d90b52 0x288454085a7015a 0x2bd2029c009039e 0x2a0431480531652) (w 0x40df81bd0372 0x5d4027888104a6 0x73c510819b02f2 0x21dc42488830c3e))) (q (q (w 0x206441980090f96 0x21d402586690ffa 0x602680b1062e 0x2d944e18c8d10f9) (w 0x206412582531102 0xf646468532809f 0x16dc66d8d4b10fa 0x19a43fe883316ca)) (q (w 0x12c13f80b1062e 0x14e026887b0002 0x1032071c6d914c9 0x38c3168199033a) (w 0xab413e8229037e 0x1f2c43b82fb054a 0x19c44c081cf1442 0x2447e87030c2a)))) (q (q (q (w 0x2d7c10340e38c42 0x1e920ccc0091682 0x21dc316831d161a 0xe8c27a419b8f96) (w 0x7940f485690ace 0x19340e0815483c7 0x1c742da868f03c6 0xb0413e819b0dd6)) (q (w 0x21dc3a281991a72 0xc5c2f988190f96 0x288413f887f0ba6 0x23f438186151302) (w 0x240e78a5d009e 0x2b45eb419990f6 0x129436c862b04fa 0x2a0c14185890b16))) (q (q (w 0x6640df81bd0372 0x2204071817902ea 0x2884338804f00a6 0x21240e7861514ba) (w 0x20cc00487cb10ee 0x21ec05885f31032 0x19a43fe804d0ba6 0x413f887f0c42)) (q (w 0x18a2000c8750096 0x1a0419481150226 0x15e2026c15f0c9a 0x12ac3e4404f8a86) (w 0x7b40fb852680a7 0x15ec2a98b908163 0xffc20040e38af2 0xae41448214822b)))))) (q (q (q (q (q (w 0x2ba20ccc18b1852 0xa2c1f1419b88ea 0xa3430541bd87aa 0x78e11a8d528383) (w 0x9820e0c28f0381 0xec41ce41ff8512 0xf9a10ac9a717be 0x1d43ad422980ea)) (q (w 0x9463738540849b 0xf32130c1ef138d 0xae214dc703088a 0x296a17ac287051a) (w 0x5f413942f78776 0xc6e1ef856885f7 0xada18ec1bf1515 0xade14381671972))) (q (q (w 0x1f321aec54d0ae9 0xb3c16a8d2919fa 0x904694439d8002 0xe761ce835706b6) (w 0xb6427c8239121d 0x1f345188cfc8757 0xffe00082cf05aa 0xd5c1ad82411461)) (q (w 0x16943dc43ff87fe 0x1d410344018f6a 0x13d629a8998881b 0x324a299c1c7128d) (w 0x5c40088007001a 0x7c418945359016 0xe3c48688cc8a9b 0x103c31b89a08aa7)))) (q (q (q (w 0xe3c50f45578b4a 0x159e282835c8ac7 0x16562ca859700c1 0x165e535847f0f4d) (w 0x167e0fd81f311ed 0x1c5421f85b10b15 0x24844b582c10c4a 0xa43de458b95ea)) (q (w 0x16c6225876c8b4f 0x2ec22dacaef0932 0x2ec2311c7b70cca 0x188c23f88db0c76) (w 0x90c2b346378b6a 0x1061da80408acf 0x18fe1fa83f30ed1 0xec320c1ed1545))) (q (q (w 0x192628084dc8077 0x117a326c6191141 0x17b42f5842d0762 0x194623a8b1e885b) (w 0x1d72116c22d0431 0x198e3a1890507ea 0x19a60b8800d1855 0x19d66a58aaf19b5)) (q (w 0x1c1a33fc1a1005d 0x27bc45a468f866e 0x5ac0f88ba88d5f 0x5ec1c7890c8dcf) (w 0x29e053830e8dd7 0x153237ec8b518cd 0x18fc482454d866e 0x1c1e03a876a8dff))))) (q (q (q (q (w 0x16d62da84770c45 0x188e4808a511579 0x1c00681570571 0x99c2a68a288e3b) (w 0x15364cf83110fbe 0xe041c1848512e9 0x235c2a988c4937b 0x1dbc23a875c8aa7)) (q (w 0x1f7c33483149383 0x287e237849a93df 0xe3c0bd8c4b099d 0x315a518c4e1113a) (w 0x30ca4a7c17b129e 0x782506ca59141a 0x12dc2ec4a358496 0x191c39a4a518976))) (q (q (w 0x299e494876694cb 0x281c68f89b102b9 0x6dc1054a8384ce 0xc3c34786689517) (w 0x1a3c37387de8d1f 0xda426a468f933e 0x122c1e6436986de 0x98c05343cd888a)) (q (w 0x269c22c8674955f 0x281c0ae8d1e8ceb 0x11dc3da4a0784ce 0x2bbe405890e958b) (w 0x10d2092c1270249 0x49e08681070862 0x10d6003801119bd 0xcd619a833713dd)))) (q (q (q (w 0x49a19bc28b0fbd 0x3b439182bd0046 0xf1461085788047 0x49e3a1882c81db) (w 0x120e1a384830aa9 0x17bc4d381a704e5 0x1c763ef871c8aab 0x172a4f7ca3d1199)) (q (w 0x68c26b4b1f99e6 0x2e545d74b298362 0x2bde06a8af6966b 0x14ac1e9812b0785) (w 0x13440db84a10626 0x242c0bd838f1876 0x112424a4b41960a 0x2b7c20883df0122))) (q (q (w 0x231a5bac47508d2 0x103c5624b91929e 0xc4c52681469753 0x1cd40c7815c949b) (w 0xc444d881291a3e 0x188a0aec2671536 0xf0423446238582 0x2a6e08883c188d6)) (q (w 0xb9617285bb0bd9 0x2ef2392c5450e49 0x28ec3cc4baf82f6 0x1b9c1874bb1975e) (w 0x1b9e2ba894703e2 0x2ef61dd840f1585 0x260461d8a7f13b1 0x2fe24ecc6150ce2)))))))) (q (q (q (q (q (q (q (w 0x306e334800d1012 0x43a614c2930bd9 0x443804c2b81a2 0x29e2624c00d000e) (w 0xa6e1f988fd0536 0x1f9a625c0d1027d 0x1bea646ccb70872 0x324e00680070022)) (q (w 0x32ce129840f0b1d 0x2254448844b14c1 0x337e2d186889973 0x251a679c1210e59) (w 0x223a693c57503f6 0x22fa694c8cf08ea 0xb445ac4d2d975e 0xf94230843c85a3))) (q (q (w 0xf342388473170e 0x174c1f9829b0ad6 0x1c0c49086250d46 0x34b441243cd91fa) (w 0x14940f784f088c3 0x5cc06a82aa970f 0x166c062873c9a5b 0x13ac2cd473d8b32)) (q (w 0x16ec3234d338b32 0x34f608e86289a73 0x182a59ac4f91669 0x2cb438e4b1f963e) (w 0xc3c2c9860a8e3b 0xe3c2518a249a8b 0x102a512c40f04a6 0x1a8c31287990922)))) (q (q (q (w 0x124625185630dc6 0x26640748afd08d9 0xe240368077185a 0x317429883870722) (w 0x13257ec3bb11c2 0x131c16385a903d2 0x94c6198ac308da 0x19c449086bf081e)) (q (w 0x1364b587150c2a 0x3a422083871859 0x46c69e42c781aa 0xe1c5d68b108b53) (w 0x43257ec8e115fa 0x43626b8b95034a 0x26620d2c3bb15f9 0x30dc6194afd87de))) (q (q (w 0xfc44cc4bad8086 0x119c03b807907de 0xf9261bc3eb07ca 0x37c06e86b91952) (w 0x10c2218449088e 0x1afc31286a3081e 0x1dc3144ca99242 0x13a404886d707d6)) (q (w 0x2ebc20880df0952 0x242c21e84410ac6 0x248458286a30c4a 0x2ca408640918086) (w 0x14746a2410d805e 0x192c16644e98a42 0x14762dd85ea859b 0x2e9a246cb950919))))) (q (q (q (q (w 0x18f44cd452182e6 0x2cec1c480a901c2 0x11cc5e08bc308da 0x25dc4e8894b08e2) (w 0x25ac0e78b050fce 0x2c6a070c40f0776 0x15d231ec7db06f6 0x464180464b83f6)) (q (w 0x30646128c49037e 0x1a641e6891e974f 0x9040d6863f173e 0xcf410f8ba7032e) (w 0xd6c18b83310682 0x27e413f8b0d06ae 0x73c4ac88fd0d8a 0x34f64d980008d33))) (q (q (w 0x7b433446998d32 0x21d26a9c1ad1a8b 0x2074451889d0dd6 0x1a6634c8d67913e) (w 0x247c3d78cd90f6d 0x1b1424b84951a82 0x339c2a94cd98c7e 0x12545d48cd88aa7)) (q (w 0x90431f85530896 0xd0419e8ba70486 0xd6c4de83170662 0x1b1469e8b0d06ae) (w 0x73c4e8895911fa 0xcc458f4ba98d32 0x6fc296883719b3 0x31a4251851b0a2a)))) (q (q (q (w 0x2ea444f88a3113a 0x6c0e78a5d0d32 0xc5c12984c68d33 0xd5c41a8893111e) (w 0x5ec0d74ba99036 0x6c4d98ba89ad3 0x124469e46998d32 0x224431088271adf)) (q (w 0x234446088c90c42 0x27826b8c62104fe 0x235c30f88951ade 0x187c6b889ed119a) (w 0x20da34cc6990036 0x289469e49b39366 0x26cc443881d02f6 0x1a6444f88a3113a))) (q (q (w 0x102c45f46998036 0x1f740268a5a9367 0x102c07083bb107a 0x1c8452881cf14ba) (w 0x2f04010836111fa 0x25ac4bb844b1786 0x112c4b589771366 0x30ec10f8bb0809b)) (q (w 0x12240df817b11a2 0x210c41488c31196 0x154c22585df009a 0x29d447e87210002) (w 0x136582894b12d6 0x224c44786eb1119 0x136026881b0002 0x386198868f1451)))))) (q (q (q (q (q (w 0x227441b895119c9 0x1344b5881d1146 0x235c1d68844809b 0x122643588b7119a) (w 0x1b0c2a9c3410719 0x27dc4f684890c3e 0x38402689e113ba 0xb0417582e705c2)) (q (w 0x38600d80f50d32 0x20fc23084e11759 0x1c5453a804b0dd6 0x206a230cba912d6) (w 0x6fc251851b0776 0x1184244c813104a 0x30ea230c1cf14ba 0x232c0df817b0efe))) (q (q (w 0x1184347c8431052 0x94c5a584c688c3 0x20f441188bf1186 0x2ea45a586508d33) (w 0x1f7646688cf0b4a 0x1d1428d84650b1d 0x25ac38a81bf04a6 0x1622232c1cf14ba)) (q (w 0x11d41e0851b015e 0xe4c1dd82c50baa 0x11943e18845108e 0x73c52e89d10e2a) (w 0x12dc486839f06c2 0x29d425184cd033a 0x1f745d4817b12d6 0x1a3c0e78a5d0912)))) (q (q (q (w 0x3d434c8461009a 0x21f41c78ca8815f 0xe4e44787e11156 0x2ecc0b5828b014d) (w 0x2e7c2f58459179e 0x5ec0d783928783 0x20620d7c96b14ea 0x209425184cb071e)) (q (w 0x6be4b58a75035e 0x22343f3840f10f5 0x22fc46387af08fe 0x2ebc44041af835e) (w 0x20a4461896b14ea 0x32fc1e084e1035e 0xe4c45f44618036 0x54454d4393904a))) (q (q (w 0x197461d89d9003a 0x73c4e8835b043e 0x24344b68a6b02f6 0x1bac439401d82f6) (w 0x24341cf801d08cb 0x29a00ec4b702f6 0x180412583171352 0x1e742d2847f0b12)) (q (w 0x128c00e882b105a 0x23f439881af08c2 0x25b41c9896b0e2a 0x7600d80e1015e) (w 0x1ebc2d2847f16c1 0x1cc400e88c5118e 0x2bc4b6846111fa 0x276200ec01b01c2))))) (q (q (q (q (w 0xeec23581110efe 0x11fc44981cf13a2 0x232c46c87b502f6 0x25b400e88291186) (w 0x76070801b015e 0xcbc1ac8b7b1755 0x146c0bb81ba815f 0x128c37583bb1106)) (q (w 0x29740bd890d06c2 0xaac4868021039e 0x2544152824f04aa 0x29d40bd84cd096e) (w 0xe4c23284a312d6 0x6c00e82c105d6 0x138c37388268043 0x2eac2ed81ed09c2))) (q (q (w 0x305c41687c10b4a 0xb8407080211056 0xb04175804d05e2 0x23f439080f5003a) (w 0x112c43d40218036 0x8446288c71576 0x7416082eb01c2 0xc5419686688043)) (q (w 0x2b9c44941778622 0x1ed423f81770222 0x2744152824b015e 0x5ec4b581cf12a2) (w 0x230c45a88cb11b2 0xb8402680211052 0x7416082eb05ce 0x359c070801b01ea)))) (q (q (q (w 0x1244442401d8036 0x236446788970c36 0x8630d882d118e 0x221c0bd8a2510e9) (w 0x44451f8588809b 0x145457381b70bea 0x221c1dd84790a36 0x1b7435f8a5d1442)) (q (w 0x1ea427084cd0dc6 0x13441b8cbf0782 0x2274453817b0946 0x8444f881d1146) (w 0x38400e89db05d6 0x7dc612401d8036 0xd0c173860b06b2 0x168c3d88c01161a))) (q (q (w 0x42078c331a82 0x25ac38a8825107e 0x8644781cf13a2 0x183409e80d10b99) (w 0x3004586834305d6 0xbdc53182fc809b 0x1343cf81bf04a6 0x11b423784770222)) (q (w 0x6c000840f0fce 0x29744e889590776 0x1e72057c021039e 0x35042378111009a) (w 0xeec56587e708da 0x73c4e880af1026 0x343c0a3404d8042 0x1d140b980d50222))))))) (q (q (q (q (q (q (w 0x6fc1298c3d17ae 0x12c45d488350582 0x74057c96b12a2 0x206c00d804d0042) (w 0x37c3144021809a 0x46c46686d70b16 0x11a42d284a5077a 0x103c6198cb31586)) (q (w 0x73c4e8896b0e2a 0x12c12987e110be 0x20fc41288cf1a52 0x15043468680809b) (w 0xbf40f482830652 0x6fc12982f71866 0x1fc445d8847034a 0x1f9c561847708e6))) (q (q (w 0x23f4381801b0776 0x27444ac896b0e2a 0x2c144a581cf14ba 0x2b0a025c04b081e) (w 0x12c41683bb1596 0x7426284b1009a 0x90460c40218042 0xd5c1ad81f30097)) (q (w 0x2bc447404d9802 0x206c00d801d0042 0xe3451740218042 0xd5c17582e1124e) (w 0x34619885f306b2 0x2f5446640e18042 0xcac1968b47184a 0x30920bbc8cf062e)))) (q (q (q (w 0xc4c0f682e705c2 0x11a4088835906ae 0x11d40bb887d081e 0x223c46781cf13a2) (w 0x105c5a3888282ef 0x333c3f3840f110a 0x23f43988317065e 0x2eac25f8d44835f)) (q (w 0xd5c17382e1005e 0x6843e441e986b2 0x6bc0f442838072 0x840708177098a) (w 0x7a20d7c4b1003a 0x2cd444a4329865e 0xc5c5378b471122 0x7a444b884f199e))) (q (q (w 0x6bc47e87310652 0x12c401080e102ee 0x10242364021803a 0x138459d8b690b52) (w 0x2e8446b802f0896 0x40d288d104fe 0x210c3f488671166 0x1c0c25885f30776)) (q (w 0x25ac4bb88fd0e42 0x14b4582894b13a2 0x1a2c38c86d705ee 0x6fc1dd851b094e) (w 0x2974465801b1086 0x82a070c4c5039e 0x18b42d4817500f2 0x236456d8adf0a6e))))) (q (q (q (q (w 0x129c36b86d901c2 0x13141dd82f70a36 0x1fa443388b31052 0x6c4658843037e) (w 0x73c52e89d112b2 0x7444986151302 0x13d430140e18042 0x236418b83890722)) (q (w 0x220406881e9186e 0x27444a5846b022e 0x73c58287e70e62 0x6c1dd847711fa) (w 0x1ed446587e91166 0x38444984b10652 0x229a010c01d0042 0xbac6198b1f0bf2))) (q (q (w 0xbdc296835710ea 0x131c05783171146 0x1c5400e883704a6 0x227c0e78a5d12d6) (w 0x84451881d0036 0x103c07e87e6815f 0x228c44f887501a2 0x840578329110e)) (q (w 0x2332010c01d0962 0x2be46788c904fe 0x3864fb838d0ea1 0xd0c58682eb05ce) (w 0x6fc5e341179802 0x1ecc48f88410232 0x46423b8bc682ef 0x9fc42287b7147a)))) (q (q (q (w 0x3820d2c01b02ee 0xd5c17582e705c2 0x188408b81a5062e 0x275424640e18c3e) (w 0x1884262887113b6 0xeec07041178c36 0x2bc00e84b1022e 0x84310861f0c36)) (q (w 0x225413f889081c3 0x38430f8621022e 0x386258801d0042 0x1afc236840f10e9) (w 0xeec08c83030cfa 0x2c343d48887037e 0x1b0a0d7c25305d6 0x2c341c681e985ce))) (q (q (w 0x11b2194cc010686 0x1ea408c830312ae 0x228c43a840f0652 0x27dc44381bf0776) (w 0x6be4518253035e 0x276c30c8b351141 0x20dc0d78303914e 0x384429889f103a)) (q (w 0x8400e84b10036 0x84068811681c3 0x45e258801d01c2 0x45c42980d10605) (w 0x12c400e802101c2 0x34cc0b3850a803b 0x269c2db8bdf08b6 0x242010c2eb04fe)))))) (q (q (q (q (q (w 0x2334447838f0896 0x22fc42f88ab0fc2 0x4468f4091904a 0x130c11f80e18fbe) (w 0x2c34699835905ce 0x2e9a08bcc010686 0xc5c1a0833d0486 0x2e9a0d7c35706b6)) (q (w 0x16d2181c3170682 0xd6411f82470daa 0x6bc17382e10606 0x16840608146835f) (w 0x110420380d5184e 0x82c036838f087a 0x206c0bd844b037e 0xca64468895106a))) (q (q (w 0x1b1408b89bd035d 0xca40e7895911fa 0x25dc30a89810122 0x1cd4010800112d6) (w 0xe7e22589008727 0xe7c6738a3d1875 0xb042d183c1843e 0xd0c5868d3306b2)) (q (w 0x105e010801b1802 0x317412080750ec9 0xcf40bb8ba70d22 0xd5c1ad83170682) (w 0xf041ac41778776 0xb8439e83030b46 0x256400d82c105ce 0x5dc39a8021039e)))) (q (q (q (w 0xca41c98417137a 0x25644c0894b0122 0x73c30a8b0512ee 0x8400d800112d6) (w 0x1d9a048c01d0e6a 0x1d520bbc8bf195a 0x2332194c83d195a 0xe4e45f88c913ae)) (q (w 0x1b041ac89811459 0x4640d2846b062e 0x22543db83bb08ee 0x28f4422801b022e) (w 0xf0611f8750834b 0x27dc0bd81a51199 0x27b4310861f13c2 0x6c39a80210122))) (q (q (w 0x8fc4044021803a 0x2c3408b835905ce 0x34ca048cc010686 0x168c08bc357067a) (w 0x13842ef85d90582 0x2022086c2c7021a 0xe7a0d2c341067a 0x182c16082c78b46)) (q (w 0x14b45d081a506ae 0x112c08684a113be 0x223c44a8835109e 0x297404889bd035e) (w 0x1b14390897712b2 0x9fc47e896b039e 0x4010801d0036 0x14040d287da8123))))) (q (q (q (q (w 0x16dc5ef835708b2 0x23320d7c2eb134e 0xe7c61d8845037e 0x34cc67785a302e6) (w 0x23346468894882f 0x11bc31f84950896 0x105c404896f047a 0xd6416082e7043e)) (q (w 0x1b146008343161a 0x6bc582894b11fa 0xcf41418ba688c3 0xd5c1ad83170682) (w 0x105c1818b5e8507 0xa0c16082e705c2 0x11840d781cf12b2 0x213c225810c8507))) (q (q (w 0x23f43908283112a 0x6c0d7896b12ee 0x1ef41bd80b4821b 0x6b40d084dd0732) (w 0xcf40d280390356 0x32e2141c35706b6 0x125422588cd191a 0x8f410f846f0c7e)) (q (w 0x694404835912de 0x43414182e705c2 0x1b144a58461137a 0x2440d788fd160a) (w 0x8400e801b0002 0xd6c12181a48123 0x268c404410d86ae 0x43417382e1034a)))) (q (q (q (w 0xd5c28081a4821b 0x135a0d7c2eb17be 0xb9c1ad81ad0342 0xd0419e87508607) (w 0xd6417083c0882f 0xf0613f841706ae 0x27dc17585b7022d 0x27da08bc3030782)) (q (w 0x43608b810d035e 0x45e0b5833d0139 0x84048861f0219 0x2b9c4464021803a) (w 0x206a048c2a502f6 0x27441c9809115ce 0x25ac0e7872112a2 0xac084409191fa))) (q (q (w 0x273c2878191076a 0x164c048802f19de 0x44409c824b0b46 0x2a8c2378a5f18aa) (w 0x2d3c4b781ed03ee 0xbac17382e1124e 0x6c1ab83590582 0x29a015c3310be6)) (q (w 0x2abc121823f0fbe 0xac00e4091847e 0x2441ac402b8042 0x19d2084c331133e) (w 0x4244fb82eb197e 0x7401083310056 0x16ec143859a8043 0xae11f824301c2))))))))) (q (q (q (q (q (q (q (q (w 0xac39a8d391011 0x2e641ab8243047e 0x3062015c2eb13f2 0x166a084ccd30cee) (w 0x4e6143810d8526 0xc5c09c81091849 0x1edc3a788948213 0x6be42288cd11b6)) (q (w 0x19941f0814d14cd 0x112c24b8495087a 0x18dc2ce8407035e 0x3004143829301fa) (w 0x25644c081091012 0x73c30a86c512ee 0x91c00088fd12d6 0xd6c0f9821f0486))) (q (q (w 0xac010801b06ae 0x130c3ef4393803a 0xed6404892d0e7a 0x256424a844b035d) (w 0x3f447e81cf0d8a 0x15e41f683c18002 0x8fc1ac833f03f6 0xe4c17382e1076a)) (q (w 0x8400e801b0056 0x16ec53281388057 0xd5c121823f0fe6 0x186c4ed82eb1732) (w 0xae010801d0056 0x34721c9c26d1a3d 0x21e002800b010e 0x27e407082410726)))) (q (q (q (w 0xbac1ab8b9903e6 0x4dc0a343939802 0xe64014802d020e 0x6ac0d0845b09ba) (w 0x1cd44048bb90a02 0xd5c5cc81f30726 0xb600e8c0105d6 0x30c0838095028d)) (q (w 0x167422c841b1412 0xa1c1488b490bda 0xb41a481670b76 0xd5c5cc81f3003a) (w 0xb6010802b05d6 0x256310861b11a9 0xd6c5fd833f0769 0x42209bcc0106b2))) (q (q (w 0x312a084c33f1012 0x9b42ce841b084e 0x10dc219813e8727 0x7d404383930e76) (w 0x4241ab83b5047a 0x30aa22cc1371802 0x43a230c41b17da 0x16742e88437085e)) (q (w 0x6ac043826d08c2 0x4dc22c82e70482 0x137439a442f9802 0x1cf40c8839908b3) (w 0x168c270807f007a 0xe7c2ef809f0146 0xd6c50a82c103f2 0x112c47e872106b2))))) (q (q (q (q (w 0x109422e40a397fa 0x354083810b007a 0xa442ce8407087e 0xd5c1a482870526) (w 0x117417083b488bb 0x112c5fe80a3047a 0xf040d783ed0c7e 0x73c4bb8959085e)) (q (w 0x400e801b12d6 0x840158095005a 0x21040df88c88057 0x132426e88be805b) (w 0x15a42b5851309c2 0xf9c1f48387005a 0x252c104820702e6 0x185458287031302))) (q (q (w 0x101443440a391fa 0xdf41c084bf035f 0x38640480e0876b 0xf06641897d17f6) (w 0x2460b7832b0121 0x10be07088091699 0x2d3c1e082430122 0xf063ef8c3e8123)) (q (w 0x1176641835b05ce 0x202466983b50fbd 0x117622e8243048e 0x118601580910039) (w 0x10ba232c32b17fd 0x11941ac8bfb065a 0x2e7c222808a885f 0x38412081ad0c7e)))) (q (q (q (w 0x32fc1ab80fd065a 0x119404a82eb13f2 0x2bdc60b446d885e 0xb6c0918a4d0582) (w 0x18544c0832f12da 0x1fcc68288b08913 0x123604a80e1184a 0x10ac1cc84590b31)) (q (w 0x43c05a843706f6 0x68431f8495088a 0xe412081ab035a 0x122407e848d05ce) (w 0x1b14217821f08ca 0x225201cc09511fa 0x112c21d88cd0fce 0x2214539887c816b))) (q (q (w 0x262c57a80b510fe 0x48c12580fd092a 0x18fc189830f0582 0xcb411e81ed06ae) (w 0x23f436287030072 0x254217821f08da 0x1184015801d0036 0x1c3c53940218042)) (q (w 0x25f41a081e88057 0x2ffa01cc35906b6 0x8fc36180b5867a 0x221a0d5c0390486) (w 0x1ea448881e98232 0xd6409b89db062e 0xc7209bc8371732 0xd5c3d4831703d2)))))) (q (q (q (q (q (w 0x1d7c1708c0100ea 0x90c11f82470d86 0x6fc0d58137043e 0x27dc05141e9906e) (w 0x316c5ef80a380ea 0xb9c12081ad0ebe 0xc7601c821f1142 0x1d7c62d8cdb0145)) (q (w 0x1b0c1a0823d03ee 0xe410f80b5063a 0x128468840a39142 0xc7617083570272) (w 0x1d7c62d80750cad 0x2ff411e86c28857 0x4dc10f831d0856 0x7a445080a3114e))) (q (q (w 0x7400d8837037e 0x29c2051c021113e 0x1d7c62d807518d2 0xbac49389f7047a) (w 0x6ac19888a106ae 0x2e6201cc5f30072 0x2d3c22e86c30486 0x237467f413788ca)) (q (w 0xe44538bfd0ebe 0x33fc3af41ab8036 0xcb41ac821f047a 0x4dc45081ab0d86) (w 0x6c2328039114e 0x28c010889f003a 0xbf41258b9c803b 0xe607582bc8043)))) (q (q (q (w 0x19ec4b8820502e6 0x309460c81bf0042 0xd5c1a08317016a 0x8616b835b043e) (w 0x8401cc1a10071 0x1c72051c2d706b6 0x5ac124413782e2 0x287c30741ab82ce)) (q (w 0x74051801a83d3 0xbd426981388147 0xc766418947026e 0x74217c2d706b5) (w 0xade07582b6886f 0x28c39383b5026e 0xb5c21b8243047e 0x7416b8357003a))) (q (q (w 0x2f241f9802a886f 0x30943f981bf1162 0x2ff4600804d026e 0x87c1ab81f3062e) (w 0x2d62015c2d706b6 0x7cc015834901d6 0xb5c00d835706b6 0xae21b80a3003a)) (q (w 0xb5c1ad80391691 0x1360df8a388073 0x10dc01580390039 0x90c1da85348057) (w 0x11941ad8b4f01a2 0xb5c39380eb0122 0x28e015801d0123 0xc1c4f48af90e5d))))) (q (q (q (q (w 0xd5c1ad80230576 0x25b407380eb0072 0xac051802385ae 0xadc361402b803a) (w 0xd5c1ad81f30486 0x34d2051c2d70e4e 0x8418b88a71792 0x6fc16b8bfd06ae)) (q (w 0x227c41b842f043e 0x7405188a10072 0x28c011802b0036 0x1fda00ec01d0056) (w 0xae00b802198f6 0x7cc14381a1026d 0xd5c1ad82bb057a 0x264004883b01d6))) (q (q (w 0x28c01180910147 0x306a00ec01d0056 0x7cc586833d137a 0x2e1a011c35b06ae) (w 0x24660d88090982 0x73c6a68b730ed5 0x1d2c3ae861b0232 0x28e3aa87530ede)) (q (w 0x191c6b184010f6d 0x186c4a786510f5e 0x6c3dc879d0f4e 0x191c5c840d1843e) (w 0x91430d89db105a 0xfd403a80d1029a 0x407e821f0036 0x228a051c0fd0146)))) (q (q (q (w 0x17aa068cd4d16f2 0x3444ed86471462 0x1d7c44380750232 0x207441b87a9114e) (w 0xa4c14380fd0146 0x401180911802 0xc5c015801b003a 0x1c9c10f835703e6)) (q (w 0x29e2051c35b0486 0x18841e684770b62 0x39e3b4874b0eba 0xa0e58682830605) (w 0xade3ce894f0f5d 0xc0e40d894f1119 0xc1e409894f1079 0x1884413894f1181))) (q (q (w 0x53418183071aba 0xa0c0738075056e 0x40cb8bfd0c7e 0x2c341ad821f0046) (w 0xac00d80a3003a 0x44a7889c8047 0x1d440e821f0506 0xcf43618bfd0ebe)) (q (w 0x316c1ad835703e6 0x8c36188a117fa 0xd6c1ab81f3067a 0x8e015801b0146) (w 0xa6c53c844b0f6d 0x4645ba40e78f66 0x1fb445b88db112a 0x1254222844b0bda))))))) (q (q (q (q (q (q (w 0x2242141c6bf1292 0xa0c1ef83f31522 0x2252141c09500f2 0x112c21c85ed1a82) (w 0xade24a83e9088a 0x218c4488d6b0fb1 0xfcc46a8827115e 0x81c1048151056e)) (q (w 0x25244c086350506 0x248430a86a30d7e 0x29e2073c09501ce 0x39c420829b136a) (w 0x300414980fd012a 0xa6c2d840e78002 0x2543b489c114f2 0x14b42b488c0856f))) (q (q (w 0xe1c0db852709ba 0xf9c1f48207076e 0x1a8c4c08631195a 0x1d44908615160a) (w 0x18fc15bc095056e 0x2445fe81ad0342 0x7cc00e800101ce 0x6c1ad821f06ae)) (q (w 0x39e01180a30056 0x2e1c1cd84c10cd1 0x197446043039012 0x149c2968569104e) (w 0xedc1c381b709ba 0x18c41f383e9040e 0x185458286a31302 0x46406843079242)))) (q (q (q (w 0x300414380fd0f52 0x34644388a7062e 0x316c1e6c075060d 0x2ff40d681a10ebe) (w 0x7cc00e80d10122 0x2074015801b043e 0x22844538619106e 0xd6c051802301ce)) (q (w 0x3b4501402386ae 0x40c0a340a38a8e 0x12ac03d87090136 0x280c63089f10786) (w 0x2442a381ef03f2 0x91c1ac8c830e4a 0x34617082e705d6 0x320c1ac80a31835))) (q (q (w 0x306c26084f08147 0x28c11f80e79012 0x7417082e701a2 0xf420140d18046) (w 0xf604f809b079e 0x317444e85631039 0x143c1cc84dd18c6 0x1ec0c883c306f2)) (q (w 0x401e806d00fe 0x128450183b703f2 0x252c0fd81ef0a4a 0xb9c0488b051216) (w 0x6c1ac801d05c2 0xbac06889f70056 0x5343b6403d8046 0x18dc24a844b0f6e))))) (q (q (q (q (w 0x2a443d4407b8c7e 0x26e03d8837110e 0xedc47e86c5007a 0xcfc501834101fa) (w 0x7400083590122 0xac00d82e105ce 0x8c17580d113ee 0x234c34888c4807b)) (q (w 0x168c2e5839f0956 0x2dd204fcb051296 0x1d343ae876b1ac2 0xd843a9876f0ec2) (w 0xf9403a807900ee 0x8a43aa40ed87ce 0xe4c25784c501da 0x1c544e8809f0c16))) (q (q (w 0x73c338894b0d8a 0x185458288fd12d6 0x51a04fc63f0a22 0x48402e813b0202) (w 0x1694207858c80bb 0x2294453888704a6 0x228c38a881d106e 0x17441c9896b013e)) (q (w 0x1741e1837f0906 0xac00d82c1010e 0x41a880d113ee 0x8f40fa81df05d6) (w 0x149425080b1076e 0xb8407381f703da 0x7401e802305ce 0x182c1e88a4880bb)))) (q (q (q (w 0x1b1404d408792de 0x17404380fd11fa 0x7dc11e80b1076e 0xb9c00e800101ce) (w 0x27dc015801b05c2 0xf41a882eb01a2 0x320c60d40238046 0x91c5fe8465169e)) (q (w 0x2fec23280a2807b 0x20245c5403d807a 0x21e232805d9836 0x7401e8243047e) (w 0xcb41ab403d8046 0x7404fc0870137 0x53457440a38046 0x1ec43f87a50eb6))) (q (q (w 0x2d0444e407b9206 0x3f403d881d10ea 0x2c45fc84e9138e 0x2eac10f81f7047a) (w 0x7341ac81230256 0x27dc043832d1706 0x7405182eb05c2 0xf4011802b0036)) (q (w 0xadc126830680f7 0x87c5fe863f012a 0xcc45fd81a1035a 0xf32043c2e706ae) (w 0x229c3af8c5b0c32 0x68419880871142 0xd5c5fe821f035a 0x6c01e801d17f6)))))) (q (q (q (q (q (w 0x8c03d82e70056 0xf623f8ae88047 0xaec0f982870121 0xb5c075835b06ae) (w 0x7404f8023003a 0xe200ec02305ae 0x745fe8bfb0486 0xb1c3a8401d8046)) (q (w 0xcfc1814023813a 0x1ee1968cfc8073 0x21e1a0833d026d 0x183204fc23f06a9) (w 0x48c39b40a3885a 0x3400387d081a3 0x2f7c13940ed8022 0x2e82080c1850a02))) (q (q (w 0x22c464941038a86 0x3b644580ec8243 0x33f42a8823f1485 0x21120c8c3430906) (w 0x18fc0f441f588aa 0xd0c0c881e983ee 0x1db422a874883f3 0x8a624c849b07ea)) (q (w 0x5040ae8a2f06b1 0x183a0a0c54d1456 0x8fc1c6815d85e6 0xade1a08551095a) (w 0xd0467e81f906b1 0xadc31f849c83f3 0x7a45c442c796b6 0x7e416382d901a6)))) (q (q (q (w 0x1d420f4c34119fa 0x9fc09b83430c46 0x11dc09089751892 0x127424c83f308de) (w 0x301407687cd089a 0x7f400e890303d2 0x7e616783a483d3 0x280442241e983d2)) (q (w 0x182c2d185cb11f2 0xd6431f81f703da 0xd0467e80090322 0x125c66f8cd0858f) (w 0x2441a88451956 0x2d6c16382b70282 0x7f400e82c105b2 0xd041ab834119fa))) (q (q (w 0xade3348a5e8283 0xcc4163c99f1016 0x7e400481411832 0xfd413486648283) (w 0x240c114849d04d3 0x7a416a893f161a 0x1bfa179c1fd003a 0xb5449f82f301a6)) (q (w 0x15545ad40d383d2 0x2a8419880d3088a 0x740f4816705aa 0x12ac13940d383fa) (w 0xe3c41e818509be 0x113424b866b070e 0x1d54419877b00ea 0x2a84586893f0662))))) (q (q (q (q (w 0x240a0816705aa 0x34e0fe801d01a6 0x5063c0814f0eb5 0x92431f838b12dd) (w 0xbce3b1843483d3 0x7a40c88c05029e 0xb645ad82cf1206 0xd0c1ac81fd003a)) (q (w 0xe7407380228323 0x7f40c8823d048e 0xd6416782d90582 0x1532011c0d30686) (w 0xd0c01181918246 0x1d2a011c2d9059e 0x7a63748771029e 0xc0e602814b1891))) (q (q (w 0xc0c183c34119f9 0x8c1c5c9bd03d2 0x34c0fe801d059e 0xd5c4de80868047) (w 0x8e0118087961a 0x2c341c6c93f03d1 0x53c3aa439385aa 0x64460c877b19fa)) (q (w 0xb6416783930686 0x21c1c982cf0716 0x34c1c980230012 0x2a0a011c1fd003a) (w 0x33f43f940879562 0x12641fa89c108ea 0x236a069c903093a 0x2af20c8c79508aa)))) (q (q (q (w 0x7d43bd438b81fa 0xe4e67e875c83eb 0x11d431d439f81da 0x4da1d2c49d0932) (w 0x27e411f83ab0516 0x6421e1c7330df2 0x22121e6c22908ea 0x482200c795089a)) (q (w 0xe92201c23d048e 0xf43c743a5879a 0x3f4574403d8ee2 0x100401e844d10fe) (w 0xf361208030807b 0x6840d68b851701 0x23aa21ac2d502ce 0x10de24c849b07e6))) (q (q (w 0xd5c603833f026d 0x4da21cc2d913f2 0xcfc2018091076a 0xd5c603835b065e) (w 0xfd41cf443b8aba 0x2d6c48280ed067e 0x34a1cfc1fd003a 0x745ad87f3067e)) (q (w 0x2d6c069445983fa 0x201a069c1fd003a 0xcfc30080910212 0x1b1c4c780d3062e) (w 0xe7c22c84750932 0x2460fe801d16b6 0xd643f984030cc5 0xb3c048832f169e)))))))) (q (q (q (q (q (w 0x7421c8b5b0876 0x2532069c55d03fa 0x34e069810985aa 0xfcc6128475093d) (w 0xe410f87f301da 0xd6c197833f0242 0x1d4201cc357180e 0x99c0f688071a62)) (q (w 0x48c16d83590626 0xb041678091065e 0x7421c8b5b0072 0x2412048c0d303fa) (w 0xd6c31f81ad1932 0x34c04882d5127e 0x2592048c1fd003a 0x168c3238193050e))) (q (q (w 0x34e18b82d90c02 0x1e2a1c5c0910715 0x26e4069439f889a 0x111420083c31712) (w 0x3f40fe801d0716 0x4da1e1c2d90122 0x27e41e1804907ae 0xdfc0d743c385b2)) (q (w 0xc7420d824706f6 0x64c255859d09a6 0xa1c17a81390526 0x35220d7cab102d6) (w 0x3f40fe801d0786 0x12f4006431d8122 0x281c4d48d1f0656 0x21e5588267010e)))) (q (q (q (w 0x2d821bdc0750eb9 0xf42d186c7131e 0xe2c22284010e66 0x24407e81fd003a) (w 0x4da01ec2d9063a 0x352218ec32b065a 0x7404880fd007a 0x10d4018403d83fa)) (q (w 0x2a841a48d490717 0x3f401e816702ca 0xf60fe801d0122 0x2e1c61d829b0059) (w 0x117c269837f0ab6 0x5cc39985eb0762 0xa1c17a82930326 0x87c0f982470692))) (q (q (w 0xd5c1ad81e901fa 0x7f400e82d90872 0x11d453c4091807a 0x3b43f981210537) (w 0x1166603843b0787 0x20d43d3828310e5 0x2a443d9428381fa 0xa0c53c83df1082)) (q (w 0x25c43628209092a 0x5cc58288fd1242 0xd2412382f50526 0x7cc22c81e901fa) (w 0xf41ab835b043e 0x7f400e809116b6 0x2aec1e08c668507 0x1fcc3a883b50783))))) (q (w 0x2d6c123823f01ce 0x1e52073c1fd003a 0x27040a7878308ea 0xf7e31f808b076b) (w 0x39c1e18cfd16b6 0x7f400e8b5b06b2 0x116655d86fc81cf 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12483739734),(3,1026919682631073927),(4,516155),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,12550848575),(13,11677450286),(14,1425561),(16,102266796621887),(17,1139511319629406255),(21,12215238719),(22,8855491099955487432747),(23,8560329705972183711912),(24,16711549097),(25,8412566580757278351528),(26,68915745429568572125208746),(28,5111761486956085855268307435454496),(29,102816686645402),(30,76169078720566698480885792),(31,874060630065554597857842421816),(32,1049431081818857606),(33,38689869442725882091987006),(34,139104060145845),(36,1121528810917257389),(37,6862999540671202861114),(38,264937908971150434294726705166),(39,1139543212648169648),(40,16980345013),(41,1094503917570801798),(42,129758143275051),(43,4722830402015614976022),(44,7158129430352400441490),(46,129204697268392),(48,9187577560622870315190),(49,73450951463264431780536494),(50,1099011912359174291),(51,9335174031210683580598),(61,12550774929),(67,1094477526137757864),(69,4722803382616941264958),(70,1121523315976634537),(72,5111783770481587943297954060156975),(73,846779546229465235),(74,138554572284001),(76,12416393279),(77,12550865069),(78,9335151511563211866284),(79,132503769120941),(80,7158165463547801387146),(81,9335174031757284933784),(83,8633923006042299809964),(85,73450729886136926427529384),(87,1053910490579599466),(88,129206173704365),(90,16980025497),(92,1139543212648267963),(99,4649961296809474806876480130086741615703203866),(100,2535600817008393585954241739202585),(101,8892389116999019921579),(104,102816753819805),(105,4237484633723784600380500802888513199128158300),(112,1094500065857601704),(113,616566985757421333402327842989),(115,2810231486363474961630252143866665480288067617),(118,98967590600794),(121,1139542659670909103),(123,15200693646216236204092),(126,16912711773),(127,36574175493945280184918033),(128,626472924033906962516938227881),(129,1139543212648358057),(130,138554572652590),(132,16174735529),(134,1094498966950027442),(138,8892357580805304238225),(139,1139544862251368629),(144,1080962878159519856),(146,842259452384034902),(147,623976789503702350425024282656),(154,846777346937946158),(155,8412544060560386654376),(156,133605830926517),(160,684626314707779617),(161,1040455770549117063),(170,29922832695026112912244742),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,626471715551056932223935971484),(175,14905419600110310195234),(176,873793445264703622),(177,873797845257437327),(184,107214464712872),(187,827014676889232329972696932399),(195,1121528814205984976),(200,9298275989428407902297),(201,623991299897477058095354331292),(202,1035927981128999046),(204,8523269561548874842287),(205,12987070839973862924320),(207,10335928343),(210,139103456174248),(213,1080963428250927248),(215,343045006045206650027463341503508829765788),(218,96768768712870),(221,2170465435547780508135207559380998),(222,5111783787408652626005323712716967),(224,139104060121269),(226,1139544311555596466),(228,792729753295634571),(231,27918336062),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(240,576493741612089370),(241,9335137971074227364009),(243,114852675792886372848328764),(244,702645114417979425),(245,102265051635847),(250,9150422813660022513722),(252,16980041909),(255,7158165463547868733606),(257,240188176162233725026115518486),(266,76473745663680668939780273),(274,13577348635934796931113),(276,871584746666182607667114770464),(278,788225053955334286),(290,4722803382616404246560),(294,79170608947215),(296,2515296122368525333366585419956258),(299,3936251688831021646868733900778557884997058589),(300,36272091640008663909163026),(304,8966180598543021482157),(308,702640713217318993),(310,837769598330101906),(311,1089973376620331187),(312,1089971177462849682),(313,8929061902373466046630),(319,16980582641),(321,5111627789432175075576002183151663),(324,96768768655499),(333,4612194978517702344766),(337,4722780864068645797914),(340,2535600817311215543840439949131810),(345,1135040155125456982),(347,76472970648195005167272104),(355,76471494908670757804802216),(357,2332704912893443004169322554933273),(358,297135834677144667480610062360),(360,851280947034923158),(365,12550815901),(370,1121529912375025817),(377,810742502202146832),(378,103916131229862),(379,13355929156955450859567),(381,73146875104243433854066857),(385,564555065922452715532454731809),(387,16979959953),(388,76171477315281164759933111),(389,18136064262251954405949466),(390,76473265980763713637466300),(397,111225898279994890272505871),(398,8412566580757815287976),(401,116009685147786),(404,827013466340099231908608032815),(410,9335079425928473149594),(411,1103507265045233832),(418,1139544860908757149),(421,8892141388229699272872),(422,101167352160422),(430,5111783787106126014170596113776812),(436,15571148995),(437,1135039063264878779),(440,2332717292293872877564855278870554),(442,106389641527147771350720529),(445,79170877382671),(453,1135044007845879977),(454,6789163013234248917025),(457,103365703581712),(458,1540294300922478614),(459,63145348290971402350547984298977746973),(460,13423403142),(461,9298240006267967209642),(462,102265118662742),(463,8486186877131357364311),(464,1085496717980590253),(466,7140032177224197095782119742595104),(469,75264524651093524567433384),(470,163354646046384696539016463816118745096239),(471,1139544311153000629),(473,977373487780929670),(474,9297843639464321851425),(480,343045836549010403599874128323328728350776),(481,623994321990611114336474300478),(482,132506990485680),(486,16711491729),(489,129207784546474),(490,9187577558973266985127),(491,12550865077),(493,499769),(495,5111761477283572313529880416862241),(497,5111783787408652626005323712725159),(508,74962256293718159898493070),(509,12765561280206010277917),(511,139100704350294),(512,1134990677303369817),(513,810745250981224560),(517,12618090917005437370455),(518,11142112670088899674129),(522,12470404365078758055954),(523,1139547057851531384),(524,465561775529117575924051373723523234676770),(525,14228807826),(526,9335079443521531822237),(532,133605831123122),(533,2920976502091764325841830043582511),(534,1121530462466408600),(535,12282364057),(538,9298280512273448837289),(539,871584749912845593437014818848),(540,136901479956637),(541,76171218795128114438799517),(556,4908788834487855891948499198525496),(561,1012735900393173226457181380626),(562,12550840473),(576,1666456664415027250),(579,16913244316),(594,194620672491619),(595,194621209362531),(596,194621209395299),(598,1139544862318100653),(599,16242229475),(600,16242262243),(611,4722848401019082522671),(626,255034388509275425107414999082),(629,950361788171845811),(632,8707921672960638042284),(633,132506722107537),(635,4464548965584470523936),(644,299615645461891783584133873686),(645,1080992019110232232),(646,5111781311226231937892171847663784),(654,1121529913448792245),(656,127008760193063),(660,14295900304),(665,623994626214584604382704558251),(670,623996742166823858302160109778),(671,1504258906229702730),(681,9335169527061702672557),(682,626472923480504640305651679401),(683,309521584070553929409848901682),(684,309520072249178594676352221213),(685,1135039063399170220),(689,13208332681419566800943),(690,15200693639618629533776),(691,623997044324460240123305754793),(694,73145620441881706022551584),(699,810743601982406702),(702,1085495067505197165),(704,37783101309060161311834200),(712,34760233285634986286137366),(714,9187573052623585460403),(715,1134992876393734237),(719,1121528813870096557),(723,14564253839),(725,213862125977699),(729,13724936101522781667380),(737,1139547610761625781),(739,1121515068766748853),(741,9150688575525389566132),(743,130303873360038),(765,2535585960821264766730413611040816),(770,1139544312226742453),(778,28992077886),(786,3514711),(787,14315123789751604543522),(789,15089733908562725388294),(790,15089887040847405711394),(791,819734300642893839),(792,3481969),(793,2810167),(794,3547451),(796,309517654397539365418002784281),(798,9003105610238565040322),(799,131951059804241),(800,102816216883354),(801,70729023428980979902275750),(802,14564303000),(803,1121530463808970936),(804,1121523314097201318),(805,1085495066230128813),(806,131950053400672),(807,113652604392412726822567977),(808,38690238436157450174840892),(809,4624869764775942602002249773301894),(810,7708226811946787237148528652976173),(813,1139539913509134509),(814,38689426536200734446575630),(816,2596428235151315378489095767769102),(819,16711983320),(820,1026919682631098536),(821,29319698067898341047541774),(824,3547447),(825,851277642123919406),(831,70126220951324129169359015),(833,3350845),(834,8412526040113757782109),(835,846779546028163211),(836,1139544861915447469),(841,15052993570294320398402),(842,12618009843415447429145),(843,136903694426229),(845,102816283967627),(848,38690238350584107506073629),(849,3514703),(850,3187027),(851,14942313105852063088706),(852,16979828793),(853,139104597278893),(855,15369650290),(856,37783101309053563100954672),(857,1026919682966675598),(859,1121523863249158325),(860,247615514018863101733507317766),(863,3514715),(865,98967590600800),(869,8486529193589360418918),(870,916177787583101432530488442964),(871,7158183480145401471146),(873,1035926881885814886),(877,14564253847),(879,8412526042313250930856),(880,874016801191291753827765051447),(886,1053944579802652841),(887,2973999),(888,3481963),(891,316950433269001832383797231648),(892,136904768684215),(893,1080944184179867760),(894,1089970077414260850),(896,702641815480746012),(898,247615514129579596624601300998),(899,1089950282311655439),(901,2535600817008393585952042715947033),(904,299616551934913576221182001177),(905,2353044269853599608671035514503206),(906,3449203),(911,1116972981198831736),(913,101167352135815),(915,16174743697),(916,2535600816706752625042968336105510),(918,1053922586415644778),(919,125903880405126),(921,136905573990583),(922,15705358563),(923,102816753819802),(924,68915708518061078327165096),(926,9003105606937009922230),(927,4464634545523806371902),(928,8633913992245169840270),(929,4612122917624927993888),(930,4722645738485490991130),(931,1139513522478481561),(936,1116991675178483832),(954,684627416971264024),(959,1507377),(972,12322906983029065572432),(977,111225898316026438285582384),(989,1026919682966675627),(994,139100771778736),(995,9335169527061300076717),(996,127008760971398),(998,98967590600790),(1002,810740300225708078),(1005,134156727894228),(1007,1026919683100868776),(1009,4722780864068108927002),(1011,4722848418613416312894),(1013,1053937981860438171),(1015,38690238422652148112670768),(1017,1135006073687965820),(1019,12483674158),(1021,1135043461781430389),(1025,1540364119910842390),(1027,76171477310752275358351477),(1028,124806650757288),(1029,8412557571359201657000),(1035,106389936675052950703570969),(1039,255044967790932805511861764118),(1067,38690090862199362336251929),(1070,1121529911972421813),(1072,133605831188693),(1092,1139543212648267957),(1134,783705507583754289),(1135,123617129618052973334986786),(1136,1504264404458881094),(1137,2974031),(1138,3383655),(1139,2941231),(1140,1117019159009239136),(1142,3449209),(1143,1058448728716075162),(1144,1094503917638443206),(1145,2596433184796295188168745448374294),(1146,316949224343182217754622492704),(1147,1121528814205984944),(1148,316949224343182215555062366240),(1149,129204361674891),(1150,27717009470),(1151,38690090731581227435180057),(1152,4722911482202137542712),(1154,4722803380417380991008),(1155,564559297457987292910505246854),(1156,12987016787981636935697),(1157,3481959),(1159,8486331036855090659496),(1160,4722645739035850784794),(1161,3023183),(1162,24764219454),(1163,2596457950851484363689409118781496),(1164,264948488252807805351311319054),(1165,1058448728514674830),(1166,91277699689437103546294314),(1167,1080949679992873053),(1168,28723642430),(1169,20871905342),(1170,15839617219),(1172,91277847263391892245962766),(1173,8965991420966902775942),(1174,9298276039463032791218),(1175,14020088512500382261301),(1176,24361566270),(1177,1062978716085379211),(1178,8523422686684984516783),(1179,1139543212648366288),(1180,1044962122311065775),(1181,1139547611231568050),(1182,1139543212648317130),(1183,12349415569),(1184,2596457950851484390713205973286944),(1185,80273610948694),(1186,102816686661805),(1187,9298244509318241452204),(1188,3514721),(1189,3481935),(1191,255041945181123260023986053134),(1192,3449143),(1193,3383643),(1194,100617260703910),(1195,2842939),(1196,3416379),(1197,3121499),(1198,626470506071623299811903905949),(1199,1089956880120168541),(1200,80273610948704),(1201,6863008530825745580095),(1203,1135009373028253852),(1204,68915745429567472613580967),(1205,28186771518),(1206,12550865053),(1207,16980345005),(1208,3481903),(1209,64080595611984007657504902),(1210,16980418780),(1211,3449175),(1212,3383639),(1213,9335151511563212128460),(1214,1482928),(1215,70729060363004822636822699),(1216,3547439),(1217,2810191),(1218,1139547607473193129),(1219,12617900205),(1220,16979976365),(1222,2892119),(1223,3416445),(1224,1139544862318485692),(1225,846777896760860839),(1226,18136064257745605194104854),(1227,103366442475689),(1228,2028466291749516060052333485178886),(1229,14315123807345938333762),(1230,38690238400125353480118301),(1231,16980418748),(1232,14020088512500852293692),(1233,16174776493),(1234,626471413208682846405227020459),(1235,1139547611231617208),(1236,102816686686381),(1237,133606032556210),(1238,16309330098),(1239,139100771729562),(1240,103366643826827),(1243,102814740168794),(1245,132503769120943),(1246,16980418716),(1247,2028456387322249135360833805762570),(1248,1134986277444886544),(1249,1139547611231699122),(1250,4722848418613416149018),(1251,1094504467595583658),(1252,3383631),(1253,75264524642109965081100456),(1254,11812577437),(1255,131957033476281),(1256,3416411),(1257,2842967),(1259,113643749955257346237980728),(1261,16913465473),(1264,136351656714294),(1265,16980517037),(1266,1089997560506671187),(1267,15503745190),(1269,783706608773414958),(1270,136354877939814),(1271,9150639005139001606187),(1272,74962293209726508034556072),(1273,100617059377294),(1274,4722929496601989447742),(1275,16644964481),(1276,16711983288),(1277,878300895263449260),(1278,132505715417264),(1279,1121523315976298665),(1280,1094478076094898346),(1281,129206173802669),(1282,3383659),(1284,14564352151),(1285,1116994424628682904),(1286,287236849089221411937397956634),(1287,3383667),(1288,76171219020309195453202601),(1289,9298280542513911234761),(1291,15200693644016407478328),(1292,833264898989719638),(1293,68915671629080378624761991),(1294,2028404384168011861222355525255174),(1297,3088755),(1299,14020376746725965987948),(1300,9335169527061367193780),(1303,626472622208523650349258932401),(1305,13651153631026661179442),(1306,806214706070511642),(1307,101167351849095),(1309,132502963167313),(1311,6272586602632224104499),(1312,129207784136843),(1314,129207784038539),(1315,1139543212648317098),(1317,1139544862318485724),(1319,13651108582383788974135),(1320,1693423836756484184),(1321,139104060407989),(1322,103915594293390),(1323,96218677321870),(1324,11585073225236054728730),(1326,3416427),(1327,139100771729578),(1328,76471494575357100204474416),(1332,1044962122311188519),(1333,1134992874514653275),(1334,139104597278907),(1335,14020088508102268911676),(1337,13577366650333239574576),(1338,3449191),(1339,8412710712439907877058),(1340,508960090381549630),(1341,279805582297415733728296304662),(1342,113643749955257344492765209),(1343,102814672379947),(1344,549957784193497929607120731413282958934050),(1346,1121515066820534441),(1347,16174776465),(1348,1914089222441615402),(1349,11142603570144864419854),(1350,7158160953349493571718),(1351,136901480038566),(1353,16616688732438838669006218255830958086),(1354,6899911046516069187731),(1355,1116996073896181912),(1356,12685082797),(1358,136905573728361),(1359,1094477526070542490),(1360,12617965737),(1361,102815948423322),(1362,15385147573955359113276),(1363,1507501),(1364,1139547611231781084),(1365,85767678812187),(1366,101167352135827),(1367,73450877464594764864536748),(1368,133603012305043),(1369,136905573990569),(1370,1441849),(1371,1094498968359362743),(1372,14027415690),(1373,4612231017210124419128),(1374,4722803382616941117472),(1375,37783101309053561758679057),(1376,16711647415),(1377,4612122917624525439038),(1378,8928926755895965884507),(1379,1099011915513651410),(1380,1441853),(1381,100063276326966),(1382,132506990739625),(1383,12359895043470191689808),(1384,499761),(1385,13356005721448725102666),(1386,1121528813870252208),(1387,316941969755201819257287737366),(1388,297140974714950986839901093940),(1389,11585118260682304167978),(1390,134702725243050),(1391,12765709902292852490266),(1392,316941969902793790644325449754),(1393,136904768684201),(1394,1099011914909311159),(1395,1558304301117038618),(1396,1585329197751697440),(1397,15637807273),(1398,1540287703315832914),(1399,569521333742904006832356163752),(1400,15975159621249294188566),(1401,3394610782213591580686),(1402,4722645736836559159318),(1405,128104850071694),(1406,16617317566374386972368886743372480518),(1407,9150422813659485626426),(1408,9298240006267967250602),(1409,9298280541963685331113),(1410,28455206974),(1411,22482518078),(1412,10335993871),(1413,27808651554922487624187926),(1414,16980050077),(1415,1121529913046130869),(1416,1657386792527921249),(1417,1121523865061089449),(1418,2535600816102142132265419658395682),(1419,1035925232752582790),(1420,101166815174799),(1421,1044962122311205058),(1422,1139544858761240749),(1424,1040432681274720431),(1425,12655042948649544515664),(1426,316941969902780279295553617942),(1427,138555110088899),(1428,127008761127081),(1429,1121524962492252266),(1430,8412544060559849750675),(1431,466993),(1432,16711647385),(1433,824254399454986286),(1435,11437828036518419513382),(1436,69823878640316744065187990),(1437,12619077197077225750535),(1438,2028466291749552949036331521163270),(1439,247615514129584100224161562642),(1441,9297942706013082640430),(1442,2535581007851665260734022372622370),(1443,4612231017210392854588),(1444,1080965077316993168),(1447,16174768301),(1448,9187577554025263235241),(1449,128107668988056),(1450,1085496718383251629),(1451,10201538649),(1452,851281496925184150),(1453,16644243545),(1454,12617965721),(1455,1540145),(1457,1062978719844114637),(1458,9335174031210683621558),(1459,16979984541),(1461,851282596369686674),(1462,139100771664026),(1463,1094478076094898330),(1464,1089975025887764626),(1467,16443179189),(1468,4929066279031579836464804787617818),(1469,70729097265498520244568235),(1470,213862662848611),(1471,138555110105300),(1472,76171514204269010885206196),(1473,129205167038618),(1474,1094477526137757862),(1475,8707921672960839467182),(1476,136901815623856),(1478,1925349),(1479,6125867125761139547940346212507662),(1481,12987070831177098764368),(1482,1044962122311344322),(1483,9187505488733100589209),(1484,16711549081),(1485,16174940333),(1487,136904768684185),(1488,132506990731433),(1489,1085496714558021774),(1490,623997044361412269568255492265),(1493,8929070911221921120426),(1495,13208337187767973240879),(1498,15200693644017212915800),(1499,3039575),(1500,1121523315305160857),(1501,1058472918575866025),(1502,37783175096032607456649278),(1503,316946806048821128525536034833),(1504,12618090910408166268950),(1506,12282364073),(1507,227808473021303582470382632986),(1509,1612345298024849446),(1510,1139547609419415733),(1511,1135041812513890484),(1512,9298280542513306992820),(1513,38690090776633716852916249),(1514,9298280542513239851177),(1515,93695994050526330485137430),(1516,316950433269082905973854011442),(1517,13651153631026661310546),(1518,12282355881),(1519,1139547611231748280),(1520,316941969865886788396133883930),(1521,819754099772031030),(1522,133605831155925),(1523,127558852591715),(1524,1058449279075868826),(1525,1085463729074946190),(1526,14564352146),(1527,1085463728604979342),(1528,1630361895557619754),(1529,1121521114201645228),(1530,27506309415048039130251290),(1531,100065759191064),(1532,129207784259722),(1533,11812544665),(1534,11342651537),(1535,12617949337),(1536,12147990681),(1537,11611119761),(1538,810742502202212376),(1539,12349513885),(1540,851280396406726710),(1541,1049465169229701254),(1542,1121529913046163637),(1543,1040428282691272873),(1544,1135035757280059467),(1545,103366643761299),(1546,833266548055834670),(1547,101716369547318),(1548,837768498281513018),(1549,1058471268838637736),(1550,1103514961828012178),(1551,9150670557827942441133),(1552,114912589840528),(1553,6899906535768877908119),(1554,1053941280395296874),(1555,8966135548799832473746),(1556,1121515067156136117),(1558,8523413684433464967302),(1559,1053944573828915243),(1560,1040450824424702118),(1561,111829918476942290041921591),(1562,15369437304),(1564,1878064824006098994),(1565,4722645732437975711782),(1566,11437499272096421175334),(1568,132503702012077),(1569,11142112670088899641361),(1570,1103483076057931942),(1571,127008760782983),(1572,8412526040113757782044),(1574,100065759912075),(1575,873799495061913738),(1576,1035927976296177703),(1577,1121528813870399654),(1578,139104597409979),(1579,1504258906229702670),(1580,13577380161131920097297),(1581,79172421288017),(1582,1504264404458881038),(1583,106390195055573522660458525),(1584,1085496717980573866),(1586,1089968428347703312),(1588,7181434955),(1589,68915929865480813361356946),(1590,6862999537922155364410),(1591,102266795933759),(1592,129758144512204),(1593,102816149790859),(1594,1053925882802675799),(1595,1089954680358510679),(1596,139100570378413),(1597,102266795712559),(1598,1094503917571063974),(1599,1094503917638443174),(1600,102816753819818),(1601,16175112368),(1602,101716571013289),(1603,76473487157030168680571050),(1604,14832787602),(1605,103366643802251),(1607,1139539913509036205),(1608,842269349196808334),(1610,6420169582762187407393),(1611,16711606448),(1612,127555698098265),(1613,12987084341976047550481),(1614,1116976276981891161),(1615,16712081577),(1616,1914087023149891622),(1617,36574175471427282584936465),(1618,6863008546769201127487),(1619,6863008549519725232191),(1621,837755298839748666),(1622,12322888965331752443921),(1623,1139543212648366256),(1624,8486335539904828006570),(1625,111829881506892948957519927),(1626,282281160255261575416230772770),(1627,1504261105521393734),(1629,96217066496016),(1630,16711983256),(1631,136901748301977),(1632,1121521663957368967),(1633,1085467577835462710),(1634,614091105974070521880817033383),(1635,819754100107386934),(1636,73146948904731627220058258),(1637,7969822201690302128264),(1638,134702792351920),(1639,138548934877277),(1640,299616551934913580619765579808),(1641,9298276039463032750258),(1642,100067235774527),(1643,9335174031207529062573),(1644,1139547061408858299),(1645,1139547611231781052),(1646,70729023428980979902242951),(1648,103366643785882),(1649,1094498966211616915),(1652,233104854622267),(1653,68915413320611904489668742),(1654,7158129430351393734795),(1655,9150666051479267508390),(1656,136904701575337),(1657,8633783376859517468778),(1658,109412398870107956040917039),(1659,837769598330101899),(1660,12617900177),(1661,56826413437437686773571754),(1662,12617883793),(1663,4612194984013313998865),(1664,122408351372412926619615298),(1665,71636012991137276994363562),(1667,123315045737123898500644930),(1668,1044962122311278786),(1669,931007080798042347317307818040),(1670,1058442681200525451),(1671,127008760971407),(1673,940891558501511095802221305942),(1674,27717009467),(1675,4722875442959758114848),(1676,623997044324487282614945054891),(1677,1085466478122491990),(1678,86321931640974),(1679,133605830836370),(1680,1049465169229701263),(1681,63145347830456800377835441619514777626),(1682,16174776495),(1683,9298244509318241558704),(1684,1135035756072149085),(1685,833264898654019670),(1686,11437733509854981980215),(1687,70730683680984159992774825),(1689,9003105606937009897652),(1691,76169300342747799676485774),(1693,96217804775510),(1694,139100570435670),(1695,38690238350579709459562525),(1696,12765583798204147130397),(1697,136905506881717),(1698,1026919682966642856),(1699,16711590045),(1701,1139547611231649980),(1703,4722803382616941092896),(1704,16711647413),(1705,1049464069583937707),(1706,1139531664621772981),(1707,16980582581),(1708,1121499672852365398),(1709,13872496542763753201720),(1711,13356465085861937504303),(1714,132503030120464),(1716,108203104088588605979025455),(1717,2028404386284037923464322595741730),(1718,68725987057750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf063f983c10ea1 0x3f42bc83ed0115 0x320c1e0833f03f6 0x39c0fe801d16b6) (w 0x1e3c0a587b28783 0x3f4230ca7908bb 0xd441e083c3067e 0xa0c16082cf01ce)) (q (w 0x7f400e809116b6 0xc741ab4091807a 0x1162073c2d913f2 0x1fcc40487510612) (w 0x48c18942838582 0xa0c67e81ed03d2 0xa0e1ab8359059e 0xc0c602814b0f59))) (q (q (w 0xcbc195832d0607 0x39c5ad8283063b 0xf40fe801d0122 0x18fc64c808a8123) (w 0xd6c1da8243035a 0xf404882d5127e 0x9ca01ec1fd003a 0x134c255809185ea)) (q (w 0x20fc1d88b870a16 0x14b429787330bd6 0x156431c88410b46 0x263c560831701a6) (w 0x1e7c22684990d8e 0x74423877b1066 0x3f416c800903fa 0x1e7c0a5803d0872)))) (q (q (q (w 0x7421c80e70ef6 0x34e01e800903fa 0x20fa01cc43b0071 0x64c42084ab14de) (w 0x211c14381af0272 0x2a6463640e7862e 0x210c558803901ce 0x2d6c1ab83171342)) (q (w 0x11d440b86c7131e 0x743bd8835108e 0xf4004884503fa 0x12ac41f403981a6) (w 0xca403a863d1232 0x20d441988310eaa 0x2c5442040e78012 0xc5c0fd86030aea))) (q (q (w 0x210c0738cfd047a 0x16942d685af09c2 0x29f42ef8c190b46 0x23b401c82c1059e) (w 0x1b1c36489c9131e 0x211423a88170d8a 0x1f0c4178833106a 0x2d6c00488470ef6)) (q (w 0xf40fe801d01a6 0x334418488068073 0x1fcc3a8880908ea 0x3382073c2c101da) (w 0xdec1f341938246 0x95c44941af88d6 0x1e9c44b87cf1122 0x5dc43e4257912a))))) (q (q (q (q (w 0xfc25b82570776 0xedc05884b119de 0xabc08881af06c6 0x7b4500830f0626) (w 0x3f416780e70582 0x18fc36289531392 0x3f424c8b4f06b2 0xb3c0738cfd0326)) (q (w 0x740698b5b06ae 0xfe01c803d03fa 0x21c3638aa50df9 0x1d4407380fd102e) (w 0xcb419787f3180a 0xe401f83170656 0x7f400e80d316b6 0xb3c60c4039807a))) (q (q (w 0x306201fc35719fa 0x1d5401f833f0676 0x1dec0a5814f0f3e 0x16c03f8972807f) (w 0xdf41c083830ec6 0xac413287df028e 0x53c09182db0626 0xb3c60281710606)) (q (w 0x33f40c981e880b7 0xfc18e835700b6 0x240fe801d0072 0x137441e4039807a) (w 0x6840d68387071e 0x53c03a835b0cd6 0x1dec4198755089a 0xacc300403f8012)))) (q (q (q (w 0x279202dc8851106 0x2b5c1c384dd103e 0x2e1406a805b0406 0x6840d6863f057a) (w 0x1b1c4c7835b0486 0x2d6c07e81e90932 0xc5c01f838b065e 0xe416a8aa1127e)) (q (w 0x8c0fe801d007a 0x8f411f863e8047 0xf661a87de8073 0x3b201fc23d06a5) (w 0x270a03fc33f0676 0x141c22f40878fbe 0x34e5ef89a717ca 0x13c2073c16b0aa5))) (q (q (w 0x327464d41778a86 0x6be11483a51382 0x33aa01fc33f007d 0x95e01f83570676) (w 0x233a141c3f50ed5 0x2bba184c847037e 0x12616c89f90092 0xc7616a81671749)) (q (w 0x241a04fc341013d 0xca60068171000e 0x2721d2c8fd142d 0xd0434443c1963a) (w 0x10e62db83d48787 0xf0a21dc4e30749 0x11661a0854b0b96 0x1592236ccab1069)))))) (q (q (q (q (q (w 0x1cfc53c88fd0bee 0x251a241c3f309c6 0x594121848989fa 0x300419f8c24891b) (w 0x440ab8a8e8923 0x9260fb8248892f 0x127e0d582931711 0x27d2264c2411891)) (q (w 0x6b426b44cb8a5e 0x13d63d68c4889d3 0xd6c195832d0991 0x13264b687ad06ae) (w 0x142e3c7844d10fd 0x143e3a583fd0f65 0x20ca289cc7510f9 0x1e9228ac77b089a))) (q (q (w 0x2af229ac771089a 0x192c1ac446188c2 0xcfc4d14537847e 0x100e12084028a83) (w 0xc0217fc00905fd 0x2417e43018012 0x1536004892885fb 0x165a2a9c8a90d95)) (q (w 0xcfc0c945598be6 0x39e13f80e68327 0x24a22cc16b08b1 0x59c5ea4093817a) (w 0xeae28283aa8acb 0xc722c5c61d0f45 0x320c4f8431d84fe 0x165e0a5870a8b1b)))) (q (q (q (w 0x35aa2d4c009178d 0xb742aa45b182a6 0x16d61a7865c8aab 0x942080c2dd0201) (w 0x243a242518972 0x173630f88f88973 0x2efa2e8c009171d 0x54c54945d58c42)) (q (w 0x38e0b680e282a7 0x24422fac61b0ca1 0xb645c045f78012 0xe5e00483968bf3) (w 0x6f21f1c9f907c5 0x5b44ae41bd93f2 0x159e13f85668c47 0x31a215c0090855))) (q (q (w 0x320c1ae40c78012 0x18a60048bd686bb 0x15520f3c61b03cd 0x59c080455582ce) (w 0x18de30b89168203 0x188a31cc6190fdd 0x5a42b34623868e 0x18ee1a7894e8acf)) (q (w 0x19a231ec0f11519 0x1f7c15b464b83e2 0x194608c8be0856f 0x1dea2eac4e30ba9) (w 0x76a32bc755029e 0x9045e2465d83da 0xbfe31a82fe8cc7 0x227a124c24906b1))))) (q (q (q (q (w 0x10ac44f46658a5e 0x19ae1b685988857 0x1ee233acaff1065 0x11e43cf46778232) (w 0x3f45a3467d906a 0x1a0645288a3114e 0x1a26196832b0df9 0xf4003800d092d)) (q (w 0x174c195843502e2 0x10d60f982d913f2 0x125e0b381ad0bf1 0xa1c14983ab0bd5) (w 0xe3c44643ab85b2 0x162a2fcc4411782 0x12d465a468b8a5e 0x14bc67a8225125e))) (q (q (w 0xd640f682c6844b 0xb1e0fc83311402 0x20da25ac18b19dd 0x210441e87550baa) (w 0x112c41b45d58012 0xdac367468d9066 0x1a2c2a9436b83a6 0x115e22b8b448aa7)) (q (w 0x1fdc195832d0aed 0x62c4f381988aef 0x1436286858c8d17 0xd2a09ac5770269) (w 0x42409a823912fa 0xcec2a98c24826b 0xd5c10f82310456 0xcfc4c3434b86b6)))) (q (q (q (w 0x16942518bd88aa7 0x1a3e1fe89c08aef 0xd5217dc16705f5 0x1a6619f86918456) (w 0x2284215c42b106d 0xb5411881988d83 0x1b2e1678c068333 0x202426087df0b35)) (q (w 0x85a36ac3c30c16 0x112c36146438c86 0x228236ec7cd0ea2 0x1b9e469887f0896) (w 0x2112374c2d50dbd 0x8c41ad468d8d1a 0x87c11b85d48dd7 0x1bfe23b88948bab))) (q (q (w 0xd5c51782d5058d 0xb1e0fc833106b2 0x1b0645088dd0d81 0x1c2615c820d061d) (w 0x1c22385c1c70cd1 0x1f4686470f9016 0x10ce219859c80fb 0x56238cc47711e5)) (q (w 0x1c76189831104ca 0x4ac09481230e01 0x4ac09486fa8e03 0x1cce23b8ae88e4b) (w 0x1cee0e982650629 0xece08583b3020d 0x8d43a2c17d042d 0x1e8e2a38c1e8e9f))))))) (q (q (q (q (q (q (w 0x5de52381ef02ed 0x338a343c6870e39 0x6a4385471d8182 0xc52385c21b043a) (w 0x724006431583a2 0x13042b941c98d66 0x2d0c40647af897e 0x1f060d1835a8f7b)) (q (w 0x13e426b81a11605 0x4c61347cf9396 0x32c21b6c36f06da 0xc436f47d183de) (w 0x150c63847d992fa 0x1fbe33388b88fbb 0x23523f8c97d05dd 0x225a40bc61d0c2e))) (q (q (w 0x225a40fc8cf15ce 0x186446946778cee 0x2b4453748698c2e 0x46419085a89177) (w 0xbe453745a98776 0x1afc398851915ce 0x33a449088fd0de2 0xeec29786190012)) (q (w 0x22ee45d8a7285f3 0x23ae0048a3516f1 0x1b0a479c9c5113d 0x23e664f85411a8e) (w 0x23ae190811911d5 0x240e537895b15cd 0x241e1748a850061 0x228240bc81711b5)))) (q (q (q (w 0x8c401846658cca 0x24461f98890921b 0x202448bc2e70dd5 0x2b4a48ccc010aa6) (w 0x12fc01749278776 0xf12494c4bd02d2 0xbfc36843c58a86 0x1b461e0835885ff)) (q (w 0x24be361861f0ea1 0x227a4a6c243047e 0x1fdc0df89ef0c3e 0x187c443494f85e2) (w 0x2d4439a495b912a 0x10741a1899e92bb 0x205e4348816883b 0x21a63b2817b0ea5))) (q (q (w 0x259613181c70fbd 0x10ca244c1650911 0xc42213c385084e 0x1922219c31312ca) (w 0x199445346498302 0x2fcc0c282b88ccb 0x8c460c496584ce 0x25432688a692e7)) (q (w 0x98c11887de812b 0x267c0e98a5f0d9e 0x6a410a464d8662 0x21e4048086930f) (w 0xad40ad80250439 0x9fc46c402584ca 0x262e310861b11a2 0x171a4d9c50515c5))))) (q (q (q (q (w 0xdbc33545c785c6 0xf4196826c86df 0xf2335c355050e 0x8e400d49b584be) (w 0x38e11f80e29373 0x19de40f8677108d 0x315a40fc0270329 0xb8c36f49d580da)) (q (w 0x348410c49d985d2 0x18643f949dd842e 0x277e17482e30242 0x1f1419882e31755) (w 0xb8c0e387cc93cb 0x22143e2898513ca 0xb4c62285ec93cb 0x279e4a4849485a7))) (q (q (w 0x22e30f844b0115 0x27a617382e10df9 0x5c42149f186b6 0x2c543014a018012) (w 0x28560058cec940f 0x235a50bc1bf0971 0x18b24c5c61f1316 0x2d9c3da4a1f83ca)) (q (w 0x28961328a949443 0x7446488a570019 0x315c4c1840a9457 0x28b62d28a7c9307) (w 0x110a517c40f0545 0x25444bb82ad0a42 0xe3c26e889c8a43 0xa343064a31870e)))) (q (q (q (w 0x28e62e285ed146b 0x3600680070ca5 0x7bc33446539746 0x28f62f6828d1566) (w 0x1c4a521cc811755 0x1c4e309817b04a6 0xfaa524c4f906d1 0x2c6a526c4df070e)) (q (w 0x298e27c8a5b86d2 0x174441e85b51025 0x299620784428ba3 0x299e2a189250619) (w 0x148e29183cf18e1 0x135a475c47911d5 0x29c66778d0f15f6 0x86a116c1cb0459))) (q (q (w 0x18942214a838d66 0x2a4661c81ce951b 0x2a4e14982870b39 0xd524cbc2d5132d) (w 0xcac4a289970e1e 0xcbc67c470f82de 0x1b3c01a835a952b 0x1f3201ac1d30472)) (q (w 0x85c60784d316aa 0x1e0254cc1d31a36 0x2fec0194a9b97fe 0x2b462178000954b) (w 0x2b5e3c0814b10e9 0x91c3d2835b05ae 0x2b5a571c001073a 0x1f3456bc7a505ce)))))) (q (q (q (q (q (w 0x2a1c4be835b065e 0x2b8e571824700f6 0x6c3c0823715a1 0x2400080230296) (w 0x18641ce87a51066 0x2b8c43f83ff110a 0x3443d2439d90ea 0xb843c088750296)) (q (w 0x3461ce832b06ae 0xd641ad832f15ad 0x1ec06887cd0482 0x2a2458240d1873a) (w 0x1e9469d801c873b 0x1d6c43a814d0282 0x335c5d540d181a2 0x221417187cd1a8a))) (q (q (w 0x21e430e86191106 0x15ea0a0c1a90002 0xa3435b43ff89fa 0xcb411586ce8d6f) (w 0xb8c28e4a89838e 0xa601483988a3b 0x192467885a71505 0x212c54487cd0302)) (q (w 0xcb43e6439990f2 0x30c5f645a78656 0xe64219885d1a86 0x117a219c5a710f2) (w 0x2e540464649803a 0x76a568c5011096 0xc44187805f0866 0x3034255826302d6)))) (q (q (q (w 0x4195800102ce 0x10cc1cc80008867 0x1f340fd826095af 0x3da130c4ab15a2) (w 0x14bc30c80f791fa 0x17ac44285a315c7 0x140418b82e90662 0x98443e832d0f9a)) (q (w 0x10cc0008ad719aa 0x2b462558ad084c3 0x90443e8cff0eb5 0x33545688885043e) (w 0xba41cc8bdf06aa 0x98421980010a02 0x33fc03d875a95a3 0x33540008b5f15af))) (q (q (w 0x22142db86d095d3 0x9842ae887d15d2 0x1b462198ad10f9a 0x304c58085e30cd5) (w 0x734030802f061e 0x436884ab16ca 0x1f3413085d30aba 0x2212130c43315a2)) (q (w 0xe64130466b99fe 0x18e2130c0010866 0xe6643e887507e6 0xe6443a8d1316bd) (w 0x187400088fd0e62 0x5c43e82611106 0x21ccc001110a 0x27144394433802e))))) (q (q (q (q (w 0x25bc189846f0222 0x6a414787cd1a8a 0xcc41ac83570782 0x220c30e800110f2) (w 0xe64219887d04c2 0x218453643998aba 0x173444285a30fb6 0x745ad83f30e86)) (q (w 0x220c068887310ea 0x10a4061841a8da3 0x98c09c83110b42 0x12ac13086d0938b) (w 0x1b4666a80010732 0x1b44164801d0f01 0x98613088831032 0x7ec32d81f706d5))) (q (q (w 0x6042748c0e86d7 0x74c4e3836b0f9a 0xe6425589c504c2 0xe6a130c55d0002) (w 0x442581d30c9a 0x21454143998aba 0xd540e881a31286 0x21e442580010d9e)) (q (w 0x196e689887489d3 0x447e873109d2 0x413580170c32 0x334a274c8850462) (w 0x21f411884e90062 0x44e281650732 0x13a619883588733 0x8c41cc86d18002)))) (q (q (q (w 0x86440f82168733 0xe6454487cc903f 0xe66000884b138a 0x250e000884b1511) (w 0x2b46131832b061d 0x1f32574c00103a6 0x1cd457482311286 0x2de24a1c2610732)) (q (w 0x23bc088887308f2 0x212c0e986cf062e 0x13344858b0495d3 0x4943d24aef8c32) (w 0xf542c988ef15d2 0x186457784e31106 0x5cc250887b0aba 0x49639a81d3042e))) (q (q (w 0x212c092864d1109 0x59410b817f0346 0x1cd40e98943103e 0x5c13080010732) (w 0x66c43941258002 0x221447e86c501a2 0x335443a86211a7a 0x45c28f859a8337)) (q (w 0xa140e08c81051e 0x4198855d152e 0x18c418d82068733 0x1afc582846b1302) (w 0x11bc43989210c2a 0x1cdc2968a6d0222 0x6a46a281c1051e 0xe6452181b709d2)))))))) (q (q (q (q (q (q (q (w 0x335443c88830c3a 0xcc45af801d0336 0x290a18dc7fd0002 0xe660f681f719b6) (w 0xba417187cd06b2 0x66c00083310636 0x193649182a48637 0x1ff466a8b5f1875)) (q (w 0x248e18d88850c32 0x16d24a1c2e11a55 0x1ec10f875b00ea 0x290a574c7fd06b2) (w 0x2064574887b04c2 0x418d88850c32 0x248a574c19b1286 0xd62574cae9036e))) (q (q (w 0x21ec1308a431a8a 0xb841738ae902f6 0x66c3fe88791032 0x2d5c55d4ae98002) (w 0x2ba40cd82c115df 0x335443d82611102 0x21f2574c31b110a 0xb8c33481cd15ae)) (q (w 0x290c574888305d2 0x5ec43d826116be 0x1ff466a88791032 0x418d88850336) (w 0x1932491c92315af 0x335440c830f0496 0x221430c819b0582 0x6dc56b80010636)))) (q (q (q (w 0x2d5c21d464d9246 0x108422b49238c32 0x16c55d824f0bfe 0x21ec13088810566) (w 0x19c439882a51246 0x21243e5861511fa 0x18641608cd51032 0x65c18b831b110a)) (q (w 0xd442d380311106 0x193419689430f02 0x220202dc19b0002 0x5ec43d826115de) (w 0xc44a1888300b6 0x19341a8832d0b4e 0x1ff466a88190002 0xc6c442819b0582))) (q (q (w 0x66e16d800080b7 0x344439873310e9 0x92c0cd87a5049f 0x25ac4a88819054a) (w 0xd5a0cdc9211292 0x40fe82f10ce6 0x16c0cd82c106b6 0x27940a083568337)) (q (w 0x187444288830662 0x506000805b0c32 0x15fc0a080170335 0x3cc50c41418002) (w 0x66e1ab83591312 0x50402d81251101 0x1f346098162824b 0x2a2410b82310ce6))))) (q (q (q (q (w 0xbc442581d31236 0x5cc000805b03fa 0x87c3354125824a 0x33e41ac819b0eb6) (w 0x494219887d0aba 0x196a02dc05b0002 0x186421988fd0e62 0x21f402d8331110a)) (q (w 0x27202dc001024a 0x51a092c16b0b8a 0x8e427441418102 0x58e000805b10fe) (w 0x86c26c83a70051 0xa627e818107fe 0x21fc0cdc2390af5 0x169c367426180b6))) (q (q (w 0x212c000856f054b 0x98218dc05b10fe 0x21fa130c84b1a12 0x9821d3c05b0472) (w 0x14941d38c0f0636 0x251a130c00103a6 0x169a18dc5751a06 0x212c1d386cf181e)) (q (w 0x4a402c44218002 0x12244be87cc80b3 0x98421081c7074e 0x58c02d887f0002) (w 0x1434575894684c3 0x8e42e981d3038e 0x207c642835a8843 0x421084578472)))) (q (q (q (w 0x9840b1805b10fe 0x27642d383548843 0x21e40e981c71606 0x108444184570472) (w 0x58c02d887f0002 0xe9c152416384c2 0x12bc54c81671096 0x12c40e9805b10fe)) (q (w 0x33620b1c00102c6 0x12c4000854304fe 0x2402130c05b10fe 0x743c08b5b0592) (w 0x61c44182b30c2e 0x21fc0b18cd51032 0x98444284af00b6 0x147c5218356830f))) (q (q (w 0x1732152c0010962 0x30043c08b5b0592 0x34443a847f0f4a 0x1c4454d44218ba6) (w 0x34415988750842 0x220a210c3ed110a 0xa940c384211aa2 0x1f320c3c2611032)) (q (w 0x2eac0e6851f1742 0x12bc02d887f030e 0x3da0c3c0010962 0x14b444182b30c2e) (w 0xc5c2d38ba10aca 0x58c66a8001030e 0x2214257805b10fe 0x1d1c5ad40f784c2)))))) (q (q (q (q (q (w 0x61e3e2827f01ce 0x21d4130cd6d0489 0xa9644283ed01a2 0x15c42378a530f99) (w 0x21d40c382450486 0x21fc06882a501ce 0x29a443d418787da 0x21d40c38904854b)) (q (w 0x335402d80d10002 0x35920c3c3ed02c6 0x108610f820700ea 0x21fc523804f036e) (w 0x1ff407b8cd500b6 0x342c441445782c6 0x169c1aa82c105c6 0xacc51344898f9a))) (q (q (w 0x14140d8888306aa 0xace44284e10912 0x10842bc852d0af6 0x260447e87310e42) (w 0x40db81cd0c2a 0x260422b805b10fe 0x58c3fe8cd50c2a 0x15bc1594489830e)) (q (w 0x16d415242b38a5a 0xa961f583870412 0x87c15284f30499 0x14941db82b30af6) (w 0x115c2448c610a56 0x1c8439889810d46 0x447e86151242 0x335402d887f1032)))) (q (q (q (w 0x58c3fe818701ee 0x28cc2098872849b 0x6ec4e582551106 0x16d40ba817910f6) (w 0x1f3403a82750412 0x91c12184210eb6 0x212443b821f047e 0x220402d887f1032)) (q (w 0x1c5430a898101ee 0x58c3fe8cd512d6 0x7ec0f88baa81ef 0x15ec2bc82b302d6) (w 0x16c43f888501ee 0x1cc4390887d030e 0x58c66a824d11fa 0x25fc17740f78002))) (q (q (w 0x1f143a38a430362 0xcc4073827f0af6 0x11bc573887282f3 0x2b745b68a6d0222) (w 0x90c21087cd036e 0x407b80e702f2 0x21f40c3805b10fe 0x248435f86151302)) (q (w 0x58c3fe8cd5049a 0x327c2d38d5881ef 0x5e630b8883169e 0x320439b85430fd5) (w 0x58c1ab81878382 0x5e4442833101ce 0x3dc02d887f0002 0x2c02f8cc88377))))) (q (q (q (q (w 0x150c12181db06aa 0x6ec51487cd1756 0x221413f80e70662 0x40b180f702f2) (w 0x1b4207bc05b10fe 0x58e02d887f0486 0x1f320ddc24306b1 0x2d3c000416382c6)) (q (w 0x32220edc05b10fe 0x196536859d00ca 0x76c0b182630b7e 0x58e00080f70662) (w 0x2baa0edc3bb0739 0x16c43f85a70486 0x9361ac81f18002 0x271212ac17b1875))) (q (q (w 0x6dc12a887b0956 0x1f34131830f014e 0x3dc40c81fd047e 0x21fc0b1888502f2) (w 0x10cc0f8800100b6 0x26e412681ad043e 0x16c43f8433049a 0x169c55787cc83e3)) (q (w 0x16c43f8243047e 0x9361d3800101ee 0x95443d84ab005d 0x1f34131830f036e) (w 0x2064121823f0b4e 0x58c442817901ee 0x7c4000805b10fe 0xe9c3fe8cd5043e)))) (q (q (q (w 0x11d4122424d849a 0x15ec1f6826084ab 0x58c442817901a2 0x7c4000805b10fe) (w 0x21d440c834f049a 0x986299831a82f3 0x1644778c731255 0x74c10b8219004e)) (q (w 0x3dc0b181f104c2 0x93402d887f1096 0x600081790ffa 0x204a013c2e11375) (w 0x1a4a02cc009002e 0x1e6202dc4470892 0x6a46a240f7960e 0x34fa0b1c35906ae))) (q (q (w 0x295c0ca41798c36 0x2b3c3cc41f1843a 0xa962d289f4849b 0x2fe2159c9990879) (w 0x2a5400e431b8956 0x48414682ba873b 0xcb40be88b11016 0x21940c48686874f)) (q (w 0x6260c48725074e 0x7cc09043a7857a 0x6241468217190a 0x104e64583a703a2) (w 0x1ba2210c0850e15 0x1082219c1ff1512 0x22c41d3825b0312 0xe9e20982650df6))))))) (q (q (q (q (q (q (w 0xafa128c3c704a1 0xc520c4c189074e 0x3bc07886fb0e4a 0x20c01240ef8312) (w 0x219407782b5043a 0x74431e40258312 0x960c48865004a 0x27da077c9310a35)) (q (w 0x2eba0c4c9db01ce 0x94c25c43159216 0x2b0421a835a874f 0x8d460743c785b2) (w 0xa244b486ce8827 0x1ce2210c00f03a2 0x5f421944358066 0x4c544843502ce))) (q (q (w 0x4e3b18421002a 0x33ea00ac2cf0e1d 0x251411581c7065a 0x27cc51b80128843) (w 0x1084179823105aa 0x18cc3144013802a 0x115e06d84338882 0x90c37e4489889e)) (q (w 0xa3c37e44b9847e 0x13661ac83570352 0x14ce02781ad126d 0xc4c586873702c5) (w 0x319219cc1230672 0xa140b14571829e 0x3174453457586ae 0x56c01188528b4f)))) (q (q (q (w 0x214a2dacb3304ca 0x56c2da85cd8c42 0xc7402445b584ca 0x56c2da88651492) (w 0x3512024c26704ca 0x87410d845f150a 0xddc0a280eb0092 0x9940ad872f06e6)) (q (w 0x12615a82b104b6 0x29920adc44d0e91 0x24542b54265871e 0x1260788048856b) (w 0x1f7a078c50b1141 0x4ac158825b0076 0xcc4550403b8092 0xac44fc803b0716))) (q (q (w 0x12631080228077 0xac631f8c5b1141 0xc7616e850517a1 0xc7415e8b390379) (w 0x96c13387df05ba 0xb7c65e431d8076 0x325440042df93f2 0x221c517887486e7)) (q (w 0x288c519438b9146 0x221c43a840f145a 0x229445188a70f0a 0x1ef447a45b593b6) (w 0x16d40118c95101e 0x276c0c98b5b01fa 0x92c04d82c105b2 0x64e210801d04ce))))) (q (q (q (q (w 0x2b0407387c7058d 0x64e133832d0326 0xcc44cf8aa10fbd 0x155a163c19304b6) (w 0x229c43a888701fa 0x155e01188a51146 0xb1c4ed82670496 0x3222dac32f062e)) (q (w 0xdcc3cd880f0f7a 0x6c40888010eee 0xb1c133801d0b6a 0xca064c32f062e) (w 0x32411c874f1906 0x14bc2bb40c9860a 0x12d41cd88a9184a 0x1fcc37e8809007a))) (q (q (w 0x1d121b9c24b0fbe 0x99c01283730462 0x155c082402584b6 0xc1419780c9004a) (w 0x99c1258357062e 0x9616389db0326 0x22b4064c1d30a49 0x1c8450785890946)) (q (w 0x11544548c150bba 0x12fc26084d70046 0x1b0c3a88807180a 0xb543ef86fd1012) (w 0x9416082af05ae 0x96c133824b13b6 0xc72012c2c70326 0x96e2e982d9186a)))) (q (q (q (w 0x960c982c7004a 0x5600a817d026d 0x1bec4b0804913d5 0xcc413f89b10126) (w 0xaec3918015078e 0xb645478c351352 0x8a024c0250ba6 0x27ac38f81938c3e)) (q (w 0x1244d8809312c2 0x24e01287230576 0xcac09b81a106b5 0xae44d480150126) (w 0x1ca42654015804a 0x8342868c251162 0x5cc05d8a250e76 0x2b9437e88bd100e))) (q (q (w 0x5a40b784c3097a 0x1a6a049c8a91172 0x11fc049815703a2 0xae418b832f0f5a) (w 0x26a442c87230576 0x130c2608c55117a 0x187c01188051642 0x1c241aa40939172)) (q (w 0x187c01188050126 0x9400a88b91136 0x8e464140158092 0x165c54a87ac8127) (w 0x22c4651843b0026 0x305449c88a90126 0x8c22a8807117a 0x1e245728c550c3e)))))) (q (q (q (q (q (w 0x12fc26088b91136 0x12425e84c302da 0xb5416782d70582 0xd441874013802a) (w 0xb3c21084350cd2 0x64c60a415785aa 0xb5416786c30ea2 0xcb40b1830e8327)) (q (w 0x4c0ab819303a3 0x940248015059e 0x2c8434685d48027 0x13da00ac0090026) (w 0x262407040258c7e 0x265c30581f90b96 0x21843ed4157933e 0x5f416a81fe841b))) (q (q (w 0x24940ee42c78462 0xb54144821703fe 0x4da18ec23102fa 0x26f41a8c6df06a2) (w 0xd041a1833d063a 0x7fa0abc01302ae 0x5f416a82fb06de 0x181c19e83510462)) (q (w 0x30121b9c4c10682 0xb5c09082f301fe 0x4dc10f8239046e 0x14b426081f90dbe) (w 0x4c0ab8373132e 0xdcc18e41579312 0x7e43a84373882e 0x4c4c48373132e)))) (q (q (q (w 0x154c3a8415782ae 0x9621b9c6cb17ba 0x1bdc059841f0b06 0x2ce19084750ca2) (w 0x3ac1ab8b5912cd 0x4c5ad825985ae 0x317c05982fe878f 0xc844ed8297078e)) (q (w 0x21143db811911b6 0x8dc1ad40b38026 0x1e4c3b682d705ff 0x1edc059814b029a) (w 0x2ce0ab889506e6 0x8dc0408d3719f1 0x29e212cc25903d2 0x2e341a5437388aa))) (q (q (w 0x30145ae82d706a2 0x1b2c2a9847506e6 0x33a4004863117ba 0x48425a87f31832) (w 0x1b2c2a981351012 0xd2e3fb8bdd04b2 0x7fa1a8c3f309ed 0x5f416a82fb164e)) (q (w 0x2f4c602417d8462 0xd4445842d58012 0xb5416b81370126 0x30643f9800908ea) (w 0xb441ab409382fa 0x353a075c2cf01d6 0x2a4c44041918322 0x1b1c2038941018e))))) (q (q (q (q (w 0x1e9424c8ae10642 0x276c6038b571556 0x3ac16781570166 0x31c2258abc818f) (w 0xd2c04980eb0322 0x1fdc0ab89db0166 0x3f2063c0090026 0x24c16780c7180e)) (q (w 0x55c4ed80b30696 0x552063c0130fee 0x161c05480d9033a 0x28b42ec832515c2) (w 0x16944a0840f1782 0x23b43628a0f12f2 0x2a623a84990d92 0x12840b98bcb1079))) (q (q (w 0x97c68f82b91642 0x1dec02380a91086 0x3ac05088330f3e 0x1b144728c07165a) (w 0x9d40b7817d0932 0x2cc1a58093059e 0x211c23a883113b6 0x4c3fb8157018e)) (q (w 0x11c07581f4808f 0xd2c4ed8093018e 0x4c3fb81570166 0x24e009868c808f) (w 0x2102050c22b06b5 0xd6429b8317140e 0x177c2d685af09c2 0x1dec05082c114fa)))) (q (q (q (w 0x263c4768833085e 0x24c24c86c70d92 0x211c41787c308ea 0x55c059834b13b6) (w 0x4c3fb80470456 0x331404080248127 0x7bc0fd8a55042e 0x5b42a98359199e)) (q (w 0x240ab80b30456 0x55c1a580470126 0x9600987f70166 0x11e115818b0369) (w 0xb5c4488b5b0875 0x173c0ff858d0582 0x24e446884f0456 0x1cd4152892d1125))) (q (q (w 0x224466287a30a5a 0xb5c1578b5b0876 0x225c115816d0582 0x24c0508047111a) (w 0x5f441a8009008e 0x24e2a98258808f 0x55c05989db008d 0x276c49040478026)) (q (w 0xfcc46a40a982ae 0x3661f980f0818f 0x6ba0bec2d90141 0x24c4ed80fd1806) (w 0x28416b80a91292 0x940098157008e 0x20d2023c17d03fa 0x240fe8013004a))))))))) (q (q (q (q (q (q (q (q (w 0xe92023c17d008e 0x85c0c588e916ae 0x20dc004822b03de 0x5f44fb88a50026) (w 0xb5c16080471142 0x24e11583590142 0x188c2a8815d0959 0x2a64ed81890682)) (q (w 0xb0429b84e10749 0x2421780a116ae 0x2a44528013106e 0x11c429817d0126) (w 0x4d41ea40478456 0x1a02049c04703fa 0x24c4ed88eb0012 0x229c3d48b21110e))) (q (q (w 0xcec14382f50526 0xb3c41b8317067a 0x11c009831d0d86 0xc7436182cf06ae) (w 0x33a2049c013008e 0x2274452858b0c62 0xbd4149893507aa 0xd5c45388a1043e)) (q (w 0x7f40fc813506b6 0x14b444d8013106e 0xb1c36182cf0126 0x225a049c04710a6) (w 0x3ac3d38b5b0d42 0xf540598025002a 0xa1c17a8293126a 0xd6c1ab8259012a)))) (q (q (q (w 0xb3c0fc86cb026a 0x11c0fe801302de 0xb7c09b40158126 0x54023802585b2) (w 0x1fcc24186d28143 0x55c05984b50dba 0x306400488090142 0x4d409086210026)) (q (w 0x11c00a8bdd03fa 0x131c44f40158126 0x20dc1bc855b170e 0x8c125859308be) (w 0x2544aa85eb0b72 0x6840d68497062e 0x241c0188ac10212 0x5400e80130fee))) (q (q (w 0xb642e98c35026e 0x6844c38272808f 0x9fc1ad81010127 0x4c2e98c35026e) (w 0xd6a023c04705b2 0xb645a480a1847a 0x2a6023801502ca 0xb64054823f06b5)) (q (w 0x23ac1c54047808e 0x221c3d480090232 0x3f40118837114e 0x4c00a87f713b6) (w 0x268c1a0833f0153 0x8c08486c28167 0x42409b40eb93b6 0x1fdc0758b0d137a))))) (q (q (q (q (w 0x5405981930026 0x5cc51840b3808e 0xfa410480eb89c2 0x1d7c62d807518b2) (w 0xc1c054410991ba 0x42433186c31806 0x2c144c086a30c62 0x228400486151242)) (q (w 0x27dc011883710ea 0x4c00a87f70166 0x4260fc80b3808e 0x20da09ac2931581) (w 0x4de4f7894f0c3e 0x55e0d187370cd1 0x11340aec0db0881 0x71c4ec835482fb))) (q (q (w 0x242019c2190066 0x90411e8ac1136a 0x2a3c16c85d306b6 0x6262db83c08123) (w 0x1fca0c8c2cf0699 0x1db20c9c7510c2e 0xaf20dac75f0c3e 0x26aa01dca8f0076)) (q (w 0x2a7c0f781571012 0x2dbc14681a304ce 0x55e13382bb057e 0x321a014c2350051) (w 0x275457d41f582d6 0x966282857a83ff 0x97e0c182dd0075 0xd4a139c4c10c95)))) (q (q (q (w 0x1662157c24105ce 0x73463042b98b6e 0xb1e0078a14857f 0x132167c34f1239) (w 0x11e42d4404d8012 0xb561b580c885a3 0xc32048c0490121 0xba42b342d7933e)) (q (w 0xbee1b48d0885bf 0x61a006c1710019 0xb24244417182d6 0xc360f98398830f) (w 0x1a8218ec6190995 0x4ac51543258c36 0x151c4998bea8257 0x1b6c589434b8396))) (q (q (w 0x61416e82bd09b6 0x277c40b434d8a02 0xb5615f82d486a3 0x10ea16fc16505bd) (w 0x25941a643698c3a 0xdae3338a3c869b 0x345a152c6170549 0x20c09543998c42)) (q (w 0xb9c17080068257 0x1961988064878f 0x105e28c86ef0415 0x2a220fc1190f51) (w 0x2ca054c0b30d96 0x121a028c0a900a2 0x14405986cb0212 0x1dbc30b876c80a3)))))) (q (q (q (q (q (w 0xebe19e83ae8153 0x10861158a5506b1 0xade198899f056d 0x223c41f88eb0f61) (w 0x14416c8092885f 0x404028409382ce 0x9601280508203 0x7e401281010125)) (q (w 0xcf4092409386b6 0x14416c80928203 0x7e603a87688127 0x12455380930129) (w 0x142024c05105b2 0x23746214093992e 0x1ea401f84358ebe 0x2467488eb12e2))) (q (q (w 0x5941f180ab106e 0x8c45388a102d6 0x5cc0248109020a 0x6f2055c05105b2) (w 0xb642e9890f136a 0x25820dec10900a2 0x59c0c183e31562 0x14416c80ab037a)) (q (w 0x12408481050046 0x4240828023110e 0x14416c8c4f0092 0x124082802310a6) (w 0xb6462740ab8212 0x414011885300a2 0x420c1c1090092 0x174c61a825d154e)))) (q (q (q (w 0x2584556805105b2 0x2ac0c18185031e 0x14416c81050046 0x27ea055c1090092) (w 0x5405541838456 0x221c47587a8802b 0x14d2055c8a7106e 0x63e482840102f2)) (q (w 0x8440d082930391 0x174c61a83d5162e 0x64402341bd8006 0xb64560835b037a) (w 0x1420c8c01500a2 0x6ac02340918122 0x11a048c09100a2 0x1440488b8905ea))) (q (q (w 0x137c47d84b0808f 0x31ac4da82d30db6 0x11c34581990456 0x174c61a8a8f057a) (w 0x2c007805105b2 0x2f3a007c191002a 0x1be41c3849f11e2 0x1a8c27083e90bd6)) (q (w 0x10d403a865f0cc2 0x23743af8c5b0856 0x22840b9805105b2 0x8c41b8009114e) (w 0x644007818b020a 0x2ca023c0490212 0x14416c85eb026a 0x221c08c838a8123))))) (q (q (q (q (w 0x1ea40048b0f01fa 0x2c001818504ae 0xb642e98c35002a 0x1240118837008e) (w 0x4240c8818b020a 0x134c4b38051001e 0x61402382570122 0x30d400a800b0006)) (q (w 0x3c02882d90ba6 0x3e00981090322 0x90c01283ab1581 0x24c028800f047e) (w 0x4e2268742801f 0x113420084750f05 0x17200ac49d0936 0x334a011c3a10052))) (q (q (w 0xb54647831b19ee 0x8c02e84b50396 0x2ae429340258956 0x72c1a5822f0af2) (w 0x2c0410c40478a8e 0x354c2b94049948a 0xf4c2a285230af2 0x2460e5831a80a3)) (q (w 0x2fe2049c1cb103d 0xfcc12240498092 0x2a8c19681628167 0x304444b410582da) (w 0x227c33281da8213 0x169a09ac095110e 0x1f72084c8d50212 0x7ec554405180a2)))) (q (q (q (w 0x249c44f41859a96 0xf9c62e8c5a8317 0x66647183e68323 0x119a0d5c5bf0689) (w 0x11d4207895307ba 0x8464af88d8837b 0x2117cb97173d 0x36c3c54257801e)) (q (w 0x976576843f1046 0x96215ec06d07d5 0x2c3c0304259846a 0x255c52c42d38b76) (w 0x18ec3b242d587f6 0x89c31d42d98ea6 0x3c00b42f580ea 0xd2e1dd83e6868b))) (q (q (w 0x76a1d0c5b71565 0x60453841db837e 0xf4e12183fe8757 0xf560078343152d) (w 0xf8e164800f0f39 0xfea215c28f1469 0xfee2078bc113a6 0x9a655e82691209)) (q (w 0x1d6a21dc57f1425 0x11fc30d8abd089a 0x58a241c7490ebe 0xc46188831304c6) (w 0x121e0888763062e 0x90c5fd81e90905 0x2d3c188832b05e6 0x1d8c2438a6f0ed2))))))) (q (q (q (q (q (q (w 0x1d7c0888479025e 0x1dac207875a8907 0x1afc4c78ae70906 0x11e449081cf0fce) (w 0xf5e17183d68907 0x1da45a78c9f05e6 0x17cc24180a90c32 0x13e40544483868a)) (q (w 0x15ec29689dd133a 0x1b41a583ed0af2 0x1af411c894b0432 0x240c573801b0ed2) (w 0xc8408c81b7037e 0x120c3aa800905a2 0x11e41dd85f3001e 0x199c14680868153))) (q (q (w 0xb466a589a70742 0x72241c4ab0e39 0x83c0ec4487903e 0xb460c282d083b3) (w 0x12262a18b630fb9 0x125e0078b310ef1 0x7860f085b10bed 0x2b443ef89871309)) (q (w 0x10224fc5b700ca 0x11d404540418366 0xfd40a789048367 0x12d6312843e895b) (w 0x347c06180bf02ad 0x2ba05fc267156e 0xa22061c61f0c36 0x7741ae80031816)))) (q (q (q (w 0x8e4581881f03de 0x114453c41579376 0x6341fc428988f6 0x195446f43f9988e) (w 0x29e41448d07162a 0x1cc438182c507e6 0x23f439085d909da 0x12542b082a4898f)) (q (w 0x1e7a265c8fd0d8a 0x9f431684c9063e 0x1eac28785610bfe 0x674160855d0f2e) (w 0x15a413e8a1e8993 0x9dc54044db8bfe 0x136c297853b162a 0x13b46838d010992))) (q (q (w 0x1eac39f85d9033a 0x11ec2d287a10f2e 0x23f439887210e06 0x67630e896b0e2a) (w 0x9de00788df0f39 0x341c32784db0a76 0x1cc40ce84530916 0x1eac47e87030e42)) (q (w 0x169430e87a10f2e 0x1e7c18f8276833b 0x1eda13bc7970f56 0x2b420a431f9576) (w 0x9e43ce8a33054e 0x18e40f2862d001e 0x1c5436684a515c6 0x13bc30a896b0ce2))))) (q (q (q (q (w 0x23f439085db13ae 0x34044cd86d70d4a 0x112c229848b1a0e 0x11ec23e819d063e) (w 0x1e843cb87ab14d6 0x1edc2d285f30c3a 0x9e454040ad8f52 0x176c4eb84ef162a)) (q (w 0x67629d85a50c3a 0x9f413b82f1064d 0x1a4c3538683033a 0xa9438a853b0a72) (w 0x1e5c3d5896b168e 0x169418e861d0f42 0x114422988fd0e42 0x2b43d487b70c3a))) (q (q (w 0x23f42658bb4833b 0x18743d480ad033a 0x314a056c7b70b4a 0x7220cec3291012) (w 0xe7c44e41c99a86 0x9de0e58c1883cb 0xaa13cc98d0815 0x9dc4e3427d801e)) (q (w 0x31f429681810192 0x168c14583870bfa 0x263c56385a102fa 0x1b14363840712f2) (w 0x113406d84990406 0x12ac30980090296 0x2c048801084ef 0x2b1c2d08c270516)))) (q (q (q (w 0x51a048cb8d0956 0x14ac0ea82130646 0x119c23483b70222 0x12ac0c08091080e) (w 0x3a40f5814683ab 0x2c640a341eb810a 0x120c520812c8427 0x724346412d8956)) (q (w 0xc8c504843f0106 0x25dc096821301aa 0x75404886bb080e 0x2640f587c90302) (w 0x12ac00780090ef6 0x5c4098277171a 0x11d413e800f0012 0x36c1014091825e))) (q (q (w 0x2112096c14b089a 0x1d544d082371732 0x1ab40a68131131e 0x184c5e087191616) (w 0x103c096877b04fa 0x2423a800f1026 0x163c2508d0e8393 0x4445078213028e)) (q (w 0x53424c83710d8a 0x35415082ff0eaa 0x26413e86130392 0x204c207812d0ef6) (w 0x7260048475001e 0x1a341ab8c2912cd 0x1dec04c81c9088a 0x204c421840f025a)))))) (q (q (q (q (q (w 0x11d400785f30012 0x3c0488017025e 0x24400b883c8123 0x3c000800f0012) (w 0x2f045db8a328123 0x4b6207829f0532 0x1c8439581bd13cd 0x169409685dd0c6e)) (q (w 0x11d430988450d1a 0x2400788130002 0x6f62a98c18825b 0x210c0968d470aca) (w 0x7262f9827d0012 0x6f66a389ff0379 0x75660c80230755 0x754603828f0e79))) (q (q (w 0x12ac0de800f0aa6 0xd143cf883d0392 0x246048827d0012 0x25dc35c80df0885) (w 0x260c34f84470892 0x1d541fa81bd98ae 0x1f0c036808115e6 0x103c1c780091072)) (q (w 0xe3c0de8af28393 0x2e4c35c41bd881e 0x27244e886c508ce 0x2e4a0eac4750d3a) (w 0xee435c805b04f2 0x103c1c781d507ca 0x1124591840a80b7 0x1cc038862b00b6)))) (q (q (q (w 0x11d430983f5037a 0x1d5411b87d880b7 0x7240f881cb00b6 0x131423a827d025a) (w 0x20bc41c87c30122 0x400488131076 0x1c60528005001e 0x20410d87c10329)) (q (w 0x1ce002800f046e 0x1dec28a80db1649 0x1b62096c6130012 0x1b1425489c908c6) (w 0x184c24a86e1164a 0x1eec5fc41bd871e 0x350c5cc89671232 0x2640de84450d1a))) (q (q (w 0x1cc3aa83f5025a 0x2c05280711086 0x11d413e85110be6 0x20ec41787c3098a) (w 0x41c780091026 0x17c2038c091001e 0xa4c0f5810f0082 0xd5c3598d470522)) (q (w 0x20ec222868d1732 0x37402d81bc8083 0x4b404c8041164a 0x1444309808907ea) (w 0x20bc41c87c308ea 0x41c780091026 0x3c0388ca50122 0x25f460c404184fa))))) (q (q (q (q (w 0x1f410d896302fe 0x1043aa8237045a 0x3c0048071194a 0x106007801704fa) (w 0x1040048345106d 0x7bc2cf89dc8083 0x13842c0884106b2 0x329c1158041107e)) (q (w 0x9f400782e905c6 0x26441b851508ea 0x2f9c569405b8012 0xe1c362883d140a) (w 0xfcc5928495049a 0x145402d85371082 0x329c06d883708ea 0x26417180010ef6))) (q (q (w 0x3c409861305d2 0x24020883f0776 0x5ac34c896680b7 0x1c602d827d0be6) (w 0x1ce00786eb194d 0x2a410f8317157d 0x20fc17f835b06ae 0x1cc6a3879f0082)) (q (w 0x2413e805b00e2 0x1c40398d470cfa 0x1f602d827d0012 0x210411c8d271375) (w 0x9f400485f300fa 0x55a03ec05b0082 0x1d52044c00f09f2 0x87c11b8317157e)))) (q (q (q (w 0x351c33e835b06ae 0x224420807100e6 0x9f42f9805b00fa 0x24020883f1062) (w 0x19f41ba883680b7 0x1c344a48c070f3e 0x30643aa83f714e6 0x87c118822b046e)) (q (w 0x10441f827d06b6 0x8e41ad40718012 0x9f4038884100e7 0x25f436f40718012) (w 0x1f641d82390dda 0x9f402086ed0fe1 0x1c402d800f0132 0x1d5407f88368113))) (q (q (w 0x14bc044821f046e 0x282c3bd807d1082 0x16c42280710132 0x9f40078009107e) (w 0x3c00b80418082 0x1c606d800080b7 0xd6203ec23904c1 0x6c436f4089954a)) (q (w 0x320c1ad897d169e 0x17cc30d818e8123 0x186c12a40a980b6 0x4b617086de81ff) (w 0x1d0a0abc00f1401 0x224c440801d18ee 0x228c5b688d902ae 0x31dc256417f8252)))))))) (q (q (q (q (q (q (w 0x7260a587b4837b 0xd6400e832f0f22 0x12e413888a302fe 0xa141ab417f801e) (w 0x5fe0bf832b03ab 0x22d40bf83050ae9 0x2dc40ea827082ff 0x266434a41f1801e)) (q (w 0xef41dc83910712 0x31741f487911126 0x1fa4440801d07e6 0x228c00788291166) (w 0x1894094814700da 0x228c4c589210d46 0x5fc46881f1017a 0x55c059412982ae))) (q (q (w 0x224c16d8ac48167 0x234409488a30166 0x5fe6a881628167 0x235c46c8a5f0662) (w 0x22d4059861d0c32 0x228a059c8d10252 0x2cc0e4c2db0392 0x2ce00e87910252)) (q (w 0xcc44b784d914d9 0x2a1a0f8c46f0422 0x15b446b4203865e 0x7260e487908423) (w 0x11d446580b911b1 0xa0c24d834b08de 0xba410840b98e0e 0xd641ad81f10d12)))) (q (q (q (w 0x228c05c82470406 0x248435189490392 0x4a440681571126 0x228a059c0b3003a) (w 0x2ce05980b99316 0x16c40f083db15e9 0x18544c082070412 0xb040f082aa8253)) (q (w 0x87c1ac835b062e 0x4a630a86710252 0x2b640d682750df9 0x180c2d183cb0be2) (w 0xd5c18b81f303ce 0x111c46b8b9905d6 0x11142248c770896 0x73c3a18245131e))) (q (q (w 0x228c23a815710ce 0xf9c08e8afc8393 0x1c1449086a30252 0x266423984948253) (w 0xe44094807707c2 0x36c0be86950712 0x1fa400e879118ee 0x3c41488b310ce)) (q (w 0x55c49089490c4a 0x224c05c88a31102 0x2ce40680b31086 0x57205cc3f302f1) (w 0xf145334129889e 0x5e616b857882bb 0x7860b281a70c85 0xa420984fd0195))))) (q (q (q (q (w 0x32e2a987b48053 0x2cc0ab824508ee 0x228c1fa898b1126 0x2cc0a680ca83cf) (w 0xa2065c1e71146 0x5340e44029846a 0xcf419d88d90f6a 0x27a448b83570dfa)) (q (w 0x262c44088930166 0x1e42065c0cb1146 0x22040ab80cb037a 0x2362065c8a31316) (w 0x11d423b85711442 0x2cc0ab8a790732 0x31dc3c888a31126 0x68c37e41bd9102))) (q (q (w 0x8ec210897d06b6 0x32c3b5808117de 0x6f446881c98166 0x2cc040822d13e2) (w 0x2cc63280cb0ed6 0x11c453c41bd8196 0x129c36b86a7088e 0x87c10c81b717e2)) (q (w 0x1384588856b0a62 0x230c1c3838909aa 0x12c446580f7196e 0x1c0c4a586f1037a) (w 0x23441f988fd160a 0x32c3b580810392 0x224c44088a31316 0x2cc0ab88b310ce)))) (q (q (q (w 0x32e27c8d188167 0x13a0abc0810435 0x48c5f4404f82ba 0x15bc4ee415d8666) (w 0x4cc09889a0837b 0x11cc1f784948263 0x1e4c13f878e8267 0x186c3ca861f0c42)) (q (w 0x2b442df89a48393 0x8e4118822b056e 0xada0f3c33109d2 0xd6411c823101e6) (w 0x71c0fa40f38662 0x3ce00781e701e6 0x71e41386211039 0x2a5a0e4c1c90f09))) (q (q (w 0x3c1ab8359061a 0x720f3c16b0662 0x127a0f3c1e701e6 0x2745b280670a3e) (w 0x267c00785b719b6 0x19e13f81e70662 0xc3a04ec2e30529 0x7c6198899f02fe)) (q (w 0x267c00781631755 0xcc40f881d50662 0x1884443406780ce 0xbd445041d59122) (w 0x200444e881d0ebe 0xda444a41f18562 0x2cc517888d1122 0x29b4032811108de)))))) (q (q (q (q (q (w 0xa3c142873713ee 0xd5c54b82c102e2 0xcc40078001002e 0x1960338b5b01e6) (w 0x7d63c780db104d 0x80e3c280db1005 0xd6410f8c3b0035 0x8240b98cee8413)) (q (w 0x6a400b806513ee 0x197428f8171036e 0x1cdc02f835901e6 0x3c54b81c11902) (w 0x17e198835700ce 0x79c02f874706ad 0x1884617405f8662 0x1fdc09b827f005a))) (q (q (w 0x227c31080c2805b 0x20dc30d830880cb 0x1940df81fd005a 0x1b0c30d87f2805b) (w 0x9fc64f83d700cf 0x6a415b40c3969e 0xcc41ab83591902 0x4de5a780c313b6)) (q (w 0x4941ac81891755 0x4dc04a89f70662 0xb60db800f005a 0x4de44e861b118d) (w 0x5c6196832b00cd 0x35a20e0c0710559 0x20b20f3c2cf11ce 0x826007881d0c36)))) (q (q (q (w 0xcda108ca9d03cd 0x267c3ef42138986 0x90c11f8357050a 0x1f3c27286d2845b) (w 0xa1466188090326 0x7f400786130582 0x90c10f824b005a 0x64e1168357047e)) (q (w 0x2c32e422d812a 0x4945d58c1d046b 0x4960c4800f0782 0x6240928d5104dd) (w 0x64c0fe800f13ee 0x153c0bc4125845a 0x4941ac417986f2 0x20dc30f8844824b))) (q (q (w 0x20dc30d88468327 0x1cd45a88808845b 0x9bc06285b70572 0x254198834116d6) (w 0x316143800f13ee 0x14b43038d5f1a65 0x8ee198800f1742 0x8ec4f6817b0381)) (q (w 0x19ec33c86f112a2 0x90c5fd82fd0392 0x9bc49789e10326 0x184c198834104fe) (w 0xa1c18b824b001e 0x136584804c8383 0x276c246859f00cd 0x2f4060804c8477))))) (q (q (q (w 0x92c0078b6b045a 0x4dc0bd80c3062e 0x7044ed82090476 0x4941438065018a) (w 0x327c4ed404d805a 0xb3c5978c3c817b 0x19ec33c897112a2 0x3060bd825305fa)) (q (w 0x349a061c0710555 0xd6c0078d330bc6 0x131439a89db12fa 0x5c411680c10166) (w 0xb41048317017a 0x7cc0868066818b 0xb406080b3018a 0x1cd418b8209009a))) (q (q (w 0x2f40b8822d098a 0x13e435b823a818b 0x3164ed80c5026e 0x13e43e7851d0961) (w 0x35444ed410d801e 0x268c0334125818a 0x2f609280c5017a 0x2ca001c0031859)) (q (w 0x172430640c58b42 0x153c4978385067a 0x4964ba827f0aa2 0x706429861f10d9) (w 0xd5c4f182e1125d 0xcf4497423b84fe 0x9fc11d89e3049b 0x477))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491030),(1,8523413684433464967307),(3,1026919682631073927),(4,516155),(6,8412526041763293757582),(7,183),(8,1026919682631073939),(9,37782510941182860370116633),(10,871585955591930147659150131232),(11,12550848575),(13,11677450286),(14,1425561),(16,102266796621887),(17,8892389116449197031599),(18,74962366992199749779972264),(19,1085470876437438617),(20,1085496718316134569),(21,12215238719),(22,128651517878315),(23,8560329705972183711912),(24,16711549097),(25,75264044828578176767950990),(26,8892389114797782163631),(28,97318389686353),(29,1121499123901980838),(30,6789212565475876470904),(31,101166680875153),(32,102262970736703),(33,38689869442725882091987006),(34,139104060145845),(35,132506923163821),(36,9298240006267967234218),(37,6862999540671202861114),(38,128654873993263),(39,9335137998015148032176),(40,9335137998015148343476),(41,1094503917570801798),(42,129758143275051),(43,4722830402015614976022),(44,12214329398),(45,8389353535),(46,129204697268392),(47,2072763),(48,9187577560622870315190),(49,73450951463264431780536494),(50,15704531050),(51,1135006073687965825),(56,100059249319959),(57,16174743727),(61,12550774929),(62,76171219020335035184537775),(63,103915124400218),(67,76473745663674068514472104),(68,1026923531190263961),(69,4464548965584940433470),(70,1121523315976634537),(72,1085495615851724975),(73,71032878224385271357874344),(74,16913399937),(76,12416393279),(77,12550865069),(78,9187577530382676279444),(79,139104395657389),(80,12349448337),(81,9335174031757284933784),(83,8633923006042299809964),(84,47153715338172231360053280),(85,9298253490124116459616),(86,74959156763271189135605788),(87,1053910490579599466),(88,129206173704365),(89,1982578),(90,16980025497),(92,4612194978515755728925),(94,1135039612953042991),(95,133605830910135),(96,34760417613448189867057194),(97,93698465914230558230364185),(98,124258908258418),(99,1135039055814991953),(100,1062978719843836079),(101,76171514199766513923522731),(104,704545),(105,76473745663672969271255192),(108,1080947479962918993),(112,1094500065857601704),(113,9187564032779745771693),(115,139104463233197),(117,472930743271088167),(118,98967590600794),(119,4722848421910810181674),(120,131951596798041),(121,16980074671),(123,38689574294820702671994942),(126,16912711773),(127,4612122917624391122976),(128,1139547611030438069),(129,1139543212648358057),(130,102816418209946),(132,12323560080301177667598),(134,76171514199766513923563694),(138,8892357580805304238225),(139,1139544862251368629),(144,1080962878159519856),(146,626470506403781793327265153153),(147,623976789503702350425024282656),(148,12618117929805699014681),(149,1026923531458699403),(150,68915597806070888721088665),(152,114852565094406978030247963),(153,12987084341976249335885),(154,9298240005709486342186),(155,138553901195366),(156,133605830926517),(160,96217603424401),(161,1040455770549117063),(169,2028404386284037923462673126735878),(170,29922832695026112912244742),(171,96768768655505),(172,873792345753075846),(173,5608458770086332391440),(174,1058448728917401757),(175,14905419600110310195234),(176,873793445264703622),(177,125356943507627),(184,1135011022496923777),(187,76473450479738993235148974),(188,9335137981520191914160),(190,12618009843414642122777),(191,136904500019371),(193,107214464753839),(194,1139547611231649965),(195,36574249186331140179812377),(196,76473745663680669208248497),(197,109416420314362518786801755),(199,623968933515183341578662428704),(200,1504281447962853390),(201,136351925149754),(202,1035927981128999046),(204,199566729756686),(205,132506722107567),(206,75264524642111064458494120),(207,10335928343),(210,139103456174248),(213,1139544311152943261),(215,871585959133813122043715788832),(217,37783396411922196894187582),(218,136349106577424),(221,16174776489),(222,72846525437937515333279914),(224,16644595841),(226,1139544311555596466),(227,131953610203190),(228,10201604120),(231,27918336062),(232,1026923531458724013),(234,16107184218),(236,6862986027123474555018),(237,38689611206323246922686511),(238,1053944578930204810),(240,8634125667475641458857),(241,9335137971074227364009),(242,1035911484024758359),(243,284758551638698822890219233322),(244,702645114417979425),(245,837765748428578951),(248,72544035498902456233623639),(250,8855256894083166822423),(252,1080943082922696719),(255,100953902908782735174328400),(257,103372086485782395685101623),(260,16912490550),(262,134156727894237),(264,41377170732345492574115432407444611114),(265,134702188298408),(266,76473745663680668939780273),(274,34714767716475112885402438281566097306805923577890),(276,871584746666182607667114770464),(278,138550948405306),(279,9187523509178924023961),(282,1053939631262097555),(285,1139543208151425153),(290,4722803382616404246560),(292,8855504611858042912912),(294,9335169497920013926529),(295,193521630494749),(296,307042983687451524422865059874),(299,86),(300,1121528812326477993),(301,9298280512273448853676),(302,103371643899063401802555474),(303,1121499123834757255),(306,12618090917005437362198),(308,47153420203777850687864864),(310,837769598330101906),(312,1089971177462849682),(313,130304208887976),(318,1425471),(319,16980582641),(324,4612231016111216959550),(333,4612194978517702344766),(337,4722780864068645797914),(340,2535600817311215543840439949131810),(343,103365435662481),(344,16107307089),(345,465522895143708307142464802077541291606022),(346,4722875446807511941168),(347,1139513522142937256),(348,1139547611231699154),(350,183628039012422),(351,1085496717980688557),(355,96768768565387),(357,2332704912893443004169322554933273),(358,297135834677144667480610062360),(359,11142297321521979711530),(360,1139547611231650008),(361,1121529913650462901),(362,2332704912893258541233834354253850),(364,4665404862538723675837768451358734),(365,12550815901),(367,136905372483753),(370,1121529912375025817),(377,810742502202146832),(379,13355929156955450859567),(380,4612194984015327617083),(381,127558852821201),(382,1414163272303001642),(384,1414163272302936090),(385,54408008319310178454085665),(387,16979959953),(389,18136064262251954405949466),(390,76473745411448850015985837),(392,1094500066394595482),(394,15680200893645053157423),(397,1094503917570834570),(402,4612122915973915475997),(404,1026919682631073959),(410,9335079425928473149594),(412,139103523266717),(418,1531967),(422,75264598429064819509657769),(424,1135039059909247105),(430,623997044324478254521815269548),(436,4464621029226359275576),(437,1121530462130905259),(438,133603750527158),(439,16376553667),(441,4464621025928092827673),(445,79170877382671),(453,8928800645210459062298),(454,6789163013234248917025),(457,103365703581712),(458,1540294300922478614),(459,7708172398800220013494626989596701),(460,508960090112901152),(461,9298240006267967209642),(462,102814874542225),(464,1139547611231617193),(466,4722911475605067776056),(467,4722884429266077171738),(469,9150666051479267565737),(470,163354646046384696539016463816118745096239),(471,139104530170037),(473,55616786497414924738887814),(474,9297843639464321851425),(480,9335151511563211866289),(481,139104597401773),(482,1139543212648112304),(483,1026922431410020487),(486,16711491729),(489,132506654998697),(490,1139547057247461528),(491,16711639221),(495,5111761477283572313529880416862241),(497,702628066148712473),(508,9150666051479267565703),(509,284754017687192385712879280150),(511,1085494517749383337),(512,1134990677303369817),(513,98967925956720),(518,11142112670088899674129),(523,267427389981714202635886968846),(524,465561775529117575924051373723523234676770),(525,14228807826),(526,1139532215182966941),(527,702614324535320603),(528,11745468558),(531,73450656252294015177212082),(532,133605831123122),(533,139102986379445),(534,1121530462466408600),(535,73450877455570519622393962),(537,284752808613717738307371589654),(538,747768377314694175175133749286),(539,871584749912845593437014818848),(540,76473745663680668939780263),(541,9298280541962477576307),(555,284752808613717738307371589657),(556,1139547061408850093),(558,8855139800492855271457),(560,594258372572334214981888966718),(562,12550840473),(566,102265051127866),(576,1666456664415027250),(579,8486322025807008301209),(580,1139543212648317149),(582,1135039612953878697),(584,8633927499195157258346),(587,136901814566936),(598,4722803380416172728337),(599,16242229475),(600,16242262243),(602,1932092624492707862),(611,11693407059938073197408824780746603723605143904290),(629,950361788171845811),(632,8707921672960638042284),(633,132506722107537),(634,810742502202245148),(644,299615645461891783584133873686),(645,1080947480969617497),(646,623996742093032377854448730280),(649,128653061865561),(650,837753100084912186),(654,136905507012789),(656,8539466439743022005193428015923222),(660,14295900304),(665,1139543212648169641),(666,702645111263797276),(667,16175136941),(670,623996742166823858302160109778),(671,1504258906229702730),(672,16174653597),(678,11142315338119512449038),(681,11745468573),(682,9335174016363987919017),(684,85770296369245),(689,13208332681419566800943),(690,1135044011537260713),(698,125356943499435),(702,1085495067505197165),(710,9150670557827942449320),(712,34760233285634986286137366),(714,9187573052623585460403),(719,1121528813870096557),(725,213862125977699),(729,13724936101522781667380),(737,1139547610761625781),(739,136903694917813),(742,13087285361),(744,6125867125761287662362824324538382),(762,4612208489316584243260),(764,12618608837559453409302),(765,2535585960821264766730413611040816),(770,1139544312226742453),(778,28992077886),(786,3514711),(787,14315123789751604543522),(788,11437499272096421175318),(791,819734300642893839),(794,3547451),(796,4612194984014522073136),(800,102816216883354),(801,8633913992795529773222),(802,14564303000),(803,1121530463808970936),(804,119311240331438),(807,113652604392412726822567977),(809,596758131740044746872449204366),(811,6862873421734660751393),(814,1053939631262097546),(818,1135039063197065312),(819,16711983320),(820,1026919682631098536),(824,3547447),(826,1116994972370542650),(827,104581381609623151082176604),(831,70126220951324129169359015),(834,8412526040113757782109),(839,9297807593624872656977),(840,103366442475693),(842,12618009843415447429145),(843,136903694426229),(849,3514703),(851,14942313105852063088706),(852,16979828793),(853,139104597278893),(855,15369650290),(856,37783101309053563100954672),(857,1026919682966675598),(859,136904768463029),(860,247615514018863101733507317766),(863,3514715),(864,594281947880402488686642200623),(865,98967590600800),(873,1035926881885814886),(874,76473561196237180246589608),(878,1116991675178483801),(879,8412526042313250930856),(883,136355548889177),(886,1053944579802652841),(888,3481963),(895,1116958684795871261),(896,102814740168732),(898,247615514129579596624601300998),(905,21436154476303134535663187721095340074),(906,3449203),(915,16174743697),(918,1053922586415644778),(922,15705358563),(923,102816753819802),(926,9003105606937009922230),(928,8633913992245169840270),(929,4612122917624927993888),(954,684627416971264024),(959,1507377),(983,16175112400),(992,11812544679),(994,139100771778736),(1000,69520208330367038190379181),(1002,810740300225708078),(1005,134156727894228),(1009,4722780864068108927002),(1011,4722848418613416312894),(1015,15369699448),(1017,1135006073687965820),(1019,12483674158),(1021,1135043461781430389),(1028,124806650757288),(1039,8486322025807343861928),(1067,38690090862199362336251929),(1070,1121529911972421813),(1076,8486322008206566809616),(1092,1139543212648267957),(1117,114861530230040104836759632),(1134,783705507583754289),(1136,1504264404458881094),(1141,8965694149300729634845),(1144,1094503917638443206),(1145,70726883246334824235384858),(1147,1121528814205984944),(1148,136905372180576),(1150,27717009470),(1151,38690090731581227435180057),(1152,4722911482202137542712),(1154,4722803380417380991008),(1155,16711876777),(1156,12987016787981636935697),(1157,3481959),(1158,16711540905),(1160,131947905630289),(1161,3023183),(1163,11745435801),(1164,124806315090073),(1167,1080949679992873053),(1168,28723642430),(1172,127008962429102),(1175,1116991675178483841),(1181,1139547611231568050),(1182,1139543212648317130),(1183,12349415569),(1186,102816686661805),(1188,3514721),(1189,3481935),(1190,1117025210820075649),(1192,3449143),(1196,3416379),(1197,16644055130),(1198,9187577555674530676905),(1203,1135009373028253852),(1205,28186771518),(1206,12550865053),(1207,16980345005),(1208,3481903),(1209,6862999540671404408890),(1210,16980418780),(1211,3449175),(1212,3383639),(1213,9335151511563212128460),(1214,1482928),(1216,3547439),(1220,16979976365),(1223,3416445),(1224,1139544862318485692),(1225,846777896760860839),(1226,18136064257745605194104854),(1228,2028466291749516060052333485178886),(1229,14315123807345938333762),(1231,16980418748),(1235,1139547611231617208),(1238,16309330098),(1239,139100771729562),(1241,136905372663977),(1243,102814740168794),(1246,16980418716),(1247,2028456387322249135360833805762570),(1248,1134986277444886544),(1249,1139547611231699122),(1250,133605830910133),(1251,1094504467595583658),(1254,11812577437),(1255,131957033476281),(1256,3416411),(1260,9187505471139035340972),(1261,16913465473),(1264,136351656714294),(1265,16980517037),(1270,136354877939814),(1275,16644964481),(1276,16711983288),(1278,132505715417264),(1281,129206173802669),(1284,14564352151),(1285,1116994424628682904),(1286,287236849089221411937397956634),(1288,76171219020309195453202601),(1289,9298280542513911234761),(1291,4722848400468722704410),(1293,68915671629080378624761991),(1294,2028404384168011861222355525255174),(1303,38689869393186286123597850),(1308,1139547609688113333),(1309,132502963167313),(1311,6272586602632224104499),(1314,129207784038539),(1315,1139543212648317098),(1317,1139544862318485724),(1318,12323465497007857680398),(1319,13651108582383788974135),(1320,1693423836756484184),(1325,127558852821192),(1326,3416427),(1327,139100771729578),(1328,76471494575357100204474416),(1329,1121528813870399688),(1335,14020088508102268911676),(1336,9150666051479267565734),(1337,13577366650333239574576),(1338,3449191),(1339,8412710712439907877058),(1340,508960090381549630),(1341,279805582297415733728296304662),(1343,102814672379947),(1345,1026919682832384142),(1347,16174776465),(1348,106665178685613),(1349,11142603570144864419854),(1350,1932092074401251350),(1352,4722888963653842223154),(1353,133604757184693),(1354,102816082534545),(1355,1116996073896181912),(1361,102815948423322),(1368,133603012305043),(1369,136905573990569),(1370,1441849),(1373,4612231017210124419128),(1374,4722803382616941117472),(1377,4612122917624525439038),(1379,1099011915513651410),(1380,1441853),(1381,100063276326966),(1382,132506990739625),(1384,133603213615274),(1386,1121528813870252208),(1389,11585118260682304167978),(1391,12765709902292852490266),(1397,15637807273),(1400,15975159621249294188566),(1402,4722645736836559159318),(1408,9298240006267967250602),(1409,9298280541963685331113),(1410,28455206974),(1411,22482518078),(1414,16980050077),(1416,1657386792527921249),(1417,1121523865061089449),(1426,316941969902780279295553617942),(1427,138555110088899),(1428,127008761127081),(1429,1121524962492252266),(1435,11437828036518419513382),(1437,12619077197077225750535),(1438,2028466291749552949036331521163270),(1439,247615514129584100224161562642),(1442,2535581007851665260734022372622370),(1447,16174768301),(1449,128107668988056),(1450,1085496718383251629),(1453,16644243545),(1458,9335174031210683621558),(1467,16443179189),(1469,70729097265498520244568235),(1470,213862662848611),(1471,138555110105300),(1473,129205167038618),(1474,1094477526137757862),(1475,8707921672960839467182),(1478,1925349),(1483,9187505488733100589209),(1484,16711549081),(1485,16174940333),(1488,132506990731433),(1493,8929070911221921120426),(1500,1121523315305160857),(1501,1058472918575866025),(1502,37783175096032607456649278),(1504,12618090910408166268950),(1510,1139547609419415733),(1517,13651153631026661310546),(1519,1139547611231748280),(1521,819754099772031030),(1530,27506309415048039130251290),(1531,100065759191064),(1533,11812544665),(1534,11342651537),(1536,12147990681),(1537,11611119761),(1538,810742502202212376),(1539,12349513885),(1540,851280396406726710),(1547,101716369547318),(1548,837768498281513018),(1549,1058471268838637736),(1552,114912589840528),(1553,6899906535768877908119),(1554,1053941280395296874),(1555,8966135548799832473746),(1560,1040450824424702118),(1561,111829918476942290041921591),(1565,4722645732437975711782),(1566,11437499272096421175334),(1568,132503702012077),(1574,100065759912075),(1575,873799495061913738),(1576,1035927976296177703),(1579,1504258906229702670),(1580,13577380161131920097297),(1581,79172421288017),(1584,1085496717980573866),(1588,7181434955),(1591,102266795933759),(1592,129758144512204),(1596,139100570378413),(1597,102266795712559),(1599,1094503917638443174),(1601,16175112368),(1607,1139539913509036205),(1612,127555698098265),(1615,16712081577),(1616,1914087023149891622),(1619,6863008549519725232191),(1622,12322888965331752443921),(1623,1139543212648366256),(1625,111829881506892948957519927),(1629,96217066496016),(1630,16711983256),(1631,136901748301977),(1632,1121521663957368967),(1633,1085467577835462710),(1635,819754100107386934),(1637,7969822201690302128264),(1638,134702792351920),(1645,1139547611231781052),(1646,70729023428980979902242951),(1655,9150666051479267508390),(1656,136904701575337),(1657,8633783376859517468778),(1660,12617900177),(1662,12617883793),(1663,4612194984013313998865),(1664,122408351372412926619615298),(1674,27717009467),(1678,86321931640974),(1679,133605830836370),(1681,63145347830456800377835441619514777626),(1682,16174776495),(1683,9298244509318241558704),(1684,1135035756072149085),(1686,11437733509854981980215),(1687,70730683680984159992774825),(1696,12765583798204147130397),(1697,136905506881717),(1698,1026919682966642856),(1699,16711590045),(1701,1139547611231649980),(1706,1139531664621772981),(1707,16980582581),(1709,13872496542763753201720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2126c3410499 0x82c32f86a318ae 0xfb408a81b500ea 0x27840bd81c10c26) (w 0x1342148579001e 0x27b439a824302d2 0x2f413f802d1742 0x3c06089e084ab)) (q (w 0x98412a80b284c3 0x64c18b8ba113da 0x9fc01681bb0662 0x181c1ac4255817a) (w 0x954121804d0b36 0x9862628735017a 0x9fc137c3bb12b5 0xe1c3e084dc84ef))) (q (q (w 0x1bcc351827707ca 0x181c2cd84a10a2e 0x14b4032804d005a 0xffc1f684fd04aa) (w 0x9fc13089ed0486 0x66428c4261817a 0x9840dd419984de 0x1bc417b895a84c3)) (q (w 0x64c12982fd0cf6 0x9fc4f083170662 0x98405981bb001e 0x19401682550a5a) (w 0xfb40cc41bb817a 0x2f413f8065005a 0x5ec13784168333 0x194016861313da)))) (q (q (q (w 0x2f413f800f13c2 0x145c250802e84ab 0x87c103865914ba 0x7f430984fb0af6) (w 0x6ec0078065005a 0x2932130c2550332 0x105c37981730d46 0x256c30983bb0a32)) (q (w 0x194016857f0962 0x95612a80bd04fe 0xe14497823f02f1 0x9340e08429038a) (w 0x109c09241c584fe 0x81c10f857902f2 0x128428b86f51302 0x1ebc12a80b3038a))) (q (q (w 0xb4309819904c2 0x9340e08065009a 0x49605e827f0376 0x1d41ac82470369) (w 0x8fc022892e82f3 0x14b413f824d008b 0x6ec1268179024a 0x24ba0ccc0bd04fe)) (q (w 0x934073860b199a 0x282a0e2c57f04fe 0x1814497809f0476 0x14b40cc81c50166) (w 0x6ec1268179024a 0x27e05e827f001e 0x2f608983191439 0x20da089cb7b14bd))))) (q (q (q (q (w 0x1ea2092c8410c42 0x2ca0bcc7b30c42 0x54c17e41998312 0x12842c280c48377) (w 0x188436140c5880e 0x8f412081218242 0x7140188120838b 0xb042d18210838b)) (q (w 0xd8c2af83ad0e26 0x12dc52e851b0a2e 0xb3c25181e70cb2 0x188446041e78ba6) (w 0x19fc26b4207913a 0x8ee04f83c08423 0x84411d85e306ad 0x3c09281e7040e))) (q (q (w 0x12c4059821f005a 0x134089809f0312 0x71c032835903fa 0x71a089c09f001e) (w 0x22a211dc09f001e 0x89c05981e71252 0x22c441d87631386 0x7f400784bd115a)) (q (w 0xcc404f804d005a 0x21a113c23b0226 0x21e4e185b712ba 0x55212ac5cd10c9) (w 0xb0c00c80d700de 0xab410585890442 0x5cc2d18205187a 0x184c28084d70bd6)))) (q (q (q (w 0xba40cb8253005a 0x88416182508033 0x79c1d6851b0a2e 0x1da400c82070946) (w 0xb43f288af10c6 0x65c03285d3013e 0x79c00c820680df 0x1bc31088dd0ebe)) (q (w 0x19404f802d03fa 0x79c10f8bfa8033 0x19404f802d040e 0x140422d8a5a80cb) (w 0x640e48065011a 0x25c437889510e2a 0x94c17e867b0cf2 0x2cc25881250242))) (q (q (w 0x1340168227010e 0xd0418b85f3013e 0x8ec0898331067a 0xd0404f81c48033) (w 0x6600c8113067a 0x6600c809f13ed 0x252016c5bf022d 0xb5200cc09f0032)) (q (w 0x12d2026c1190642 0x284c1c24065880e 0x1be13f8d430b8e 0x29da043c2e30241) (w 0x182c30683b10a92 0xb8c19e85c50bd6 0x27e49d80b2811b 0x2dda06bc3150cd9)))))) (q (q (q (q (q (w 0x186c443411385c6 0x186c4384155912e 0x2e1c1aa41c590a6 0x8fc2a38c41095e) (w 0x1bc1c280670b72 0x140c27c85e30a0a 0x9fc0e2801903fa 0x8fc5aa406f8986)) (q (w 0xba4171806683cf 0x1bc0f385ef040b 0x19a037c27f0032 0x79c1ae82430226) (w 0x6403785e50bc2 0x2dda037c27f038a 0x9fc033827f040a 0xf3c50183548227))) (q (q (w 0x8fc0f380e30bc6 0x141456640e386fe 0x1bc2a280e30226 0x1be13f81c50032) (w 0x9fc03782050bd5 0x274218864881c7 0x92c129822d02e2 0x2f0435a8671055a)) (q (w 0x4dc0bd81fd0c26 0x82403782050c8e 0x9fc28280670a06 0x2bc2033c0e3088a) (w 0x13342ce86e50496 0x18432484a1084a 0x640fe800f0c26 0x814323813702f6)))) (q (q (q (w 0x138413f820900de 0x55204ec0e30a06 0x9fc04e80b300ce 0x1922033c00f0002) (w 0x7f4071850306fe 0x406d81c8813b 0x3c033809d172e 0x12fc13f81c50412)) (q (w 0x9fc10285ed01c6 0x7bc630406780de 0x19c11f801906aa 0x4351853e813b) (w 0x27425084cd0dc6 0xd540f78527076e 0xfb40f384e1001e 0x23dc09b817b0af2))) (q (q (w 0x640338547047e 0x30a04ec27f0412 0x128426686e50ce2 0x30f2061c00f0c26) (w 0x3c03080b301ae 0x30c15f822d00de 0x4dc0bd82eb0392 0x8fc47b81e709c2)) (q (w 0x19c00c82090a8e 0x404e82c104fe 0xba40434061801e 0x17bc0d6812080cf) (w 0x1be0338095179a 0xedc1ac81ed0a4d 0x30cc38b86bf08ce 0x2cc23781d5081e))))) (q (q (q (q (w 0x152c2d185b70c1e 0x640e383410786 0x17c092800f0002 0x852043c061012a) (w 0x65c166409d96ca 0x12ec14081510372 0x2834060812101b6 0xc5c19e89950616)) (q (w 0x2c340bc83570232 0x94c00085d302f6 0x21c033809d0166 0x25402f81250032) (w 0x3060078061038e 0x6b42c884a10421 0x2340e4812101b6 0x24a4037801d088a))) (q (q (w 0x2cc12980c1040e 0x9540e381fd013a 0x49400780010032 0x21c033809500be) (w 0x19c0ea835b00c2 0x13a030c061010e 0x9342a1899f008a 0x276c00c89f70206)) (q (w 0x11ac4ad404580c2 0x19644d789d10222 0x90c167821309e2 0x2644237821f047e) (w 0x7f44cf860f009e 0x27b42a1800f13c2 0xedc52381b7008a 0x1844ed89f7127a)))) (q (q (q (w 0xcc40bb406f8032 0x27dc00c81fd00de 0x1eda037c06113b6 0x21e03087a90c3e) (w 0x464180805508d5 0x17c0c9846f12b6 0x1afc3728635062e 0x2b3427084cd0dc6)) (q (w 0x27dc00c8543034a 0x128400789e102f6 0x21c02289ed00de 0x15603089db0686) (w 0x308403a8a8b0a4d 0x292c2de8115036a 0x1334372898100aa 0x14cc56683c509c2))) (q (q (w 0x70430981a50486 0x27dc00c89db0a86 0x1844f089ed02f6 0x12bc25e84a1001e) (w 0x253202ac04500de 0x12bc02a804f0c0a 0x150c022806f097a 0x6403089f713b6)) (q (w 0x64692801a8033 0x19a022c9f70c26 0xd5c022805584fe 0x184c00c801b1312) (w 0x1141a08054808b 0x78c4fb405586b6 0x6c1ad8055125e 0xcf41a086130032))))))) (q (q (q (q (q (q (w 0x48202ac0450662 0x6c02a82390462 0xcf41a086130032 0xefc28d4045808a) (w 0x24469340558386 0x1144ed406186b2 0x1be11c809480cf 0x11430980190036)) (q (w 0x2360228094810f 0x327c4ec859f103d 0x19c007835b06b2 0x6c04680871906) (w 0x2762043c6130032 0x19c1ad835903de 0x6c11c8c83010e 0xd42033c6130032))) (q (q (w 0x19c1ac835b03de 0x6c0378087008a 0x6602286130032 0x1160078cc70c5d) (w 0x31c202bc01900ad 0x106c1fc837f0ade 0x347c6138c7f0b2a 0x12ac0028143031a)) (q (w 0x1260e58048800b 0x271415f84fd01c1 0x6841ff40678956 0x8c4175803c80df) (w 0x60c544403d8ba6 0xe32043c16d0112 0xc44070832f05d2 0x1afc56f8111020a)))) (q (q (q (w 0x1e543c189210776 0x99c00b82630f1a 0x22600c801d197a 0x1ec2308c9f01c1) (w 0x98c0f487b90ab2 0x6465e8267002e 0x48c1978310811b 0x113400e8cbd011a)) (q (w 0x226044814b01a2 0x1acc21080310651 0x53c3ba408d9506 0x2340958cbb010a) (w 0x21c01e4085997a 0x22413580851732 0x245c070403d84c6 0xf44d6846503a2))) (q (q (w 0x8dc0188032810b 0x21416d81e90102 0x382019c03d135a 0x1ec053832b079a) (w 0x744d682db03d2 0xf7a019c03d0066 0x327c48383cd088a 0xbe43c1403d8032)) (q (w 0x113428984010a16 0xac447e86c5092a 0x300c2a08657076a 0x3446a3803d01c2) (w 0x74007802b197a 0x1cd2042c0190066 0x168c22e873d0b3e 0xc5c217860114de))))) (q (q (q (q (w 0x1cc435f86770032 0x3f401988fd1242 0x3c67e80a10032 0x2d4c6a1408983d2) (w 0x2461a48a930d6e 0x2cac24988bb0801 0x2a1c1ab846108ba 0x1c0c39880890122)) (q (w 0x2140f480fd11fa 0x74019800f0056 0xf407040858032 0xf665e8d470aa6) (w 0x7a4044809119f1 0xf60198085007a 0x31bc020c041108d 0x3c01e80898012))) (q (q (w 0x3f424a403d8066 0x1b146a18d47088a 0x27e447e80e10562 0xbac48b822b0472) (w 0x21401980891732 0x24600c800f007a 0xf404882371731 0x151c258403d810a)) (q (w 0x5fa042ca6311ee 0x64490409183de 0x28600c82b4812b 0x2b1a053cb3f07cd) (w 0x45a060c53d0b82 0x67c57a40c3851e 0x241d382530222 0x741ea40d78032)))) (q (q (q (w 0x11406b80b30312 0xd6416081fd0186 0x30e0368b0d0686 0x35e076823d06f5) (w 0x306403a82410ea9 0x2a5a071c3310682 0x3c0fe8105803a 0x8d4138411381c6)) (q (w 0x33f402541159756 0x12e07180750eaa 0x6a415b830d0225 0x3c071804b06ae) (w 0x38e00781048097 0x3f447981e9031d 0x48c07182eb0562 0xd3c0fe83110222))) (q (q (w 0x3c5d5801906ae 0x2d3c03a82f281c7 0x11e43f140e381c6 0xc4c3808111020b) (w 0x1c3f98c250776 0x351406b80e319fa 0x38e00c8045069e 0x444091810509e9)) (q (w 0x641dd88bd02da 0x74626865c820b 0x35c08281470626 0x3c0fe80e3115a) (w 0x38e022834f00da 0x11e435883f30d85 0x38c18b832f09ea 0x1fcc6128403043e)))))) (q (q (q (q (q (w 0x41612080d7047a 0x35c08281db1831 0x30942978045069e 0x8f412087f30806) (w 0x1d4179805d0032 0x38a06bc2f10096 0x35c19682f10096 0x35e03a88688097)) (q (w 0x7dc00789c7166e 0xcb4187824b047a 0xd3c4b5895103da 0x59402540e38032) (w 0x2f43a5404b82d6 0xac4539876f0186 0x5d40a981bb142e 0x6fc38186351876))) (q (q (w 0x12c3aa88fd0c2a 0x1d343b087570ece 0x87c03a807700f2 0x8f411f81f903be) (w 0x640b58045069e 0x2f64e380b28097 0x12c0b580e30089 0x1d540a98b368187)) (q (w 0xad44a884e70186 0x7cc0ef821f12d6 0x1dc1a7823f03f2 0x1143ab876100f2) (w 0x1d9400780d702d6 0x7dc02581ed138e 0xac400c823d00ea 0x17ea061c23d047e)))) (q (q (q (w 0x2b6c0dd86270b56 0x94c0ba817b0402 0x641a786150c6a 0x1c400e874881af) (w 0x1d340fe80d7055a 0x254412987570ec2 0x1c600c834f12d6 0x1d2407d80f90c51)) (q (w 0x11bc1e8822f048a 0x183c22c852714c2 0xad427080710ede 0x25ac4a882b10ebe) (w 0x30c0598bab0eaa 0x1d403b80790eb2 0x77c0b6821f001e 0x7e40f981ed03ee))) (q (q (w 0x5ac022834f047e 0x640258511047a 0x12e25582d2808b 0x20b440e847f14f1) (w 0x2ca038c8270f3a 0x16fc05940758b76 0x1e62cc80b280ef 0x2ca061c59d0165)) (q (w 0x15fc25840d78956 0x3e600c849c81c7 0x2ca082c0190931 0x642ee41138b6e) (w 0x48600c8568822f 0x1252092c0190c05 0x16e4059412b8032 0x50e2bf84ae826f))))) (q (q (q (q (w 0x2bd20a8c0191579 0x6447f41538032 0x5c600c8b2482ab 0x23f20bac8f10165) (w 0x6448041778032 0x60e00c861482f3 0x73a0c4c01912d5 0x64582418d8032)) (q (w 0x64e00c87e6831f 0x215a0cfcab10165 0x641cb41b58032 0x6ee3ed80b28373) (w 0x3452021c0190085 0x6448241c18032 0x71600c8c588387 0x1fea0e3c0190489))) (q (q (w 0x2e1405941c98afe 0x73e66d80b28397 0x15920eacb270165 0x2f7c05941db8afe) (w 0x7b642e80b283cf 0x348a0fccc270165 0x352c05942018032 0x81e4d380b2840b)) (q (w 0x2ca031c0630165 0x64528420996ca 0x84e00c82288417 0x2ca10ac019086d) (w 0x4e405942218e7a 0x38607080b28273 0x2ca113c57f08b1 0x15fc0734229958e)))) (q (q (q (w 0x6be00c81ae81cf 0x2ca069c0d30165 0x641d2422d8872 0x8d600c8460845f) (w 0xa8a11dc6d50165 0xdb405942458032 0x2cc00c88ea849b 0x9561a680b284a3)) (q (w 0x1742130c019145d 0xae405942638032 0x9ae1b780b284cf 0x2ca137cd430165) (w 0xc6c0594271938a 0x9e663f80b284ef 0x3ba140c51d0165 0x2a4c05940ef8032))) (q (q (w 0x3de00c80f68507 0x2ca00ac0190029 0x641c5420d841a 0x2ac05942858afe) (w 0x6454840ab8032 0xa2e4d680b2850f 0x9a20c2c1850165 0xebc05942698032)) (q (w 0x6ae0d580b2852b 0x2ca14cc2d30165 0xe840594025804a 0xa8656880b2853f) (w 0x2ca151c01911e5 0x6426342a585a2 0xad600c84ac854f 0x2ca05fc0bf0165)))))))) (q (q (q (q (q (q (q (w 0x64583405380a6 0x6600c8132856f 0x2ca099c57f0405 0x274059402d805a) (w 0x80e17280b2813b 0x2ca002c0050165 0xcc059406780ce 0xf601e80b28067)) (q (w 0x2ca042c57f0109 0x15fc08a40c18182 0x12e02580b2822b 0x21d41c78ca1031d) (w 0x4bc0dc80aa8167 0x263c4e88959106e 0x229c443805b031a 0x3f415140ab8f52))) (q (q (w 0x221c02d88a68373 0xb0e37f88a48573 0x2842030c23900c1 0x16c41642cd82ca) (w 0x5dc39842cf9036 0xc84100830085a3 0x71a100c11908f2 0xfcc05042d387ea)) (q (w 0x6c02d87fe85ab 0x10441a405b9022 0x35043db40418012 0xe6441b42d7914a) (w 0xe6440e42e59082 0x26245f142f5904e 0xbe608c826085ef 0x206a17fc14b0649)))) (q (q (q (w 0x204a182c79d08ee 0xc1440d82f900be 0x207400080590f3a 0x2e641238070860b) (w 0xc943bc814d0ea6 0x1e74222881d05fe 0x1c602c8305105a 0x11fc09882611035)) (q (w 0x1cc43ce8445064a 0x164182882d02ee 0x2074038882b0002 0x4c64bb818880e3) (w 0x30241ac42ff9782 0x8cc0ab4305879a 0x52c40e41578302 0xdcc41542338f3a))) (q (q (w 0x2a1c66388271a8e 0x1d4c3ce834306b2 0x11bc02c814f0296 0x331a184c779103a) (w 0x305c1ad8357067a 0x53440e430b860e 0xc241858753061b 0xb9c17b801c861f)) (q (w 0x1e741848b0d1802 0x8cc3bc42f7861e 0x355466342338616 0xbdc1a18b0d06b2) (w 0x25bc60b42338466 0x53c40e43098ef2 0x8cc3a982f70612 0xc343ce42f7961a))))) (q (q (q (q (w 0x8ce119875305ee 0x2044be84210019 0x3600e8bfd046e 0x1de40a687531042) (w 0xbde3ce881d0296 0x2f8a184c6c50255 0xbdc6008553122e 0x92c061430b803a)) (q (w 0xc3606b820c8187 0x894247822314e5 0x13b41548825024a 0x1c0c39886f104f2) (w 0x63c55d822f02f2 0x208c0ab87f502ee 0x16440a87bf06d2 0xc5c4158b5b105a))) (q (q (w 0xd6c0d881a30582 0xcbc4098c09032e 0x1d4c6638305152e 0xc2c3bc881d029e) (w 0x1e20cbc23305ee 0x123439a825d080e 0xfb40d9841880f3 0x1e413c857b1046)) (q (w 0x1a8c31285a30b5a 0x20543df809502f2 0x2d6c000882d00b2 0x8cc0d182c11056) (w 0xd6c0d88197104e 0x331c1828a971812 0x207417b814f0ea6 0xb0455d830b0ef2)))) (q (q (q (w 0xc141ad8b5b1056 0x20740a78753198e 0xbdc119882d00b2 0xd6203cc30b0ef2) (w 0x65e03c82f70676 0x8cc41680590535 0xbdc03c8d4716b6 0x53c3a98247104e)) (q (w 0x20740cb830b0ef2 0x242c0c740799036 0x68e2078192832f 0x2252111c40f050d) (w 0x25640c6422585ae 0xb5e20f88868553 0xc1644382a38546 0x20f2027c239009d))) (q (q (w 0x43a185c00901e6 0x30c201bc3c7006e 0x32cc3bd410f8752 0x29140ec430f8f06) (w 0x12841e0852b0786 0x119c1878147076e 0x1c5408880d50b46 0x9840a982870d7e)) (q (w 0x1e0c20780950312 0x94c0078bf706b2 0xc4616081d98ef6 0x22c4c0808f0a99) (w 0xa3c4c8878d0306 0x30143c987490036 0x278c13f82470472 0x2fdc10f81a90622)))))) (q (q (q (q (q (w 0x2c341ac877b0466 0x1e1419c800f0686 0x94c41a408f8f12 0x1d72147c15305fe) (w 0x25241ca8bc11212 0x195c41b43118c4a 0x3c004802b19f2 0x18a42268836862b)) (q (w 0x60c33886a9051e 0x17c11980db062a 0x344047800f0686 0x53c3b1408f88de) (w 0xfea18cc89b0f12 0x46406d82cb01f6 0xa3e06d828e81f7 0x34402f80fb0ea9))) (q (q (w 0xb2e0a4800f0466 0xd5c18dc2c102a5 0x3c119831d867a 0x18a41208ab4863f) (w 0x1ad418f86710606 0x1e7c5e0800904a6 0x34402f853501b6 0x3c119814b0f4e)) (q (w 0xd6a18fc08f060e 0x1b0a18dc2410636 0x24129831b063a 0x34402f80db106e) (w 0xc7c183800f0466 0x3c5fb82f88467 0x34402f877b0f06 0x23c23782330ee2)))) (q (q (q (w 0x1e140a487a88467 0x8cc0a4c1e90ebe 0x53427a408f811e 0x5343aa423385e6) (w 0x5343b342f38f3e 0xcf4361431b8f62 0x30e2d180c2863b 0xc5218fc3f50385)) (q (w 0x22458683430132 0xaa417e4321802e 0x94c0a2821d036e 0x1114149836a828b) (w 0x1b14095808d02fe 0x5c044408d82ee 0x23607e808d043b 0x232154c2b90269))) (q (q (w 0x745cc8667041e 0x4ac0f48445001e 0x5dc36280fd038e 0x244334408d8562) (w 0xdf425f8a5a8123 0x2ac044808c841f 0x3411a408d801e 0xdac22280ab011a)) (q (w 0xa4c04480fd0c8e 0xb8c1eb8d47067a 0x226007809102fe 0x9a44bb81331039) (w 0x212046c0010312 0x76c0ce843b047e 0x6761a782ce810b 0xae60078b5b0119))))) (q (q (q (q (w 0x1d243c183f50151 0x4046844d0802 0x1c542408520811b 0x36c0888189147e) (w 0x20743c28285081e 0x76c044808d110e 0x3c00082b9197a 0x306a044c14901fa)) (q (w 0x6d2046c1db07ae 0x23445280a98b4a 0x64c41b889f00f6 0x229c3c2840f01f6) (w 0x444d88870f52 0x3c17b808901fa 0x5dc1f6830881f7 0x25f4505830307a6))) (q (q (w 0x29e422e824706b6 0x52607e800f16b6 0x1adc22e84e105a9 0x25f41ab821f048e) (w 0xbe43c141b585c6 0x29e422685350a2a 0x33f403d859f08ba 0x5240ed81b50606)) (q (w 0x3f4007800101f6 0x3640a840fb8112 0x306c6934149838e 0x32f40ed84f90b3e) (w 0x2d6c0a841b592fa 0x5245438247036a 0x3ee07d808901fa 0x20da046c07b0119)))) (q (q (q (w 0x2a4452808d009a 0x1e142078193113e 0x221c40e87a9114e 0x404480fb1136) (w 0x3092044c0fd001e 0x21c02e80ed0346 0xb4a043c91708ca 0x221c3d3875d029a)) (q (w 0x2094026883e811b 0x103c0d188cf0f62 0x38c107800d011a 0x3f4044801d010e) (w 0x1360078001043a 0x1cc11c80470259 0x2e2023cb8d003a 0x211c3cf884105e6))) (q (q (w 0xa1c222869681f7 0x1ee41298a79015a 0x103c17c879d0f66 0x53405c40ad801e) (w 0x224444b87a70eba 0x11c05580fb015a 0x21c0268b8d001a 0x3f4044801d122e)) (q (w 0x11e007821d0002 0x3b43f98bbd1849 0x154c48b805d0d86 0x3c10e801d1802) (w 0x2a46a388cc809b 0x64c412878d184a 0x226007840f08ea 0x33e422682b50eb9))))))) (q (q (q (q (q (q (w 0x4044807f0f06 0x2d6c17f4089801e 0x1e1436180db1a8e 0x3c0008887103a) (w 0x100406d82fe8153 0x22441688970f2a 0x22600780010152 0x2240ed848d0755)) (q (w 0x4026821d01c6 0x2260238553001e 0x1e5446d8187108d 0x195c17240a9905a) (w 0x1e417a40ad906e 0x1e1414d87828173 0x2e4219845703ea 0x13741c380a9015a))) (q (q (w 0x2d6c1ad82c10362 0x55c01481810462 0x13410e81db1776 0x2240078001008e) (w 0x1e540d987928053 0x2242054c7850f06 0x19bc31283111782 0x2e405480db0c52)) (q (w 0x2d6c16082b1015a 0x301c0ae82370472 0xa402e897d1a8e 0x13410e85530112) (w 0xa60078001008e 0x225c44a82c91575 0xa1a044c0db05fe 0xbfc2d28abb053a)))) (q (q (q (w 0x1e0c3ca8793081e 0x49c40e40a98ef2 0x2a404480791036 0x20b2044c00116b6) (w 0x1e440d881d0026 0x3b415a83928027 0x417f888700fe 0x3ac21a407f801e)) (q (w 0x316c46e80a10886 0x1b0c450840f1806 0x11142268085110e 0x24a400980db00fe) (w 0x60c4c0818912ee 0x13404481db1a8e 0x4023802900b6 0x1e32009c00f043a))) (q (q (w 0x64c1db83590162 0x103c23a8ac3067e 0x1e143c18795180a 0x2240ed8d470026) (w 0x410e8047009a 0x11bc0ec4013801e 0xba4602849712de 0x2c346a382c105d6)) (q (w 0x17c00780010686 0x5243c2402984fe 0x25bc00e846f011e 0x1a1417c40479312) (w 0x1fe27a80ed1832 0x84400e84a1061d 0xc428080710462 0x1fa038c00f19e2))))) (q (q (q (q (w 0x26f402380711aae 0x4c02f827f0052 0x3c00081890e2a 0x1dec23b82f88053) (w 0x11e3b887850f06 0x2d448b898900fd 0x11e4de8047003a 0x246411c832914e1)) (q (w 0x267c1ea801d0aa6 0x23c08240718686 0x10ac3c28b5b08de 0xd640d480711802) (w 0xa40238343161a 0x3c00081770d8a 0x9a2014c01300be 0x326405c813303d2))) (q (q (w 0x1fc49f8243035a 0xd6c5868341137a 0x6244bb805f06ae 0x2e2038c00f0002) (w 0x36c3144085851e 0x38a044c81d106e 0x9fc1778b290206 0xb04044844d010a)) (q (w 0x3d4009805f00e2 0x40c489510052 0x23c0a84071801e 0x10ac0448b5b08de) (w 0xcf41ab82c105c6 0x3d40c4895100e2 0x17c00780010052 0x11bc10940298026)))) (q (q (q (w 0xcf42158237062a 0x20dc007802b12fa 0xb2c10a40718012 0x78c0ab879f08da) (w 0x26240388c1907aa 0x25e436280f50056 0x31bc20780590d2a 0x2441b800f0002)) (q (w 0x166009805f0052 0x16417182e91831 0xac4c4800900be 0x166009800f0052) (w 0xd5c1ad833d12e5 0x1643bd40719312 0x2401580710132 0x3c009805f0052))) (q (q (w 0x37406f86b88027 0x16638a81888053 0x1d7a038c3f3038d 0x9f400d408582b6) (w 0x2861688a6e8113 0x15cc64182470809 0x130425f838106fa 0xa2c27586ae8153)) (q (w 0xd0c24240ad82de 0xe0c1c0899f12ea 0x17408a80328163 0xb6c54a8359152e) (w 0x5a40b78303065e 0xce058800f02da 0x7412780870375 0x130c25e839d0f5a)))))) (q (q (q (q (q (w 0x2c43f984750706 0x3760b7816d02d2 0x54422284550fdd 0x1b1406e87890066) (w 0x2c43f9847502ee 0xce0b7816d02d2 0xff465f86dd0255 0xcc3b183190466)) (q (w 0x2c43f9847500e2 0x1b140b7816d02d2 0xbac4fc403382ee 0x22c4019888a80e3) (w 0x1c465e4033868a 0x12cc1538aba80e3 0x1fcc41088550fae 0x5a40b7816d194e))) (q (q (w 0x2c403881c91172 0x22c40078033015a 0x175c5a28b1081bb 0x208442a87d7058a) (w 0x5b465387f30512 0x1c84327816902de 0x72441d81c10e06 0x3c01980ad0162)) (q (w 0x37422988b107e6 0x135a06ec0711172 0x356c61e88a902e6 0x60c390867101ba) (w 0x1c445c81c90382 0xcc41d8ca7015a 0x5a425e816f1162 0x3c41084bf02da)))) (q (q (q (w 0xce44d80a90162 0x2112038ca8d0129 0x154c36f40a9844a 0xcc1c240ad8066) (w 0x4601980108163 0x2e5a003c033000d 0xcc66040dd8066 0x3ae01986de81c7)) (q (w 0x286a081c0330d65 0xcc19a41058066 0x38601980e0822b 0xd2093c0330ca5) (w 0xcc0b140358066 0x4ce0198a82825b 0x1420a4c03303a1 0xcc2ba40518066))) (q (q (w 0x56e019817e82af 0x302033c03300cd 0xcc00640c18066 0x13e019804e801b) (w 0x24201bc033006d 0xcc03f40918066 0x18d410088868067 0x5dc0c186bf0e62)) (q (w 0x1ea4004889f012a 0x60c4c0840c80ff 0x91c00d875f037e 0x2444f821f0472) (w 0x2b24180415d906e 0x227c09781bf05ae 0x240c186350036 0xd0c16686c28037))))) (q (q (q (q (w 0xd642a0897d06b6 0x3aa00dc01b0f52 0x15044be835b0dda 0x25f403f87d4825f) (w 0x4bc376801b03fa 0x6e0ae88370036 0x9fc58180cb0329 0x6c1ad407f801e)) (q (w 0x31a40c8401b82ba 0x1a8c0368081025f 0x20dc004889f012a 0x86c696814682bb) (w 0x6244a8881d02ba 0x7720b1c8370012 0x5a616382190842 0xb40b6ccff114d))) (q (q (w 0x1b0c3a08173187a 0x8dc11589510ebe 0x5a40c4821f0462 0x20dc00d80091142) (w 0x5a6007881d113e 0x3cc09181b9110d 0x5be088800f002e 0x5a40aec15d1141)) (q (w 0x5720b4c16f0036 0x1a8c097415d8036 0x3cc03080951142 0x1b4040815d002e) (w 0x4d2040c00f113e 0x3cc030815314fe 0x3ce007881d002e 0x40c016816d0ebd)))) (q (q (q (w 0x58c129821f046e 0x6c00488a102a6 0x51c06a80f3106e 0x207444f81690102) (w 0x8c418e4081801e 0xb0463c835b06ae 0xac431c40d58102 0x6a079c21f046e)) (q (w 0x20da00dc0d500c2 0xd6a081c009002e 0x6c450810301e6 0x20416080d5114e) (w 0x18200dc00f113e 0x18611c83590662 0x92c21f8407013d 0x36c04a81530c4a))) (q (q (w 0x204007881c8103 0x111406e88750f0a 0x214c0f385e90582 0x73c1ec80090226) (w 0x107415140d5840a 0x221c42980d509fe 0x81423788370012 0x204175878481ab)) (q (w 0x207408985e9088a 0xc12040c0090582 0x1b0c152834708de 0x20427c8501139e) (w 0xbc406a8009051a 0x20439a82208103 0x1102040c11305e2 0x11ac38283dd01be))))))))) (q (q (q (q (q (q (q (q (w 0x189424783f1048a 0xfa206ec0950d7e 0xd9c5ed40a7814e 0xbbc62040df86ca) (w 0x37c150801d01c2 0x1c540db81bf105e 0x17cc246818901de 0xd3c14b836706c6)) (q (w 0x37e0fe85110ba6 0x21bc06f80610ff1 0x202206fc51100be 0x1f4017810d169e) (w 0x21ac13f84f9091a 0x144414b835f01be 0x1fdc0df80ee805f 0x20bc004836706c6))) (q (q (w 0x6dc15e821880fb 0x37e04a80ef0d46 0x3be1b3836306c2 0x2403e823901bd) (w 0xd8c1b0802f105e 0x3004056402f86ce 0x293a03ec239122e 0x9e2056c36506ce)) (q (w 0x19c02e82fb00de 0x217c06b82bf04e2 0x6ac4374067805e 0x1e84233846f08ea) (w 0x2fd4356811913a2 0xa64435844b087a 0x1be1b2836306c2 0x1bc0288ac310dd)))) (q (q (q (w 0x244248851109a 0xd8c06b8067105e 0xbe017885f06ca 0xba02cc0590159) (w 0xd84038402f8026 0x49a033c84906ca 0x112c435820304b2 0x1be222835f10a2)) (q (w 0x1bc03682b707d5 0xd94098843d06c6 0xadc1f2406f86c2 0x1df403783ed015b) (w 0xd84424806701b6 0x16602c806786c6 0x74c06481bd0335 0x50c14b8059105e))) (q (q (w 0x2b202cc02f00ce 0x1641f6836306c2 0x5ec0cb84d080b3 0xd8402c87f900cf) (w 0x166017885b06ce 0xd3c41780350ff1 0xd61af80590012 0x24077405980c2)) (q (w 0x217c11c8059105e 0xd3c0334035806a 0xbc42d80350ff2 0x2142017c36706c2) (w 0xa5c00b403591c2 0x16604a8009105e 0x218c1b183610069 0xbe02c86a3005e))))) (q (q (q (q (w 0xbe017800f1029 0x2cac07180530da5 0x31a01ac2e305d2 0x70c0a8891108ea) (w 0x97c00340598552 0x7340828158800f 0x594049406183ae 0x2402f883480cf)) (q (w 0xa7c44384450732 0x67c0308c2280df 0x72c15d89b70e6a 0x95400380bf05ba) (w 0x213c0b2816704b6 0x2232003c041043a 0xbb45dc85ef03fe 0x11344a58783003a))) (q (q (w 0x1c1cc818f088a 0x157443988871222 0x140413c400780de 0x1c16f889080c3) (w 0x53c4434007909e 0xba41ad82410eba 0x1c486801d0f06 0x17d453c88d4800f)) (q (w 0x192408781f1076a 0xac0688317088a 0x17ac2d18137001e 0x24340d081ad03ce) (w 0x241c1ad824106ae 0x1be00382e9193e 0x22746278c510165 0x13842f38501034e)))) (q (q (q (w 0x1bc486801c8127 0x2fec118801c80df 0x54434788d4815b 0x5dc36280f90e86) (w 0xb7c1bb845e8167 0x2fe12189b313fa 0x7f40ce80b303e1 0x6b412080611932)) (q (w 0x1bc00380310342 0x2fc007800105d2 0x9a40494061815a 0x27c136800b127e) (w 0x141c63d845f084a 0x1f141a1844504d6 0x44c0f380a3013a 0x1bc0b38061053e))) (q (q (w 0x2b405f82e9001e 0x182428f82168017 0x2743e2842d0fee 0x44c0698209045a) (w 0x18605f82e9001e 0x2c030890d00b5 0x1994090400b815a 0x71c38188a10efe)) (q (w 0x1bc07e82b102ee 0x2b405f83cd05d2 0x3c02d819d0016 0x18648682e912da) (w 0x8c40f08c990165 0x10405f82e90036 0x3c41fe80848127 0x5dc36280b3002a)))))) (q (q (q (q (q (w 0x27636088a6802b 0x4049805b002a 0x24fc02080bf001e 0x2b4037800700c2) (w 0x25ea003c00b05d2 0xa7c0898645085a 0xba405f800b000e 0x11dc4884007815a)) (q (w 0x329a005c1510386 0x278c4be835b03c6 0x5c020800f0472 0x56007802b001e) (w 0xcf4015c231194d 0x31e4007835706b6 0x8dc0e2875480b7 0x540048841043e))) (q (q (w 0xf94489812080c3 0x14ac29283b70a5a 0x24e19e815a80df 0x211409480b50ef5) (w 0x204c38189790126 0x8dc3aa83f700de 0x4185838f043e 0x2442080130286)) (q (w 0x3c02f8021002a 0x14b42e1884480df 0x1bc030812109c6 0x87c11b875507ee) (w 0xcf400a80091082 0x17c01080130616 0x18619e8359001e 0x19d416480db0a11)))) (q (q (q (w 0xc2c1188bfb0ef6 0x21141138013194e 0x5442080210002 0x3c004805f1026) (w 0xc4653406f80c2 0x3c02f802100ce 0x24c647802a8127 0x18403780130286)) (q (w 0x186007805f0042 0x3c010822b0055 0xc44c48ca68057 0x17c015800f0042) (w 0x31e404c82ee8063 0xc2a037c00f02ca 0xb2406d85091a5e 0x329c5fd877b0cea))) (q (q (w 0xac018884500de 0x5442080210002 0x3c004805f1026 0x4c185402b80c2) (w 0x1dec16480db0a12 0x19d400088451026 0x17c420800f0042 0x16a018c0150012)) (q (w 0x1be00780210132 0xac03781010061 0x10400a805f00c2 0x10200bc00f002e) (w 0x1dc02e402b868a 0xc606b8b290442 0x29ec0b8832108d9 0x204c00080db071e))))) (q (q (q (q (w 0x5442083f30ef6 0x1bc00488370a2a 0x261a2800f0056 0xc401686ed194d) (w 0x5c00a80090616 0x84015805b1312 0x2222004c00f068a 0x1dc11440158912)) (q (w 0x2415b40178182 0x8c02480e08043 0x1c10480d70096 0xae0f2887a8047) (w 0x60a018c0090129 0x240bb40418012 0x12e00481c28093 0xb7458981a70075))) (q (q (w 0x5600a80508077 0x2b0a028c02f137d 0x240a9405b8012 0x25435180a680c3) (w 0xbac085406f8012 0x982049c4450dce 0x37418440958012 0x1f94049800b02ee)) (q (w 0x1ecc0888891115e 0x247c43f80091142 0x3c413400b9142 0x39405b811f0016) (w 0x1be036806e8017 0x29448f84711a3a 0x21fc44888af0fca 0x2c0a082b11142)))) (q (q (q (w 0x51a049c01d01ca 0x24c095844700de 0x1f9405281770d8a 0x228443f8891115e) (w 0x39400581410562 0xaaa005c009003a 0x24156406f8012 0x26600481508127)) (q (w 0x55204fc0090e85 0x240bc40a38012 0x29e0048a78814b 0x632056c0090311) (w 0x240c740b38012 0x2fe0048192816f 0x266a060c02f0d4d 0x2402140c7805e))) (q (q (w 0x32600481c68087 0x8ba017c02f1a01 0x2411a40d38012 0x38e004839881bf) (w 0x15a045c0090115 0x2407b40578012 0x3be00482b481cb 0xc7a019c0090065)) (q (w 0x2407d40f38012 0x236004808c81ef 0x3fa038c00900e1 0x2405040f98012) (w 0x3ee00481448143 0x11a043c009010d 0x2405c40478012 0x37600480dc8173))))))) (q (q (q (q (q (q (w 0x88a02cc00900b1 0x30c03040098012 0x3c66140c3814a 0x40613f810081ff) (w 0x8a081c27f0219 0x337432140238026 0x42e4c08262820b 0x2da010c0210211)) (q (w 0x55c18941099216 0x43609182db065e 0xbbc09281b10af9 0xd6c1ac897d062e) (w 0xfb41fa8749048e 0x1244a487310256 0x11d4053878f0062 0x7e2087c7950f06))) (q (q (w 0xec2aa411981ae 0x48622280a68077 0x48e586842b07a9 0x57a049c1730125) (w 0x42c020402f805e 0x8fc1158b010112 0x3c1ac812d043e 0x8dc248831a8217)) (q (w 0x4961ab835b122e 0xcfc19d8bfd1849 0x4f423780a6824f 0x41c12388c90176) (w 0x25c6658445019e 0x1ac61282e106a6 0x1cb205dc127055e 0x25c08380bb01d2)))) (q (q (q (w 0x309417080cf06a6 0x49c157806900d6 0xfc01b8cf280d3 0x4ec09f846f0242) (w 0x309412380cf1192 0x49c157803f06a6 0x300c612403780d2 0x49c157803705c2)) (q (w 0x33408f813a806f 0xde0938069006e 0x1c9c4648d29014d 0xfe01b8513161a) (w 0x300c06180351199 0x1bc0b988bf0026 0x10433888250582 0x144c02b803f001e))) (q (q (w 0x189434a840701b6 0x3c41280d10062 0x7201ac0370f1a 0x1d9c0a7878d024a) (w 0x16bc0174037806a 0x26241248610805f 0x4ac237802f119e 0x23241fe84ed09de)) (q (w 0x77c19f85410b46 0x3094225811701a6 0xbac17382e1119a 0x252439080370582) (w 0x53c01880490f1a 0x22ac3f080350ece 0x343c6402f81a2 0x1ec40a6814b0ece))))) (q (q (q (q (w 0x1d9c079802f805e 0xa4c6124035801a 0x7cc1ab85ed120e 0xde1758b9906ae) (w 0xdc466844b10f9 0x34a01ac035088a 0x2bc164804b1476 0x3c412802f013e)) (q (w 0x232444780350f1a 0x1d9c1fe88c90472 0x11dc3d8834319f2 0x27c04c804b119e) (w 0x144a01bc88f005e 0x2b5201bc037006a 0x23241f681030806 0x38c02588bf0ece))) (q (q (w 0x144c06d805701de 0x3c412802f10fa 0xde01b80350f1a 0xbc1ea809f119d) (w 0x1e3401b88cd08aa 0x3643c24037806a 0x3243c2403f8aba 0x44c01f846f011e)) (q (w 0x1e14200896f16b6 0xfc07380f0807f 0x1e142008b5b0226 0x1a602f8514807f) (w 0x1e0c03482530011 0xec3bc87810f0a 0xfc602844516b6 0x2d6c2d181130b8a)))) (q (q (q (w 0x992004c7850802 0x1ae41c784cf003e 0x1e1c08d80130056 0x1e1422484470ee6) (w 0xc4a00fc781012a 0x45439b860b04e6 0x29d4233801f0a2a 0x2b408886250d7e)) (q (w 0x1e1420080950062 0x17a42708ab30bda 0x103c2228b5b0012 0x301200fc7810f06) (w 0xee5598a390d56 0x2401d846f003d 0x11145ad87850802 0xd6411d8198803f))) (q (q (w 0x2acc137827f034a 0x111400f803b041a 0x2d6c3c284010012 0xac01482648013) (w 0x111c3b987870026 0x1de43c087850892 0x16c0188625001e 0x1e0420780090f0a)) (q (w 0xe44e6401f8f06 0x94407c80e10ee2 0x243c2844504de 0x2d6c00f80070f06) (w 0xfd403d87488053 0x145413780f901c2 0x243c284450052 0x2d6c00f80070f06)))))) (q (q (q (q (q (w 0x7dc05e802a8053 0x2141ac8089195a 0x1e04601833f0aa6 0x38400485f3007a) (w 0x1c222826f0122 0xa45ad8785003e 0x94403d85148073 0x1a8c01c853503d2)) (q (w 0x1e1400487830062 0x1c222826f01c2 0x26014801f16b6 0x7e004844d04ad) (w 0x21d41c780130055 0x36c443840f00e2 0x21d4004800f103a 0xf0c0404029803e))) (q (q (w 0x18a015c2070226 0x22404e81f103ee 0x300c19f855306b2 0x229c12887a911f2) (w 0x3c13786c30056 0x221c43a8445106e 0x2d6c0148007003e 0xe6222826e8057)) (q (w 0xb04030824b0291 0x36c01c86c30136 0x1c015800f103a 0x21d4014800916b6) (w 0x92c0624009803e 0x3c565825c803f 0x2400985f901b6 0xa612b80310c4a)))) (q (q (q (w 0xae40d80431045 0xb0c14a83d50f6d 0x27c04c88db08de 0xe60148009112a) (w 0x11dc4168b0d07c5 0xb04164881b013e 0x2e407f857a8077 0xfe13a827b0146)) (q (w 0x27c0d784f31221 0x1c6c01f85b30be6 0x13841d184230182 0x82c01d80d3014a) (w 0xf241f689490e42 0x26402580310092 0x3c00080290012 0x2bac0d240398072))) (q (q (w 0x8e400a804f195e 0xc403280c28077 0x207416480db007f 0xa40048039114a) (w 0xfa01cc00f0002 0xb2401f404f8012 0x5c0d38010807f 0x101c26f81750232)) (q (w 0x5f434a80d7070e 0xc402b8625118a 0x1db43db810d1806 0x1e406d80290012) (w 0x52c0a7800f0002 0xa4004803f0072 0x3c000807901b6 0x2df402a40118072))))) (q (q (q (q (w 0xe242048999018e 0x5f434a80191676 0x297442283bb00ae 0x43435186251292) (w 0x1fb43db80310166 0xa40048895116e 0x3c000807901b6 0xe4008802f0296)) (q (w 0x36c0148009007e 0x3c000803900f2 0x36c014804e8023 0x4445282c90002) (w 0x46007803900f2 0x2402180130f15 0x158a00bc7830f02 0x35c044878b0212))) (q (q (w 0x1e3c00a803b0942 0x11dc0918770802b 0x29c00a401988de 0x243c180170032) (w 0x1e1400787790f02 0x43c3c240158022 0x4400a800f0012 0x26400c8794802b)) (q (w 0x243c28783013e 0x144159402f8022 0xfbc1f8811d1676 0x1894204841101ba) (w 0x2fc045877b0d46 0xeec00c805f0062 0xbc3c28783021e 0x543c6800f0ef2)))) (q (q (q (w 0x1e1c3b987810f26 0x15a008c0090022 0x231c416801581b6 0x5440e40198002) (w 0x15c44e4015913a 0x38418382b0805f 0x9fc10481010096 0x4c003800f0012)) (q (w 0x300c4e040398022 0x3f46a380ef01c2 0x4c00380090132 0x35201cc0390022) (w 0x17c1048267034a 0x7b4055403b801e 0x114044403f9a8e 0x22842a983590322))) (q (q (w 0x10e47c833f1806 0x2e0c0db80cb00b1 0x20dc0888aa30c82 0x1ea407e825108d6) (w 0x229c01f80e10086 0x10242088b3d0076 0x110421f8391080e 0x20743e9889901b6)) (q (w 0x27444bb894b110e 0x2cc05680b70072 0x440048013000e 0x17e201cc00f0002) (w 0xac05680db12ee 0x61414a80e08057 0x1504076403b800e 0x27c6a380e31122)))))))) (q (q (q (q (q (q (w 0x11bc01d801901fa 0xe401580070132 0x44004800f0002 0x3c0008009002a) (w 0x24c26f40158072 0x19a00cc4a1003e 0x14dc070401f8456 0xae00384f90502)) (q (w 0xe6171828306ad 0x35c011800304ed 0xd040cc83588007 0x229c0c588a08047) (w 0xc011803d110e 0x6401c80e10122 0x110421f8387080e 0x2b452e867112ee))) (q (q (w 0x36c00480b30082 0x3c003800100f2 0x4400a80290056 0xec421280b08007) (w 0xa0401c864504d6 0xa4008826f00ea 0x1bc0958c508033 0x15e4338894907da)) (q (w 0x2240fd80410062 0x207c1ac80fd0582 0x9fc11f854106b6 0x403c80db0012) (w 0x2440708003001e 0xa400380150032 0x3c00f403f8022 0x10608983c2803f)))) (q (q (q (w 0xac40f8814f05b1 0x3c10f8045047a 0x37c05540438112 0xd6419f832d01fa) (w 0x2400f80410086 0xc0078001002a 0x44003801901c2 0xba020c03f0052)) (q (w 0xfc0208023007a 0x5403c80db0012 0x384001800f0002 0xa400880070032) (w 0x1e5200ac0170007 0x1e1423784750076 0x440018783002a 0xac053878e802f))) (q (q (w 0x4400a87850012 0x301200cc0170006 0xfb42038b9b0072 0x1b14312812b04ba) (w 0x29c02480310f1e 0x2400380170032 0x1e0400787850022 0x1432001c0150006)) (q (w 0x121c082864300fe 0x59c0b58027067a 0xc00e8239001e 0x163417586908013) (w 0x121c075827303de 0xc00e8239001e 0x2ac07e80c88023 0x1cc05a80158562))))) (q (q (q (q (w 0x7460082e1001a 0x2fec00840178006 0x5c001801d0472 0x11c00a40198026) (w 0x400180f5001a 0xd200ac019001e 0x1b0c076805d01ca 0x3448b82b10da6)) (q (w 0x4c00a855300fa 0x740078001002e 0x3ec1d940158006 0x2ac18b829101ee) (w 0xb8405a807306ae 0x7ac0ca800d00f2 0x5448b800f0026 0x42a00ac003003a))) (q (q (w 0xcc4b3822b0fa2 0x54099806d008e 0x407a81eb032a 0x50c00e8917001e) (w 0xda00ac0030026 0x17436182b101ca 0x154c03e80ed0da6 0x4c00680151802)) (q (w 0x7448b800f0002 0x13407e40138006 0x740078001010e 0x6009805f0006) (w 0xb414a80770619 0x264c67740138002 0x406b81390736 0xc170816b02ce)))) (q (q (q (w 0x147c09c40138026 0x9c00484870b1a 0xc00e80010472 0x382004c167001e) (w 0x40018c010aa6 0x140c08052802b 0x392002c001004a 0x234c46288cd07e6)) (q (w 0x101c05f4017912a 0x4c1418035011a 0x1cc1ab80fd0156 0x3400082e1016a) (w 0xc00e8917002a 0x134c5bf81ba8027 0x45cd85370a52 0xd640f782171312))) (q (q (w 0x66001801d0456 0x6401080a10015 0x1b4041831702c2 0x6c01a80fd06b2) (w 0x144c4822b0842 0x934006801301c2 0x540f5800f0002 0x16001801d122e)) (q (w 0x22c20386bf0151 0x3f405582830062 0x2405a83570562 0x95c006800105c2) (w 0xc00e8917002a 0x22c00b4009800a 0x262400f80fd0156 0x2400880e10562)))))) (q (w 0x3448b8015000a 0x95c001801d0002 0xa4450483b2800b 0x8ac07082030506) (w 0x545cc81eb06ae 0x14003800d05d6 0x16001801d0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,186),(14,1425561),(47,2072763),(112,98967590600818),(234,138555109695602),(562,12550840473),(1163,11745435801),(1186,102816686661805),(1348,106665178685613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076594 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x251454482eb03a9 0x1e02f80010006 0x1c48b846501c1 0xc00e8001000a) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4025 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1141,Z2056,(R Z3200 u61 61)⟩,⟨⟨(R u79 Z334 79),(R Z4121 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1303 18),Z2374,Z3602⟩,⟨Z594,(R Z1471 u61 61),Z2682,Z3823⟩,⟨Z950,(R u98 Z1740 98),Z2920,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1185,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨⟨(R Z404 u80 80),(R Z4137 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1353,Z2488,Z3684⟩,⟨(R u79 Z646 79),Z1510,Z2745,Z3858⟩,⟨(R u82 Z997 82),(R u34 Z1803 34),(R (R Z2964 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4061,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1225 96),(R (R Z2195 u47 47) u59 59),Z3428⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,(R u98 (R u82 Z2586 82) 98),Z3741⟩,⟨(R u111 (R u79 Z763 79) 111),(R u96 Z1541 96),Z2779,Z3883⟩,⟨Z1039,Z1888,Z3001,Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4094,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,Z2281,Z3543⟩,⟨(R Z533 u15 15),(R u96 Z1432 96),Z2647,Z3789⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1663 1) 34),Z2871,Z3910⟩,⟨(R u18 Z1081 18),(R u39 Z1965 39),Z3111,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1154 u55 55),Z2065,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z353,(R Z4125 u109 109),Z353,Z353⟩,(R u82 Z1322 82),(R (R Z2379 u109 109) u112 112),Z3632⟩,⟨(R Z613 u80 80),Z1481,Z2694,Z3829⟩,⟨Z960,(R u39 Z1751 39),(R (R Z2934 u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1208 u32 32),(R u98 Z2151 98),Z3325⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1365 u59 59),Z2513,Z3706⟩,⟨(R u79 Z656 79),(R Z1526 u32 32),(R Z2751 u125 125),Z3862⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2969,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4081 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1231,Z2228,Z3488⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,Z1404,Z2604,Z3760⟩,⟨Z788,Z1551,Z2787,Z3895⟩,⟨Z1052,(R u34 Z1916 34),Z3010,Z3992⟩⟩,⟨⟨⟨Z275,Z4098,Z275,Z275⟩,Z1277,(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨(R u79 Z543 79),(R u96 Z1438 96),Z2655,Z3799⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1689 65) 98),(R Z2883 u55 55),Z3914⟩,⟨(R u18 Z1094 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2077,(R Z3229 u128 128)⟩,⟨⟨Z377,(R Z4129 u109 109),Z377,Z377⟩,(R u82 Z1331 82),Z2452,Z3639⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2700,Z3833⟩,⟨Z964,(R u39 Z1764 39),Z2946,Z3937⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R u96 Z1213 96),(R u98 Z2158 98),Z3335⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1370,Z2539,Z3721⟩,⟨Z674,(R u96 Z1530 96),Z2756,Z3873⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2989,Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4085 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,Z2235,Z3495⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1423,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u96 Z1643 96),Z2794,Z3900⟩,⟨Z1063,(R u98 Z1936 98),Z3017,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4102,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1285,Z2330,Z3579⟩,⟨(R u79 Z555 79),Z1447,Z2666,Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z2901,Z3918⟩,⟨(R u82 Z1109 82),(R u39 Z2016 39),(R Z3123 u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4039 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),Z2089,(R u63 Z3266 63)⟩,⟨⟨Z398,(R Z4133 u112 112),Z398,Z398⟩,Z1342,(R Z2458 u47 47),Z3652⟩,⟨Z628,Z1506,(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R u18 Z981 18),(R (R Z1794 u103 103) u107 107),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z175,Z4057,Z175,Z175⟩,(R u96 Z1217 96),Z2172,Z3399⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z704,Z1536,Z2767,Z3877⟩,⟨Z1025,(R u39 Z1854 39),Z2994,Z3960⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1259,Z2265,Z3538⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,(R u96 Z1427 96),(R Z2643 u119 119),Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2804,Z3905⟩,⟨Z1070,(R u98 Z1948 98),(R Z3092 u59 59),Z4003⟩⟩,⟨⟨⟨(R u39 Z319 39),(R Z4117 u107 107),(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1293 18),Z2339,Z3593⟩,⟨Z572,Z1455,Z2678,Z3813⟩,⟨Z934,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),Z3923⟩,⟨(R u82 Z1119 82),Z2025,Z3195,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4026,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1146,(R (R Z2058 u103 103) u112 112),(R Z3201 u61 61)⟩,⟨⟨(R u79 Z340 79),(R Z4122 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1306 18),Z2375,Z3604⟩,⟨Z599,(R Z1473 u61 61),Z2690,Z3826⟩,⟨Z951,(R u98 Z1742 98),Z2922,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1186,(R u34 Z2134 34),Z3317⟩,⟨⟨(R Z405 u80 80),(R Z4138 u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1358,Z2499,Z3686⟩,⟨(R u79 Z647 79),Z1519,(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨(R u82 Z998 82),(R u34 Z1811 34),Z2965,Z3948⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1226 96),(R (R Z2196 u47 47) u59 59),Z3439⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1397,(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨(R u111 (R u79 Z765 79) 111),(R u96 Z1542 96),Z2781,Z3884⟩,⟨Z1043,(R (R Z1900 u103 103) u109 109),Z3003,Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,Z2283,Z3547⟩,⟨(R Z534 u15 15),(R u96 Z1433 96),Z2652,Z3791⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1666 1) 34),Z2872,Z3911⟩,⟨(R u18 Z1083 18),(R u39 Z1971 39),Z3112,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1155 u55 55),Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z358,(R Z4126 u109 109),Z358,Z358⟩,(R u82 Z1323 82),Z2446,Z3633⟩,⟨(R Z614 u80 80),Z1490,Z2696,Z3830⟩,⟨Z961,(R u39 Z1752 39),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1210 96),(R u98 Z2152 98),Z3327⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1366 u59 59),Z2525,Z3716⟩,⟨(R u79 Z658 79),(R u96 Z1527 96),(R (R Z2752 u119 119) u125 125),Z3863⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2972,Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4082 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2229,Z3489⟩,⟨⟨(R Z483 u2 2),Z4159,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1414,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨Z790,(R u63 Z1566 63),Z2788,Z3896⟩,⟨Z1053,(R u34 Z1917 34),Z3013,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,Z1280,(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨(R u79 Z544 79),(R u96 Z1439 96),Z2656,Z3800⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1692 65) 98),(R Z2884 u55 55),Z3915⟩,⟨(R u18 Z1095 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1167,Z2083,(R u63 Z3236 63)⟩,⟨⟨Z378,(R Z4130 u109 109),Z378,Z378⟩,(R u82 Z1332 82),Z2453,Z3641⟩,⟨Z624,(R (R Z1497 u95 95) u125 125),Z2710,Z3835⟩,⟨Z966,(R u39 Z1765 39),Z2947,Z3938⟩⟩,⟨⟨⟨Z146,(R Z4054 u107 107),Z146,Z146⟩,Z1214,(R u98 Z2160 98),Z3337⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1375,Z2541,Z3722⟩,⟨Z675,Z1532,Z2757,Z3874⟩,⟨(R u82 Z1012 82),(R u98 Z1840 98),Z2990,Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4086 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1248,Z2240,Z3496⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1424,Z2624,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2795,Z3901⟩,⟨Z1064,(R u98 Z1937 98),Z3071,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R (R Z4114 u107 107) u109 109),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1286,Z2331,Z3582⟩,⟨(R Z562 u107 107),Z1448,Z2670,Z3808⟩,⟨Z917,(R u98 Z1730 98),(R (R Z2906 u119 119) u128 128),Z3920⟩,⟨(R u82 Z1113 82),(R u39 Z2019 39),Z3177,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4040 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2112 u107 107) u109 109),(R u63 Z3267 63)⟩,⟨⟨(R Z400 u80 80),(R Z4134 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1343,(R Z2459 u47 47),Z3680⟩,⟨Z637,Z1507,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R u18 Z983 18),Z1799,(R (R Z2960 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1218,Z2174,Z3417⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨(R Z718 u80 80),(R u96 Z1538 96),Z2768,Z3880⟩,⟨Z1027,(R u39 Z1866 39),Z2995,Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,Z2269,Z3539⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1428,(R Z2644 u123 123),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2805,(R Z3907 u107 107)⟩,⟨Z1072,(R u98 Z1950 98),(R Z3093 u59 59),Z4004⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4118 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1297 18),Z2341,Z3594⟩,⟨Z584,Z1464,Z2679,Z3814⟩,⟨Z935,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z3924⟩,⟨(R u82 Z1120 82),Z2028,Z3197,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1151 u55 55),(R (R Z2059 u103 103) u112 112),Z3220⟩,⟨⟨(R u79 Z343 79),(R Z4123 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1316 82),(R (R Z2377 u109 109) u112 112),Z3613⟩,⟨Z607,Z1478,Z2691,Z3827⟩,⟨Z952,(R u98 (R Z1745 u66 66) 98),Z2932,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,(R u98 Z2145 98),Z3318⟩,⟨⟨Z406,(R Z4139 u112 112),Z406,Z406⟩,(R Z1363 u59 59),Z2511,Z3697⟩,⟨Z650,Z1520,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨(R u82 Z999 82),Z1824,Z2966,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1227,Z2223,Z3452⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1398,Z2594,Z3758⟩,⟨(R u111 (R u79 Z768 79) 111),Z1545,Z2782,Z3885⟩,⟨Z1044,Z1905,Z3004,Z3986⟩⟩,⟨⟨⟨Z249,Z4096,Z249,Z249⟩,Z1273,Z2294,Z3553⟩,⟨(R u79 Z539 79),Z1436,Z2653,Z3792⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),(R Z2880 u55 55),Z3912⟩,⟨(R u18 Z1087 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3113,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,Z2074,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z361,(R Z4127 u109 109),Z361,Z361⟩,(R u82 Z1325 82),Z2448,Z3635⟩,⟨(R Z616 u80 80),(R Z1494 u95 95),Z2697,Z3831⟩,⟨Z962,Z1754,(R Z2937 u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,(R u98 Z2154 98),Z3328⟩,⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1367 u59 59),Z2537,Z3718⟩,⟨(R Z669 u109 109),(R u96 Z1528 96),Z2753,Z3866⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),Z2977,Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4083 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,Z2230,Z3491⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,(R Z1420 u32 32),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z792,(R u63 Z1568 63),Z2789,Z3898⟩,⟨Z1058,(R u34 Z1922 34),Z3015,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,Z1282,(R (R Z2302 u47 47) u61 61),Z3577⟩,⟨Z546,Z1440,Z2664,Z3801⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1694 65) 98),Z2897,Z3916⟩,⟨(R u82 Z1103 82),Z2011,(R (R Z3120 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1176 u95 95),Z2086,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z385,(R Z4131 u109 109),Z385,Z385⟩,Z1337,(R Z2456 u47 47),Z3644⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z967,Z1766,Z2948,Z3939⟩⟩,⟨⟨⟨Z158,(R Z4055 u109 109),Z158,Z158⟩,Z1215,(R u98 Z2161 98),Z3339⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1381,(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z694,Z1533,Z2761,Z3875⟩,⟨Z1021,(R u98 Z1841 98),Z2991,Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1251,Z2242,Z3524⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u96 Z1425 96),(R (R Z2641 u119 119) u123 123),Z3771⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2799,Z3902⟩,⟨Z1065,(R u98 Z1942 98),Z3086,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z4115 u107 107) u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1288,Z2332,Z3585⟩,⟨Z565,Z1452,Z2671,Z3809⟩,⟨Z922,(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),Z3921⟩,⟨(R u82 Z1114 82),(R u39 Z2020 39),Z3188,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4041 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,(R u63 Z3269 63)⟩,⟨⟨(R Z401 u80 80),(R Z4135 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1344,(R Z2460 u47 47),Z3682⟩,⟨Z638,Z1508,Z2732,Z3849⟩,⟨(R u18 Z985 18),(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,(R u96 Z1222 96),(R (R Z2191 u47 47) u59 59),Z3422⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3738⟩,⟨(R Z720 u80 80),(R u96 Z1539 96),Z2776,Z3881⟩,⟨Z1037,(R u39 Z1867 39),Z2997,Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1264,(R (R Z2270 u107 107) u112 112),Z3540⟩,⟨Z528,Z1429,(R (R Z2645 u119 119) u123 123),Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2859,(R Z3908 u109 109)⟩,⟨Z1074,(R u39 Z1959 39),(R Z3094 u59 59),Z4005⟩⟩,⟨⟨⟨Z329,(R Z4119 u107 107),Z329,Z329⟩,(R u18 Z1299 18),Z2343,Z3595⟩,⟨Z588,(R Z1469 u61 61),Z2680,Z3816⟩,⟨Z948,(R u98 Z1737 98),(R Z2911 u128 128),Z3926⟩,⟨Z1129,Z2031,(R Z3198 u61 61),(R Z4023 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1153 u55 55),Z2064,Z3221⟩,⟨⟨(R Z349 u103 103),(R (R Z4124 u109 109) u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1319 82),(R (R Z2378 u109 109) u112 112),Z3620⟩,⟨(R Z612 u80 80),Z1479,Z2693,Z3828⟩,⟨Z953,Z1746,(R (R Z2933 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R u98 Z2148 98),Z3323⟩,⟨⟨(R u1 Z415 1),(R Z4140 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1364 u59 59),Z2512,Z3704⟩,⟨Z652,(R Z1521 u32 32),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),Z2968,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,(R u96 Z1228 96),Z2224,Z3458⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,Z1403,Z2598,Z3759⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1546,Z2783,Z3886⟩,⟨Z1051,(R u34 Z1911 34),Z3007,Z3991⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,Z1274,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z541,(R u96 Z1437 96),Z2654,Z3794⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),(R Z2881 u55 55),Z3913⟩,⟨(R u18 Z1089 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3117,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,Z2076,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z362,(R Z4128 u109 109),Z362,Z362⟩,(R u82 Z1329 82),Z2450,Z3637⟩,⟨(R Z617 u80 80),(R (R Z1495 u95 95) u125 125),Z2699,Z3832⟩,⟨Z963,(R u39 Z1763 39),(R (R Z2938 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R u98 Z2157 98),Z3333⟩,⟨⟨(R u1 Z423 1),Z4145,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1369,Z2538,Z3719⟩,⟨Z671,(R u96 Z1529 96),Z2755,Z3868⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2978,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4084 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,Z2233,Z3493⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u96 Z1421 96),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z795,(R u63 Z1571 63),Z2793,Z3899⟩,⟨Z1059,(R u98 Z1932 98),Z3016,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z303,Z4101,Z303,Z303⟩,Z1283,Z2329,Z3578⟩,⟨(R u79 Z550 79),Z1444,Z2665,Z3803⟩,⟨(R u82 Z914 82),(R u98 (R u65 Z1695 65) 98),Z2898,Z3917⟩,⟨(R u82 Z1107 82),(R u39 Z2013 39),(R (R Z3122 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4037,Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2088,(R u63 Z3265 63)⟩,⟨⟨Z391,(R Z4132 u109 109),Z391,Z391⟩,Z1341,(R Z2457 u47 47),Z3651⟩,⟨Z627,Z1500,(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨Z970,Z1770,Z2958,Z3941⟩⟩,⟨⟨⟨Z172,(R Z4056 u112 112),Z172,Z172⟩,(R u96 Z1216 96),(R u98 Z2163 98),Z3341⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z703,Z1535,Z2762,Z3876⟩,⟨Z1023,Z1852,Z2992,Z3959⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4089,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1256,Z2243,Z3536⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,(R u96 Z1426 96),(R (R Z2642 u119 119) u123 123),Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2802,Z3904⟩,⟨Z1069,(R u98 Z1943 98),Z3091,Z4002⟩⟩,⟨⟨⟨(R u39 Z316 39),(R Z4116 u107 107),(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1290 18),Z2333,Z3591⟩,⟨Z571,Z1453,Z2673,Z3810⟩,⟨Z926,(R u98 Z1732 98),(R Z2908 u119 119),Z3922⟩,⟨(R u82 Z1115 82),(R u39 Z2021 39),Z3194,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u34 Z2125 34),(R u63 Z3270 63)⟩,⟨⟨(R Z403 u80 80),(R Z4136 u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1347,Z2461,Z3683⟩,⟨(R u79 Z645 79),Z1509,Z2733,Z3854⟩,⟨(R u18 Z986 18),(R u34 Z1802 34),(R Z2963 u125 125),Z3945⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4060,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1223 96),(R (R Z2193 u47 47) u59 59),Z3427⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨(R Z723 u80 80),(R u96 Z1540 96),Z2778,Z3882⟩,⟨Z1038,(R u39 Z1868 39),Z2998,Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,(R (R Z2271 u107 107) u112 112),Z3542⟩,⟨Z532,Z1430,(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),Z1659,Z2870,(R Z3909 u112 112)⟩,⟨Z1076,(R u39 Z1962 39),(R Z3096 u59 59),Z4006⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4120 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1302 18),Z2345,Z3596⟩,⟨Z590,(R Z1470 u61 61),Z2681,Z3817⟩,⟨Z949,(R u98 Z1739 98),Z2912,Z3927⟩,⟨Z1130,Z2053,(R Z3199 u61 61),(R Z4024 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
