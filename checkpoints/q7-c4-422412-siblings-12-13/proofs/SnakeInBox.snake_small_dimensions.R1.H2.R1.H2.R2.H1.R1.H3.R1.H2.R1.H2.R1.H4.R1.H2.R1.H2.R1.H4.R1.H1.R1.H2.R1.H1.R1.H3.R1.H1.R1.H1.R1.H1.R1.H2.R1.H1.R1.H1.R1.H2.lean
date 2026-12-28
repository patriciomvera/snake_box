import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570532 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (lf 15637749927) (lf 8707854109071898132620) (lf 16980549875)) (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 65426780905495) (lf 3522845)) (node (lf 963870385950048390) (lf 11437512781245968695334) (lf 68725718605901) (lf 3539279)) (node (lf 19193348118) (lf 1876173) (lf 59930565173291) (lf 3219847))) (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 6510223437) (lf 1999064)) (node (node (lf 114909770817679) (lf 15704342624) (lf 114909770817679) (lf 114909770817679)) (lf 106114751733905) (lf 999917878962176198) (lf 3162411)) (node (lf 972865490711134356) (lf 33539064487963) (lf 139103053652125) (lf 3342685)) (node (lf 352291) (lf 7047028807) (lf 8389501035) (lf 9663963152))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 118211795902611) (lf 139104597410012)) (node (lf 10403111059) (lf 133602945163411) (lf 14564384969) (lf 3277113)) (node (lf 50031738707987) (lf 33539064504349) (lf 16309379299) (lf 3342697)) (node (lf 1482925) (lf 1663051) (lf 202317388120144) (lf 95667712540696))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 166029477404714) (lf 14832804051) (lf 3547567)) (node (lf 3691192343) (lf 12148170901) (lf 121510733439131) (lf 3195205)) (node (lf 51129237069837) (lf 175926222979120) (lf 16040878279) (lf 3506545)) (node (lf 12282355879) (lf 5436448843) (lf 13651122103080490516530) (lf 100066027552796)))) (node (node (node (node (lf 286739) (lf 14362632278) (lf 286739) (lf 286739)) (lf 1044931881915957384) (lf 22415016006) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 12618104419557713690646) (lf 3473695)) (node (lf 48932092846089) (lf 12282380454) (lf 68725987057741) (lf 3424599)) (node (lf 2342934) (lf 5839069255) (lf 1630362445917274154) (lf 3473789))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (lf 129205167038635) (lf 14027423888) (lf 68727329366109)) (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 999917328870719638) (lf 3326251)) (node (lf 1269787) (lf 1414163272302936090) (lf 1135028616763637916) (lf 3440993)) (node (lf 1400995) (lf 5973286921) (lf 110016824868412175078228012) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009357) (lf 133605092909203) (lf 1949918)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 977398781112287384) (lf 3506491)) (node (lf 120407060603027) (lf 35738221977629) (lf 893029) (lf 3506539)) (node (lf 1368103) (lf 6107521035) (lf 202317119488048) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 16443449557) (lf 3260681)) (node (lf 3691175943) (lf 1499191) (lf 122610245001371) (lf 3342661)) (node (lf 10478164998020038606860) (lf 12953452704) (lf 130857454813350) (lf 3539315)) (node (lf 1384489) (lf 5436448781) (lf 134706483585203) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 1335392) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 663629) (lf 9298262528114529304756)) (node (node (lf 44533509398541) (lf 14630518874) (lf 44533509398541) (lf 44533509398541)) (lf 4362477609) (lf 119311441748119) (lf 3195173)) (node (lf 84122774184073) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3277145)) (node (lf 106113677893777) (lf 14430052551) (lf 130307900334251) (lf 3383707))) (node (node (node (lf 11208351879) (lf 11677769774) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3506479)) (node (lf 32437539397651) (lf 12550815898) (lf 53332555800657) (lf 3539297)) (node (lf 368681) (lf 15638012103) (lf 139104127393965) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 105565599039546) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 1089990970819895442) (lf 3227907)) (node (lf 99516339626131) (lf 3825639475) (lf 51133398212635) (lf 3350935)) (node (lf 120409073868947) (lf 68723839311901) (lf 1941733) (lf 3309933)) (node (lf 10846928731713944436742) (lf 129207314784459) (lf 65428794531923) (lf 10201374744))) (node (node (node (lf 86321394720907) (lf 128655746220096) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866318) (lf 16443416725) (lf 3457297)) (node (lf 118207768879251) (lf 31339772698647) (lf 990912328639266970) (lf 3342663)) (node (lf 121506572230805) (lf 680003) (lf 1908841) (lf 3342709)) (node (lf 3825606697) (lf 14832738507) (lf 134156727763122) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 15704809578) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 5436416017) (lf 1684411689229533238)) (node (node (lf 79724190736521) (lf 133055537627226) (lf 79724190736521) (lf 79724190736521)) (lf 106114751783081) (lf 122609976631495) (lf 3326245)) (node (lf 119307280490633) (lf 35737953542169) (lf 139103053766861) (lf 3490139)) (node (lf 105563922071696) (lf 117661167575174) (lf 1071986469458690218) (lf 3506559))) (node (node (node (lf 13356032135) (lf 138550143057966) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 139104597410012)) (node (lf 5570453523) (lf 102816485367955) (lf 53332287234073) (lf 3424567)) (node (lf 6107127827) (lf 35738222026805) (lf 193520556769360) (lf 3342691)) (node (lf 1417379) (lf 14027399305) (lf 1135037413527748780) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 12483035194) (lf 10403029131) (lf 10403029131)) (lf 1062946280693907596) (lf 5973385237) (lf 3350935)) (node (lf 954862087519248530) (lf 4094107701) (lf 1558296054712582170) (lf 3506497)) (node (lf 981886983818403978) (lf 35738222010417) (lf 15638225063) (lf 3408241)) (node (lf 100616656707719) (lf 119860459298954) (lf 65428660183091) (lf 138548666662936))) (node (node (node (lf 112711552835723) (lf 14630469699) (lf 112711552835723) (lf 112711552835723)) (lf 35737416622125) (lf 65426915254343) (lf 3244315)) (node (lf 118209782145171) (lf 65424633258023) (lf 53332555817037) (lf 3359055)) (node (lf 990879889489084564) (lf 1679561) (lf 1908905) (lf 3277175)) (node (lf 7046897705) (lf 15906513101) (lf 68727329415221) (lf 11678277678))))) (node (node (node (node (node (lf 155655) (lf 12885426211) (lf 155655) (lf 155655)) (lf 11879653513) (lf 5436432455) (lf 16443662549)) (node (node (lf 918828891648401546) (lf 119861129461846) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622097) (lf 12618104419557713788998) (lf 3359007)) (node (lf 1253401) (lf 11437512781245968695318) (lf 68725718605853) (lf 3162451)) (node (lf 19193348118) (lf 1876181) (lf 59930564976683) (lf 3375485))) (node (node (node (lf 4765048839) (lf 100067235512366) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 6510223433) (lf 16376463576)) (node (node (lf 97317584773261) (lf 16241279072) (lf 97317584773261) (lf 97317584773261)) (lf 797232803100295312) (lf 999917878962176150) (lf 3195179)) (node (lf 972861642219094152) (lf 33539064422427) (lf 1135028616763703500) (lf 3318163)) (node (lf 417827) (lf 5973352521) (lf 68726792478765) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 119858981978166) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 133605361361107) (lf 139104597410012)) (node (lf 12013723795) (lf 133603213598867) (lf 14564384921) (lf 3359035)) (node (lf 50031738707979) (lf 68723570860085) (lf 1089999767986790562) (lf 3359083)) (node (lf 1876141) (lf 6107537483) (lf 202317388120112) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 166029477404710) (lf 16443416787) (lf 3383707)) (node (lf 5838675991) (lf 16443154611) (lf 121510733373595) (lf 3227973)) (node (lf 51131384569883) (lf 1581232) (lf 16040878247) (lf 3539313)) (node (lf 11745419399) (lf 6241755211) (lf 13651122102529593851954) (lf 102265050841116)))) (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 22414966854) (lf 16980549845)) (node (node (lf 79174434898054) (lf 128657222615126) (lf 79174434898054) (lf 79174434898054)) (lf 4362477613) (lf 12618104419007622332438) (lf 3490079)) (node (lf 10330573011789929414664) (lf 12282380438) (lf 53332555702301) (lf 3490135)) (node (lf 19193348118) (lf 4899528711) (lf 1630361895557480490) (lf 3506557))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 14027391120) (lf 68727329366077)) (node (node (lf 7674638256168252850316) (lf 16241279077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 1777753) (lf 3359023)) (node (lf 1946378251) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3473761)) (node (lf 1466531) (lf 7047028745) (lf 139104127639757) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 133605361344659) (lf 3162371)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 1794139) (lf 3522875)) (node (lf 102814874558603) (lf 68723839311925) (lf 958565) (lf 3539307)) (node (lf 30239724216359) (lf 7181262859) (lf 1657384043480219696) (lf 117657945423896))) (node (node (node (lf 15944059559947) (lf 12885688384) (lf 15944059559947) (lf 15944059559947)) (lf 131403519221927) (lf 14564368533) (lf 3457291)) (node (lf 5838659591) (lf 31339772796967) (lf 999920078253867210) (lf 3162439)) (node (lf 88521223397525) (lf 12953452704) (lf 127558517047462) (lf 3195253)) (node (lf 3288670247) (lf 7315628109) (lf 133605898215603) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 827427) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 5436448785) (lf 7986896983)) (node (node (lf 1225023080250834952) (lf 14630559834) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 4362477585) (lf 122610110881991) (lf 3227941)) (node (lf 119307280507029) (lf 35737953558581) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 106113677861009) (lf 118210990497927) (lf 130307900137643) (lf 3408255))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 63228026216531) (lf 1711436585662906428)) (node (node (lf 5570224147) (lf 133056611369066) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 53332287348761) (lf 3522863)) (node (lf 32437539397643) (lf 12550750362) (lf 1585320401323098192) (lf 3162467)) (node (lf 827445) (lf 13490512009) (lf 1135037413930598604) (lf 9664462864))) (node (node (node (lf 5033385995) (lf 12482797626) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 5973385299) (lf 3260675)) (node (lf 99516339658901) (lf 4094074931) (lf 50033349713947) (lf 3375425)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 2007269) (lf 3342701)) (node (lf 100617059377319) (lf 120410282221707) (lf 65428794531891) (lf 15369175064))) (node (node (node (lf 112709673787531) (lf 133053792796736) (lf 112709673787531) (lf 112709673787531)) (lf 1071953480082833550) (lf 1761367) (lf 3490065)) (node (lf 100615582834823) (lf 65424767508519) (lf 999919527894007962) (lf 3424585)) (node (lf 121506572230797) (lf 811075) (lf 7047028777) (lf 3162487)) (node (lf 3288670217) (lf 15906480331) (lf 133605831098546) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 794705) (lf 16443580633)) (node (node (lf 88520417992845) (lf 138553095848026) (lf 88520417992845) (lf 88520417992845)) (lf 97318524493969) (lf 122609976631447) (lf 3162407)) (node (lf 119307817394313) (lf 35737953443865) (lf 121510733389981) (lf 3539291)) (node (lf 105563922038928) (lf 1646665) (lf 1071986469458493610) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 102266795671606) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 102158438020455122562727954) (lf 16980541676)) (node (lf 10403094675) (lf 133603213615283) (lf 12691760790363645214744) (lf 3522871)) (node (lf 3959644171) (lf 35738222026797) (lf 1859683) (lf 3178857)) (node (lf 1482915) (lf 15638143177) (lf 1958123) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 7852499029) (lf 3449251)) (node (lf 1237015) (lf 3825639445) (lf 1558295504352788506) (lf 3522881)) (node (lf 981886983751221386) (lf 1441187618913452080) (lf 16040927431) (lf 3441009)) (node (lf 12282306727) (lf 128656552321162) (lf 65428660052019) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 786499) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 48934106488855) (lf 3375389)) (node (lf 118209782145159) (lf 65424633258007) (lf 68725987057755) (lf 3408207)) (node (lf 990879889489084556) (lf 1745097) (lf 15638012073) (lf 3342711)) (node (lf 7046766601) (lf 15906611405) (lf 68727329169461) (lf 12214255651))))) (node (node (node (node (node (lf 286727) (lf 12886237248) (lf 286727) (lf 286727)) (lf 15637815465) (lf 183623811153990) (lf 16443662517)) (node (node (lf 918828892453707914) (lf 14362083414) (lf 918828892453707914) (lf 918828892453707914)) (lf 4362477615) (lf 12617969311018801217558) (lf 3408159)) (node (lf 31337759301653) (lf 11437512780695877238806) (lf 68725987057749) (lf 3277139)) (node (lf 19193348118) (lf 125358554317000) (lf 1630362445917470794) (lf 3391869))) (node (node (node (lf 9666409167489918369799) (lf 102266258800686) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 129204361732267) (lf 6510223377) (lf 1900760)) (node (node (lf 6493974569610265067656) (lf 16912449632) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 864788446778294416) (lf 972895731106496662) (lf 3244331)) (node (lf 972865490711134344) (lf 1414163272303001642) (lf 995415378645057692) (lf 3375457)) (node (lf 811043) (lf 7047094345) (lf 8389501005) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 12214599734) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 133605361377491) (lf 3129462)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 14564368537) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 827491) (lf 3391851)) (node (lf 1876149) (lf 7181279307) (lf 1657384043480219696) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 166029410254886) (lf 14295916693) (lf 3424519)) (node (lf 3691175955) (lf 16443154581) (lf 122610245066955) (lf 3260741)) (node (lf 10478020865789331144716) (lf 1581216) (lf 16040648871) (lf 3391859)) (node (lf 12282290311) (lf 7315497035) (lf 134706483716307) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 1712209) (lf 16980549813)) (node (node (lf 95667109314694) (lf 133055269191766) (lf 95667109314694) (lf 95667109314694)) (lf 3288702993) (lf 122610110882003) (lf 3522847)) (node (lf 10330573028832560988180) (lf 100617260679318) (lf 68725987057693) (lf 3178841)) (node (lf 88521223381137) (lf 5839052807) (lf 131407546245323) (lf 3539325))) (node (node (node (lf 13355786375) (lf 119858445107246) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 1728595) (lf 68726792364093)) (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 53332287348821) (lf 3408175)) (node (lf 3959660571) (lf 102816351084699) (lf 14967070935) (lf 3490145)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 139104127639725) (lf 9664225296))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 981902380739747986) (lf 3187075)) (node (lf 46731190542357) (lf 8929061901273685835922) (lf 51133398278219) (lf 3277117)) (node (lf 120407060603019) (lf 35738221912093) (lf 1876195) (lf 3178861)) (node (lf 30239724199943) (lf 58829979607051) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 24740957921293) (lf 12885729344) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 16443482325) (lf 3195149)) (node (lf 5838921751) (lf 31339772796951) (lf 999920078253867162) (lf 3211591)) (node (lf 121506840682651) (lf 581699) (lf 130857454583974) (lf 3277173)) (node (lf 3825541159) (lf 6241755149) (lf 134156727894226) (lf 10469769244)))) (node (node (node (node (lf 1335435) (lf 1335397) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 6510223433) (lf 7986896951)) (node (node (lf 1225023082331250700) (lf 15369715802) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 106114751783085) (lf 122610110881943) (lf 3260709)) (node (lf 119307817394327) (lf 35737953558569) (lf 139103053766869) (lf 3391835)) (node (lf 88521156264080) (lf 13490512007) (lf 131407411765419) (lf 3441023))) (node (node (node (lf 11208417415) (lf 128654538260526) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 48934106505241) (lf 3162419)) (node (lf 50031738724379) (lf 102816283967642) (lf 193520556802136) (lf 3195235)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 1135037413930598572) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 7852433491) (lf 3293443)) (node (lf 117108525703317) (lf 3557187605) (lf 1558296054712647754) (lf 3408193)) (node (lf 981870491076804746) (lf 95509714830349899516968988) (lf 16040927459) (lf 3285391)) (node (lf 96218610196615) (lf 129206375243915) (lf 64329148555315) (lf 128653061865496))) (node (node (node (lf 95118293049483) (lf 138551351017536) (lf 95118293049483) (lf 95118293049483)) (lf 1071952929991475342) (lf 65426915254355) (lf 3522833)) (node (lf 118207768879239) (lf 65424767508503) (lf 1810525) (lf 3162443)) (node (lf 720662262378037388) (lf 696393) (lf 1621353596925313064) (lf 3211639)) (node (lf 7046832169) (lf 13758980237) (lf 2007157) (lf 138548935098396)))) (node (node (node (node (lf 4764803079) (lf 16241680498) (lf 4764803079) (lf 4764803079)) (lf 90068884478223274941366282) (lf 6510223377) (lf 16376463576)) (node (node (lf 88520417992841) (lf 827488) (lf 88520417992841) (lf 88520417992841)) (lf 106114751783057) (lf 118211661586583) (lf 3211559)) (node (lf 720660063086346376) (lf 11511025036863824265240) (lf 139103053766813) (lf 3178845)) (node (lf 1335331) (lf 5436416071) (lf 1071985919098699946) (lf 83572547584016))) (node (node (node (lf 40133852209159) (lf 105565330604086) (lf 40133852209159) (lf 40133852209159)) (lf 3288703019) (lf 120410953392339) (lf 16980541660)) (node (lf 12013707411) (lf 102816619585683) (lf 14564384981) (lf 3178809)) (node (lf 6107127819) (lf 35738222026781) (lf 13060772240729089523746) (lf 3211625)) (node (lf 1417385) (lf 15638012041) (lf 16040943791) (lf 10200834072))) (node (node (node (lf 10403045515) (lf 15369453626) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 7852433429) (lf 3482023)) (node (lf 1677910035) (lf 7852204085) (lf 122610379350227) (lf 3547567)) (node (lf 1286173) (lf 175926223011896) (lf 16040927399) (lf 3457393)) (node (lf 11342766215) (lf 128657491845258) (lf 13651122103080490647634) (lf 10940022812))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 65426915254295) (lf 3391773)) (node (lf 819738705199775878) (lf 65424633159703) (lf 53332555816989) (lf 3457359)) (node (lf 990878240020267148) (lf 1876169) (lf 1925227) (lf 3449251)) (node (lf 11879653543) (lf 14832738445) (lf 13724904574675183108148) (lf 12215148598))))) (node (node (node (node (node (lf 548871) (lf 14362001443) (lf 548871) (lf 548871)) (lf 15637749897) (lf 22415016010) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 14362124374) (lf 96216999387275) (lf 96216999387275)) (lf 3288719377) (lf 12618104419557713788950) (lf 3440927)) (node (lf 48932092846103) (lf 100617327796375) (lf 53332555767837) (lf 3359063)) (node (lf 2342938) (lf 1630279) (lf 1630362445917470762) (lf 3416479))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 14027423944) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 15704342629) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 999917878962077846) (lf 3309867)) (node (lf 972865490711117960) (lf 1414163272303001626) (lf 1135028616763703452) (lf 3408225)) (node (lf 1368227) (lf 7047159881) (lf 8389500973) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 120410953375891) (lf 1958111)) (node (lf 12013756563) (lf 8929061901273753084066) (lf 14564270233) (lf 3473723)) (node (lf 102814874558611) (lf 68723570860061) (lf 860261) (lf 3457387)) (node (lf 1026919682631073954) (lf 7181393995) (lf 202317387923504) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 14832836821) (lf 3211529)) (node (lf 5838659603) (lf 134152566751380) (lf 122610245066907) (lf 3293509)) (node (lf 10478164998020038606868) (lf 12953452704) (lf 130857454813382) (lf 3424627)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 134706483716275) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 786467) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 6510223437) (lf 16443416757)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 119311441748167) (lf 3178789)) (node (lf 88520954929301) (lf 12282282134) (lf 68725718556701) (lf 3211609)) (node (lf 106113677893785) (lf 12027664485213765386246) (lf 131407546245291) (lf 3359103))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 50033618231379) (lf 1711436585663037532)) (node (node (lf 7674638256168252833928) (lf 16912449637) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 48934106603545) (lf 3457327)) (node (lf 6107144219) (lf 12550815914) (lf 14967062742) (lf 3514795)) (node (lf 434211) (lf 14564270279) (lf 130307900154029) (lf 117657408552976))) (node (node (node (lf 5033271307) (lf 138550679928886) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 1089988771796639890) (lf 3195139)) (node (lf 86321931657363) (lf 1482805) (lf 51133398278171) (lf 3326269)) (node (lf 120409073885339) (lf 68723839311917) (lf 1908965) (lf 3244397)) (node (lf 10846892702916925472774) (lf 99740291233316286277107722) (lf 65428794531939) (lf 10201333784))) (node (node (node (lf 9887797121271134789642) (lf 15369502784) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1071953480082866342) (lf 14832803989) (lf 3326221)) (node (lf 100615582834835) (lf 65424767508531) (lf 999920078253801626) (lf 3293511)) (node (lf 86322065875085) (lf 614467) (lf 130857051930790) (lf 3309941)) (node (lf 7046766631) (lf 14027432139) (lf 134156727894194) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 15704342563) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 663625) (lf 7986667575)) (node (node (lf 1225023082331250696) (lf 128657491050586) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 97318524526737) (lf 119311441649815) (lf 3309861)) (node (lf 119307817394325) (lf 35737953558553) (lf 121510733455517) (lf 3473755)) (node (lf 105563922071704) (lf 14430036103) (lf 1071986469458690250) (lf 3473791))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 139104664527069)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 53332287332377) (lf 3277107)) (node (lf 3959644179) (lf 102816283967642) (lf 193520556802128) (lf 3309923)) (node (lf 1384611) (lf 15638077641) (lf 1067481769849749676) (lf 133050571571216))) (node (node (node (lf 9814001136677395988491) (lf 119859250413626) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 15906218125) (lf 6241853525) (lf 3326211)) (node (lf 954862087250813074) (lf 7852171315) (lf 1558296054712647706) (lf 3473729)) (node (lf 981886983818403986) (lf 1581121) (lf 15638225095) (lf 3375473)) (node (lf 11745435815) (lf 129207314768011) (lf 65428660183123) (lf 133051108442136))) (node (node (node (lf 112710479093899) (lf 14362001475) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 48934106587159) (lf 3424537)) (node (lf 118209782161559) (lf 30239992635415) (lf 53332555817045) (lf 3342667)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1908937) (lf 3252619)) (node (lf 3825541129) (lf 14832771277) (lf 68727329415253) (lf 11677319203)))) (node (node (node (node (lf 2617434119) (lf 16912449571) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 663569) (lf 1999080)) (node (node (lf 97317584773263) (lf 1876064) (lf 97317584773263) (lf 97317584773263)) (lf 106114751766673) (lf 122609976533143) (lf 3326247)) (node (lf 7969714099905612644488) (lf 1531963) (lf 139103053717661) (lf 3244381)) (node (lf 319523) (lf 5973286983) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 9740205152083657170950) (lf 12214362166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 133605092925651) (lf 16980476124)) (node (lf 14161191059) (lf 133603213631667) (lf 119311441764505) (lf 3211577)) (node (lf 6107389979) (lf 68723839311931) (lf 13060808269526108487714) (lf 3309929)) (node (lf 1482921) (lf 8560262142083443769480) (lf 1958063) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 14564368595) (lf 3514795)) (node (lf 1677910023) (lf 7852236853) (lf 122610379350171) (lf 3178821)) (node (lf 33537051025421) (lf 175926223011888) (lf 15637995687) (lf 3482023)) (node (lf 100617059360903) (lf 1679437) (lf 13651122103080490647602) (lf 95667980976156))) (node (node (node (lf 112711552868493) (lf 16241279043) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 65426781003799) (lf 3490077)) (node (lf 963853893275631750) (lf 11437233557518980268054) (lf 68725718605909) (lf 3490127)) (node (lf 990879889489035404) (lf 1745101) (lf 59930565173323) (lf 3187075)) (node (lf 11342766217) (lf 15906480269) (lf 13724936101521842143284) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e63d98287105d 0x209a45dc5490b51 0x1eaa45ec2870526 0x22f645e87a5050a) (w 0xe1245fc41b0809 0x1e4434148c1876a 0x1b4a462c6d31187 0x198436d48c78f22)) (q (w 0xd8432f86d88db7 0x4fc42c48c98d16 0x23362a085669197 0x1c92467c7910d55) (w 0x234e0c488d19186 0x2356331878f0c89 0x191439287910f1d 0x1b0a46cc53911af))) (q (q (w 0x231c35546c38f22 0x23763c8875691b7 0x198434648df8f1e 0x1d3a471c18711c3) (w 0xddc2d486e30eee 0x19ce39786728b53 0x4a4472c20b0665 0x1aac473c18704c2)) (q (w 0xc2a341c6630d06 0x77c18748e9857e 0x233c3ab48eb81e6 0x23be142836091db) (w 0x1e6a478c7990c89 0x23ce34686450cc2 0x23d6357875f0d11 0x14e247bc0db0615)))) (q (q (q (w 0x4fc0c348f9884a 0x23f610a826091f7 0x23fe0d582c30031 0xac4347877f0d69) (w 0xcfc1ad42b1836a 0x2406015804a8d6b 0x240e13880610b35 0x24163248565094d)) (q (w 0x622483c8f5030d 0x94c31d490981c2 0x243636186d29217 0x243e19f835d064a) (w 0xddc38f87770dc5 0x7842b445118a22 0x244e26186249223 0x62248ac6010be1))) (q (q (w 0x24661af8917918a 0x246e3c287870e4d 0x1cb248ec8090031 0x248636c891f8e5e) (w 0x1d7c37e49238a6e 0x1bfe39786fe8dfb 0x196c35c49258d62 0x1ae646885368cb7)) (q (w 0x1e1c36a41838306 0x53400c49278f0a 0x1e4438949298292 0x1b22496c7251257) (w 0x1e1c362492f8cbe 0x1c62499c6851263 0x24a442b492f925e 0x203400c49299002))))) (q (q (q (q (w 0x53c0a3814b101b 0x24ac3c149299252 0x24de4108018926b 0x62402c8050031) (w 0x200400c48119022 0xddc32c86e89003 0x1e5432249398d32 0x24ee0f0826e8f2b)) (q (w 0x1aba49ec4450941 0x1b5c13186af8cba 0x198c3558262927f 0x56400981568d57) (w 0x566153832682af 0x25062a885530c71 0x1a1c384c77d0e11 0x1c1e3c887069287))) (q (q (w 0x1d8a4a2c65b0d0d 0x4024a3c5c90cc2 0x185c41e49498182 0x1ff400c494b90ce) (w 0x253633086b28ffb 0x213a4a7c22304e1 0x78418849518c2e 0x255628c838492a7)) (q (w 0x1e124abc7070e49 0x197c34549598f0e 0x2576261862092b7 0x1a424afc201038d) (w 0x1afe0da86bf0f02 0x1a2c131865f0d61 0x222440481c68cbf 0x258636f83769013)))) (q (q (q (w 0x258e2a885530c75 0x20864588821038d 0x19660da86590d31 0xb6e1bb82db0dd2) (w 0x188234cc05d04e9 0x93c19748b18c02 0x18144af496586c6 0x69c31086250aa6)) (q (w 0x259e031832e92bf 0x233c39249698662 0x25b629b826312d7 0x2042490c92106bd) (w 0x128a4b7c82f045a 0x8bc1374971888e 0x25d6117859a92e7 0x25de433861310e5))) (q (q (w 0x16624bcc6010bdd 0x24fc1af497b8a82 0x25fe3c886f892fb 0x1e1c38a49818e4a) (w 0x2616300861c9307 0x10244c3c6fd0d11 0x15b24c5c1891313 0x9d24c6c1e10b7e)) (q (w 0xcf43fa498f83c2 0x231c3c74991867e 0x21824c9c64506be 0x6224cac7f3067a) (w 0x1afc18e49979192 0x8b434c83328d7f 0x1fe400c46998c8e 0x266e17080d89333)))))) (q (q (q (q (q (w 0x26763f6812f1121 0x267e2a685530bd9 0x6224d0c22d04e1 0x128a4d1c26311ea) (w 0x1e62220c4bf0882 0x1a2e34584bf8e5e 0xcba3ccc8f30311 0x154c30f49a58566)) (q (w 0xaf418549a78a9e 0x19743ae49a981de 0x229428188909357 0x1e443a149ad8fda) (w 0xd1c10a8328935f 0x26ce14183609363 0x1d9a4dac93f06c1 0x17c05247678efa))) (q (q (w 0x231c3a149b780b6 0x231e493835c8e87 0x26e61ae890d064d 0x1a3c4ddc77f0c95) (w 0x85c4dec1b50016 0x1e1c3b249bf841e 0x270610a82648ecb 0x270e13088db06bd)) (q (w 0x192e326864b0015 0x18c2326c9590eb1 0x93c11c49c58bea 0x27263c386ac938f) (w 0x198436546c58d8a 0x1b2e36187828cc3 0x272e03180650b39 0x273602f80610b39)))) (q (q (q (w 0x1b5a37cc8dd0df1 0x11b4292465d8cba 0x197632e875c91bb 0x13ac3aec51512a9) (w 0x1c0c3bf868e92ab 0x54427649cf836a 0x274e3af874693a3 0x1d124eac2ad064d)) (q (w 0x118c22749d78f0e 0x276e2cf863e93b3 0x9824eec6610649 0x27243a248ed91da) (w 0x1c0e3bf87028e8b 0x18f237ac77f0de9 0x9dc2e349c98c16 0x27862d0863493bf))) (q (q (w 0x171a4f1c44509e5 0xd1c3f249e58b42 0x27a6233838493cf 0xa924f5c5f50c39) (w 0x85442849ed8382 0x27c6153833693df 0x18924f9c57113d5 0x81431249f58ae2)) (q (w 0x27e6357826093ef 0x62359c9470d65 0x1e0c31a47bf8f7e 0x26ec36f46638cc6) (w 0x26f24a3c3770016 0x624ddc2a90556 0xedc1c241b7836e 0x27f615f831093f7))))) (q (q (q (q (w 0xcda4ffc5710c3d 0x24e40da4a01857e 0x280e2dd888a9273 0x281644181350fd1) (w 0x14d2503c3af0731 0xdfc29449219242 0x1cbc3b045278a4e 0x282622284a28a53)) (q (w 0x25ea505c46d0bd9 0x234429a497b8b76 0x13b2507c185141b 0x612508c4f307e2) (w 0xafc2f94a1381c6 0x285e15a830a942b 0x14d250cc7870d09 0x260c3c948d791ae))) (q (q (w 0x287632284d51437 0xf244a34a1f89f6 0x24cc1944a218786 0xf6a509c12d1426) (w 0x288e27684eb00ca 0x251618189450311 0x1c4a512c35106b9 0x14ca331c4d50cc6)) (q (w 0x106c389c4071302 0x28a62d08584944f 0xece01683b30095 0x12244abc9570a71) (w 0x28b609f81849457 0xd92517c47d0a69 0xcfc4274a31831e 0x1c5650c87149467)))) (q (q (q (w 0x286609f84d9145a 0x28d61e3812f09b1 0x13543a3875f0e2d 0x71a3a3c3c70b16) (w 0x78c0eb80190446 0x28e6171832e946f 0x61c51dc8d10a71 0x61251fc41d147b)) (q (w 0x10f41ec4a41825a 0x9c0254a43870a 0x1362013c0af0156 0x24b429a4a4589f6) (w 0x61a524c4d7148f 0x165a345c6450d16 0x14a43964a4b8b56 0x1cb615f85ee8a53))) (q (q (w 0x293629c89810809 0x250e24389430311 0x1702527ca3b0309 0xa841b44a518836) (w 0x29560be87de94a7 0x122432284bf0e15 0x295e3938534897f 0x235a52cc7930c89)) (q (w 0x180c2f64a5b8a1a 0x297e0ec830e94bb 0x1e4a530c4fb11ad 0x19143c9c7850f0e) (w 0x1ba6374837694c7 0x150452e4a65881e 0x29a6392853694cf 0x12fa385c72f0e15))))))) (q (q (q (q (q (q (w 0x8cc47f44bf81da 0xb14009823494d7 0x29be330879a94db 0x612538c6450656) (w 0x1b6c5124a7391a2 0x1b7435d4a758e62 0x128401b84a28d77 0x19143c9863094ef)) (q (w 0x170429485328f27 0x29ee37c85c094f3 0x189253ec41b117e 0x23440c34a7f8956) (w 0x171a540c53711a3 0x106c53c4a838836 0x76c5358a6c950b 0x15e42b385690072))) (q (q (w 0x17cc2ce82e3038e 0x16bc2a085bb0bda 0x1fe4533838507e6 0x24b429b4a6d9066) (w 0x106c4ab8482950f 0x2a26076818492af 0x1b7a46fc8df0c89 0x1b7e1bb87330efe)) (q (w 0x1922545c0c50615 0x15e43124a8d8b76 0xe142d781c6951f 0x1884548c4630c0a) (w 0x8d42ce4a93951e 0x11341f985af0026 0x15c45424a95870a 0x23a2542c4990ace)))) (q (q (q (w 0x15042268a95018a 0x117c5494a958b76 0x20ac30b8823152a 0x1fe426584fb150a) (w 0x1504536859f1066 0x76c2b44a958b76 0xadc2f74a978af2 0x2a5c0e38a998c0a)) (q (w 0xe1430b85af1046 0x1fe422284431056 0x16ec2a08a6d1066 0xe1422f86209537) (w 0x2a4a54ec5ab0c02 0x20bc54a8a938956 0x2a6c4168a9d1072 0x29b441987f9151a))) (q (q (w 0x1e143c38a56952b 0x295e27d862f0f0b 0x295a371c6e306ed 0x2a7441c859f0bea) (w 0x14d252bc83314da 0x291c26a4a9b8e4a 0x94c2ce83c1153f 0x2a14226837f0b72)) (q (w 0x167c52b85ef0196 0x2a342dd8541085a 0x2a7441c84fb0996 0x29b4549883314da) (w 0x295e41787f91066 0x14342f782e114a9 0x15e453c8a91038e 0x255c1c385670ae2))))) (q (q (q (q (w 0x16ec2a0842d0b3e 0x20cc5368a9d1072 0xffc549841b0ff2 0x20ac1c2882f0b5e) (w 0x139c222844309ba 0x2a545468a57105a 0x255e53688330ff2 0x19362e0864d0c5d)) (q (w 0x29562b480390731 0x4fc4124a578ace 0x2a16300863894db 0x2a4610583c10b35) (w 0x1292549c13f0655 0x1e445344a95870e 0x13ec3c7c6450f1e 0x181415b85f08f23))) (q (q (w 0x2a7609f84d894d3 0x16a2373c6e706ed 0x1a340c44aa1848e 0x14da346c6dd01b6) (w 0x2a8e20389819302 0x13ca38cc72f0e31 0x29bc3224aa582a6 0x2a9e28a863894df)) (q (w 0xf6253aca750a69 0x2aa62cc859700ce 0x20e2537ca6f064d 0x2aae27a84fb0c72) (w 0x1022556c3c10b2d 0x286c26b4aaf8dfe 0x1b2c3194a1b8c8a 0x2094413833f064a)))) (q (q (q (w 0x71c127822906c6 0x82c41987f90af2 0x1b2e17182a70bea 0x6454782c103cd) (w 0x15a452b80390926 0x20e427d86cb0ace 0x17cc03385ed0c7e 0xfc441787f912f6)) (q (w 0x299c1c283d1105a 0x255c2a085971066 0x1b2e2dd86490b76 0xd823fcc3870811) (w 0xd41844a67862e 0x26240c34ab18616 0x24060ff89009567 0xb2a4cdc0bd1335))) (q (q (w 0x69c0f342cb8356 0x18462a9861083cf 0xb222a1c1ad0a85 0x6a411a42c98356) (w 0x8e60d48238846b 0xb3211bc1a9046d 0x6ac16342cd8356 0xb160d582c4858f)) (q (w 0x16e22dbc5510b6d 0x15442d945b98aa2 0x16d62a885b48b67 0x22f24f1c52d13c5) (w 0x6a44e34ab586ae 0x8760d0821c938f 0xf3a1c7c36d071d 0x68410f43cf86de)))))) (q (q (q (q (q (w 0x15d62a38574843f 0x17f22ffc54b0bfd 0x68c15745fd8a96 0x10ee1b8843a855f) (w 0x10e221bc371086d 0x68410d443986e2 0x7460cf81d08437 0x14fa0e7c19f039d)) (q (w 0x69429e453f834a 0x110607884408a7b 0xac252fc0f314bd 0x6a451b42b18346) (w 0x26fe0d089be946f 0x12fa510c36f1441 0x195400544bf8c2e 0x195e32b800a8cab))) (q (q (w 0x2a327c64f0015 0x194c00546518ca2 0x9633280248017 0x6d202bc66b00ad) (w 0x1a440da46538d1e 0x19ae34981b48ccb 0x6d2347c6950369 0x1b841bb41b58d2e)) (q (w 0xdde37283768d23 0x18621d6c6f30759 0x1dd430c46938ef2 0x1a5e3bd86188d2b) (w 0x191230cc7730c31 0x1e5c32246e18f36 0x19f63c3867c8c8b 0x9233bc77d0ced)))) (q (q (q (w 0x1df41d640258efa 0x19c63af8670875b 0x19fa02bc75f00ad 0x1b7433a467f8e5e) (w 0x1a0636e86808ceb 0x1baa36ec77f0e65 0x1dfc34d46e58efe 0x1a863bf86a08d37)) (q (w 0x1cd230cc77f0c31 0x1e0433646eb8f02 0x1a8e3c086a28cdb 0x193a379c7810ed5) (w 0x1e04332464f8f02 0x1a463c086908ccb 0x19aa328c7770ca1 0x1ddc371466b8eee))) (q (q (w 0x19a63aa86688dc7 0x1a3a005c7550015 0x1d541bb468f8eaa 0x1bbe39186ee86ef) (w 0x1b9a32ac7230ca9 0x1b4433746e78e46 0x1a7e368869e8cdf 0x1b3a354c6d10d51)) (q (w 0x1b4432b46cf8da2 0x69e0d380188caf 0x620ddc1bb0031 0x67400c41ad835a) (w 0x6a60d48018833b 0x620d5c1ab0031 0x205400c41b98372 0x1c8e40e80188da3))))) (q (q (q (q (w 0x62397c7dd0031 0x1e8c00c47339032 0x4600881c68033 0x71a00ac015038d) (w 0xdcc29f4017802e 0x14f61b9853c838f 0x14f20e3c545038d 0x15342a1453d8a8a)) (q (w 0x191437e840a8a7f 0x1cd64c186fa8a87 0x28b23aac931064d 0x6aa3afc76311c2) (w 0xd723b5c0150022 0x18c11b4773867a 0x1dde06483308eeb 0x171a3bcc8d50da5))) (q (q (w 0xc8c2c4477b91be 0x1dfe32e85c68efb 0xc3a3c0c715030d 0x1d5434247878392) (w 0x1e5e2308a0a8eab 0x1e6e2f784630be5 0x102c3d1c987030d 0x3ac07386568fbb)) (q (w 0xd3c32c48158312 0xe341c489469033 0xcfc32e835e903b 0x2ade2818a349417) (w 0x113255cc9ab0b8d 0x32c2264abb818a 0x1dfe3bf835e957b 0x266255fc77906c1)))) (q (q (q (w 0x2b0600a80170022 0x101a561c42d0be1 0x2b1620f87a38f46 0xc22563c2111271) (w 0x1dea564c61f0ab2 0x3ec4cc4acb8b42 0x10b42764acd81f2 0xe5c2544acf8252)) (q (w 0x23c44ad818495a3 0x2b564ac863295a7 0x1a1256bc4351441 0xf1c3314ad595aa) (w 0x1de41ae46638b42 0x2b6638a84d68ef3 0x2b6e2e086f90809 0x165a4efc59f13bd))) (q (q (w 0x94c2dc4add8b3e 0x36c2534adf8b3a 0x18e42cf85c095c3 0x2b9601881a695c7) (w 0x1cfa47bc2a711ed 0x3044cc4ae78dce 0x2662574c4a314ee 0x13ac27680c100ca)) (q (w 0x10f4575c4a314ee 0x2bbe2d0879295db 0x170246fc8df0b81 0x182c3104af18b42) (w 0x2bd609484ee95e7 0x13aa57bc60b0c71 0x10b42514af98782 0x2bf62fa862095f7)))))))) (q (q (q (q (q (q (q (w 0x2bfe1b0865d0b91 0x2c06097850309ad 0x5fc0bd80bb01ad 0x2c16376838e9607) (w 0x2872560c8331581 0x100c2994a1d878e 0x260c48f848309aa 0x1e5452c88f10e12)) (q (w 0x106c20344038866 0x147c2908384960f 0x1f7c585c63f1613 0x1352586c833025e) (w 0x16ec21685970782 0x1362587c6cb0a82 0x1c944958b11961a 0x16843174b138a66))) (q (q (w 0xe1c21684a0962b 0x12840628450962f 0xb8c1984b19894e 0x2c7621684d69637) (w 0x159a58fc53d0bbd 0x16ec4664b218722 0x2c8e4bf8406919b 0xf1c3894b258e4a)) (q (w 0x2ca62a08596964f 0x76c1874b2b8b76 0xf9c1f18404965b 0x2cc61f983da965f) (w 0x2cce20a83890811 0x20cc1c284430d95 0x1b8c38f8512966b 0x111c0a689988e3f)))) (q (q (q (w 0x2cde29684eb09de 0x13b459cc129030d 0x2cee29684f5088a 0x266259ec0fb15a1) (w 0xfac5504b3f888e 0x2baa550c5c10b92 0x1d02575c52d088a 0xf4459a4b418cb2)) (q (w 0x2d163c286329687 0xe4446683bb0941 0x1343254b478d96 0x54c1eb84f09693) (w 0x2d361e084069697 0x255c12983790b71 0x16ec2a08b290b3a 0x7941ca856e969f))) (q (q (w 0x16ec2a082c11332 0x15bc1d88568872b 0x2d4628685348763 0x150459483f11551) (w 0x2d561cb84a696a7 0x8cc5abc14b0665 0x13bc064844e96b3 0x15c41c3856696b7)) (q (w 0x17c4094815896bb 0x15c42b34b5f89da 0x2d8e29d8b5c96c3 0x120a5b2c33f1325) (w 0x32c3bb4b67885a 0x2da611483328eef 0x2dae1bd83911631 0x13ba5b6c42d0bc1))))) (q (q (q (q (w 0xf6c2774b6f8782 0x2dce15f830896e3 0x14da5bacad90309 0x7d42ba4b778a1a) (w 0x146c28b838496f3 0x19ac352821c96f7 0xe4e1c984a696fb 0x1424573cae70ae9)) (q (w 0x14e40fa83a70a0a 0x247c2e085c70a6e 0x2dfe32288f11356 0xd1c29b891b0c69) (w 0xe40f34b818a1a 0x14e201cc5690ace 0x2dec3ef4b838956 0x15d410d839b1702))) (q (q (w 0x161c3a086a50796 0x173c32c866b1452 0x18d40fa82430bf2 0x16842e085c70c5e) (w 0x26bc3fb88311066 0x256439589ab0e4a 0x2e1627a85370e4e 0x2e1e1c884c1094d)) (q (w 0x235c5c4c4ab0c41 0x2e3620d85369717 0x2e3e478891f09ea 0x2e4626084bd0709) (w 0x2d52590c5771641 0x12b42994b9381f6 0x106c5a64b958a0a 0x165c2cf8b7e972f)))) (q (q (q (w 0x17725ccc8291062 0x14dc569862908ee 0x247c3ca87670a72 0x26ac2e0861311e2) (w 0x18a64fa86130c8a 0x13c42168afd0bb9 0x2e6429d86290252 0x19143b386fd172e)) (q (w 0x20e4417841b0f2a 0x14b441586130b76 0x18a641b882d151a 0x2e662b383af14ad) (w 0x2e6e26384c50709 0x14e25cec2e30c21 0x106c46c4b9f923e 0x18a45d1c4ab1743))) (q (q (w 0x2a34296882b0c26 0x18a6417882d106e 0x2e9623383f71181 0x1e3a5d3c5770c49) (w 0x184c5c74ba98836 0x18a4546852d1056 0x18a6416882f106e 0x18fa5adcb5b09d5)) (q (w 0x27d45504bab8b5a 0x14dc29c84570962 0x2a8631388291062 0x247c546852d1056) (w 0x15f432288f11356 0x14b45464bad8836 0x2eb45d7c6131056 0x2ebc5d14bad906e)))))) (q (q (q (q (q (w 0x20b44178837175a 0x20c45bf46298c52 0x2cfc2504bad9052 0x29f41c2838707a6) (w 0x18941e085710aee 0x14b44198aed166e 0x2cfe19f835c94fb 0xe9c5d7c1f515cd)) (q (w 0x1f7a5d8c5c10b8e 0x2e4c29b850d14fa 0x20ac29686151046 0x20e420d8bad0c26) (w 0x27d42e04a7d906e 0x29f439589ab1767 0x5242764a7d8836 0x2cdc1e98999088e))) (q (q (w 0x168453e4b378a5a 0xcfc1af4a7d9072 0x123c57c8a4c976b 0x2be629684ab070e) (w 0x18bc5dbc5f50c3d 0x79459b87df0a1a 0x2e442b88af90ad6 0x256441588230b82)) (q (w 0x1c9c30986151356 0x20cc29c8b7f0e56 0x12ac41c88291062 0x20dc53e85a10836) (w 0x20b441c88350a7e 0x170253ec629105e 0x106c2b88b7f93b6 0x10225dcc82f0c4a)))) (q (q (q (w 0x1d5c5dc4bbb88f6 0x2ba25dcc8d514fa 0x14b427584ed07a6 0x2ef620d840895d3) (w 0x20bc5bfc41b16fd 0x129c2ad8648977f 0x20944708a4101b6 0x13bc5df81530ec6)) (q (w 0x2ba4223899907a6 0x15dc1c28b370fbe 0x2e4c57688330ae2 0x20ac41186250a5a) (w 0x20dc5dc86130c2a 0x2e0a574c82d14fa 0x186c5714aed8836 0x183430f4ae38ae2))) (q (q (w 0x2e0e2d8863e966f 0x15ac0ed8b371582 0x208c5c88af915c6 0x26ac30986151056) (w 0x2bb4392872b11aa 0x29f457488330836 0x14fc417882d106e 0x16845d64a7d8c52)) (q (w 0x20d441b841b170a 0x2e445d34ae99072 0x14645c786131056 0x18a453e8ae90eba) (w 0x20bc41688371066 0x292e1e88a4a8c53 0x2b0253ec60d0c79 0x31c1644ae9951e))))) (q (q (q (q (w 0x2e3e1978b858666 0x2eb632986a10435 0x2ee63ca87670bb9 0x2ef256ec3c115b9) (w 0x178c05a8a21071a 0x10cc30987f70a7a 0x20c41e186e70e6e 0x1c643b384d71052)) (q (w 0x23c43ca8a1f0dfe 0x10cc20184b1095a 0x13ec2be88370c26 0x2d641786291072) (w 0x118c201c55f0949 0x3dc3128621061e 0x18bc4f985c08e6f 0x1c9c4ac872b1356))) (q (q (w 0x3e45ac8998943f 0x208c21684a501f6 0xe1c3ef88250c2a 0x136445f812f027e) (w 0x24ac4bf84fb09aa 0x10b42524bbf8e4a 0x2f060c284d701b6 0x2b045e1c2b30661)) (q (w 0x4a409f88250452 0x166c2cb85571782 0x18942bc8bbf0782 0x23844958a1f0b3e) (w 0x13ec29b87310e4a 0x1e4430a88230c8e 0x20dc41c86290836 0x20bc54680b51056)))) (q (q (q (w 0x106c2be8aa0816b 0x184c46a87250eae 0x2a8605a882f106e 0x2eac310860d15d1) (w 0x167c5d94ae989ea 0x2c1c2698bc09767 0x155c3124bbf8722 0x13641e08597178b)) (q (w 0x16ec5df8b0d1782 0x24ac4bf873111c2 0x1cac4d58bb30e4a 0x2a844158ae90a6e) (w 0x2d4417841b0c52 0x2cdc1148ac09543 0xf042bb88250b36 0x135c26a8b0d027e))) (q (q (w 0x26ac5d98a8f1542 0x14dc392872b1256 0x18a42dd841b15d2 0x172205ac0b5105e) (w 0x287c29b4a0b9416 0x106c574c5a11543 0x2efe27d88351767 0x2d441788390c52)) (q (w 0x2f1e1e38b069783 0x20d447886ff105e 0x29b25e4c629016a 0x82c26d81290666) (w 0x26bc2c285890bae 0x167c2e087571256 0x106c41b8835078e 0x175e2b884f50c7e))))))) (q (q (q (q (q (q (w 0x29b63ab897f160d 0x2f2e20d83c70b82 0x2f2c2cf8a871621 0x2f242bb841b0bae) (w 0x2d441a83c70ae2 0x18945e0882f0c52 0x2dac3238b20816b 0x2b5e2188ad68baf)) (q (w 0x2d4588c4ab11ad 0x6125e0c62909f6 0x15641874bc981b6 0x12ac27d87129797) (w 0xe2c2b983ac8e27 0x1944371866b007a 0x169c1a1821d0d4a 0x134c31786330656))) (q (q (w 0x174421884350bb6 0xf1c3fb88291062 0x4fc26b403d8792 0xf1c54688348717) (w 0x76c1598ac0875b 0x8a4566830f0616 0x167c2cd83c98466 0x174401e862f104a)) (q (w 0x185441186131056 0xf1c41a85bb0782 0x20941e48332807b 0x135a1e4c129027e) (w 0xf1c41a83c9007a 0x198449589590e26 0x1cc439287270e52 0xf7c3e0841b0a66)))) (q (q (q (w 0x20ac4118b910986 0x13ec5e086130c2a 0x12ac41b86291066 0x2e7c3b0403d816a) (w 0x167c218c5c10793 0x106c51384f50c86 0x20e425585710c36 0x134e05a882f007a)) (q (w 0x24ac254842d09b5 0x293c392838701b6 0x2c3420d8539149a 0x20e425586290b56) (w 0x13044198b91007a 0x2d441b86131056 0x15ac24b830e8ae7 0x18fc2d88ac103b6))) (q (q (w 0x2cdc4198b9109ea 0x185441184ab144e 0x15cc29f86131056 0x20bc01e883909a6) (w 0x2c4a269c0b5106e 0x26ac57184f507f6 0x12ac20d85390e56 0x15ce26088331722)) (q (w 0x1362371c4f51755 0x2c343718535125a 0x14fc0ed85ab1582 0x15cc59b85670ada) (w 0x18a426986470926 0x20bc01e88390956 0x20cc5c886151046 0x20dc309882b0982))))) (q (q (q (q (w 0x18a41d684d3816a 0x2e9404680a8875b 0x2eac127822b04a2 0x24040ed81e51582) (w 0x1e945e58b370ada 0x124c24a8b0d147e 0x16ac2cb859b075a 0xf041e388350b76)) (q (w 0x2e4426084c309a6 0x184c30a882b1046 0x12ac31488371066 0x20bc01e8839016a) (w 0x2d65d180b4807b 0x159a115c037140d 0xf405a43ad8926 0x291c587403d905e))) (q (q (w 0xf4459540b592ae 0x2e6424786ca89a7 0x23342a085bb075e 0x15ce20d8a86891f) (w 0x13ec2bb8957161e 0x181431046299072 0x18a6314803c8d97 0xe2371c8c70c65)) (q (w 0x260445f4713951e 0x23345a783870782 0xf427d86290836 0x2d0c5a746299072) (w 0x14b45a347298aee 0x112c2f947c1888a 0xf5c4cc8395104b 0x15a452b81e5169e)))) (q (q (q (w 0x185c41185410b76 0x20b439487c11056 0xe5601e882f0c52 0xeec4ab8aab0169) (w 0x2d6300848f0956 0x15dc4ab8b531509 0x132c05a861d0b76 0x2a1205ac601105e)) (q (w 0x20cc4ab86298eba 0xebc1dd88cc8f83 0x26062bb861c918f 0x2d441687c1118e) (w 0x2d601e83950c02 0xe5620d85a114f1 0x20e427d841b164d 0x12ac05a8835105e))) (q (q (w 0x295e27a863c8f83 0x12ac41a83c7144e 0x20bc3e0803d0c02 0x2efc41c47c1816a) (w 0x2b362cf863a9557 0xf43e088b11555 0x15d23e0c0b5105e 0x1db439e85fd06ea)) (q (w 0xb7c121868f0cca 0x171c317863503ea 0x1cac39389ab12b2 0x106c2d083950a66) (w 0x3840c243758b9a 0xfec1f984ea872b 0x2c3628c8a849557 0x1fdc41884ab06e9)))))) (q (q (q (q (q (w 0x2d441a8839007a 0x167c53c4375905e 0xeec3ae8a850836 0x187c25588330ae2) (w 0x20b441783750c02 0x12a21bac03d0f82 0x12ac57c8a4f01b6 0x106c29684ed0252)) (q (w 0x1b7c0e347f7888a 0x2b6c51483890dbf 0x7941874a798b42 0x266457cc0f315b7) (w 0x12ac2b88430961f 0x16844178b138836 0x1322593c0b5106a 0xde40a68149161e))) (q (q (w 0x2c3e3018a2309da 0x4c0a483db09e1 0x2d0e26480ff06f2 0x2664040814d02ed) (w 0x3bc0898115070a 0x7945608b43098e 0x179c185830903b6 0x180c58786471732)) (q (w 0x208c4198a690c3e 0x1f7c3fb882b0c2e 0x20b41ba84f50a1a 0x20bc01e80b50f82) (w 0x131c07f4b0f964e 0x53427783d3070a 0xc2c18481e51332 0x17942f48b990c8e)))) (q (q (q (w 0x2c3c22f844b0c3e 0x20ac30b88231066 0x13d428687df0fee 0xf43e0882d06ea) (w 0x1fde41c8b27105e 0x11142968aab1721 0x106c1e48ae29557 0x1fdc300861f0956)) (q (w 0xf4417837509ea 0x2bac27a8aa086eb 0x20d441c85a10836 0x15c457e864c8fef) (w 0x15ba550c5a10836 0xc3c18480370bce 0x5244cc81e50c42 0x13ac2788647029a))) (q (q (w 0x1f7c53c83c109ea 0x20c4550850d0a12 0x26bc01e85cd1052 0x1d8448f8b950eae) (w 0x106c2b885a10b82 0x534558899894f3 0x35c087830a95c7 0x17a4571817d02f6)) (q (w 0x14343ef80810c42 0x1b2c5508ac109ea 0x110c1c2844b0af2 0xf453c88330aee) (w 0x20ce15f83308fbf 0x185c41187df0c49 0x20e401e87f71056 0x20b41ba88b1106a))))) (q (q (q (q (w 0x20bc01e80b50f82 0x2d4530882e816b 0x123c01e43758956 0x256c59d88d6891f) (w 0x12ac05a882f11e2 0x1f0601e8375105a 0x20b44ab84d31669 0x1f7e20d8af089a7)) (q (w 0x134c41a88d50eae 0x2d441785710776 0x17c21bac03d06ea 0x123a269c6050576) (w 0x2ccc5d7437586ea 0x235c5ca85c70a12 0x1c9420d85a10fbe 0x23c437f88d50eae))) (q (q (w 0x20ac1ba8835091f 0x20a441888390f82 0xdd625580b5105e 0x2d44178a5711ad) (w 0xf41ba86010956 0x2e445558b0c86eb 0x13ec05a8ba88f83 0x20ba3fbc839105e)) (q (w 0x2d446a8725171a 0x295e1c388cc92af 0x20bc3ef87291069 0x2d446a87571072) (w 0x15c401e87f7105a 0x295e52b84088e53 0x20d42d08bb1091d 0x20a4418841b14ae)))) (q (q (q (w 0x23c437f88d50eae 0x20e42848505016a 0x13d4575882b105e 0xf43fb882d12ae) (w 0x18ea05ac72906ea 0x22c405a448f8c02 0x17ba01ec03d06ea 0x2c8205ac5ed157a)) (q (w 0x3f21bac5410b76 0xb5c2ff4729801a 0xe122eec5dd0bc6 0x2bdc1c247f79392) (w 0x4ac40a48318eba 0x14a42e34839830e 0x295e5bd84ee92af 0x29e614582910cb1))) (q (q (w 0x170a550c0ed0311 0x187c1b1857104ee 0x2af60c883649557 0x2b06373876f0bf9) (w 0x29724f4c3f113d1 0x544279443f887e 0x1adc1574ae38896 0x1ade22f8450855f)) (q (w 0x79a575c5f50bc1 0xfe41c24af783fa 0x2c3e2bc861e961b 0x23e4593c5290b91) (w 0x10cc2414b33884a 0x2cd647f83308907 0x38c4a1c4331285 0x24bc1944b3b8c26))))))))) (q (q (q (q (q (q (q (q (w 0x2d0e1538308925f 0x28625a3c60d0c41 0x1e0451a4b4f81c2 0x2ebe12a863a973f) (w 0x18425d8c27706c5 0x2f0630f8bbf88d2 0x255e212895711f1 0x135a57ecafd0c65)) (q (w 0x3140d34bcb826a 0x78c1394bcd806a 0xfa422c82da979f 0x5a40b381f1048a) (w 0xb6e1058260848b 0x24821f4c50d14e9 0x14da22cc3510a1a 0x248c5da49218e62))) (q (q (w 0x15042ce4a7589f6 0x197632e89e497a3 0x9825e9c3c71085 0x4ec32b48db91b6) (w 0xb743194bd5826e 0x194a5ebc34b06ba 0x19525ecc27904fa 0xd725edc139027a)) (q (w 0x6d25eec3390632 0x1ff25efc27904fa 0x2f864248017002a 0x2bda5f1c14f0665) (w 0x292257bc03104d2 0x445f04be589fa 0x11a422f85ec97c3 0x2fa6044827297cf)))) (q (q (q (w 0x2f9a5f5c22f0665 0x117c2264bed8a82 0x9cc4e3827497df 0x13bc06484ea938f) (w 0x14e448d863097e3 0x2fd60eb856897e7 0xcba55dc45f1575 0xfcc1ec4bf78576)) (q (w 0x2f825fcc59d0b32 0xb0c1984be19092 0x2ff60a3817897f7 0x29c05582030765) (w 0x2ffe0688bfc8767 0x30060bd80bb02fd 0x2bc10383bd004d 0x2ca42a08ade804f))) (q (q (w 0x1ff447f882495bf 0xaec30285ee9653 0x30160eb826e9807 0x301e19980c7065d) (w 0x1f3a604c12f030d 0x13b2605c3170986 0x7241314c0d8eba 0x304615685de981f)) (q (w 0xb22609c94d181d 0x25341304c1585c6 0x30663598262982f 0x23b64f2821511d9) (w 0x306e1c2846709d9 0xb1260ec0c30355 0x307e2f985ed05c6 0x17ca610c5a30c61))))) (q (q (q (q (w 0xb8c2f94c23888a 0x26f2612c4450bda 0xb142f94c27847e 0xcca612c445184a) (w 0x284460d4c29845a 0xa4c32e8bb49837 0x30ae0f0830e8cbb 0x30b619f833110a9)) (q (w 0x30be0d481a704e9 0x159c2b7820103cd 0x30ce10a825e9863 0x211261ac33d06bd) (w 0xe5c2b74c0b9816 0x30e63628324986f 0x1eba3a2c7450b11 0xe441c24c3b884a))) (q (q (w 0x30fe1fd8524987b 0x1ea2620c63d0c76 0xab42f04c43850e 0xc1410589f0988b) (w 0x17d4255861c93e3 0x31264a6825e988f 0x299a625c2ad0601 0x15144de4a67850a)) (q (w 0x30e41324c4d86e6 0xc4019856e9873 0x128c1c88c1a989f 0x15c42e14c1b8952) (w 0x314e1418bb498a3 0x2a94227846109dd 0x2d0e0e48b4298ab 0xc9262bc1c904bd)))) (q (q (q (w 0x225a62cc2a90686 0x1b44de4c5b8b36 0x16ac31d406b80d6 0xe141dd861e80db) (w 0x1b65f3860100da 0x18840368551091d 0xfcc2ce406d8c02 0x107c2e449bd8b32)) (q (w 0x10c620d843098bb 0x2c9620d8b250a71 0x8d40068a071861 0x216409687ec98bf) (w 0x12fc4424c618862 0x2112631c5710862 0xe1c6318c658862 0x8c40d581e30ade))) (q (q (w 0x15e43b582bb18be 0x15442cf85af0ae2 0x2cac56f859d1732 0x16ec24680b509ca) (w 0x17b4065806d151a 0x2b7e5f384ab0bde 0x220a5f3c0e1132d 0x188262fc8430c2e)) (q (w 0x27743704adf95be 0x21ca631c33f13bb 0x1c8a633c7b7053a 0x31a645680150022) (w 0x31ae2cf84f50c7d 0x31b614c82950021 0x31be14c82950ed5 0x217400a80111001)))))) (q (q (q (q (q (w 0x31c62df82709003 0x9ba639c735080d 0x5400881a9034e 0x9bc02e8ae498eb) (w 0x5c4004ae584e2 0x31de6038ae49003 0xcca63ac01718e9 0x11842284c7798ee)) (q (w 0x5c40244e189c2 0x31e64378011002a 0x31ee0ef80f30621 0x15ba63ec3b10731) (w 0x15042b44c7f8a82 0x320e1fd85b69903 0x242c642c63d0c76 0x18fc12985b6990f))) (q (q (w 0x321e643837f08da 0x322613a8225138d 0x1fd2645c2210665 0x1f8a646c4fb09fa) (w 0x71a647c85909fa 0x1012648c6590e72 0xf1c2034c93878e 0x1ed414b876a992b)) (q (w 0x28441ed48a99152 0x77c18843db89e6 0x32662de8bf8992f 0x226a64dc5bb0ad9) (w 0x323664687eb0a1a 0x320a64ec7670bc1 0x320e31e863b045e 0x2b0a64cc22f1931)))) (q (q (q (w 0x32344d64ac38bea 0x2fec06485f0935b 0x128c53b80fc993f 0x2f3e6278bce9943) (w 0x109a651c1d517d1 0x9ca652c3f9076e 0x191c653c02f006a 0x32a61878309183a)) (q (w 0x13ba655c75d0a49 0x10aa656c3d7029a 0xcc2214c42906f2 0x10ae1718a3900c6) (w 0x191c129825504dd 0x9cc02f8238995f 0xea400e803e9963 0x107404b85390812))) (q (q (w 0x32d6306863a9967 0x13b265bc3c709b1 0x168446f4cb9829e 0x32ee28c863891bf) (w 0x15a265ec2150b0d 0x15dc1c24cbf8af2 0x330e032815a9983 0xb2a662c317157d)) (q (w 0x331e17185e90196 0xc22664c3c71169 0xef40544ccb85c6 0x228425987d4999b) (w 0x1f5c25988a2999f 0x334e14a836299a3 0xb2a02fc05f04dd 0x335618783090186))))) (q (q (q (q (w 0x240a66bc5bd0c91 0x17c13949038462 0x33661ff808280bf 0x5e40bf863f00b2) (w 0x814100827299b7 0x1dee149877a99bb 0x337e2a681d718e9 0xe0c2a784c90c39)) (q (w 0x30721bec37d0aa6 0x33861988333045a 0x2b9a671c5bf0c91 0x33962a3836d0712) (w 0x1a6c348800703a1 0x7bc2ba873b0e7a 0x276c2e340078a8e 0x235c3ab8ce789ea))) (q (q (w 0x18f2674c41b11aa 0x16ac31f4ceb8c12 0x33be1d7856c99db 0xe12678c12d0fc1) (w 0x34c093460f8c1e 0x124455d4cf39736 0x138606484e09577 0x25d249ec52d1279)) (q (w 0x181c55349758b7a 0x1dae00b876a8c0f 0x325a553c5bf1809 0x13042eb4c0581f6) (w 0x120e30984828baf 0x240a626c1a51899 0x152c56049038b7a 0x325e0e28cf29583)))) (q (q (q (w 0x327a39bc4bd0e6d 0x16ec5a94c9f8586 0x33ce30988d496a7 0x263a400c85d1001) (w 0x13d42764cf58b7e 0x23342a08a5499ef 0x33e648f853494ab 0x1e7a67dc41d0f71)) (q (w 0x94c11c4cfd883a 0x2aa267fc26f00be 0x1534554c3810aa2 0x340e4ac89e09a03) (w 0x8d2682c06315c9 0x25ec5958067049e 0x342606689389a0f 0x33525a0cb410ae9))) (q (q (w 0x107c3d94d0b83fa 0x187c171830a9a1b 0x34460f083089a1f 0x26f42dc4d13856e) (w 0x5c61745b98b32 0xa5414c8c6d002a 0x31f663e856e98db 0x162a68ac3c709b5)) (q (w 0x3040aa4d17878e 0x17c017808a9a33 0xef40254d1b84e6 0x2161ff80849a3b) (w 0xcc268fc0c10661 0x7044d287758eea 0x348e07b830a9a43 0xcba692c52d0c91))))))) (q (q (q (q (q (q (w 0x88463b4d2784a6 0x5400b81ac9a53 0x1daa695c54d0022 0x5c0d34d2d8566) (w 0x34c620f87b69a5f 0x1362699c68f0d99 0xa641b14d358782 0xccc03281549a6f)) (q (w 0x16f463b4d39980e 0x34f64258d3b845e 0x195a69fc44514ed 0x53c2774d4181be) (w 0x1c9c2868d029a87 0x35164d585c89a07 0x166a6a3c08904e9 0x352e1e08d498b76))) (q (q (w 0x353614f82a11a59 0x2ac26a7c2bf065d 0xd41854d519a5a 0xc2a6a9c2bf16e6) (w 0xd40ec8d559a5a 0x16fc1cb856c83b3 0x35662718d389aaf 0x356e30584670c41)) (q (w 0xc3a6aec0f30245 0x18926afc031005e 0x18426b0c3b7076a 0x9d26b1c2bf0566) (w 0x9542cc4d6583be 0x3e41854d678b72 0x33de2168cf69ad3 0xc2c18781db1a59)))) (q (q (q (w 0x35b63ab89e49ad7 0x4546b7c49501fd 0x8140fe8625061e 0xcc41b183651a5a) (w 0x135c56186329ae3 0x2f065e086249587 0x2f026b9c15115c9 0xab41814d758af2)) (q (w 0xe6629683989aef 0x1efa6bcc93f06b5 0x443e98015002e 0x12040c447bf8fa6) (w 0x17843b28a588fa7 0x2f3e3238bce9af7 0x7dc1d484ad1271 0x14e429b83ed0492))) (q (q (w 0x25404b835f06c2 0x230c33886d30e4a 0x74c18742498d12 0x35fe1108c069afb) (w 0x360600b80110351 0x6526c1c2b50611 0x1faa6c2c30f01e6 0x61c47d8d87825a)) (q (w 0x8543a288fc9b13 0x2ede2b88bb68e8b 0x22426c5c6010c3d 0x4fc6c34d8d878e) (w 0x28661e38a189b0f 0x363e07680e10f95 0x364641d82151095 0x5400b80111021))))) (q (q (q (q (w 0xc411c82709b27 0x38c42a4031801a 0x38c42042398f8a 0x212a6c7cd8f0f86) (w 0x23d447d4d95992a 0x227c6c94d9784c2 0x25ae4b582609b27 0x101a634c01718d1)) (q (w 0x1b82492c261124a 0x111460d4c499892 0x234c5c64c1b8a5a 0x366e142835e9b33) (w 0xc126cec31706b9 0x8726cfc0b10556 0x3686192832700a2 0x6d26d1c1ef0ae9))) (q (q (w 0x36962a581ed05ba 0xd42158d1f034d 0x369e17183090616 0x268a6d4c6051145) (w 0x20bc4358dab850a 0xc2c06d83090392 0x9dc4d14dad85c6 0x20bc6d68daf86c6)) (q (w 0xc2c06d83090392 0x18546d44dad85c6 0x36ce38a8b009b63 0x62451880e10f9d) (w 0xcc442c812d0fda 0x23c44ad868b0252 0x36b44228db105c6 0xb6e35782da9b6b)))) (q (q (q (w 0x9826dbc2ad1b51 0x21ac4178db9850a 0x36c46da86e1129a 0xc126ddcdad108a) (w 0x36de4228db11b6e 0xaac29e85df1b51 0x6d432c86550e72 0x21ec1098215041a)) (q (w 0x17d4167880f113a 0x7340e587950ece 0x36c437086bb1b6e 0xab46314da9908a) (w 0x181445288a31b6f 0x20bc6d48db10c1a 0x36d44358dad108a 0x28e41058dba9b53))) (q (q (w 0x22126d4cda910b2 0x21626dac52d01da 0x256c105832f11f6 0x36c417188f11b76) (w 0x21146d48db51122 0x10cc6224da99b5a 0x1fa428e863c988b 0x22326d6c88f1106)) (q (w 0x2e226d8c6150c2e 0x36ee31985350bea 0x18726dec12d14dd 0x32f22a9c5530a9e) (w 0xafc2f84dbf8b42 0x370e14f83669b83 0x13626e2c41f1595 0x954055492f925e)))))) (q (q (q (q (q (w 0x7541394dc784ae 0x372e10a8d969b93 0x20626e6c5050dcd 0x297c6a848198696) (w 0x373e10585889aa3 0x20226e8ca790ee1 0x2b026e9c2970536 0xd74284850505ba)) (q (w 0x37562d089e10c62 0x375e28485050dd1 0x374616e8dd10bf9 0x256429b86310a0a) (w 0x17043b08759123e 0x37661eb859c8eb3 0x33526e6c5091b99 0x29e439c4ddb8b9a))) (q (q (w 0x377e0fc8b409bbb 0x1b7a6f0c2b90661 0x142428285cf0846 0x26ac4f0863113ca) (w 0xd7c36a86d712b2 0x17041d385388b9f 0x16842e74de38846 0x73e00f81ce8b9f)) (q (w 0x170c21082411175 0x74c4044de58b92 0x15bc01b8c7c9bcf 0x37ae116832e9bd3) (w 0x26ac6f6c41b13c9 0x24726f7c35f0dae 0x1c40ba4df1828e 0x37d61d285749be7)))) (q (q (q (w 0x36c26fbc5c30b8e 0x18b429b4df98a82 0xfac2d44dfb8b8e 0x268604389a08b53) (w 0xe3a6fec9d30b0d 0x2c1a6ffc6570de2 0x10da700ca5115ba 0x14343f449cf939e)) (q (w 0x381609d864a9c07 0x381e44585410bdd 0x150465fc1d7197d 0x382e4048e098b7a) (w 0x222c1128e070c0a 0x22346d88db69c0f 0x82c43388411c0e 0x37f66fe86449b6f))) (q (q (w 0x378c6ea4e078b42 0x1b6c48f87570f06 0x161c3a58749135e 0x221410588770b42) (w 0x219c19f85ef0a76 0x37562e688551b6e 0x17d4433833f15dd 0x38366ea88551b6e)) (q (w 0xbbc0e38ddd0d69 0x26bc1928c590b0e 0x1e343c186db0cc2 0x17d470685a10c62) (w 0x210440388871baa 0x36dc1058867067e 0x318a6dbc5cd10aa 0x36c415688550416))))) (q (q (q (q (w 0x219c4208db7111a 0x17d43c94db790aa 0x25ec2a0859f15be 0x1e4e4458867067e) (w 0x1e6c1c288c7174d 0x22243c98df9137a 0x1e4e44585bd1082 0x36c4433833f0ef1)) (q (w 0x1a946d04dd59082 0x19845b2823d0cd6 0x201c44386e118c6 0xc541898ddd867e) (w 0xab46d888671baa 0x96c3c98841111a 0x15c462385388f27 0x1f7c20d8631188f))) (q (q (w 0x26ac48f8e0d8b42 0x1b5436b86d912b2 0xcfc442835d1c1f 0x187c58986209c23) (w 0xa2c5a08a509627 0x26ac48f835f1bc6 0x1e343c4878b0db6 0x168458985f50c62)) (q (w 0xcfc4038887110a 0x21047088313062a 0x10da3c5c79310ce 0x178c34785f70e0a) (w 0x84409b813f0bbe 0x29646318a6f0eca 0x3a43cc4793867e 0x8641088137189a)))) (q (q (q (w 0x221c6318a6f0f26 0x866156833f100e 0x1e2e42a8db70f15 0x1e4e441813f14dd) (w 0x1132589c29318b9 0x1e3a226c5f30f36 0x1fa4286879b883a 0x38460e483049b6f)) (q (w 0xf8422983a31581 0x18cc29b85350552 0x1c941938a4509ae 0x230c498898312b2) (w 0x27fa709c4fb0d0a 0x1ebc4048c5d0c0a 0x9dc14c829d052a 0x25644c18ac29c2b))) (q (q (w 0x1a244d58e149587 0x210451887cb1212 0x385e0c783689c2b 0x1ebc70cc19106d1) (w 0xee01d80929c37 0x38763f48e1506c5 0x387e3c58855025a 0x230c710c7251719)) (q (w 0x1fa40c3850d1c47 0x221470f83631c2a 0x24243e54e158f16 0x4b447087e91462) (w 0xab46d88a6f0dc2 0x387e42a8841111a 0x10944d5891f1bf5 0x1ebc442864511e2)))))))) (q (q (q (q (q (q (q (w 0x387c1b18277053a 0x38546fdc8411b62 0x24cc0c5478b8f16 0x1e3a70fc3291c2b) (w 0x25ec4454e258a1a 0x3a43254e278b3e 0x4ec32987991c53 0x7c411e8313026e)) (q (w 0x2d94631877914de 0x82c7134e2b867e 0x247c1928e0d0b8e 0x1b6436189591356) (w 0xd7c36986d50dae 0x1672713c41b067e 0x82c4458df9172e 0x26ac48f83251c1a))) (q (q (w 0x1b64361897f12b2 0xcfc36986d50dae 0x1c947068da09c5b 0x230c49889591356) (w 0xcfc12d86850d12 0xbd432986a10312 0xa44716835d0626 0x21dc7158e270516)) (q (w 0xa9c4208807110e 0x21543c585bf067e 0x3772350c88510ce 0x375418a83130432) (w 0x2104350888d1b62 0x219c3c582a704b6 0x256c0c3421990aa 0x1a8609683270d92)))) (q (q (q (w 0x86470e8da1868e 0x1e2e42a878b054e 0x375609f84fb0305 0x86610c878b1bf5) (w 0x123a3c5c6010c79 0x31ac29b4ddd84aa 0x26ac48f8c6b8b8e 0x17c26fdc6d70db2)) (q (w 0x325c4044e0d963a 0x389e3c5888e9c3b 0x260c7064e2b8432 0x18dc09f88fb0d0a) (w 0x13d428e8883091e 0x86444788551c56 0x38b646181869c1b 0xd7c0968e2f8da6))) (q (q (w 0x1fa44338e31867a 0x38ce13b88551c1a 0x33fa71ac7151469 0x25e46c585410ab2) (w 0x86444785bf0c72 0x864300888e9c6f 0x38ee71181869c73 0x221471c8e3709ea)) (q (w 0x38cc42a87e9025a 0x13742f84e0d9c1a 0x1b4c46183949c67 0x38de1908944872b) (w 0x38e631e84c71611 0x4a409f84ef1105 0x2f2e27e8bca9c7b 0x194a2ffc4550bfd))))) (q (q (q (q (w 0x10943bd4e3f8d36 0x954404829b0f5e 0x36b4306863f0b3e 0x2214478895b11f6) (w 0x5744208db1111e 0x2a3c404477b90ce 0x390e1058aa69c83 0x36c452c8931064a)) (q (w 0x3842722c88d055a 0x31342768caf01d2 0x18fc11e842d1012 0xc942ef85e10c1a) (w 0xc4c09481370276 0x24c43b286bb062a 0x264c3bc8a6f1c8a 0x219c3c98a590dc2))) (q (q (w 0x210444682ad1b62 0x223c3bd863d0bea 0x23623bdc8550432 0x294420d857114fe) (w 0x221432289ab0b3e 0x223c4208db10c7e 0x36f2708ce0d0432 0x210444682ad1b62)) (q (w 0x1dea6dec867067a 0x1dee10c888f0f16 0x1dec3f4878b1b79 0x1dee42a8219111e) (w 0x5f4321818d19b1 0x2f40e082e302f2 0xb341638013018e 0x63412b8cd8858f)))) (q (q (q (w 0x31c05e817902fa 0x179c6638c1f0026 0x1fa4163863d0c7e 0x2154708877b067a) (w 0xb1e4338219111e 0xa9c1568e0d1119 0x2db2166c84110aa 0x36c44a2477b8bea)) (q (w 0x1f2c6c783171c56 0xb344338841058e 0x2db64ad88fa858f 0x336609f83270d92) (w 0x61a6dec51d1106 0x1a843f44e0d825a 0x4fc71746a19b7a 0x1a9c1e3821c9b7b))) (q (q (w 0x15422983e10dce 0x2a7426b85350a6e 0x24c44c187250656 0x4fc47d86851186) (w 0x2c24441839b110a 0xcec19e87e90a3a 0x222444388770d42 0xb1c27a886704b6)) (q (w 0x8644478855059a 0xd741778326843b 0x363c5168882858f 0x2022166ca310a3a) (w 0xd8c14c829514fa 0xe6e10e8219111e 0x23841668e0d0fd1 0x1ebc21285370e62)))))) (q (q (q (q (q (w 0xd8c44284f5053a 0x223c1cd821d10aa 0x173c6df42198432 0xc9210ec285067e) (w 0x270a166c25f05f2 0x18c42cf897b0416 0x222c6fc8adf0bea 0x36c44d78959043a)) (q (w 0x2ed45b286d30daa 0x221c43b8885050a 0x219c19f882b1082 0x167c4e2421d911e) (w 0x21521cdc97b15be 0x29ba10ec219043a 0x1b8435d82ab1b3e 0x233c36182cc87c3))) (q (q (w 0xe6e2a0839a859b 0x6d429e85f90bbd 0x2c432b86550e72 0x312c6bb81cd0396) (w 0xbc40c445cf855a 0x4dc1558a708d43 0x192c13d8652938b 0x98413281cd0396)) (q (w 0x201c44388770276 0x99417b818a9b3f 0x8644158d9f14e2 0x2534478895b138a) (w 0x2104370866118b2 0x62217bc855111e 0x24c44ad832505f6 0x5ea4e2c6ad0d62)))) (q (q (q (w 0x1ebc03d8b7b0322 0xa1c40488830fd2 0x15e4094813f025a 0xbf41d885691c3e) (w 0x271413082650392 0x18142dd8df91112 0x20ac42a8df915be 0x210417b821d0432)) (q (w 0x38460e38dbe9b3f 0x2f54363873913a6 0xbf417c8e1f064a 0x21dc4e28265039a) (w 0x222c2e6888f100e 0x215410c882b1b3e 0x386a4e2c84105ee 0x367e1308277050e))) (q (q (w 0x81470dcb99151d 0xdac68382551012 0x256c48487cb031e 0x20ac4208d9f0d62) (w 0x18142dd821d0432 0x341e4208df915be 0xcaa6cfc1371c09 0x72c3298d9f1c2a)) (q (w 0x38160e682fd05f2 0x62e19082fb0315 0x21dc5ea87391c21 0xc862e6882b100e) (w 0xcac19080e91345 0x63c1b582770316 0x275c4ad89090f96 0x99435686b11262))))) (q (q (q (q (w 0x201c44388771c0a 0xd0c1a288411056 0x341c44583470fd2 0xbdc4e283470fd2) (w 0x87442a888f0432 0x222c105839a8317 0xbde46a8783042a 0xbdc190c323030d)) (q (w 0x62c44788f112b6 0xbde10c882b10aa 0xe142bb88c70e25 0x2b7c2dd8603137a) (w 0x85444582f71bf2 0x2154444818b0416 0x62e10c882b1082 0x72c17bcd9f0ca5))) (q (q (w 0x31641328345039a 0x19844a68a71064a 0x9dc70b439b8dc2 0x4b43f4894d04c6) (w 0x1ab6370866113aa 0x195439c8da5163d 0x1ab40e685cf17aa 0x275409b89090f96)) (q (w 0x198435d88f112b6 0x84c3ca87670dc2 0xab41cd8215041a 0xc8443b8887100e) (w 0xab4478895b0736 0x21dc0c5888d1b62 0x20ac4208807110e 0x87442a888f0432)))) (q (q (q (w 0x8760728e288317 0x84c0e681cb1375 0x8544ee4321841a 0x25e444582a70b9f) (w 0x9741ad46ad80da 0x2716142825e8e27 0x1ab42a0888b042a 0xd6a356c6e1129a)) (q (w 0x85414282cd0da6 0x25e46fc82cd9116 0x1b21adc2a705de 0x27124eac8411bf2) (w 0x85419286c70d5e 0x1ab41ad89d51116 0x16ac4bd435b9082 0x173c1058b9b1116))) (q (q (w 0xbac19288b10f96 0x29643bc8931062e 0x62c1ad88411112 0xbae42a82191056) (w 0xbac4ea82f30599 0x20ac420885506b6 0x178a166c18b0432 0x14f4175c5df0bfe)) (q (w 0x196436e835b8ee2 0xc5418985ff8ca6 0x1ab438983008d5b 0x1b6c35d8325041a) (w 0x296437089310eca 0x22346d882ad0b9e 0x21544038887059a 0x189c10c882b1082))))))) (q (q (q (q (q (q (w 0x150403642cd8316 0xb36166886680db 0x222c65e8cf90e91 0x187429d85410956) (w 0x2c2428e8577016a 0x1e2c2cf84f50a3e 0x22144448601091e 0xd6461986ac8a3f)) (q (w 0x1ab6156833b0602 0x220c2c4851d13b5 0x36b20a1c14300a6 0x19540a080b715d6) (w 0x14f410a8a710286 0x196436e877105d6 0x7340e581b50ca6 0x1d944a686bb0d5a))) (q (q (w 0xab452c86e113ae 0x21dc28f888d1b62 0xcec3138807110e 0xb3419e87e90672) (w 0x20ac420885510ce 0x98a0a0c18b0432 0x12ac29a42cd84ee 0x15dc3a4861d123e)) (q (w 0x11842cf8385197a 0x18f424784f507f6 0x22244bc85f10a76 0x123a356c88b0c02) (w 0x1b7629d8cbd0b3e 0xdec1bf87970fed 0x27163ae863c8e27 0x1c4c05a8d8b0aee)))) (q (q (q (w 0xc9436389d30dba 0x8543008889054e 0x21540c5806d1116 0x1b435682191056) (w 0x864415818b110a 0x11544e7471390aa 0x14ec2ef85e305ba 0x1e4c2658b970b3a)) (q (w 0x312c1f082630502 0x23c437f8807110e 0x1b8435d894d0eca 0x83410585cf1116) (w 0xab452c8931064a 0x1d444ff8de487c3 0x178c2fa80b70caa 0x201c43b853b0bbe))) (q (q (w 0x167c62840b78c4e 0x97405b85990ad2 0x84c1f081c9039a 0x222c19285bb0416) (w 0x29bc49887650eae 0xab452c88d50b9e 0x2154389888d1b62 0x62c10c882b1082)) (q (w 0x83412f40b7910a 0x32c162425d8486 0x16dc4bc85ed0382 0x173e4a6826487c3) (w 0x50c3f447138dc2 0x4c41aa41438266 0x1b7444547938d9a 0xab4446806d12f2))))) (q (q (q (q (w 0xf824e7c841054e 0x1e2c44583fb0dba 0x21540368601091e 0xf860c582191056) (w 0x1d321adc73906b5 0x7c40fc8de5043a 0x854109835b0cb2 0xc0418282d90e26)) (q (w 0x201c443887704ba 0x1aec4a68a590eca 0x97646a87570dc2 0x1ebc6c7819306d5) (w 0xc161308277050e 0x1b76403887717a9 0x1c4e121824b1bed 0x1c4c34787931899))) (q (q (w 0x1dc41ad82eb0286 0x38dc16c86dd0e82 0x201c4438a71060a 0x1d941ab86271082) (w 0x23543ab86e1129a 0x50e52c89d7139e 0x195c16c80b31aed 0x177c2f0853d0e72)) (q (w 0x84c10685ff05be 0x7340e58143042a 0x273c1f0888d04ba 0x1b844eb87650d76) (w 0x201c443887714b2 0x2dc313884110aa 0x5040c582191056 0xa9c3564143910a)))) (q (q (q (w 0x270444542139b62 0xf843a5894d13aa 0x62c42081431b62 0x97642a82191056) (w 0xd5409981310ca9 0x4c60da868f0d9a 0x4c41a0813f1b59 0xcac12e81cd0396)) (q (w 0x16dc330823b0426 0x222c1fd874b042a 0x1804247878b07c2 0x21dc0a18db113aa) (w 0x210442a8807110e 0x62c31382191056 0x2dc0a08357110a 0x4c61418d78816f))) (q (q (w 0x4ce64d853f0ad5 0x2b0a0a0c8f504c1 0x31f20a1c4fb027e 0x5640a1418b8a82) (w 0x311c5284143827e 0x25644d5891f0c62 0x106c36a86d70db2 0x86648f8b8c8427)) (q (w 0x2e5c2cd425d8db2 0x8944af8ca885bf 0xc16323890305be 0xe9c1aac3770d25) (w 0x12ac18282770b92 0x106c10985390b3e 0x1734174888710ee 0x1b5c4d586d312fe)))))) (q (q (q (q (q (w 0x141428486d9123e 0x383c445430584ba 0x1de41ae8305860a 0x2dc42a888f067e) (w 0x23521f0cce3110a 0xc1605b86d3060a 0x14f6348870f0975 0x167c48181e11951)) (q (w 0x12ac31285710eb2 0x173440388870a72 0x2ed413b83e1016e 0x223c19f8ce3060a) (w 0x16de442841b10aa 0xb7c65482251bcd 0x18c22f0c6471206 0x17842cf8a51176e))) (q (q (w 0x1c9c4bf89ab12b2 0x9dc2db87250e56 0xcfc6718305176a 0x344c42a8885111e) (w 0x17d45f945b7816e 0x15c4312861f0956 0x16dc44585a10eb2 0xf841828bb50836)) (q (w 0xcfc403888719c6 0x22142e68855111e 0x93c12a859a860b 0xcfc1428dee87c3) (w 0x2e3427a8e3c8b6f 0x25fc48f8187172e 0xd7c36986d91186 0xcfc182882b050a)))) (q (q (q (w 0x178642a8885111e 0x233c2ffcc0f061d 0xd7c48c86d301b6 0x25fc2cf82de8d27) (w 0x1b4c109820b1116 0x106c1af89c311da 0x20ac2f08647050a 0x223c19f8885060a)) (q (w 0x854192421390aa 0x30ac06d891885bf 0x2dc42a888f067e 0x360c653891c860b) (w 0x7846158cd500be 0x20ac109830504ee 0x329c60e4213816e 0x784615830900be))) (q (q (w 0x223c19f8692860b 0x84c14280b710aa 0x16dc501421390ce 0x215410985bf1056) (w 0x84e433888f110a 0x123a2f0c05f1951 0x106c6fd46ad8b5a 0x1e2c1dd8b088d9b)) (q (w 0x382a36ec8b11b16 0x32aa356cd130d5a 0x18f42d58d5b1612 0x2cdc30685770c76) (w 0x22240f086ad19aa 0x12ac4fa46ad816e 0x15c459987ae8e9b 0x22c46c58dd30956))))) (q (q (q (q (w 0x37a23acc2771a26 0x30ac18287590a7e 0x2dc41586ad03c2 0x48a356c213110a) (w 0x2a4426c4759808e 0x1b4c361892b0652 0x28143f4833d06be 0x22243ae8b091106)) (q (w 0x8544e1479389ea 0x273e20d85389207 0x2a3a4eacaed151d 0x1b3444249dd8956) (w 0x76c6778a8e93ff 0x18343c988090aee 0x215405b863b0c7e 0x76c67784c89407))) (q (q (w 0x1894404860b1736 0x28164448b370c3e 0x27261c28b091391 0x280c2d58a050aee) (w 0x27fc1af833d0fd2 0x27fe05b88551112 0x1b3614286cd06bd 0x82c1918d350b35)) (q (w 0x7244a6892b04be 0x14d42b687310e4a 0x220c31284ab075e 0x1b3419e87e90a3a) (w 0x18fc27a87930aee 0x221442a89ff0b5a 0x1ab44338213050a 0x1e4e20d85c88d9b)))) (q (q (w 0x222c481c2851205 0x167c21849ff90aa 0x2c2425586431407 0x18342b885770c42) (w 0x14fc54b8809166e 0x27fc19e87e90a3e 0x215444280b71112 0x27fe5cc86248c87)) (w 0x22244ff85771615 0x170c6f18dde940b 0x247c369875706c2 0x548c6b1119e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(18,15532473782929555783687),(19,70427603630808318149271692),(24,589330187723269991831885373575),(28,8781695138456325701800),(29,10035389077813222014983),(30,1425454),(43,15680065752117033402379),(47,1071953480082833547),(53,16616688715103144019930474951534026758),(54,16980533483),(66,1067447680156934282),(90,9003105606939157643476),(91,117660227911766),(152,2398346976349363945489),(153,133056477839526),(160,157783140196394),(161,1032536902406527520764768780347),(171,119859250954395),(172,1414228693312036890),(193,436899746758737942),(197,8966189605741135184006),(206,80273610948643),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(227,23757471843),(231,1324083581899038743),(232,1324087979945549830),(236,8412557571358731853959),(243,819750800968704134),(265,1135024766727962710),(268,28790497372),(269,10994520702001000833034),(270,14351864157160289263626),(271,10994736881380184383498),(277,119311374540951),(282,837765199746654346),(283,1053937981860438154),(284,963872585039691799),(290,25942769225122153660684405521167855167062856146970),(292,390660774542793824806364689483518691262481),(302,21542740060),(343,14757656497436332810258),(344,282280554095039643588122443794),(354,837769598330101906),(355,792376530210100980833615011866),(356,1089971177462849682),(357,1089973376486105234),(358,166038134448166),(365,233657696911407),(367,11585037196439035723823),(373,921139219441961295988102955058),(379,2028404386283927211470834052063238),(386,130854166069423),(400,2028404386284037923464322595741730),(426,2413889023389824555842962287247414),(429,1010270902270508675781376770098),(442,133606435119305),(443,14794739153262386675778),(446,15369683096),(453,1558296054712647739),(455,1468220762355195910),(457,8191327264457543041159),(458,176475307458585),(460,1004423126850265222),(461,20771581006080498721295233621917253666),(470,8781695138459077517527),(472,130857051955366),(473,62871485144761566481203340),(484,202866405605456),(487,12175328519691929477130),(493,8634076146023963771018),(496,1071985917487882413),(500,4612122915974116999197),(513,8597155634079757295766),(532,1712272),(533,134702725243019),(536,59380608016472),(539,12470404365078758055954),(540,12470512451469814947858),(541,12470512453668838203410),(543,133605831139541),(544,999917329071677587),(550,8966135553199758000274),(556,4612122915974116933661),(577,12618090910408166268998),(583,16980533484),(607,48384350666807),(617,133604757168309),(624,133055739748507),(648,2028478672963555933725056765018140),(655,76473524172101755834163247),(659,138553297944732),(660,3023201),(670,247614909629780805311978291224),(671,16242262243),(673,7919452230),(681,1876184),(697,23287570524),(698,197919140020264),(724,2515288693821595332952751874785324),(729,138554371817676),(730,138554371817644),(731,4612167956918193053743),(732,9298230999068712468650),(743,238047421874214),(747,1089995369269092553),(750,921139219441961295988103217234),(752,8781654582419776725158),(766,1675403390463148084),(767,1360187702846554159),(771,1139544312226996437),(775,1103507266723184821),(776,1135041812513849524),(780,1751965683640090678),(788,9335147005764158841032),(801,5132038959912628949952955429691439),(802,3473526),(805,14351864145614343323654),(806,4612208495364770857040),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,4612167947572344217617),(815,157783140196390),(816,3547451),(817,4612167954171159003196),(818,14499591230488700059682),(820,3285257),(821,14647165183078376472610),(822,3219725),(823,3350797),(824,3481873),(825,3514641),(826,3547409),(827,3449113),(830,3416349),(831,3514653),(832,3547421),(833,227061700886575),(837,966682),(838,3547287),(839,14794739135668052885538),(840,14499591248083033849922),(841,824194469963628591),(842,1765476482522202166),(843,1837534076560130102),(844,1004405532986228875),(845,3186983),(847,3350823),(848,157233988427815),(849,3219755),(852,3350827),(853,227052372746278),(854,8781614054971603075118),(855,3481903),(857,166582991585328),(858,11806479192865622130736),(859,1089990971155439762),(860,157786428899408),(861,3547447),(863,247605237042488134778759692312),(865,3383611),(866,2580783),(869,16309223605),(870,8781708642658809233494),(871,3350845),(872,80273610948709),(877,3547457),(878,139104530235549),(879,34458075653734221088358466),(880,3539062),(881,4612208486566060326968),(882,3187015),(883,14942313105852063088706),(884,15052993570294320398402),(885,3219811),(887,3318087),(889,3219829),(890,3187019),(892,3023183),(894,3481935),(895,3514703),(897,3187027),(899,3383639),(900,3449175),(901,3514711),(905,1657522579059351592),(906,2842911),(908,3514715),(911,2515266406971510306941989988876316),(913,1089951383434608754),(916,819738705199775883),(918,1099011914909311159),(919,702641815480746012),(921,1053922586415644778),(922,2842959),(923,118211795673241),(929,2974017),(930,3984978645767281836079),(931,3948044635120968810538),(934,860249),(938,1292566082363998234),(940,7969898747490334834833),(942,1139536064883155144),(943,202866002714646),(946,3416435),(947,3449203),(949,1026919683100868776),(953,1441187618846343197),(954,8633918497494601662635),(955,14161502355),(956,64875548606520),(957,13651694112460170485810),(958,109411771653769707727052827),(959,486432744583692336),(960,2842650),(962,209463475404888),(963,12282150951),(965,16980533468),(967,64877696352336),(968,563014831117656144),(969,202317119627312),(970,3440758),(971,133605831188693),(972,966678),(973,64877696352273),(977,5369315354),(991,810742502202212376),(992,9335147001365508333783),(1001,157238149439559),(1006,4966629402),(1007,1657393389530579041),(1019,1139536064815923400),(1020,22415990864),(1022,819735405792378934),(1024,837768498281513018),(1026,864771402066083904),(1028,963869287847886934),(1030,981864992377716826),(1032,80273610948704),(1034,15090724729621026455562),(1036,123617277192009961460531234),(1038,2028456387322249135360833805762570),(1040,1135006073687965820),(1042,1094498968963268755),(1048,9335115476168116633800),(1049,133603213631642),(1052,15090724729621026455581),(1108,4746529559774594979481672800354320),(1112,16980533464),(1116,95667176079409),(1117,13429788191944845393964),(1118,105564794388529),(1119,183624952004678),(1120,1026940026280878284),(1121,3383583),(1122,2629919),(1123,133606435135689),(1124,157784281120816),(1125,102261024579611),(1126,133606435258566),(1127,3383599),(1128,2891802),(1129,2891798),(1130,3383414),(1131,64877696352344),(1132,64877696319568),(1133,176474837868586),(1134,1103503419372044444),(1135,563014831788851280),(1136,3547423),(1137,3547162),(1138,12550619179),(1139,1360244330178412591),(1140,133603213631638),(1141,100617059246215),(1142,4612167947571941474351),(1143,175926222979119),(1144,3506294),(1145,2351222),(1146,2482463),(1147,12281339927),(1148,193520556769297),(1149,19193880635),(1150,1360145915297792047),(1151,1094477525801844870),(1152,109962371203209),(1153,481920898283561007),(1154,999917878961823894),(1155,2482202),(1156,19193585689),(1157,139104596893867),(1158,2629947),(1159,4611978784842518511658),(1160,1071984269831102639),(1161,15571017881),(1162,139104530088114),(1163,2629654),(1164,35738154827798),(1165,3121505),(1166,963850593868234838),(1167,3514721),(1168,237501021913168),(1169,176478126571600),(1170,360328655341477930),(1171,3121473),(1172,707150362641645626),(1173,3383643),(1174,2892123),(1175,27808651491857247890653210),(1176,3416379),(1177,2580767),(1178,3121499),(1179,1134987379708313724),(1180,2028448957264014187371642338213922),(1181,1071957328440713386),(1182,1094495120471548102),(1183,176474837868582),(1184,16980418780),(1185,4353949565386287144982),(1186,531455546046693398),(1187,2028448957264014187361744988487686),(1188,963870386218524806),(1189,963875885588340800),(1190,3547439),(1191,8781442908839042203787),(1192,1135007169977966679),(1193,100617260753046),(1194,76472970805842434749710536),(1195,486442091975933969),(1196,3416445),(1197,3514655),(1198,16376324249),(1199,133605159698599),(1200,14315123807345938333762),(1201,2072805),(1202,106115422896301),(1203,102816283844747),(1204,12550815883),(1205,194067023913002),(1206,3579082725449057820710),(1207,6899852479376994861102),(1208,8191340775807120490643),(1209,8781708627814328426662),(1210,1062978718233223343),(1211,1089988770453708864),(1212,139104530219186),(1213,133606502391978),(1214,292766964349526054),(1215,3383631),(1216,16376332489),(1217,3416411),(1218,139104530268376),(1219,2744607),(1220,19260899398),(1221,5369282582),(1222,127556637876399),(1223,1071957328373563534),(1224,1134992872366907451),(1225,64875548606512),(1226,8929061886975671803965),(1227,35737886392342),(1228,783706608773414958),(1229,116560246309013),(1230,119857237196827),(1231,16309330130),(1232,8781492448984833335435),(1233,26391433494550),(1234,102816619602090),(1235,229),(1236,102816619372691),(1237,3481969),(1238,138553096110173),(1239,3383659),(1240,94905289007684416478355482),(1241,1441187618644942865),(1242,292764765326270502),(1243,6494024117452704669832),(1244,2398346977999235465242),(1245,16616688732438838669006218255830958086),(1246,1071985919098724522),(1247,2170465435547780508135207559380998),(1248,1360145915297783846),(1249,292766964349526058),(1250,1139544861445939400),(1251,71939720181062681064751242),(1252,1139536063742148765),(1253,1071985919098314891),(1254,1071985919098216587),(1255,23623114840),(1256,8191345281055680061587),(1257,3481963),(1258,23623704673),(1259,3416427),(1260,1103514963975757970),(1261,16980344941),(1262,1384537),(1263,202326045761616),(1264,1711436585058926652),(1265,1094495120404332698),(1266,1657393389530382384),(1267,7084252354570109820987),(1268,1026942225639629000),(1269,15571026037),(1270,864790646137094288),(1271,7084387452663326171179),(1272,767579347321131384049401905174),(1273,14496473193),(1274,1769577),(1275,14496964777),(1276,233649442512938),(1277,1049464071731683532),(1278,1094477526070509718),(1279,130857454813398),(1280,1094477526070542490),(1281,130299108008024),(1282,76473339803778152282693718),(1283,119311374540934),(1284,8966117539351138853014),(1285,4612154436773462106160),(1286,157786428899416),(1287,436899747295608854),(1288,999919527894032538),(1289,3210003717241516040217),(1290,1094498968359362743),(1291,100617461874835),(1292,481935743770910742),(1293,531475339672174618),(1294,531483586076565586),(1295,13024374162285180715088),(1296,247615514018863101733507317766),(1297,8634076146574324023500),(1298,1441220604597829661),(1299,53332488683594),(1300,1630371791766306890),(1301,35666890743346461640540182),(1302,157236270161942),(1303,12987043809579670102039),(1304,12953297049),(1305,9297978704020017471542),(1306,1558304301117038621),(1307,8412526041763226640530),(1308,134702725243050),(1309,157786428866640),(1310,53332220182554),(1311,53332219740177),(1312,157234122432534),(1313,68916704768357243251392650),(1314,12765709902292852490266),(1315,190771777732696),(1316,3579082731499056414746),(1317,9335124487216131956941),(1318,436897547735875654),(1319,436897547735482390),(1320,202317388120161),(1321,106114214789265),(1322,8966189605742343536840),(1323,68916963058801972490772634),(1324,3407990),(1325,563014831117631517),(1326,133605831123154),(1327,100616656593031),(1328,563014831117656152),(1329,3121270),(1330,123314123386402266510065730),(1331,1441187618577834009),(1332,133604757135541),(1333,8966176068551625236614),(1334,24763965514),(1335,531457745338384410),(1336,531457194978525210),(1337,23689642006),(1338,37782510941179012280967216),(1339,999917878962176135),(1340,15089887047994768236578),(1341,184175446261840),(1342,16980345013),(1343,1900633),(1344,53332488618010),(1345,202317388062768),(1346,139104530301148),(1347,190771777732688),(1348,157236001693722),(1349,116010759110803),(1350,1925342),(1351,1769641),(1352,6145837535181666232073990674153506),(1353,1414180314733232170),(1354,972895731106103367),(1355,130857051807913),(1356,133605830877365),(1357,226505905635416),(1358,1558296054712582203),(1359,3579082731499056414794),(1360,19193847863),(1361,53332488618058),(1362,8191340772507713495179),(1363,96768768688297),(1364,1071985919300223194),(1365,202326515654764),(1366,1071986469458690123),(1367,28790358086),(1368,12282380423),(1369,5369282586),(1370,95667175825457),(1371,1558314197728321565),(1372,233653469315120),(1373,119861331779735),(1374,12953297041),(1375,64875548573744),(1376,35365286459720864111280180),(1377,1032515441575152628765896966170),(1378,4966268945),(1379,145657470096019569166547312004427082432546),(1380,134155653800114),(1381,563014831788654640),(1382,16980541549),(1383,999920078252826651),(1384,999917328870326407),(1385,7919058966),(1386,1292601820317450300),(1387,284756435538809090376894529542),(1388,1292583676697788442),(1389,12282151047),(1390,1071985919097937995),(1391,1099011915513610422),(1392,999917878962077719),(1393,8966117539350199099539),(1394,8781442908838840983698),(1395,31737992492042912719716392),(1396,7969556448626330009680),(1397,13651694061332678197298),(1399,563014832392855612),(1400,1657393389530579024),(1401,16980312277),(1402,999920078253801499),(1403,100067437764751),(1404,12282175623),(1405,999917878961684563),(1406,1711486614045950012),(1407,468418346074177584),(1408,1558314196654506013),(1409,66498742309027761852973196),(1410,1765458337761648646),(1411,22415155274),(1412,1139536064882999453),(1414,1067478470241165512),(1415,1999017),(1416,119304931254364),(1417,202317119365137),(1418,1711436585663029340),(1419,999917878961135687),(1420,73148203422957272563351750),(1421,134702725243034),(1422,1558361475721682970),(1424,130857052070089),(1425,27716616266),(1426,6510280778),(1427,194070782279728),(1428,601707171482019217629267410998),(1429,133606502392010),(1430,12282306710),(1431,183624683593798),(1432,130307833028746),(1433,468427693466451985),(1434,1094477524124123270),(1435,16980443317),(1436,2343067),(1437,517963990832963609),(1438,999917328870596743),(1439,1441220604597854264),(1440,31737992437986521172475938),(1441,12281339943),(1442,4612208489316651565116),(1443,16980312245),(1444,14352192925980401221638),(1445,8670960626972128403595),(1446,22416023632),(1447,3394610777814538313753),(1448,1585335794821431325),(1449,1094504467595501786),(1450,999917878961684615),(1451,102815746990219),(1452,129205166907531),(1453,73148203431966121018425546),(1454,130857051168839),(1455,6369280803736230665563365718851643),(1456,130857051930729),(1457,130848930947143),(1458,563014828969910320),(1459,12618523270815800811590),(1460,129205167038618),(1461,8929224050653963935945),(1462,28790448187),(1463,999920078253408331),(1464,70730351792736861997449354),(1465,133603213631654),(1466,414381199000289302),(1467,1585335794821365789),(1468,197919140020273),(1469,1026942225773822109),(1470,2150183021712667094620374800023562),(1471,1657463765858058337),(1472,4612172460518827057181),(1473,139102986543277),(1474,8929066404873380454570),(1475,122060220735638),(1476,1998937),(1477,134148338229340),(1478,23623114844),(1479,1089973926376145066),(1480,125358889951436),(1481,999917878961954951),(1482,12987070831177098764368),(1484,1071984269831381206),(1485,125358889861273),(1486,1135041812513849523),(1487,481935743770664986),(1488,7919640664),(1489,14563590241),(1490,125359158403281),(1491,1769673),(1492,7919640668),(1493,139103993299117),(1494,2028384577127457100133599765872650),(1495,139104596926637),(1496,1581105),(1497,972846246170206300),(1498,1441220604597854256),(1500,531488535422451794),(1501,1504251209648308247),(1502,22415155270),(1503,1135041812513890484),(1504,138554707345588),(1505,102816619602074),(1506,15235481799),(1507,183625623281755),(1508,19194372122),(1509,12765583798204147130397),(1510,116009685147786),(1511,1017936123144822919),(1512,1094505567106973866),(1513,981884781506158646),(1514,15089733922307694616582),(1515,14020966716625669070901),(1516,117269494144196338226946082),(1517,14942272563556993163270),(1518,1441187618846318617),(1519,122105197422654854925770786),(1520,819754099772031030),(1521,120409073991837),(1522,3579078226249758515226),(1523,292764765796040729),(1524,8781442908838572466311),(1525,129205167055002),(1526,133606435135701),(1527,981904030141407378),(1528,999920078253801619),(1530,1071984269831037097),(1531,133603213615274),(1532,8781708649257623699594),(1533,133603213394067),(1534,8117409653533988520083),(1535,8117409665079062012051),(1536,990879889489027212),(1537,133605830910133),(1538,968374537145409671),(1539,12550750355),(1540,19193880605),(1541,8006855301971831169081),(1542,76472970805842434749694106),(1543,166037463367727),(1544,111829992268435379385229367),(1545,238055474987055),(1546,1103514961828012178),(1547,238047489024042),(1548,468418344933253158),(1549,8966144560948835467414),(1550,98416425255046),(1551,8966135548799832473746),(1552,14020088509751536091181),(1553,1094498968963571890),(1554,73450582456316567458594962),(1555,16616688737389691836617105506075492358),(1556,102816082509963),(1557,12282355862),(1558,64684099083895969310842941),(1559,8781438389294415822982),(1560,8781668101465398689926),(1562,1441187618846277661),(1563,1071980970557882503),(1564,2213875028714106208294),(1565,963849491604750417),(1566,1026938926769209543),(1567,1067474622353146012),(1568,1139544860774793372),(1569,837748699420827695),(1570,916111296663022624077387358263),(1572,531451147463245862),(1573,93696104969681552993083430),(1575,130857051480199),(1577,11806479192865622056977),(1578,4908892835657731691631724427624587),(1579,1360178899908419626),(1580,11585118260682304167978),(1581,71939794112169007653929050),(1582,202317119225873),(1583,981902378725728346),(1584,6862891416342430941211),(1585,4612217478921505357866),(1586,819714512789372982),(1587,8929021365024385925136),(1588,8929251051358054056050),(1589,13578389044413795532848),(1590,71939498851661743459262606),(1591,68915892971992665942253714),(1592,96768768688270),(1593,23287431242),(1594,71939498793112749145948328),(1595,1071959527463968938),(1596,864790096045736000),(1597,824256600088977543),(1598,1071980970490773638),(1599,1094505567106941094),(1600,1094505567107219622),(1601,9335151482422194176171),(1602,139104597393580),(1603,139103926132907),(1604,71937949244090909535092874),(1605,102816082665626),(1606,1135026963334570077),(1607,837755298839748666),(1608,34458075653716626754568226),(1609,1504261105521393734),(1610,183625623232592),(1611,7527086821577518686344),(1612,8670987648018593210506),(1613,129208187142310),(1614,15532689998598864781362),(1615,134156727574675),(1616,67103352950441142543122578),(1617,8781442908838773792903),(1618,15906709713),(1619,1071953480082710663),(1622,8670969634721742692491),(1623,1067475718978773158),(1624,589330187723269991831885406374),(1625,7140235206648326674794322409488401),(1626,16980476085),(1627,1558304301117038618),(1628,8191345281055680061597),(1629,1139544861982810317),(1630,13355929156955920621615),(1631,130857051742377),(1632,128108407193804),(1633,981896331680506002),(1634,531460493849002009),(1635,134704335896755),(1636,1135035757280059467),(1637,134702456807590),(1638,70427603743407104456769676),(1639,1053925882802675799),(1640,1089954680358510679),(1641,12953444525),(1642,1089973376687440038),(1643,15772401839),(1644,50031806079026),(1645,76472675432724834878128272),(1646,1071984816164249742),(1647,71939461899624601726845095),(1648,842269347921715334),(1649,1818799),(1650,3874208114831176294440),(1651,1657463757335035952),(1652,1139475583421055024),(1653,139104530170037),(1654,139103993299149),(1656,819740898048262171),(1657,27716902999),(1658,100617059385486),(1659,999919524135018579),(1661,1134986279256858705),(1662,702640713217220636),(1663,71939831077705953421156518),(1664,130857656164570),(1665,13023964324822746890269),(1666,8781442908837834277003),(1668,136125575894832257351907518491613175422997),(1669,8929061901823508881577),(1670,9664462929),(1671,127555631227030),(1672,12282380463),(1673,133602945179823),(1674,1558304301049856026),(1675,1630361895557619754),(1676,981870491076845706),(1677,8781442908838572515472),(1678,1049431082355728518),(1679,102816283811987),(1680,8633918500243850543278),(1681,118209782366361),(1682,15973703895),(1683,130304678707373),(1684,1071959527463968941),(1685,124806650757288),(1686,8412557571359201657000),(1687,68915413320611904489603206),(1688,133050571571281),(1689,11695686131284848214050),(1691,12953444521),(1692,981896331747737756),(1693,129205167063215),(1694,6899902035468321898550),(1695,8966117539351138852999),(1696,123615100178949695544115210),(1697,8191345281055143190685),(1698,233653200879664),(1699,8781438402490166026375),(1700,129758144315562),(1701,129758144053323),(1702,68915893003520062491336849),(1703,133603213631658),(1704,8412557571358731739271),(1705,133603213631623),(1706,8412557571358731862166),(1707,1044953322795352199),(1708,8154375214119725007003),(1709,16980353237),(1710,7969817682696907849863),(1711,12282093703),(1712,1712329),(1713,9298262511619103187123),(1714,8781474434036232470663),(1715,9298230999068712509610),(1716,118209782366355),(1717,1026923531660001430),(1718,1855551773134684208),(1719,8228225221566617763974),(1720,4624941569227672839205303499243654),(1721,71939166783244619765596315),(1722,138554706919593),(1725,531488535422320690),(1726,100617059377302),(1727,102816082665619),(1728,8412526040113959207050),(1729,100617462005907),(1730,6752256017036995592327),(1731,119857236893723),(1732,157244793782331),(1733,16980533480),(1734,119853948862539),(1735,117659959230487),(1736,8633913996085943459883),(1737,98967590600800),(1738,12323478983612450865206),(1739,409860004905345066),(1740,6510313494),(1741,175926223011887),(1742,1441187618913443865),(1743,14351864159359312551942),(1744,68723436568605),(1745,197919140020263),(1747,134702725259445),(1748,1103504516400398432),(1749,35737282330646),(1751,106106026508310),(1752,133055269232695),(1753,1292601818639646749),(1754,1004423119869763607),(1755,64683287296548489344499729),(1756,166030618255402),(1757,14021110831814080692284),(1758,21542690875),(1759,13356005718149585920047),(1760,1099011913835569335),(1761,106114483224721),(1762,563014831788392465),(1763,8744693534779314937998),(1764,8781442908838773768327),(1765,481935191867523119),(1766,122408351372412926619615298),(1767,1630397080600928330),(1768,289712427268365154106437148706),(1770,4612122917624391098390),(1771,123315045737123898500644930),(1772,8781708649257690808459),(1773,837770148085809267),(1774,139104529817773),(1776,102816485163155),(1777,1657518184167383113),(1781,102816284008587),(1782,1657393389530521648),(1784,64684431138816591129526358),(1785,5903665253400882323595),(1786,197919140093992),(1789,1445794575117058096),(1790,531484136839069738),(1791,212947450041573385342862573574),(1792,111233498901573041151344737),(1793,7895909093815544946774),(1795,563014831788802090),(1796,133606434791593),(1798,19193618461),(1801,47688589932263962165024121108308615194),(1802,21139505174),(1804,106114684526737),(1805,1071984269831356585),(1806,4340940786707494975976953850429526),(1808,27649646684),(1809,19261038684),(1810,563014831117565981),(1811,1094495670092398678),(1814,3383322),(1815,2629658),(1816,35738087718941),(1817,9003105605290091569330),(1818,1292591923102179357),(1820,9335151504965000994969),(1821,6510313498),(1823,10884029392041627942946),(1824,972895179337203798),(1825,96768768679979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570532,get4 s2570532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c0e483b11391 0x28142cf85b11522 0xce43f4851f0a7e 0x190c11d8903067a) (w 0xa14366888b042a 0x201c44488870d5a 0x84c433888510aa 0x15dc263862484bf)) (q (w 0x190e2df825e8a3f 0x12ac356c9f50b91 0x1b3646a8ce90eae 0x2a44481cc5719a9) (w 0x18fc31e859f0c1a 0x253448149c9850a 0x2e342bb8731166e 0x1b744e484f51612))) (q (q (w 0xcec19e83390fd2 0xa1420d8dfb06be 0x222c321882b042a 0x201c44488870b76) (w 0x219c44280b710aa 0x2d9212fc25f0426 0x2d342cd4643850a 0x27260e98cd49207)) (q (w 0x28160e480db061d 0x16345ad4a918312 0x1b141944aed8c16 0x6d2362c21511fa) (w 0xd7c18983150512 0xa3c1244b0b86ba 0x2c2c1a7834b0cb2 0x1b4c29b8dd71b9a)))) (q (q (q (w 0x2c2e55088c30e4a 0x14e258fc8e504c1 0x82c62b4b9791a6 0x4a406d8333061e) (w 0x253447081870312 0x2d5a5f9c283176f 0x9440be4c33845a 0x19e40a24c478666)) (q (w 0x238455041458ca2 0x19e629a86518e62 0x23d60c488f504c9 0xcdc0e480db0416) (w 0xcca626c3090616 0x234429a4c5184a6 0x3cc626896e91a3 0x315e4d483370616))) (q (q (w 0x2e2e31985f51715 0x1e9a654c4250f4d 0x1b4c1af8aa10526 0x25646dd4cab91aa) (w 0x33a646187250d0a 0x2e2a655c8f31955 0xa0c48c4b8b94c6 0x33e60a08aa099df)) (q (w 0x1e62655c18d1955 0x12ac54d4d0781da 0x2a6e5508a8f1186 0x2354369829306c1) (w 0x7a434786c1063a 0x34d63fd88470206 0x35de2558ca911b1 0xa0c60bcc170dc1))))) (q (q (q (q (w 0xb8c3b58221007a 0x1e9c69a8d770c42 0xd2c199820b1a0e 0x6341988cab069e) (w 0x4a45694cab934e 0x3696094868a9af3 0x2d9c2784cab9956 0x293439283c10e0e)) (q (w 0x11fc53947078a72 0x2dd25b3ca490a6a 0x11d65b3847508fa 0x23844bf87d30811) (w 0x262a5b3c7310e4a 0x2d9c29c847d08f2 0x2dd630b8ca91317 0xd4a655c18d1956))) (q (q (w 0x15c45894d339a66 0x14e42558dad8c4a 0x1a2446189ab0e4a 0x6343dc8cfb1542) (w 0x2032655ccab109e 0x2b4a6ddc9a915f2 0x1c9426b853508ee 0x13ec34288c31306)) (q (w 0x377e615803c9ba7 0x36ee0948dd31b75 0x374e3098af90e45 0xafc6e98dbb1671) (w 0x374c5694dbb9352 0x3cc5e681ad142a 0x36ec185830901b6 0x26a4094814b029e)))) (q (q (q (w 0x8046238d2c979b 0x187c08a8117061e 0x426ddc9a70c42 0x5f26f2ca5f188e) (w 0x6ac6f3c33300b6 0x36ec6b180d51bca 0x37a64d489a70566 0x2f366558bcd0662)) (q (w 0x52c6f7caf9126d 0x379c49b4df79352 0x36ec6b180d51bca 0xcc44d489a70566) (w 0x2f366558bcd1bee 0x2132655c5411379 0x14ba6fbc6170c26 0x12ac0914df982a6))) (q (q (w 0x382e142803c9c0b 0x383e076861715a5 0x1e62708c22d0e5d 0x387e0768e178c2e) (w 0x27e6344835913f1 0x1afa6a3c22f1a8d 0xd7c5eb81f10516 0x1c9c36d8959144a)) (q (w 0x1fec4238b8d0e62 0x38a63f083510a1a 0x38ae5e681031c3e 0x2a8271bc9ad0f1d) (w 0x3b430b894513f2 0x27e67118aa0928b 0xe2425884151455 0x38ac70f884e9457)))))) (q (q (q (q (q (w 0x354c6e9868a9c57 0x2e2a71ec9a90e5e 0x36c18582bf1ba6 0x4a44d48ce9030a) (w 0x54c71e83510a1a 0x38f609484730a5e 0x38464d488eb1c21 0x3572575caeb0c41)) (q (w 0x358c23881ab0082 0x9926aec9a90c42 0x1b844a68799140a 0x82c7088613007a) (w 0x28161a883330fe6 0x263e043822d131d 0x2e2c20d8b671719 0x23ac4c7872e9c23))) (q (q (w 0x1441324e459352 0x39c18781450392 0x1e640c380db01d6 0x256c4a68e45007a) (w 0x1fcc30988f10dc2 0x384428687e70fb6 0x28140cc852f0996 0x38f4419831f08e6)) (q (w 0x38464c18a58940b 0x226c50dc4331435 0xafc45b86130252 0x234625588d09c7b) (w 0x4a471e81531aba 0x3cc03189369c7b 0x39164d4830b065e 0x38f44d681531bdd)))) (q (q (q (w 0x28147224def9352 0x37be50281991bde 0x61a5d4c6131751 0x23ac7054e3d82c6) (w 0x1c1a722c9a9126e 0x1ba41c484b1082a 0x264c722804d102a 0x142c478895b1c7a)) (q (w 0x22045d489ad0a0e 0x184c3fa881f115e 0x28146f78833116e 0x14da383cbcd1c56) (w 0x20f2328c41d0ca2 0x37be4a58bcd9a0e 0x12b44a34e2b88e6 0x1c1c7154e3d881e))) (q (q (w 0x4a456c8b389c8b 0x37946f3880495b3 0x2b646dd8d6301aa 0xafc15988730866) (w 0x31e26f3c9a910de 0x8040a5842b188e 0x3cc3128621100a 0xc2c1848115021e)) (q (w 0x13ec6f3410f9352 0x21c26f3c10f10ea 0x15c44028b4b11be 0x107406a86251bca) (w 0x36ec6b18bbf13b2 0x21bc6f38869029e 0x25dc15989a910ea 0x664239810f057e))))) (q (q (q (q (w 0x43e38387ab1c8a 0x38f2588cb111ab9 0x235c07580e7082a 0x2c4402687990f1e) (w 0x21b423982bf12ee 0x1f9428688651006 0x2012588c875031a 0xc2c19880f312ce)) (q (w 0x43c4b3c9a91622 0x281a087c7071c8a 0x387c42247078066 0x20425a5c10f1623) (w 0xcc4185814b01e6 0x2edc3704dbb9352 0x228c30982831bcb 0x25bc5ab4de7857e))) (q (q (w 0x379c01e88eb1022 0x26a4087886b1b76 0x43c3d981991696 0x18c42c085de96af) (w 0x1a9c5ef821f05ba 0x72409582650caa 0x9e41878a25030e 0x1e0c4ad894d0ece)) (q (w 0x36c07580e70da6 0x23c437087951326 0x227418f879911aa 0xa9c1a8887b101e) (w 0x160615f88a30c26 0xf4475898f1021 0x16064d488a50b02 0x54c4ac89ad0c65)))) (q (q (q (w 0x188440886850bea 0x4540798129030a 0x1604185833101b6 0x6343f683511352) (w 0x2d5c2c0c8a510d6 0x2dda087cb4b021e 0x1c9407687e11952 0x213a32ac8d50f32)) (q (w 0x19565ba86551a0e 0x1daa4c7c193031e 0x19443dc4b4b8af2 0x93c1994651909e) (w 0x10ac00a4b5786c6 0x34b452f8d708857 0x2ce44d389a916ae 0x2dde5c6873111c2))) (q (q (w 0x1e645efc6ff1775 0x1fcc30988f11b77 0x184c46c82bf0a1a 0x2ddc2868cfd0fe6) (w 0x2dde15f8193031e 0x36ee4788dbb11b1 0x33ec45b8e3d8c26 0x2dde0c982bf16ee)) (q (w 0x1884100842b034d 0x259408a80f30c4a 0x26a45bb830b0612 0x35aa5bbc98f134e) (w 0x2ddc0874e4581b6 0x283e0978a0e96ef 0x334c4d38d371a59 0x15a42bc8d929c8f))))))) (q (q (q (q (q (q (w 0xb9a724c5411806 0x2c42725c621022e 0xa1c1314e4d96ee 0xc3c35781c91c9f) (w 0x184c3cc80db0c8a 0x391c41782bf1146 0x1884100842a9c8f 0x45407988110c4a)) (q (w 0x391c185830912ca 0x227c3d98e4d1352 0x43e087819316ee 0x1cac3228a2f0311) (w 0xa0c13086af0d12 0x2dde1058221007a 0x2a6c1a7834b1a69 0x15e42b64a9b9716))) (q (q (w 0x1dac5ba8a9a9a6b 0x2a6e5bb89a70576 0x19e625586791aed 0x19e4310846d1739) (w 0x19e627a8a9b1bee 0x194433c8e1f0f4d 0x5b419984f51c56 0x20f2328c10f0332)) (q (w 0x6340818e1f1c52 0x27e442746518ca2 0x194608784f50ca2 0xcc233cc16d0661) (w 0x19e429389f989be 0x194608786511537 0x235a5bbc46d1ac5 0x80469682271ba6)))) (q (q (q (w 0x187c2558115061e 0xafc27a89a70c42 0xccc3288b77057a 0x259a5cec10f02da) (w 0x259e0cc8651140a 0x13d44b38ba9116d 0x43c5ce8651057e 0x35aa328c10f1536)) (q (w 0x2ddc31089a7022a 0x63c29384df16ae 0xcc4328898f021e 0x19440c7852709be) (w 0x77c4b74651821e 0x379c1878333007a 0x6643d9811502da 0xaf45bb85810c42))) (q (q (w 0x19444358e1f108a 0x315c58841df821e 0x77c33c852709be 0x2c420efc10f0ca2) (w 0x137c19887b31c8e 0x77c0c781930a4e 0x1882087c10f0ca2 0x35c164860308d6)) (q (w 0x704128817d017a 0x119c1dd84c883bf 0x66a2c0c6210c3e 0x15ec1c24651821e) (w 0x88414b827092cf 0x187c47f8bbe92df 0xa6c66e8dc90c4a 0x263e4b789a70ed6))))) (q (q (q (q (w 0x2f3a502c1e304e9 0x8bc0be853f0146 0x16040dd8a05065a 0xaec17082e30572) (w 0x3332051cc33131e 0x330401c498f9ac2 0x146c28b86110bce 0x269c0de81df0b02)) (q (w 0x11cc297814f0666 0x28166c7879883bf 0x2efc54dc5e71731 0x15e423986250c3e) (w 0x269c08781df0ed6 0xaec6fb8a0483bf 0x77e239810f03be 0xb84171858102f9))) (q (q (w 0x2e742bc8c74973b 0xccc04d809f0442 0x53c4d3810f0146 0x6aa04dc4730a5e) (w 0xb0c61980a30112 0x189430f82e3177e 0x43c23981df0136 0x26e08781970ca2)) (q (w 0x1e643ca84771939 0x12ac15386210bea 0x43c04d82bf19a2 0x38c3cc409f9742) (w 0x77e47081888147 0x622328c725139d 0x19444618b9d81c6 0x184c66887d7179f)))) (q (q (q (w 0x43c04d82bf013e 0xa6c0e982728137 0x315e1428992813f 0xb2263ac0151b01) (w 0x51c0b68a7d0f16 0x5f42d58082993b 0x94c00980cf046e 0x33363c5863f0592)) (q (w 0xb244cd80c30245 0x11431088b10c16 0x33765a3876b168e 0x35de3c58c3f091d) (w 0x48a66ec55319b9 0x11dc26b4d81808a 0x540aa44778e32 0x2a5c63a4dc9802e))) (q (q (w 0x2d64199853f044e 0x269c3238dd30296 0x2a5e15982bf1352 0x26cc5acc2f304c5) (w 0x38ae4708c089bcf 0x2b4a723c7f10dc2 0x11d446b88f108ee 0x11de27e8a0e88eb)) (q (w 0x2b4c38584cf090d 0xcc2267c8f111ae 0x53c53e8a0f999a 0x664666cbe30a3a) (w 0x18f426f83329c9b 0x2c3c3b54e5184a6 0x154430082bb1ca2 0x7041298b84961f)))))) (q (q (q (q (q (w 0x4c11b8c06970b 0x2e14642860d0592 0x2c3e323810f161e 0x16b42d58b9b19b9) (w 0x14bc0c68551161e 0x2c3e323810f08e6 0x14643ae8b9b0eb1 0x30c23acc1c30c7e)) (q (w 0xf4400786470a7e 0x269c5cd875d09e2 0x1d6466e84c7140e 0x54405e80c30196) (w 0x32d424782c9001e 0x14bc726818d161e 0x1d66323810f08e6 0x2a0a3bac775065d))) (q (q (w 0xa141af86d71356 0x394e6938774961f 0xbc65282050151 0x1146c086251292) (w 0x31d430580d91736 0x5440428a7d0c7a 0xcbc198896909be 0x349c2a884730a5e)) (q (w 0x39340c68e530b56 0x191c08784730a5e 0x27e431f40858eb2 0x18047198a849293) (w 0x31a64568c6893f3 0x624204847b0a71 0x1d6404289489c67 0x191c08784730a5e)))) (q (q (q (w 0x1d666da8798810b 0x25ac29b4db58c2e 0xccc27a820b1ca7 0x131c3ae4e558c7e) (w 0x2ae655c86889caf 0xa1420d8dfb11dd 0x141c41c86e89cb3 0x236446b88e1081e)) (q (w 0x164c5984e5b8dc2 0x18fc4ec84f100ce 0x14740a7863d0f16 0xa14541459397c6) (w 0x2a0c5db87629507 0x39762cf8b31850a 0x94c0a98d4f1ba5 0xf272fc9a918a2))) (q (q (w 0x89c60e4e5d9cba 0x15ec0918d2d01e6 0x2e6c1c28625008e 0x11b419980d9134e) (w 0x18ec4a484df0a32 0x26a42c98e618c7e 0x166a731ccb508e6 0x1d3429c4e6587ae)) (q (w 0x191c732474d8b92 0x399e0d383089ccb 0x398a734c011002a 0x106c6dd4e5d9cba) (w 0x354272fce5f1cd7 0x25dc7354d51934e 0x20144b482bf1cdb 0x26a42398e5f1aa2))))) (q (q (q (q (w 0x263a72fce5d1cc6 0x1fdc40886251abe 0x95426f81531736 0x269c62882570b62) (w 0xa146f242579352 0x25a415f88a30c26 0x263e4d48d511022 0x263c0e082571cc1)) (q (w 0xa1434942579352 0x397c12b886a931f 0x2144d485930332 0x43c01e84730a5e) (w 0x14944a040858c8e 0x15ba12bc3810706 0x129423186110bca 0xef4024802b005a))) (q (q (w 0x6f40e086470246 0x14bc26186211226 0x13ec20e8182805b 0x24dc49488110032) (w 0x14bc01680db01ea 0x53c0a5814702d6 0xb6094831f0332 0x5ae54185291719)) (q (w 0xe0e5c6852914a1 0xef6392897f0811 0x362292c41b171a 0x14fa294c0bb08e2) (w 0xe1c252856f0bca 0x48c02081e70a4a 0x188429481bd0c8e 0x14960e0818d0986)))) (q (q (q (w 0x14a620d8b271719 0x191c16485e71861 0x2912593c6210382 0x2c9c4b44a45878e) (w 0x3d4078849f02aa 0x1496261818d0a4a 0xb24593c5e70b39 0x191c1978c071a72)) (q (w 0x7040c682291bcb 0x1fb45cf88a09cbf 0x188472f85251122 0x4a429789ad0986) (w 0x61a292c02d031a 0x1fa41a8850d19d2 0x14b44428867111e 0x4a4016818d0a4a))) (q (q (w 0x1d5c2e4402d810a 0x22f435982608a4b 0x1ec2359c03d0836 0x1aca5cfc7b909f6) (w 0x397e2b886b38416 0x3634730cd0d1249 0x21ac3d988a10506 0x82c29789131cbe)) (q (w 0x16845414e5f807a 0xa0c13088cf0eae 0x219c44787af1116 0x8a472f852d110a) (w 0xf404283330416 0xa14294402d805a 0x398e238899a9cbf 0x1f94737ce231811)))))))) (q (q (q (q (q (q (q (w 0xf4738ce5f10d2 0x39ce0c689130ae2 0x1fb41a88ad51811 0x39cc452886b1122) (w 0x26b426186210bea 0x397a56ac18d0a5e 0x39d63128e738ae2 0x39d4255828508b1)) (q (w 0x223c3f48e778a1a 0x14b44428e7990ce 0x214016818d15aa 0x4a471d402d807a) (w 0x106c45e8e5295ab 0x2b54199820b007a 0x394e739803c95ab 0x39ce3b58c75066d))) (q (q (w 0x7a465986690e21 0x19c437e87250976 0x230c22b839f0ed6 0x28fc559832f0d12) (w 0xccc20e8129030e 0x1acc14181031472 0x18842a98e53173e 0xf448985710986)) (q (w 0x2a3c3028c788d67 0x10743c7861510e6 0x21a43d5883d09f6 0x130c31086b310ea) (w 0x1ace01680850a5e 0x23844d986a104c5 0x1a8614186db129a 0xf8c282839f0a79)))) (q (q (q (w 0x101c20485370a72 0x107435087010e62 0x26ce420888f0f5e 0x14b443b888710ce) (w 0xf404281030d66 0x36a415d8e4a8d67 0x185454788a31b26 0x1ecc26186a10dc2)) (q (w 0x1acc442886b108a 0x1ace016803d010a 0x26b448985711ce1 0x14b473c4e4b8a5e) (w 0x257c7244e4b9c96 0x185451a88a31142 0x1a144ad88f11306 0x26744d68891030e))) (q (q (w 0x21143f684c30a5a 0x1acc0c68e4b110a 0xf40428647005a 0xb4726852e805b) (w 0x107435089208d67 0x185426685dc9243 0x1bcc2a288ab1126 0x12ec388870f06ee)) (q (w 0xdbc1f18457073e 0x1da420384090a72 0x107435087010e62 0x1336507833286ef) (w 0x31d42d589671225 0x3274693832f0eea 0x18f431f860b099a 0x154c0cc8ad509ea))))) (q (q (q (q (w 0xb435984c3168e 0x167c3b18a82899b 0x1a843b18dac8aa7 0x21ac01e84c30f66) (w 0x2142668885108a 0x177634186d2899b 0x1cc4178894d04c5 0x1a0e20d85371b32)) (q (w 0x18fc0c3859f1571 0xd7c34184f502c6 0xa1420d8e591bf6 0x219c42087e90d07) (w 0x1ace5c28d268d43 0x16b41148de50c75 0x3c405d8d808de7 0xcbc198815518ea))) (q (q (w 0x2d1c2968cdd12d2 0x1acc31f40bb8986 0x22c42b88e5f09ea 0x3022359c4c31226) (w 0x1c4627e870f9c6a 0x1acc3f2886910e2 0x14b412b80bb0de6 0xcda05dc4c3168e)) (q (w 0x1a82379cc751b92 0x23c205dc18d0176 0x211414288ef16b2 0x1b4c34486af12b6) (w 0x14b44ce81871186 0x63405d888510d6 0x17762ee83608177 0x1da628585070dd1)))) (q (q (q (w 0x13442cf858318b5 0x2c1c5418b8d0782 0x25fc4d5891f030e 0x1b5c36c820b1186) (w 0xa141af89c30da6 0x2ec266495f8c8e 0xb6042803d005a 0x1cc405dc4f50a6d)) (q (w 0x53c5f98c4d1bd2 0x664442841d0a5e 0x358a266c8670f5e 0x259e26186210e6e) (w 0x2142668a0f9a46 0x14ba266c03d005a 0x7244b64ab98b26 0x26a455c819892db))) (q (q (w 0x2d6622884029573 0x244c15f830f0e6e 0x14b469184c301ee 0x26a42668ab9170b) (w 0x39dc44744cd805a 0xf40c68e789573 0x18fc26f8e5498b7 0x106c59882850b3e)) (q (w 0x2214433852f18b6 0x13340168085007a 0xb601689a9170a 0x1cc4042cc13061d) (w 0x82c0e48264899b 0x2abe1c38aae970b 0x216419f80ed19dd 0x304e45288450f66)))))) (q (q (q (q (q (w 0x2b4a23ac13f08e9 0x28ac5854c5b827e 0x1ea443180ed083a 0x20ec3ff885310b6) (w 0x213c1418b649457 0x2dd45158d070f4e 0x36ea515c25f1826 0x2c2e5ba8d071952)) (q (w 0xb412f8c139622 0x387c714884e993b 0x20ec34187e29953 0x230c3698d9a8d07) (w 0x1f8419e812d030e 0x40c65486831c3e 0x3274588818d007a 0x97c6f7802d04be))) (q (q (w 0x36c0424c9d805a 0x14e266ec7990dc2 0x13362558115099a 0x1ea420e8dbb04bd) (w 0xd2c1244d81805a 0x11f44318cef0312 0x2d9c43085391162 0x10742668d810c26)) (q (w 0x97c01e87a90506 0x216c42987ff193a 0x12b43744d81805a 0x103c4ad88151cb6) (w 0x36ec478812b082a 0x216c42987ff0d16 0x102441c8a648257 0x1ac423d895b0dfe)))) (q (q (q (w 0x12b425882631346 0x2d1c66a81c9050a 0x1ffc01e84ab1162 0x1da223dc85b10a6) (w 0x20e429c8535082a 0x1afa532c95b123e 0x98c1a4834d03da 0x1ac436c835f06c2)) (q (w 0x29946d6c285069b 0x39dc431447b88f6 0x1f8c23d8a658fc6 0x214c42d8d81031a) (w 0x97c01e81030ffe 0x11ee64e82e9005a 0x2cca6c0c61319b9 0x6246dd857108fa))) (q (q (w 0x33ec26682490c4a 0x2204457881f0f72 0x2ad4349833f0672 0x36ee4c88692899b) (w 0x36ea5b3cb670a71 0x13340c68dbb850a 0x11f45b344cd807a 0x9240c48cdd16cf)) (q (w 0x206c43f88ab083a 0x360419c878b0f6e 0x66428e8ab50d26 0x11ec266803d0a5e) (w 0x926016825f193a 0x26543c58e571161 0xa144d386931b02 0x1334124818d1b93))))) (q (q (q (q (w 0xb412f803d0a5e 0x2cca124c47b193a 0xb4435f447b8ae2 0x24c4369832706ba) (w 0x4b40c386851186 0x9f43d9818d0fda 0xcfc34982790506 0x203c44e82e90206)) (q (w 0x360436e88a285a3 0x269c3d981990506 0x1fb419e898e899b 0xb4445284cd031a) (w 0x216464e825f007a 0x3352124c02d0492 0x2db447842d183b6 0x61c6cf8bd8899b))) (q (q (w 0x61c1918c16931f 0x22f466e432391e6 0x1eac20e88f39316 0x106c4c54b6d90d6) (w 0x256c6f2c8f11b03 0x6343f2812d030e 0x327412f803d16da 0xb4124885110d6)) (q (w 0xddc45888628493 0x215c081892109f6 0x129455786b096db 0x18840e48cc704c6) (w 0x20ec07b830f0616 0x14b423984c316da 0x2abe3d4841d0506 0x33bc17a82fd0261)))) (q (q (q (w 0x210c44d833f16ca 0x379c47841318506 0x256c42786af0da6 0x23ec53a86891186) (w 0x4c620e82830262 0x189c49088b106ed 0x1bf42a9890286ef 0x1a24470884b0416)) (q (w 0x210c47d8dcb1b2e 0xa0c20e813106ee 0x384a098c1030c8e 0x23f43da4377867e) (w 0xddc3dc806d117a 0x1abc47886150f6e 0x4fc47d868912b6 0x4c43d387b10f5a))) (q (q (w 0x4c6261852d08e6 0x18841878cc70805 0x3dc201cd231226 0xf426181310aa7) (w 0x924016803d155e 0x196430a835a8263 0xc9c03683391146 0x227442281cb0642)) (q (w 0x834450887b101e 0x3dc1874321914a 0x314c190c1c90642 0x1d9435786d304c6) (w 0x230c6e58d971262 0x23ec14186850d12 0x216444887b3027e 0x14b4016803d0262))))))) (q (q (q (q (q (q (w 0x323c73741318492 0x257a481c8570fc6 0x248629687eb067a 0x1fcc1bb88b10fe9) (w 0xdde3f387e10c2a 0x176c17788470561 0x2e413c827d05aa 0xd7c1ae832702ce)) (q (w 0xddc19e84fd1796 0x1a144c189310cfa 0x23c42a988c30da6 0x256c2618921027e) (w 0x240c296803d1b12 0x634124852d005a 0x348c42242d58262 0xa9c478835d05de))) (q (q (w 0x256c49886d3064e 0x23ec19e86851186 0x216444887ed133a 0xb4098818d05aa) (w 0x17fa098c2490a5a 0x32ca16ac6890d5e 0x13dc29e43778cce 0x21b451f8537073e)) (q (w 0xf0c20e8ab310ca 0x40c3d5841d080e 0x14b4434886b08e6 0x1f9427e8b8c8bff) (w 0x1bf439285ff031a 0x23ec09f86891186 0x4c4435885110d2 0xb601682490a5a)))) (q (q (q (w 0x210a098c8470d7d 0x1a4a124c88301da 0x4e44a345ff8506 0xc3c5c283328fcf) (w 0x240e0c380db0252 0x24861978d2718e9 0x18844a3c3fd1735 0x34c58d817902ea)) (q (w 0x22c42628d76955f 0x2db611383329637 0x29a5c2c14b1be1 0x1ec0bd4bcb881a) (w 0x34007815498a7 0x31441148598993b 0x11ac4cd4c518c8e 0xcc2677c125023a))) (q (q (w 0x1dac3794d779a5a 0x1ec12780a48de7 0x1046af8d510666 0x379e72281889aa3) (w 0x13d456a4de992b6 0x2b56199825102f6 0x269c0a78aaf0022 0x21dc44389b29bdf)) (q (w 0xccc12881749367 0x40c58589b29be3 0x53c56a49b3807a 0x14bc66689b295ab) (w 0x2dec6b080ae9367 0x1ec199817b049e 0x269c0a780410022 0x185c4a28b8a9617))))) (q (q (q (q (w 0x82c27a87fd126e 0xccc0bd80cf054e 0x1ec6f88b6d0662 0x269c0a78b0b1ce6) (w 0x2e2e4d38aae928b 0x33360e485790411 0x9dc66689f104c9 0x1a2432d86af163e)) (q (w 0x185c0768aa10d0e 0xb641a7813093e3 0xccc10585dd1386 0x27c442782850ff6) (w 0x2e2c4a281e9008a 0x6e24a2c14f0206 0x2c2c6f88b6d019e 0x269c0a78aaf1012))) (q (q (w 0x102c20a838e93e3 0x2c40a28053124a 0x256c37f81870312 0x98440c86b10de2) (w 0xccc105831f1386 0x2472557c01b007a 0x87408e804d019e 0x194c4ad818901b6)) (q (w 0x270c130834f0d62 0xccc2ee820b0626 0x2abc403888710ee 0x27c40f48045050a) (w 0x221c4038841111e 0x132c01e894510ee 0x2ff24a2c14f02ba 0x251428e8593019e)))) (q (q (q (w 0x2516297802d1366 0x2db400c828319b9 0xf46f78d2d1367 0x27c64d489a7029e) (w 0x1eb43d08b490031 0x62465980b101d6 0x19cc4ad8669030e 0xc7435886bd0d82)) (q (w 0x984380873105b2 0xba45db85dd1386 0x7a452f831d956a 0xccc54b820b13e2) (w 0x53c62689a90206 0xe7c6e64669807a 0x102429b8539036a 0x1c04398834b03d2))) (q (q (w 0x2fcc2ff834f1a5a 0x1ebc4478ad5083a 0x19a443b8887100e 0xf40a78c4d134e) (w 0x2922ffc9a90b26 0x93c6ae808d0232 0x34b403d8df116da 0x4664d38d510666)) (q (w 0x269c1308de90d61 0x6f4199820b050a 0x31342c985ff0232 0x25140a7803d1352) (w 0x1fca08cc52f005a 0x360473545938a1a 0x17fc3508e4a8bff 0xd322ffc119007a)))))) (q (q (q (q (q (w 0x640ce86d10506 0xac67740198e5e 0xd360798ab1061e 0x54c0c3895b0031) (w 0x7a418e40198252 0xc764d4803d0206 0x26a45b68dd31365 0xccc105831c8cd3)) (q (w 0x313415f86691a5a 0x40c00c89a7007a 0x26a4174852f007a 0xb408c85ff069a) (w 0xc764ad8dac8033 0x61c397819d0da2 0xba4081812902a6 0x8145e0419d9352))) (q (q (w 0x5402289b70cd3 0x6ac19989a7044e 0x313415982bf1352 0x3974297834d033a) (w 0x14bc01e802d0032 0x395200cc5ff0232 0x106c59882850b3e 0xd3448e81531572)) (q (w 0x17fc00c87e91352 0xf4016852f0232 0x34007815a8033 0x11c30786208233) (w 0x20ea0cecc971736 0x148431e434d827e 0x4022ffc60d033a 0x183e09280a7005e)))) (q (q (q (w 0x15ec09280110201 0x18843058385008e 0x5da350cb9b0c4a 0x379412f46bd80fa) (w 0x64094818712b6 0x1cbe70f88488d83 0x2e6c0238d610c1d 0x14bc629851b16f6)) (q (w 0x33c0ba460f80f6 0x183e397807b0c1e 0xa144108a0b1001 0x3541c2857b0836) (w 0x2e6c31281790ae2 0x6760bd807d033a 0x13d428d8b9b1ce9 0x1cbc360860f033a))) (q (q (w 0x14bc01e802d1456 0x2a0a0cec01904be 0x1a244d5863f0b3e 0x147401e8129030e) (w 0x1a8403e817a8af7 0x147462989410bfe 0x2e6c093460f8a5e 0x5c0bb804500fa)) (q (w 0x25042ff860f019e 0x15ec297851d18a6 0xb4297819d1826 0x330a0cec01904be) (w 0x5e22bdc4011802 0x147c1c280d508da 0x183e4d38b9b0c42 0xe12350c0d30239))))) (q (q (q (q (w 0x2e6c310860b0a3e 0x14845c146c1934e 0x22c41008cd48e5f 0x34c66d47a18c4a) (w 0x5400881a68f5b 0x269c45887a119aa 0x20863b58e688f43 0xc3c16582011b15)) (q (w 0x1dc0bb81130616 0x1e844108a5f036e 0x47203bc521134e 0x3bc00b830f03fe) (w 0x1b0203bc077019e 0x3cc16a41ff8e5e 0x5340a481870372 0x106c47947a18252))) (q (q (w 0x357c05248f3807a 0x1e840dc82770082 0x1e8603d814d0292 0x15c40bd84f51cbd) (w 0xf44d38b9b0c4a 0x146c0bd494180f6 0xf43d08941128b 0x1a823d0c8f300f6)) (q (w 0x297c18780110056 0x6ac73346a181e6 0x26ce0a681491283 0x23cc307807d1289) (w 0x269c3d086a11366 0x1de4d380768c1f 0x26cc03b85ff0f59 0x269c0ff86c10d42)))) (q (q (q (w 0x183c29740778a3a 0x6412f802d033a 0x7fe654825e833b 0x1f84096831d030d) (w 0x1a0c70f88470ff6 0x97c01e810303fe 0xf20ffc19d0032 0xc7601e8dbb14ca)) (q (w 0x7fc18e8dc90a5d 0x6412f803d033a 0x256c4a688e68033 0x268a0cec8f10dc2) (w 0x1aaa0ffc2f305ea 0xd844cb86d305fa 0x7e472f431d83fe 0xd2c1a785dd0262))) (q (q (w 0x67418e87fb0206 0xc7442184fb12be 0x2f822ffc03d033a 0x213c5a38a8f0d66) (w 0x17fc0ce84c3063a 0x101a2ffc03d0a5a 0x1a0e3c7860f89a2 0xf400c82850bfd)) (q (w 0xafc2388b588bff 0x26a448986210242 0x17fc07b830f0616 0x64296802d0986) (w 0x1a861cb8c9a8bff 0xdb409c813d1bfd 0x256c074898e8d57 0xce447887990646))))))))) (q (q (q (q (q (q (q (q (w 0x1ace142831c8647 0x224c42b803d0646 0x257c29688791016 0x14b4421852d007a) (w 0x1a0a191c4c30aa6 0x1bfc0c385538836 0xf2341c8f112b6 0x28cc41d47a18d66)) (q (w 0x7b409847ad8f42 0x1fec1428e5904c6 0xcec19c86890d5e 0x1eb43d0883b11f6) (w 0x17fc19181030d06 0xb1a098c03d0032 0x1a1446189310da6 0xf4296895e858f))) (q (q (w 0x100a098c0190262 0x4c4191c0f70986 0x204200cc5ff0032 0x228c57c82bf12d2) (w 0x240a098c9a90c26 0x1b843cc895b129a 0x36d4422813111e2 0x22142978019007a)) (q (w 0x2c4444241318032 0x17fe1d28ac08807 0xcbc4b48ab10351 0xb7616e86308f43) (w 0xcfc3f680771149 0x2c441428693067a 0x221409888590a5e 0x1de016803d0032)))) (q (q (q (w 0x4c61928b4304c9 0x21640ce81ff0bb9 0x6401e8285108a 0x4a44b38330833b) (w 0x3dc01e82d5030e 0x1cbc1c245dd80ee 0x1fb439b851f1ad6 0x224444f82d51812)) (q (w 0x177407b803d0a5a 0x6403b819d10b2 0x166a0cec03d050a 0x1cbc11485ad07b2) (w 0x5ea16ac52d0c8e 0x2cac5a983ef0af6 0x364c1c285af0102 0x2b7c547843f1b52))) (q (q (w 0x14b444f84c306ea 0xab4537457b8a82 0x7fc37145dd8c2a 0x2b7c4d685f5099a) (w 0x177445185410af6 0x228418f802d108a 0x4fc452833f0d8a 0x1dc2968891033a)) (q (w 0xc8a2bdc019007a 0x67403b857b063e 0x1d122bdc03d050a 0x123c450859f1b1a) (w 0xc84131469380da 0x25343308767042a 0xab4370879514e2 0x4fc34988a30c2a))))) (q (q (q (q (w 0x2114313852d1122 0x67418f803d0646 0xa142bd801900ee 0x191c5fc4019807a) (w 0x168420d864c80ef 0x136456b84d6833b 0x15ee4a8888e8643 0x224c40588791271)) (q (w 0x22d427d88968d27 0x1b8e12a80a48d8b 0x1d161c38b6114a1 0x18542cf848f10e5) (w 0x1bf43ab864514a2 0x18942b88b0712fe 0xf1c29784c3107a 0x64438886b0996))) (q (q (w 0x14b455088668f5b 0x219c4a58d06913f 0x1eb4479c8690a5a 0x2b23d6c019107a) (w 0x313c01581c9059a 0x1eac3238c310ade 0xb361c3840d083a 0x18942b88a6d0fbd)) (q (w 0x132c1e3852f0986 0x2d74204490390d6 0x23c437f841b11be 0x240c434852d1296) (w 0x240e00c886b0c8e 0x209c20582cd080d 0x24e637f8b06859b 0x1d245144945878e)))) (q (q (q (w 0x21ac1e3853b128a 0x1eb443a890311e6 0x1eb600c8871107a 0x2942479c6050c3d) (w 0x25343ab82cd15ba 0x23c437088d50dfe 0x1cd454e42cd8c8e 0x2cac42883c1160e)) (q (w 0x31e44de859f0452 0x18141c284fb0c9a 0x2b7c21f88750bea 0xb3430a887300da) (w 0x191c590883d10de 0x2a3c31285710836 0xb4265852f0986 0x1cd600c87ad10d6))) (q (q (w 0xb32481c64713fd 0x14b44a589030ae2 0x21ac016873510d2 0x2142166c0190f5a) (w 0x242c11485f51822 0x16b458383c10b36 0x21ac3238b4718f2 0x1cd6547883d0c2a)) (q (w 0x9940e686ab0641 0xe7c2cf859b0416 0x235c52884090782 0x244c2b8841b160e) (w 0x130c39a887509f6 0x191c265852f08e6 0x209c435880310da 0x23c438c86ff0a76)))))) (q (q (q (q (q (w 0x23543ab86e1129a 0x21cc30a87950ece 0x20f43d682cd0a82 0x227c43443218032) (w 0x1854478895b0642 0x1eb4166854110e6 0x26f2166c019107a 0x14b4434432194d6)) (q (w 0x179c30f46ab90ce 0x1eb610a8a928e6b 0x35ac4d4872f01b1 0xc8c1c28b470242) (w 0x147c39b84c301ee 0x21bc016852f0e6f 0xc8a44fc2cd0032 0xb3444f852f141e))) (q (q (w 0x9942c18b06913f 0x7244a686fd14a2 0x1b8432287570ae2 0x25dc679890318fa) (w 0x209c32388730a7e 0x280a485c86710e2 0x362c31484ab0ae2 0x2516435886f1162)) (q (w 0x240c2b8898b11bd 0x254620d852d10ce 0x2e543ef83c519c9 0x247c3ab8b070812) (w 0xa043a489af0dfe 0x257e20d88ed1b7e 0x187c19b82270855 0x20140ed855902a6)))) (q (q (q (w 0x214415f89a916e6 0x21d44a8853b12be 0x14b4433890b128a 0x209c435886f113e) (w 0x21c41668af90a3e 0x13f43f2442b8032 0xc8c39b8a0e913f 0x240c2b88e008647)) (q (w 0x39b443347378c8e 0x1d5c37e87369207 0x106c4c588d50c8a 0x219c43589030a82) (w 0x6443783230856 0x28d200cc2cd005a 0xf3426d402d89fa 0x24d431742cd827a))) (q (q (w 0xf361278c748647 0x5400b86150e45 0x1eb2215cbe10022 0x29f45c74737855a) (w 0x9843c7820b09ea 0x25341b182770836 0x23ec42f49038dc2 0x212c30a86e111c2)) (q (w 0x14b468380b69217 0x212c30a890b112e 0xb439b87e29217 0x24c401e80191462) (w 0x1cde4858a591306 0x1cdc518802d0fc1 0x644858a591306 0x106c5d889248e6f))))) (q (q (q (q (w 0x185441d8215078e 0x6401e890b0e6e 0xd8c13b88fc8e6f 0x14b409580b6928b) (w 0x28c44a287e310ae 0x253439b80191216 0x210a095c03d0dc2 0x185405b890b8a5a)) (q (w 0x4ae39b812b1bee 0x6762fa85710339 0xf1c203802d19f9 0x19144c186fd1c8e) (w 0x4bc562473794b2 0x1f843d38951878e 0x257e39b86151096 0x37dc30a890b1081))) (q (q (w 0x64c4af89031217 0xf400c8365031e 0x63c72349038256 0x257e425861506ca) (w 0x225c2968d071115 0x257e425861512be 0x1cda4b3c3650031 0x644b3818f0326)) (q (w 0x25740ce89128e6f 0x18544278841033b 0x132c64687371bee 0x64518890312be) (w 0x1ebc6db888e8e6f 0x32343cd87b092bf 0x64c087895f0a5a 0x64518864712ce)))) (q (q (q (w 0x4ac48187371216 0x29644c1802c8257 0x1cde51887f31166 0x22642968d071119) (w 0x1c6a39bc84d0e6e 0x1c4444c49039c56 0x1fcc39b8db10a5a 0x4ac42688b31462)) (q (w 0x30243f6412b8032 0x1c443ac88908e23 0x185437088e11462 0x6409588451146) (w 0x217c70687f08257 0x1cde6c488568e23 0x1d6627e86b91811 0x130c46c8b75016d))) (q (q (w 0x64c20d88b10956 0x242e095801912ce 0x32124c7c1c11909 0x18042478b1b1ca2) (w 0x242c1b2818f136f 0x2522485c0190256 0x1132490c9631242 0x302439b49498ed6)) (q (w 0x1ed447687b893e3 0x195405b49ff8f52 0x1d646c487e28cab 0x14dc39888e10e6e) (w 0x106c32a852d135a 0x259c0c781930cab 0x38da39bc90b0032 0x187a4afc95f0a5a))))))) (q (q (q (q (q (q (w 0x81448986251536 0x280e32382a30eea 0x238c507c76313c9 0x2a02515c57b1116) (w 0x4a4515852d135a 0xd8c13b8a0316ae 0x64c087841b12be 0x242c39b8967031e)) (q (w 0x1cde09580190c8e 0x1ac4dd83cb00ad 0xd04155827f039a 0xcac13082650486) (w 0x1a2449886af0652 0x1ecc09681870d0a 0x22740c781930fda 0x15e10a887b101e))) (q (q (w 0x259a035cd0d11d9 0xf400c885900ae 0x15e39b88451142 0x63c02b89b70255) (w 0x2ada095c01912ce 0x14b4448827f9206 0x4ac452810f110a 0x15c4b3818f0fda)) (q (w 0x6432387371142 0x4ae6c58cd480af 0xa8a155c0171041 0x342a1a0c1bf0382) (w 0xd0464282a30c02 0x13d44b68cd48e6f 0x1cdc12a863f091e 0xd8c1a08277007a)))) (q (q (q (w 0x641b281930836 0x2ec31f473780ae 0x1c442868ce89043 0x1fc41a388b50fe2) (w 0xd92388c85f116a 0x242e00c89038326 0x1a1449882150261 0x2152098c6890d5e)) (q (w 0x6243cc81311316 0x30e2098c0db01ee 0x7246218855842a 0x4c4185830f054e) (w 0x35b4431495f8836 0x7241318855119e 0x4c4185830f054e 0x3172098c41b12be))) (q (q (w 0x1a2431289ab0ae2 0xd9406d81150312 0x641b1827713fe 0xf439b890b0836) (w 0x37b40af87f490ab 0x256c3ab8095030e 0x98c35888cf0ce6 0x27fc42a830f0392)) (q (w 0x1c44098836304ee 0x1cdc485841b1462 0x4c600c8057007a 0x30740a98b6d1ae1) (w 0x26a43d0896301e6 0x1c4607b852f02bf 0x1ac45ab895b1671 0x7f41318d2d0e6f))))) (q (q (q (q (w 0x1c44185830f0392 0xf41b1896304ee 0x1c46098801900ae 0x223c3f4850d1b31) (w 0xa8a3d0c0db01ee 0x7240fe82630e6e 0xd9408787a1061e 0x1c44481836304ee)) (q (w 0xf432381311462 0x2512098c01900ae 0x1fb2388c6890d5e 0xd9439bc18f1c1a) (w 0x228400c88590e22 0x6242ac131007a 0x137c31f490b86c6 0x7f46c98b5704aa))) (q (q (w 0x259c087815f061e 0x2544448852d110a 0x242c48187b30682 0x228442a8a310fda) (w 0x6432380570262 0x10241c38c9a80af 0x3172098c6890dfa 0x27c43f1415f850e)) (q (w 0x31aa4a2cd8910ab 0x1a2446189ab0e4a 0x4c24a2c52d128a 0x18fc2d682a3040a) (w 0x98c29b81c909ea 0x1a2446186af0e4a 0x9dc0c9841b007a 0x61c678883a8263)))) (q (q (q (w 0x4c60c781311542 0x15c0988945016d 0x6413b841b031e 0x63c32a89671216) (w 0x4c600c89670326 0x326c2e2c5710b89 0x7241c3859b0b3e 0x98c55983c10416)) (q (w 0x22e46868ac504c2 0x4b434489ab0d5e 0x21643f687b30e6e 0x259c0c781930262) (w 0x6401e80570c8e 0x18ec1f888dc8263 0x191c55486f28cab 0x13a469c48dd9a56))) (q (q (w 0xa8c5b4822907c2 0x28c41b283630326 0x4c400c80570c8e 0x25160c98a529217) (w 0x187c2638a55177d 0x6fc32382050c4a 0x46c0e4820892bf 0x15c44a6862504c6)) (q (w 0xa1c29b85290e62 0x1fa444787af0a1a 0x191c4af8369021e 0x46e4a28a310836) (w 0x14e24a2c9130a5d 0x2e3c255820b12d6 0xd8c13b8d8b0c4a 0x13a4593863c92bf)))))) (q (q (q (q (q (w 0xccc5c7832f09be 0x106c4af49678c8e 0x14b40df811b007a 0x242c1b18205128a) (w 0x6402b803d0262 0x259c16d86888237 0x2114442810f1542 0x8144a2852d0236)) (q (w 0x6fc1b2836304ee 0x191c01e81311216 0x69a08dc0570032 0xc2c1848ab101de) (w 0xc3c6c28c1c8263 0x14dc4f88cfc834f 0x98c358895b123e 0xd1c3aa8d8885b7))) (q (q (w 0x21644ce88a50fda 0x18fa16dc9ad05b6 0xa8c12a83e10caa 0xc3c15381c905b6) (w 0x191c29780f71a46 0x64c5188057007a 0x46c1b1827706ca 0x1cdc42c42db8032)) (q (w 0x98c358895b1272 0xf0409881a70392 0x93c12a83e11cca 0x64c13b82db0546) (w 0xf41b28a3106c6 0x6408d80570c8e 0x8a469c83e08263 0x14bc69182b311ba)))) (q (q (q (w 0x268c4cc41a78c8e 0x2ac44b480db0392 0x43a16dc30b0612 0x191c696880912c6) (w 0x13a41f0410f8566 0x349416d810f16d2 0xd941b18277034e 0x191c09889a91462)) (q (w 0x15e00c811b00ae 0x7f418781150c49 0x15c1b28363040a 0x321200cc0190236) (w 0x18f202bc1c10c12 0x2a3a087c60d0b02 0x133a08dc647075a 0x2522098c4b301c6))) (q (q (w 0x20320d3c0171a56 0xb6e00b80150022 0x4ae0ed85790255 0xa8414f810f0555) (w 0x43e1b18365032a 0x43a1d6cd190615 0x43e12d801906fa 0x18f431d84bd187d)) (q (w 0xaac306862106fb 0xd8c0ca829f0542 0x43c296825706ca 0xb6a087c25b0032) (w 0x2a441314257912a 0x208216dc94d11c2 0xa8a267c2550836 0x64439884cf04b6))))) (q (q (q (q (w 0x14e2267c36306ca 0x18ee20d84e994fe 0xb6c39884cf040a 0x43e087836304ee) (w 0xf1c4288b6910e1 0x4a4296886911f6 0x2e740c3840710ce 0x1cc439288e112fe)) (q (w 0x14fc59087f6899f 0x1d5629688668cab 0x1952410c8fb10a1 0x18f45d588670c02) (w 0x14dc29c84f50966 0x191c397841b099e 0x64087886f0f8e 0x208443444cf84b6))) (q (q (w 0x219c094852d1786 0x2d1a32acb9d030e 0x230c39289cf0956 0x6408787c70caa) (w 0x2394428482184b6 0x21a40e488fb04ca 0x36c094852d061e 0x2e740c4818710ce)) (q (w 0x275244ac94d11c2 0x208463c88950e62 0x6408787c7099e 0x12cc3aa44cf84b6) (w 0x1aaa3aac53910d2 0x1d52355cb9d1812 0x230c392841b0eb2 0x1f1c26787e50d56)))) (q (q (q (w 0x43e12d8019021e 0x2caa267cc75065d 0x223a355cbd104a6 0x1d564d6852d1c06) (w 0x2086398827705b5 0x1e4a3a6c7630e99 0x273c53f88958ae2 0x208413b82db0ec6)) (q (w 0x238447d482186c6 0x223a485c73111bb 0xaaa49cc7d90966 0xa8470c4945934e) (w 0x257e72787b09293 0x84a4b3c0db1b31 0x643e3852d179e 0x242c29a421384b6))) (q (q (w 0x21d4109886909f6 0x388c47d421390a2 0x219c296886909f6 0x21443e382130966) (w 0x208412d801910ea 0x1aac4384213821e 0x2f0a4b5c3c1078e 0x143443487e5029e)) (q (w 0x28345ce496d89f6 0x1f1c29688670966 0x14d24dbc25b0032 0x195446187251712) (w 0x1f1c43a8da712da 0x96c00c810f1042 0x26c128817a8cab 0x53c43383310666)))))))) (q (q (q (q (q (q (w 0x143443487e50a5a 0x21d432384f509f6 0x9940f581d08137 0xccc34e820b04c2) (w 0x37c094813d0c9e 0x23840c481870162 0xba429a8731129a 0x26c43488651006)) (q (w 0x208412d80190f8e 0x103c203496d821e 0x4f432b8a210dd2 0x6240c380b101be) (w 0x1cc439288e112fe 0x25b425b84b9171a 0x31e404d89b710d2 0x96c00c87c70caa))) (q (q (w 0x208443688651006 0x35a04dc213021e 0x11be0ba817b08de 0x1f1c32ac4b3179d) (w 0x96c00c882112db 0x1cc44708de6936f 0x21a427d886f0a6a 0x259c18749bb90ea)) (q (w 0x26ec25586250402 0x219c296886909f6 0x43c4108875136e 0x26e109809b037a) (w 0x370a087c9a70ed5 0x106c5cb42138322 0xb460df82d092cf 0x18924dbc5550e69)))) (q (q (q (w 0x12742b749bb8aba 0x218c09f889a93ab 0x27fe09f87a893e3 0x280e07c80fb0359) (w 0x1eda506cd0f1781 0x15743244a21883a 0x12dc3744a2b941a 0x3482519c4210846)) (q (w 0x6fc6ba4a538566 0x1c9420e8b2294ab 0x540088d2e94bf 0x29ae5d78c8494cb) (w 0x215a482c905061d 0x5b431f4a6d991e 0xdc24b8a069523 0xa8e12a82a29527))) (q (q (w 0x1f8c54bc12f10ad 0x285e0778a169537 0x1e62554c34106c5 0x3dc4824aaf9316) (w 0x2ace21289e4920b 0x2cca55cc4c31209 0x8142b44ac5850e 0x241c1304ad583b6)) (q (w 0x2b5e5468a52920f 0x1fa256ecccf1115 0x1434585c7bb0966 0x16cc1fc8dc69623) (w 0xee402545b38b6a 0x3472055c0a50156 0x14b469f4207840e 0x16d612d88bc8773))))) (q (q (q (q (w 0x2db245ec5bb17a1 0x16ec3554b1b8296 0x24462df89108d57 0x46a58fc6151895) (w 0x30c68f411b8af2 0xc162df83049647 0xb522f0c6470bc1 0x151c5a042d59636)) (q (w 0x2cc60d08bac964f 0x16a2599c5bf19bd 0x6c438945a98a92 0x1c4e6ac83328363) (w 0x351a5a0c5410bd9 0x185c6224b438b7a 0x4ae0df812a9693 0x2dc25acc41d080d))) (q (q (w 0xf6c227846106fe 0x2dc61298c7496c3 0x2f92267c76b099d 0x93c11b4b75826a) (w 0x2e562d088a09717 0x23b2334c1bf0cd1 0xaf40d54b97883e 0x2e00582ae975b)) (q (w 0x2b82157c5bd0b31 0x1545984ae1870e 0x27260df89c880ab 0x13aa598c287172d) (w 0x4b41934b97888a 0x1ac4504baf868e 0x17c501406b90b2 0x2bee2558afa976f)))) (q (q (q (w 0xac434e800303a1 0x32f2001c1a30cca 0x7ac00185450a92 0xca4132824305a6) (w 0x1abc10a88fd0f5a 0x1a14344893113ae 0x32c41374003827e 0x2e344968cb68487)) (q (w 0x23ea158c13509fa 0xaf46b440038006 0xaf41598c6e85a7 0x2f460f08309060a) (w 0x25c22dcc1a90b71 0x106c649497181f2 0xccc1138d7697cb 0x2fe62cf864097e7))) (q (q (w 0xccc19882bd0351 0x30461e485c897fb 0x304e067818d0239 0x21a261cc2311bb1) (w 0x1474276489f913e 0xb7616e835c987f 0x5f2412c2c11049 0x6942f14c4388e2)) (q (w 0x66408f4c458346 0x19c0098c549897 0x2a2a626cbfd0666 0xb8c31e4c558196) (w 0x21d428687e498d7 0x32a627a84ea991b 0x31e06380c90be5 0x50a658c7970a45)))))) (q (q (q (q (q (w 0x3522659c931067e 0xcda666c2290b5e 0x253c00a4ccf845a 0xaf4198494f98da) (w 0x33961e984ea99bf 0x2d6e1bf83f316b5 0x33a61e9815309dd 0x24fe4778285127d)) (q (w 0x288a4e8c44713a1 0xa142e14a2399ca 0x33be07087d499cb 0x162a678c0db15a1) (w 0x6e42dc4cf3842a 0xd444f045b9835a 0x30f661e893c9a17 0x223a687cb130f4d))) (q (q (w 0x34763f4888b1a16 0x347e3d3865d1075 0x226a690c129064d 0x225a697c8b5196e) (w 0x34bc26b8d3993c2 0x1a3a69fc9591306 0x8f42a5870503e2 0x115421c8bb517ae)) (q (w 0x2e421cc35d0c66 0x1f3c6c68b4e8173 0x1e6222ac8451142 0x38450c470581c2) (w 0x2a7449a89e09433 0x22444508d8d067e 0x237438d4b4f90d6 0x22444508d8d153a)))) (q (q (q (w 0x351e4958cb68e37 0x24be09a8347125d 0x16843be4d51878e 0x24ac65b83c713c2) (w 0x1c9c4ac8725135e 0xcfc69c4d598a6a 0x1e163c28d5d90d2 0xcfc19480b30871)) (q (w 0x21c409f8a2d0716 0x24ac4ac8d59102e 0x1c9c36d88e10cc2 0x1e1429a87310e4a) (w 0xf1c3be8cb68167 0x279221cc9af1256 0x1cac4d5841b1762 0x1e1610a8d508efb))) (q (q (w 0x361c4d889331b11 0xe561ca8d9c9267 0x14da0acc1591585 0x32da4d8c41d14be) (w 0xfec6584a5f8e2a 0x562561cb530a82 0x56636986d50d86 0x324a540c41d1501)) (q (w 0x12844bf8b53870e 0x198c4f0842d0f06 0xe9c59346638836 0xca405c83269963) (w 0x1cc439386611a7e 0x2e65c6891b171a 0x14cc3ef81f51961 0x106c392875713ca))))) (q (q (w 0x21c443585a10872 0xcfc1a183451006 0x4fc0ac80b883eb 0x2e62e6881710e2) (w 0x324c2c28b630fbd 0x1e244bf89af1356 0x27842d0841b0f06 0x198c3238159878e)) (w 0x2b0c0fa8b4f0172 0x5cc4f508e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4206339583997645340719),(3,3874194599633979097127),(5,1338782651207984607975840436797446),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,14966702233),(18,15532473782929555783687),(19,70427603630808318149271692),(22,1558304301452582941),(24,589330187723269991831885373575),(28,8781695138456325701800),(29,10035389077813222014983),(30,1425454),(42,247610677356250354299502420008),(43,139104530284725),(47,1071953480082833547),(53,70729023284838298934444079),(54,16980533483),(59,8670987650769452613770),(66,1950159254032089135),(77,1004403328727646255),(79,8781474434036165386382),(81,7919558681),(85,435805674616520401644369838214),(89,38884340917409143570332308290027569211),(90,9003105606939157643476),(91,117660227911766),(92,41875611039993929143651839700244324411),(93,193528878342224),(99,133605830647955),(135,98968060395688),(140,119859250946183),(141,124259780976809),(149,139100704661673),(152,531478088451285017),(153,133056477839526),(160,157783140196394),(161,1032536902406527520764768780347),(162,1825580289944514897476308764278790),(171,119859250954395),(172,71935698435027355900272700),(175,202317119217681),(181,486442092244508719),(193,436899746758737942),(197,8966189605741135184006),(206,7932789071164753059932),(211,73450656238788712510881960),(212,94018043199622),(213,98416089710726),(214,124804368777350),(216,202334299201581),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(227,23757471843),(231,1324083581899038743),(232,1324087979945549830),(236,8412557571358731853959),(239,3547158),(243,819750800968704134),(255,535959695429861423),(259,128103306305670),(265,106114483200145),(268,28790497372),(269,10994520702001000833034),(270,14351864157160289263626),(271,10994736881380184383498),(277,119311374540951),(282,837765199746654346),(283,1053937981860438154),(284,963872585039691799),(289,71939720181063231424790694),(290,25942769225122153660684405521167855167062856146970),(292,981902378725490711),(299,981883686357368922),(302,21542740060),(303,117660630597718),(319,68726658129949),(337,1067450430144184464),(341,1026921332435419304),(343,1062978719843737770),(344,481938492549980189),(354,837769598330101906),(355,86744818175206151246241818),(356,1089971177462849682),(357,1089973376486105234),(358,1558304301049856011),(360,133053390708905),(361,118210050842771),(362,76473229064760865743806621),(365,238056548728879),(366,114859759342606277121900597),(367,11585037196439035723823),(373,921139219441961295988102955058),(379,2028404386283927211470834052063238),(386,12282364079),(398,535964093476372527),(400,601710798849949524908637053062),(401,1562817797959811164),(416,99517682008208),(422,837769592356388891),(426,2413889023389824555842962287247414),(429,1010270902270508675781376770098),(442,133606435119305),(443,7951576175374453117374040390172689),(446,9335151499467443331228),(449,59380608016476),(453,1558296054712647739),(455,1468220762355195910),(457,8191327264457543041159),(458,292766964819116057),(460,1004423126850265222),(461,20771581006080498721295233621917253666),(470,8043604672736178430090),(472,130857051955366),(473,62871485144761566481203340),(476,1094495120471548039),(478,23690084422),(484,202866405605456),(486,1026919682966642856),(487,12175328519691929477130),(493,8634076146023963771018),(496,1071985917487882413),(500,4612122915974116999197),(513,14362787936),(532,1712272),(533,73148424621736776397291639),(536,59380608016472),(539,12470404365078758055954),(541,12470512453668838203410),(543,133605831139541),(544,999917329071677587),(550,8966135553199758000274),(554,579421831558026408699181621307),(556,4612122915974116933661),(567,54407565547911714012545164),(570,436899747497435195),(571,436899197539819542),(573,1049392045397245969),(577,12618090910408166268998),(583,16980533484),(607,48384350666807),(614,7919591483),(615,1026923531458674856),(617,133604757168309),(624,133055739748507),(628,193529616539728),(648,2028478672963555933725056765018140),(655,1646745),(658,226506375299120),(659,138553297944732),(660,57181114957872),(670,247614909629780805311978291224),(671,16242262243),(673,7919452230),(681,1504267153238089755),(697,23287570524),(698,197919140020264),(701,1135024766056366199),(704,134155251400856),(713,8928926761944420720733),(724,307042076882487431396084695084),(729,9298226494914899878030),(730,105562780344367),(731,4612167956918193053743),(732,9298230999063343480966),(738,1657452763225391152),(743,238047421874214),(747,1089995369269092553),(750,517946946456313882),(752,1004403334030155942),(766,1675403390463148084),(767,289712427452832603640900894772),(771,1139544312226996437),(775,1504253408939999259),(776,1135041812513849524),(780,1751965683640090678),(788,9335147005764158841032),(797,23624220769),(801,563014828969910319),(802,3473526),(805,14351864145614343323654),(806,4612208495364770857040),(807,14499438098204019736582),(808,27649646680),(809,14315123789751604543522),(810,6510272537),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,4612167947572344217617),(815,157783140196390),(816,3547451),(818,14499591230488700059682),(820,138554706895017),(821,14647165183078376472610),(822,3219725),(823,3350797),(824,3481873),(825,3514641),(826,3547409),(827,3449113),(828,995398333932773533),(830,3416349),(831,3514653),(832,3547421),(833,7919640667),(837,966682),(838,3547287),(839,14794739135668052885538),(840,14499591248083033849922),(841,539769061058762446553242501160),(842,1765476482522202166),(843,1837534076560130102),(844,1004405532986228875),(845,3186983),(847,3350823),(848,1058473470210654343),(849,3219755),(852,3350827),(853,133606435012781),(854,202324635680816),(855,3481903),(857,65425304379439),(858,11806479192865622130736),(859,1089990971155439762),(860,157786428899408),(861,3547447),(862,66498483964537087903039633),(863,247605237042488134778759692312),(864,16980213913),(865,3383611),(866,9298212975316300472413),(869,16309223605),(870,1139475583420989488),(871,3350845),(872,80273610948709),(877,3547457),(878,139104530235549),(879,34458075653734221088358466),(880,3539062),(881,71635238106271946609098888),(882,3187015),(883,14942313105852063088706),(884,15052993570294320398402),(885,3219811),(887,3318087),(889,68916815340722098231640220),(890,3187019),(892,3023183),(894,3481935),(895,3514703),(897,3187027),(898,7919296537),(899,119311374540943),(900,3449175),(901,3514711),(903,58830046847005),(904,1292639203108544559),(905,995407130629849244),(906,2842911),(908,3514715),(909,1053962166015328315),(911,2515266406971510306941989988876316),(913,1089951383434608754),(916,819738705199775883),(918,1099011914909311159),(919,139101979648157),(921,1053922586415644778),(922,133606233890995),(923,10552406893410900508731),(929,2974017),(930,13577875619213606658119),(931,3948044635120968810538),(934,1945748559580758064),(938,9298163401634934923350),(940,53332421509149),(942,1139536064883155144),(943,202866002714646),(946,3416435),(947,3449203),(948,123314123386407213708361757),(949,1026919683100868776),(953,1441187618846343197),(954,1053945129088696492),(955,14161502355),(956,64875548606520),(957,13651694112460170485810),(958,1589876779723350113),(959,486432744583692336),(960,2842650),(962,37782879880570133010571293),(963,12282150951),(965,16980533468),(967,64877696352336),(968,563014831117656144),(969,202317119627312),(970,3440758),(971,133605831188693),(972,966678),(973,64877696352273),(976,76169078846698280345935958),(977,5369315354),(982,11585037213481465954351),(991,810742502202212376),(992,9335147001365508333783),(1001,157238149439559),(1006,4966629402),(1007,1657393389530579041),(1011,16617195854582279560451134473835200518),(1019,1139536064815923400),(1020,22415990864),(1022,819735405792378934),(1024,837768498281513018),(1026,864771402066083904),(1028,963869287847886934),(1030,981864992377716826),(1032,80273610948704),(1034,15090724729621026455562),(1036,123617277192009961460531234),(1038,2028456387322249135360833805762570),(1040,106115153797167),(1042,1094498968963309715),(1048,9335115476168116633800),(1049,133603213631642),(1052,15090724729621026455581),(1066,1288149352678916154),(1098,202325776670768),(1103,8043645193034236928064),(1108,4746529559774594979481672800354320),(1112,16980533464),(1116,95667176079409),(1117,13429788191944845393964),(1118,133606435012778),(1119,183624952004678),(1120,1026940026280878284),(1121,3383583),(1122,2629919),(1123,133606435135689),(1124,157784281120816),(1125,102261024579611),(1126,133606435258566),(1127,3383599),(1128,119303521927194),(1129,2891798),(1130,3383414),(1131,64877696352344),(1132,64877696319568),(1133,176474837868586),(1134,29058883643),(1135,563014831788851280),(1136,3547423),(1137,3547162),(1138,12550619179),(1139,1360244330178412591),(1140,133603213631638),(1141,100617059246215),(1142,4612167947571941474351),(1143,175926222979119),(1144,3506294),(1145,16309354677),(1146,25841342136342),(1147,12281339927),(1148,193520556769297),(1149,19193880635),(1150,1360145915297792047),(1151,1094477525801844870),(1152,109962371203209),(1153,12953264273),(1154,999917878961954969),(1155,26391433527322),(1156,19193585689),(1157,23690174523),(1158,2629947),(1159,4611978784842518511658),(1160,127558516924591),(1161,15571017881),(1162,139104530088114),(1163,2629654),(1164,35738154827798),(1166,963850593868234838),(1167,3514721),(1168,76472786324873304572575912),(1169,176478126571600),(1170,360328655341477930),(1171,3121473),(1172,707150362641645626),(1173,3383643),(1174,2892123),(1175,37782326473734976247775261),(1176,3416379),(1177,65892213116157068654796829),(1178,3121499),(1179,1134987379708313724),(1180,9298122867041077305433),(1181,1071957328440713386),(1182,1094495120471548102),(1183,35737886384166),(1184,100615112966278),(1185,4353949565386287144982),(1186,100617394946216),(1187,1026942225639219341),(1188,106114214764689),(1189,963875885588340800),(1190,3547439),(1191,589328374592813001318297878667),(1192,58829979230225),(1193,100617260753046),(1194,76472970805842434749710536),(1195,486442091975933969),(1196,3416445),(1197,3514655),(1198,16376324249),(1199,11142815284410213326886),(1200,14315123807345938333762),(1201,2072805),(1202,106115422896301),(1203,6510280726),(1204,12550815883),(1205,73451025056554050428428352),(1206,864774697849118784),(1207,8781492448434943303822),(1208,8191340775807120760979),(1209,8781708627814328426662),(1210,1062978718233223343),(1211,1089988770453708864),(1212,139104530219186),(1213,133606502391978),(1214,292766964349526054),(1215,3383631),(1216,16376332489),(1217,3416411),(1218,139104530268376),(1219,2744607),(1220,19260899398),(1221,65427452125264),(1222,127556637876399),(1223,139104597393589),(1224,1134992872366907451),(1225,64875548606512),(1226,8929061886975671803965),(1227,35737886392342),(1228,783706608773414958),(1229,116560246309013),(1230,119857237196827),(1231,16309330130),(1232,8781492448984833335435),(1233,26391433494550),(1234,102816619602090),(1235,229),(1236,102816619372691),(1237,3481969),(1238,138553096110173),(1239,3383659),(1240,53332488568849),(1241,986388934245441670),(1242,292764765326270502),(1243,133606703653043),(1244,2398346977999235465242),(1245,16040788135),(1246,1071985919098724522),(1247,2170465435547780508135207559380998),(1248,1360145915297783846),(1249,292766964349526058),(1250,1139544861445939400),(1251,71939720181062681064751242),(1252,1089973376687399081),(1253,1071985919098314891),(1254,1071985919098216587),(1255,23623114840),(1256,8191345281056015605907),(1257,3481963),(1258,8781668110813193617559),(1259,3416427),(1260,1103514963975757970),(1261,16980344941),(1262,1384537),(1263,202326045761616),(1264,1711436585058926652),(1265,1094495120404332698),(1266,1657393389530382384),(1267,7084252354570109820987),(1268,1026942225639629000),(1269,15571026037),(1270,864790646137094288),(1271,7084387452663326171179),(1272,1135026965348057115),(1273,14496473193),(1274,1769577),(1275,14496964777),(1276,9335147005763823296690),(1277,1049464071731683532),(1278,1094477526070509718),(1279,837748701635239952),(1280,1094477526070542490),(1281,1022435325195247754),(1282,117659959230582),(1283,119311374540934),(1284,8966117539351138853014),(1285,4612154436773462106160),(1286,1135040162575081622),(1287,1945623765682094128),(1288,999919527894032538),(1289,3210003717241516040217),(1290,1094498968359362743),(1291,100617461899411),(1292,3948017612971301068825),(1293,4353949565936244285466),(1294,531483586076565586),(1295,13024374162285180715088),(1296,1089950282312065105),(1297,8634076146574324023435),(1298,1441220604597829661),(1299,53332488683594),(1300,1630371791766306890),(1301,9298249006317510647958),(1302,157236270161942),(1303,12987043809579670102039),(1304,12953297049),(1305,123314123386405015289085977),(1306,1558304301117038621),(1307,8412526041763226640530),(1308,134702725243050),(1309,157786428866640),(1310,53332220182554),(1311,53332219740177),(1312,157234122432534),(1313,68916704768357243251392650),(1314,12765709907790813421594),(1315,190771777732696),(1316,3579082731499056414746),(1317,9335124487216131956941),(1318,436897547735875654),(1319,436897547735482390),(1320,202317388120161),(1321,1053945129424298158),(1322,16913416361),(1323,68916963058801972490772634),(1324,3407990),(1325,563014831117631517),(1326,133605831123154),(1327,1292591923102179354),(1328,563014831117656152),(1329,3121270),(1330,1026919682631073959),(1331,1441187618577834009),(1332,133604757135541),(1333,139104597393585),(1334,981886983817895994),(1335,531457745338384410),(1336,531457194978525210),(1337,23689642006),(1338,37782510941179012280967216),(1339,999917878962176135),(1340,15089887047994768236578),(1341,184175446261840),(1342,16980345013),(1343,1900633),(1344,53332488175633),(1345,1657384043010334767),(1346,139104530301148),(1347,190771777732688),(1348,157236001693722),(1349,116010759110803),(1350,1925342),(1351,1769641),(1352,1139540458902626459),(1353,14564253847),(1354,972895731106103367),(1355,981886977240703003),(1356,133605830877365),(1357,981886983817609243),(1358,1558296054712582203),(1359,3579082731499056414794),(1360,19193847863),(1361,53332488618058),(1362,8191340772507713495179),(1363,96768768688297),(1364,106115020210320),(1365,202326515654764),(1366,1071986469458690123),(1367,53332153073686),(1368,12282380423),(1369,13577366647034033340433),(1370,95667175825457),(1371,1558314197728321565),(1372,122060220588185),(1373,119861331779735),(1374,12953297041),(1375,64875548573744),(1376,35365286459720864111280180),(1377,1135040712532533466),(1378,468427693466443793),(1379,145657470096019569166547312004427082432546),(1380,134155653800114),(1381,563014831788654640),(1382,16980541549),(1383,999920078252826651),(1384,999917328870326407),(1385,7919058966),(1386,1071980968410489001),(1387,999901933895852206),(1388,85218325913682),(1389,12282151047),(1390,1053959970750283865),(1391,1099011915513610422),(1392,999917878961037335),(1393,8966117539350199099539),(1394,8781442908838840983698),(1395,31737992492042912719716392),(1396,7969556448626330009680),(1397,13651563456943484452914),(1398,42041805156286080216497951413611749590),(1399,563014832392855612),(1400,1657393389530579024),(1401,16980312277),(1402,999920078253801499),(1403,100067437764751),(1404,12282175623),(1405,999917324843294803),(1406,1711486614045950012),(1407,468418346074177584),(1408,1558314196654506013),(1409,66498742309027761852973196),(1410,1765458337761648646),(1411,22415155274),(1412,1139536064882999453),(1413,7895909108658951888924),(1414,1067478470241165512),(1415,486442090432528431),(1416,64683287418149527574257753),(1417,202317119365137),(1418,1711436585663029340),(1419,999917878961135687),(1420,73148203422957272563351750),(1421,102815948316811),(1422,1558361475721682970),(1423,11437499272096421175334),(1424,130857052070089),(1425,12550594707),(1426,6510280778),(1427,3874140543242431954978),(1428,601707171482019217629267410998),(1429,133606502392010),(1430,12282306710),(1431,183624683593798),(1432,563008781253206033),(1433,8375632554165831827623),(1434,1094477524124123270),(1435,16980443317),(1436,2343067),(1437,517963990832963609),(1438,999917328870596743),(1439,1441220604597854264),(1440,134156727967954),(1441,8670811983992216232071),(1442,4612208489316651565116),(1443,16980312245),(1444,111829918476942290041921591),(1445,1049464069583954092),(1446,22416023632),(1447,70730204092631798459891771),(1448,1585335794821431325),(1449,1504311684130103376),(1450,999917878961684615),(1451,106115422855322),(1452,183624952004625),(1453,73148756843296081651089613),(1454,130857051168839),(1455,6369280803736230665563365718851643),(1456,599233709365912283561411625098),(1458,563014828969910320),(1459,535981687810162711),(1460,129205167038618),(1461,8929224050653963935945),(1462,102815948292235),(1463,999920078253408331),(1464,1067478468093370536),(1465,133603213631654),(1466,3579078226249758760989),(1467,9298262516566905512115),(1468,197919140020273),(1469,1026942225773822109),(1470,2150183021712667094620374800023562),(1471,1657463765858058337),(1472,4612172460518827057181),(1473,139102986543277),(1474,7896048723000072126550),(1475,122060220735638),(1476,1998937),(1477,1053939631262097546),(1478,23623114844),(1479,1089973926376145066),(1480,125358889951436),(1481,999917878961954951),(1482,128651249950816),(1483,8966117539901095993546),(1484,1071984269831381206),(1485,125358889861273),(1486,19193847833),(1487,9298140877039728304144),(1488,7919640664),(1489,14563590241),(1490,125359158403281),(1491,1769673),(1492,63228428910679),(1493,139103993299117),(1494,842273747645841542),(1495,1414199006430904349),(1496,1581105),(1497,972846246170206300),(1498,1441220604597854256),(1499,589328073173028348253332357271),(1500,531488535422451794),(1501,1504251209648308247),(1502,22415155270),(1503,1135041812513890484),(1504,138554707345588),(1505,102816619602074),(1506,15235481799),(1507,183625623281755),(1508,19194372122),(1509,5903611203607747166289),(1510,864791191932821568),(1511,53332220239897),(1512,1026926830463410351),(1513,981884781506158646),(1514,15089733922307694616582),(1515,14020966716625669070901),(1516,117269494144196338226946082),(1517,14942272563556993163270),(1518,1441187618846318617),(1519,1932093174248505367),(1520,819754099772031030),(1521,120409073991837),(1522,1504261105924137030),(1523,292764765796040729),(1524,8781442908838572466311),(1525,129205167055002),(1526,133606435135701),(1527,981904030141407378),(1528,999920078253801619),(1529,8412557571358463312011),(1530,1071984269831037097),(1531,133603213615274),(1532,139104597278829),(1533,133603213394067),(1534,842273745968119942),(1535,8117409665079062012051),(1536,990879889489027212),(1537,133605830910133),(1538,968374537145409671),(1539,12550750355),(1540,19193880605),(1541,8006855301971831169081),(1542,76472970805842434749694106),(1543,166037463367727),(1544,468427693466714160),(1545,5792966772361025167496),(1546,1103514961828012178),(1547,64874407649322),(1548,468418344933253158),(1549,8966144560948835467414),(1550,98416425255046),(1551,8966135548799832473746),(1552,14020088509751536091181),(1553,1094498968963571890),(1554,73450582456316567458594962),(1555,16616688737389691836617105506075492358),(1556,102816082509963),(1557,12282355862),(1558,64684099083895969310842941),(1559,8781438389294415822982),(1560,8781668101465398689926),(1561,102816082534539),(1562,1441187618846277661),(1563,1071980970557882503),(1564,8781708649257690849419),(1565,963849491604750417),(1566,73450656243293413999018188),(1567,9335052420824926757018),(1568,1139544860774793372),(1569,9039895505144227512460),(1570,1666396741031313443),(1571,8117409660680814149780),(1572,531451147463245862),(1573,534848131166699065170480726152),(1574,599230082477750442392032592006),(1575,130857051480199),(1576,8670987650767372263578),(1577,8117346603139205382289),(1578,14161469587),(1579,64875548606511),(1580,11585118260682304167978),(1581,64877293428758),(1582,202317119225873),(1583,981902378725728346),(1584,6862891416342430941211),(1585,4612217478921505357866),(1586,819714512789372982),(1587,8929021365024385925136),(1588,1089970077414260850),(1589,139102986346675),(1590,71939498851661743459262606),(1591,68915892971992665942253714),(1592,96768768688270),(1593,23287431242),(1594,1026919682631098536),(1595,1071959527463968938),(1596,864790096045736000),(1597,824256600088977543),(1598,1071980970490773638),(1599,1094505567106941094),(1600,1094505567107219622),(1601,9335151482422194176171),(1602,139104597393580),(1603,139103926132907),(1604,71937949244090909535092874),(1605,102816082665626),(1606,9298023790046486437952),(1607,837755298839748666),(1608,34458075653716626754568226),(1609,1504261105521393734),(1610,183625623232592),(1611,7527086821577518686344),(1612,8670987648018593210506),(1613,129208187142310),(1614,119857237680263),(1615,134156727574675),(1616,67103352950441142543122578),(1617,8781442908838773792903),(1618,15906709713),(1619,1071953480082710663),(1620,999919527894007901),(1621,1094505567106998442),(1622,8670969634721742692491),(1623,1067475718978773158),(1625,126039482375448200147902523),(1626,16980476085),(1627,1558304301117038618),(1628,8191345281055680061597),(1629,1139544861982810317),(1630,13355929156955920621615),(1631,130857051742377),(1632,128108407193804),(1633,981896331680506002),(1634,531460493849002009),(1635,134704335896755),(1636,1135035757280059467),(1637,134702456807590),(1638,1058458625931436205),(1639,842270998598467723),(1640,1089954680358510679),(1641,12953444525),(1642,1089973376687440038),(1643,15772401839),(1644,50031806079026),(1645,76472675432724834878128272),(1646,100613233180719),(1647,102816619380883),(1648,842269347921715334),(1649,1818799),(1650,1657384043480096815),(1651,1657463757335035952),(1652,8191345281055344517259),(1653,139104530170037),(1654,139103993299149),(1655,1053925882802397207),(1656,999917328870203415),(1657,13355924648406880313391),(1658,100617059385486),(1659,999919524135018579),(1660,391843407372607530),(1661,1134986279256858705),(1662,702640713217220636),(1663,71939831077705953421156518),(1664,130857656164570),(1665,13023964324822746890269),(1666,8781442908837834277003),(1667,7919558711),(1668,136125575894832257351907518491613175422997),(1669,14020088504802727174173),(1670,9664462929),(1671,13577623372554228473910),(1672,12282380463),(1673,133602945179823),(1674,1558304301049856026),(1675,1630361895557619754),(1676,981870491076845706),(1677,8781442908838572515472),(1678,940910600817564813145750028353),(1679,460568706052179229900936847414),(1680,1414215499172503602),(1681,118209782366361),(1682,15973703895),(1683,130304678707373),(1684,1071959527463968941),(1685,124806650757288),(1686,8412557571359201657000),(1687,104581381609640741120475162),(1688,133050571571281),(1689,2515266397298923014271456770277404),(1690,130855172645030),(1691,12953444521),(1692,114856586921469712085499964),(1693,129205167063215),(1694,6899902035468321898550),(1696,123615100178949695544115210),(1697,8191345281055143190685),(1698,233653200879664),(1699,1860045476150861850),(1700,129758144315562),(1701,129758144053323),(1702,68915893003520062491336849),(1703,133603213631658),(1705,133603213631623),(1706,8412557571358731862166),(1707,1044953322795352199),(1709,16980353237),(1710,940905160060981640721525850171),(1711,12282093703),(1713,9298262511619103187123),(1714,8781474434036232470663),(1715,9298230999068712509610),(1717,1026923531660001430),(1719,8228225221566617763974),(1721,71939166783244619765596315),(1722,138554706919593),(1724,10402840598),(1725,531488535422320690),(1726,100617059377302),(1727,102816082665619),(1729,100617462005907),(1731,119857236893723),(1732,157244793782331),(1733,16980533480),(1734,119853948862539),(1735,117659959230487),(1736,8633913996085943459883),(1737,98967590600800),(1738,12323478983612450865206),(1739,409860004905345066),(1740,6510313494),(1741,175926223011887),(1742,1441187618913443865),(1743,14351864159359312551942),(1744,68723436568605),(1745,197919140020263),(1746,1269878),(1747,134702725259445),(1749,35737282330646),(1751,106106026508310),(1752,133055269232695),(1753,1292601818639646749),(1756,166030618255402),(1758,21542690875),(1759,13356005718149585920047),(1760,1099011913835569335),(1762,563014831788392465),(1765,481935191867523119),(1766,122408351372412926619615298),(1767,1630397080600928330),(1768,289712427268365154106437148706),(1770,4612122917624391098390),(1771,123315045737123898500644930),(1773,837770148085809267),(1774,139104529817773),(1775,12282150958),(1776,102816485163155),(1777,1657518184167383113),(1781,102816284008587),(1785,5903665253400882323595),(1786,197919140093992),(1788,1004420377198420107),(1790,531484136839069738),(1791,212947450041573385342862573574),(1794,689133216292995161),(1795,563014831788802090),(1796,133606434791593),(1797,11677474865),(1798,19193618461),(1799,5838921754),(1800,2842742),(1802,21139505174),(1803,5838921750),(1804,106114684526737),(1805,1071984269831356585),(1806,4340940786707494975976953850429526),(1807,712759),(1808,27649646684),(1810,563014831117565981),(1811,1094495670092398678),(1813,29058883613),(1814,3383322),(1815,2629658),(1816,35738087718941),(1817,12988012187403739127888),(1820,9335151504965000994969),(1821,6510313498),(1822,63228428869712),(1823,10884029392041627942946),(1824,972895179337203798),(1825,96768768679979),(1832,76473561169208987493032109),(1840,5313094679477730271274),(1841,134702188167317),(1845,7919640663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d62d08323196d 0xc8e4f08935196d 0x1a140a1c9310285 0x18742ab85ec8653) (w 0x14ce0708d988873 0x4fc5408cb70f69 0x106c29b87251256 0x198e1b281910e36)) (q (w 0x2e427a85271586 0x2b0c57488968173 0x2e4448841b09ea 0x2b0c2b98d2e8173) (w 0x2e444d88a5027e 0x2cc5a740b989ea 0x19b6336873c8167 0x1c6e3ea85331095))) (q (q (w 0x14d23c4cce30079 0x2ca3bec8970efa 0xf1c51440b38b9a 0x13d43be88909237) (w 0x12ac05985270cc6 0x2ce05c847309ea 0x2ca331c8fb1121 0x291c54e40b39586)) (q (w 0x226c45a83c709ea 0x2cc4528ac30956 0x30c2f940b38172 0x159a05cc4a3183e) (w 0x15342a7899f0932 0x3ec1c9454f8c8e 0x1df645880b28727 0x24d64358d0d15fd)))) (q (q (q (w 0x29424cfc4390949 0xc1401e4a478ae2 0x1df42338c4095d3 0x2c225a7c0b30c02) (w 0x2cc5a78b63934e 0x1492059c77d0982 0x1ec4467841f050e 0x36cc42a452592be)) (q (w 0x1df642b88630fc6 0x26c242ac9271b35 0x8843b54927878e 0x30cc59a495f8576) (w 0xccc4af8330969f 0x2fa60f18be892bf 0x2a040c38a5f0f69 0x297e52f81869963))) (q (q (w 0x2874205842d1529 0x3ec4fe4a95878e 0x51c0d449fd83ca 0x34fe6a7883300c6) (w 0x354607280e90289 0x356642287050f9d 0x107406d8a950f69 0x235c3c787990956)) (q (w 0x2a5632286fd1ab2 0x2d3c6acc1470359 0x8643a44d619866 0x1446a387568433) (w 0x1aa453c821b13ca 0x28a42c481c70e72 0x106c1a7834b0432 0x21641e381590b42))))) (q (q (q (q (w 0x217c42d886310a2 0x86e2df825b0ffe 0x15e413a82211a55 0x78c252856d005e) (w 0x134c6b085bf072e 0x1ce62f286208d53 0x302c49a46a98d52 0x4a413b8cb110d6)) (q (w 0x257c1108259052e 0x355c2b885791a56 0x1d262a68d6103c6 0x24d62df81d71a69) (w 0x34ac1108d4f0e91 0xfec1fe84d3126a 0x1aa45c8848d0926 0x173410d854d19c6))) (q (q (w 0x78c2b746a989ea 0xcba3a4c5bf072e 0x32c647f81470352 0x32fa5a7cc33169e) (w 0x1d245a74cbf8b7e 0x173427a821b0d52 0x246a10dc5270166 0x218c42c82198432)) (q (w 0x2f1425046a990be 0x246c3a188ee978b 0x2294450886b1816 0x212c53387d48e87) (w 0x26bc69acd1710e2 0x14d439887250db6 0x52c199820b0e86 0x351e255853b035a)))) (q (q (q (w 0x355e6a3814717f5 0xf26acc14b1ab1 0x130c27a8d3f1aae 0x1d0c46985349aaf) (w 0x27f425480db007a 0x2f142558d57072e 0x149c10d853b0d52 0x22825e2c4f50166)) (q (w 0x130c3a3c7470e36 0x356419a820b0c42 0x135a6abc53b1a7e 0x13d456c4d618f02) (w 0x35a629a88a095b3 0x14d46b6cb951149 0x1c946b483c70b0a 0x135c38b892b13a6))) (q (q (w 0x82c3a34d698252 0x12ac2618d69066a 0x17946ab89fd0c42 0x1aa45e2842d0bd6) (w 0x13d405985270a76 0x179c6a3899e866b 0x2fec19880fd0bd6 0x241a3a3cd3f1ab2)) (q (w 0x4a4105899f8b6a 0xcbc1fb83fd014e 0x179c29186790662 0xa4017862108da) (w 0x14ec3548397094a 0x1ce427a803d0166 0xfde65b871a8053 0x4a4199820b1a69)))))) (q (q (q (q (q (w 0x1b6c49589af07ee 0x1d0c29a87310e4a 0x1d1c4fe80290956 0x1aa419a8019007a) (w 0x2cc293821b0a76 0x16840b5402989ea 0x214442c803d066b 0x278233cc85f10c6)) (q (w 0x27f469f46a990aa 0x22841e38e608e37 0x1d0e0a58cb08e73 0x31d23a3c5e90c41) (w 0xccc47f8227151e 0x300c1c087430662 0xcc242ac4f50cf2 0x29dc2168ad90e8e))) (q (q (w 0x215627a867910aa 0x2cd253bcb1b0029 0x2b641984b358e86 0xd4252842d0bd2) (w 0x19e41cb856f0c42 0x46c53b8b3509ea 0x300c1c088550c8e 0x2f9a42ac4f50cf2)) (q (w 0x211460587cf050a 0x2d4c4384ad990d6 0x9940e48db90ad6 0x1c944a6897f0836) (w 0x15e456c85350e62 0xccc105822718ea 0xf46018b350e86 0x2d4e2618d3f0956)))) (q (q (q (w 0x2b6429a892d07ed 0x36525e2c4ab0252 0x106c6cc8cb185fa 0x34d447282649a6b) (w 0x1cc4392894d12fe 0x2f1456c88d70a6a 0x13d45a989fd007a 0x215426184ab0702)) (q (w 0xa43cb85230cf2 0x149c05984f50436 0x15b42b883828053 0x16fc5a7839703c6) (w 0x20b210dc8970b42 0x1684448821b02d6 0x226c42b8869112e 0x149c05984f50052))) (q (q (w 0x18943ab8a468053 0x2c1c513897f0956 0x218c42c83c70b42 0x5b41b2421b90be) (w 0x338c69b854f12be 0x148e45c87388703 0x25fc1328cb10311 0x1cc4392894d11c2)) (q (w 0x106c33cca950a6e 0xaec23781910a46 0x2fec198820b00b6 0x28c43a18b350666) (w 0x82c291446f807a 0xd940b681910666 0x106c10586788a47 0x13d40b681910666))))) (q (q (q (q (w 0xfde3c083f68cf3 0xfdc0948b8b0665 0x34291867906ce 0xf451884f508de) (w 0x13d410d83810e36 0x1f3429988428437 0x215c4488a310e36 0x2cc27a80290436)) (q (w 0x8b40d440298a4e 0x86e48487c48167 0x25d21b3c27718ed 0x18821c0c3fb07e2) (w 0x2b0c01443f788da 0x11be5c889808053 0x148e3f2870f10e1 0xd8233cc293132d))) (q (q (w 0x23843a5436786ce 0xa8414f86f28e37 0x22844a887b28e73 0xfda3a1c8910fda) (w 0xa43008c4108ce 0x1804290846e87ef 0xa41fb89631612 0xf1c63984d48053)) (q (w 0x20cc0318d4e87ef 0x301407c81a888df 0x35f46aa43118622 0x1e060178d6489ab) (w 0x1f8a42ac503125d 0x239642b885f0e1e 0x17242e3824b164d 0x25466928898925f)))) (q (q (q (w 0x64c45185330fad 0xa141b488729303 0x7fc4cb4a2784ee 0x18942ad84a701b6) (w 0x289c3238db10986 0xd9443985bf106e 0x289e4898db083ff 0x21cc0c9815f0f6d)) (q (w 0x62434489ab0d66 0x15c42ad84a701b6 0x16fc41b81ff144e 0x57e6d884c30c8e) (w 0xbf40ffc1df0ec5 0x228a513cc190b92 0x1d644a84a958836 0x63c69888a30fe6))) (q (q (w 0x57c6d883650326 0x1d8c17a81de9587 0x34c41498b1315fe 0x2b6656188730f6e) (w 0x23841af81630309 0x2bfc3b182f50db6 0x2cd620d85c90a52 0x18ca4a8c4fd12a1)) (q (w 0xbd40c44b4f86a2 0x2654110825896a7 0x10ac03f8b5306ba 0x22dc305860d070a) (w 0x25642e0859f169e 0x1c9c36d88e11356 0x25445c687310e56 0x228c20d8b3504ee))))))) (q (q (q (q (q (q (w 0x22b456c818d0fe6 0x2a3c561887302be 0x15dc2b886210bea 0xba46d884c30c4a) (w 0xbec17a89b892a3 0x265409682c71482 0x20da4cac8610fe6 0x21cc4a889b98d66)) (q (w 0x2b8420449519586 0x143435c8b5295b3 0x1c94332837695c3 0x230c1a786710dfa) (w 0xa4c0c489190d12 0xb94238861086ef 0x36c4261812112ba 0xd72308c62712a2))) (q (q (w 0x52c670425d84ba 0xd4419f87f310c2 0x1edc18a837696a7 0x5d427a807104ba) (w 0x40c40d88ab02f2 0xf45a980db12a2 0x3d407887230d66 0x36c456188730c22)) (q (w 0x22621bbc0d3059e 0x4a40a6818309f6 0x3c439180db06ee 0x36c420d861101ea) (w 0x1434570825c86ef 0x256457e425d8836 0xf45a98b8d0e4e 0x3d407887230d66)))) (q (q (q (w 0x130c56188730c22 0xa6c2154ae19b62 0x5dc08880a5052e 0x2462088c071010e) (w 0x53408887b70526 0x2b8427a84fb1132 0x2d4c12e87f306ee 0x3d439186b3007a)) (q (w 0x22b430880db01e2 0x254456188731b62 0x2e9a07ac8a305d2 0x2e3a088cdb10986) (w 0x10ac4ca825d8442 0x21cc4568019168e 0x22dc1748a8f1586 0x338c6d884c301ea))) (q (q (w 0x3d445b81111612 0x2b0c43989b9115a 0x3d445b863f0223 0xddc2d887f686ef) (w 0x2a3c5a3842b0222 0x130c17480f5116e 0x14fa1bbc8ad1b62 0x57c1bb8b211756)) (q (w 0x2a3c5a3842b0222 0x130c17480f5116e 0x242207ac8ad1b62 0x1ba2088c6d31186) (w 0x24220afc4b70972 0xdde29c873111c2 0x1fcc3978a8f0855 0x20641678349116e))))) (q (q (q (q (w 0xddc255815f14f2 0x22b414881111b3a 0x1f5c40d887f1156 0x228c20d82e901ea) (w 0x247c274434987be 0x2bfc36c857109d3 0x1f5c18b834906c2 0xd26451841b01ea)) (q (w 0x184620d89f515fd 0x88429f8cbf0855 0xce44308b8f045e 0x57c6ce8a79059e) (w 0x1acc01e881b0222 0x22b41a48b910c22 0x1f5c18b88a31b62 0x22ac43f82e901ea))) (q (q (w 0x22b45c88a8e92a3 0xf9452849959b62 0x1cac4bf89ab080e 0x101a1f2c41b0e4a) (w 0x2e341f183eb14f6 0x106c3a0857507ca 0x10ac12e886087cb 0xf46ce89950672)) (q (w 0xf9453c82cf0d66 0x2e44308881b0522 0xc5c4518db1115a 0x22ac17480f50fae) (w 0xd2425c89510222 0xddc07a87d71146 0x228c07a87d70836 0x6442c989808223)))) (q (q (q (w 0xd26633836884bb 0xd2443943e5807a 0x18942b88a268693 0xdae54a836b04ee) (w 0x21cc1b583490079 0xd2412e88a28693 0x1edc0888873116e 0x1bb400d838e84bb)) (q (w 0x129c5f8869101fa 0x14e41c383c10972 0x1bf43928409080e 0x14b40c486891186) (w 0x13f4283841b1132 0x228c3f984f50a16 0x21fc45581911302 0x1f5c07086171b62))) (q (q (w 0xba4088887301ea 0x29442c188ba8693 0x23d4140827b0aea 0xe3c01183e51346) (w 0x1a4439f87510dda 0xf8c25b84b90dce 0x10242038b8d0a72 0x230c4d586fd0e4a)) (q (w 0x2a5445189090d12 0x22ac12e86270692 0x1f5c070861710fe 0x1edc088887301ea) (w 0x228c20d83768047 0x3d43eb80230956 0x24c146806e8047 0xe3c000801d012e)))))) (q (q (q (q (q (w 0x1ba4348866f0dda 0x57425b84b907c6 0x228c0ca8539171a 0x23c3eb887f1156) (w 0x19c430b8365083e 0x102420388c30e4a 0x3840c486890dfa 0x8c20f80f50fae)) (q (w 0x249200ec11110e6 0x2aa011c3c7042a 0x2cfa055c27700b2 0x9dc57440f5918a) (w 0x9dc1438ae88223 0xd7c6cd811084bb 0x121421783ce8223 0x1ba42e184af0b06))) (q (q (w 0x102c20b84110aea 0x744000838d0812 0x194c37b87410d36 0x1bf4130823f0cb2) (w 0xb6438489ab0d5e 0x265c343868903da 0x38c5ce89a31232 0xb6435f423f850a)) (q (w 0xd7c1b0824b03da 0x1abc36985c304c6 0xa1434488c31356 0xd266658620851b) (w 0x25fc1b5cad90311 0xa1443943779186 0x228c00e884d1042 0x2a403d819687cb)))) (q (q (q (w 0xfac0fd8ae6885f 0x171c2e480970a6e 0x230c4d586710e4a 0x97421281890d12) (w 0x228c43f88ab0f6e 0x33520fdc01d109a 0x2ed445b44858692 0x31a46968b4710c2)) (q (w 0xc2413b82970536 0x240c43981e1060a 0x164e456801d109a 0x1c16c8421125d) (w 0x268c14688ef03de 0x4442c9883707ca 0x1a2446189ab0da6 0x21cc40d88ab0312))) (q (q (w 0x7442688a31206 0x12cc25884ab03f6 0x334423e88a3095a 0x14dc1f585c683df) (w 0x7ee21087250eae 0x40c25d86190e19 0x170a146c01d03de 0x6d412584bb93ea)) (q (w 0x366c37383190636 0x1b4c3ab81fb11de 0x21cc40d887f1156 0x228c00e884d1042) (w 0x368c2108d4483f7 0xd8439d89610dae 0x37c08380510c96 0x98c0c3826101ba))))) (q (q (q (q (w 0x7ec46188cf0312 0x21fc455828d0fae 0x208443984ab1036 0x7ee451801d109a) (w 0xa3620784f90a6d 0x10860f08bd10909 0x3354171847b0c3d 0x2f44184827718ce)) (q (w 0xf445681e1060a 0x213443988a31042 0x108223dc4ab003a 0x228c410803d115a) (w 0x11ec00e884d10e6 0x25c08485388843 0xa4c33c86710e4a 0x1edc51086891186))) (q (q (w 0x108445180870312 0x109e1f784268213 0x213223dc987160d 0x22da242c01d060a) (w 0x106c27a8a0b0c82 0x164417188610a52 0x15c429f80111a5a 0x263449a856f049e)) (q (w 0xc2460e80370f02 0x213445685bf03c2 0x10842428277003a 0x288451d44859146) (w 0x8c467a80870312 0x16fc0f08c7d0a7e 0x74426888d03de 0xd222c9c00d1146)))) (q (q (q (w 0xb2c29f856f092e 0x42467a822d0462 0x4c2df81e10612 0x12142c980f70fae) (w 0x30ac00e884d01b6 0x195a084c01d109a 0x5040c4448581ba 0x3400980fe8283)) (q (w 0xffc1fd817e892f 0x164e2648385022a 0x228c06d81ef12cd 0x12dc0fd4611911a) (w 0x42441b88a30972 0x12e425b835483f7 0x101c29c853707c6 0x228c43f88ab0836))) (q (q (w 0x184407b87d708e6 0x1a2437e801d109a 0x36c0c488c30e4a 0x7c0f68c2686ab) (w 0x98c13080b100a2 0x23844a68189030e 0x206416e461185b2 0x195a16ecdd70cb2)) (q (w 0x984058801f00a2 0x233c0c4818704c6 0x10bc056401f9186 0xd7c3088700885f) (w 0xe1c369840906c2 0x1f5c00c84a706ee 0x206c43f88ab03f6 0x223425583550842)))))))) (q (q (q (q (q (q (q (w 0x7be084883703de 0x7ee10a8bb51175 0x42441b83e504c5 0x14e4398894d0f0e) (w 0xd54451801d109a 0xd560fc8b26803b 0x76451841b0039 0xf94451841b03dd)) (q (w 0x7600e8109106e 0x1b6c1b0861106bd 0x7be1fc8d488213 0x35a1f2c0131a09) (w 0x5ec23582e1022e 0xccc198805b02fa 0x29c202dc14b0026 0xef429c43f9842a))) (q (q (w 0x2fe454143bd8836 0x106c29c872b1356 0x18461a88d9a8843 0x29f2320c28704c1) (w 0x7ac40c467989ea 0x30aa35fc36106ba 0xf242e3470d81b6 0x4243b1473b8836)) (q (w 0x1c4e3898d488ea3 0xcda3c3c08712dd 0xaf418582bd0182 0x24663c080fe866f) (w 0x3160a880c507b5 0x2012492c1e116e5 0x16fc2b7492f81f6 0x101a4c0c53f12a3)))) (q (q (q (w 0x7842b749958df2 0x26e04d886a9373 0x136a513c9ab0fbd 0xfc41ec47158e2a) (w 0x29ee131803c87b3 0x102a561cdcb1141 0x3044024ad9870e 0x4fc38a88fa95c3)) (q (w 0x2ba60e985e095cf 0x171a57fc28515fd 0x31b41394b538526 0x191c6554bc58c8e) (w 0x2fe623f818497e3 0x13fc26d82cd0fcd 0xe341c489830a02 0xf1c2a18a59143a))) (q (q (w 0x7160e28bd08713 0xe362a585451771 0x14060d081a50b15 0x150c1c6836d0711) (w 0x29644eb85010866 0x2e743dd4389878e 0xc3c1158624871b 0x1406518825e8457)) (q (w 0x2e6a2c5c4fb0a69 0x5fc66d87e780fa 0x14d42c584f5111e 0x222409384ab110a) (w 0x10c0de814f1106 0x6144618725170a 0x2876280812901b6 0x44e50e8113151d))))) (q (q (q (q (w 0x1c94255858b1109 0x220c4618125143b 0x14045c28043029e 0x2f4609481870226) (w 0x2244428a831055 0x12ac47c888497f7 0x1c945fd87af184f 0x61c34488c31356)) (q (w 0x167c09288670252 0x44c08e81710c7e 0x2f444478b850086 0x309a5fdc5011462) (w 0x4a43d78e2d0e4a 0x2e140218113024a 0xed45864c278a02 0x18fc5fd8c27014e))) (q (q (w 0x49406a816f02e2 0x44c5e8888f023a 0x14045c288890086 0x5bc37188088087) (w 0x2304057411381a6 0x5bc40482550b62 0x164a1dac88901a6 0x11a41da811d098e)) (q (w 0x1044448e391112 0x38b450e43b5970a 0x4a41da8469911e 0x1404021814f1106) (w 0x49c0178112876b 0x10402183b5024a 0x60a021c501170a 0x49406d802f1796)))) (q (q (q (w 0x5c431f888f09f6 0x53c441812902de 0x1040938b850082 0x5cc31f4113970a) (w 0x103450e80a7111e 0xbc0c28a4f1186 0x53c441812901b6 0x22142808b850082)) (q (w 0x11a20b7c4ab0086 0x5bc08e81710c7e 0x53c44181290226 0x22142808b850082) (w 0x42437040438086 0x4760c680428227 0x49c06781010249 0x4920b7c18d008a))) (q (q (w 0x1140c6816f005e 0x42439889ce805f 0x221443b8807110e 0x12ac0b7ca3110ce) (w 0xbc44487e682e3 0x2bc5d2817a82e7 0x1140c6888902e6 0x5da0b9c02f023a)) (q (w 0x5c441543b5819e 0xbc0b982770536 0x5c64e78884805f 0xa6c415827702dd) (w 0x219c14286ac82df 0xedc0ea820882e7 0x3540678385036e 0x22240b9803d024e)))))) (q (q (q (q (q (w 0x103429c872b1356 0x1c403e8b9b1462 0x22240b780ad014a 0xbc0228885031a) (w 0x1140c6812682df 0x27ea0b9c16f0956 0x27dc052820900fa 0x22240928101006a)) (q (w 0x12ac0178045031a 0x5cc06780d502de 0xe1401b83be814b 0x1c403e8125036e) (w 0x29405680a7040a 0x12ac0b980d5019e 0x634444802f02de 0xff464b402f808a))) (q (q (w 0x2024069817902ea 0x33c5b6891c808b 0x10c05b807b02ea 0x10c02240a5831a) (w 0x116052802f031a 0x11c1c2846d05cd 0x1c448e82b9008a 0x34c0bc817507fa)) (q (w 0xbc44480a51012 0x1160c68043016e 0x5d41fe807b1c39 0x634021802f02f2) (w 0x3662023c0450082 0x202403d817b09ea 0x221406d804701a6 0x11e0c68043005e)))) (q (q (q (w 0x5ec0538ba50249 0x2224069880900f6 0x251c08f4071831a 0x11c038817902ea) (w 0xbc44480450082 0x3872020c18d0086 0x5d41fe807b0132 0x104017818d02f2)) (q (w 0x36c411488bc8087 0x101c1e388f11116 0x14dc392891f12fe 0x422022c0b71082) (w 0x14dc3988047850a 0x221c044882b0836 0x61a038c877100e 0x1cc447081891aa2))) (q (q (w 0x21dc4038537008a 0x106c05b831f1082 0x1c448e804d00c2 0x5ec27a821310ce) (w 0x33c069880900f6 0xbc020811d0086 0xbe0ae818d110a 0x1060438d7f1239)) (q (w 0x212a021ca6d11c9 0x1872022c88b0c2e 0x123c44740718aae 0x2102052c59f0b42) (w 0x300c40440ad863a 0x222c2a08e0918a2 0x13d427d8e2681ab 0x4a42f38c2c8203))))) (q (q (q (q (w 0x187c0c2857b1732 0xd7c17a8d8b0c4a 0x15c436d88e106c2 0x16fc5c685290e62) (w 0x21046d880ad007a 0x13a43b0411d910a 0x27940a780d4823f 0x167c542857b0eaa)) (q (w 0x220c20d84f50b8e 0x36c405b8ce30202 0x53c4af40d59082 0x15c42bc8b350fd2) (w 0x220c20d80d5023e 0x2224442811d0202 0x36c405b80ad007a 0x4a44af40ad9082))) (q (q (w 0x23841b082f5030a 0xa5463b40d58db6 0x1c1c5e241018442 0x20240eb8935151e) (w 0x222467185bf0202 0x2214052873a823b 0x47e4208db10956 0x2212092c71b1235)) (q (w 0x47c312416f8836 0x3242738bee823f 0x4744af84d30d96 0xf20b9c88919c6) (w 0x2534470817311ce 0x15e405285c30ec6 0x21046d8811f0ae2 0x47e0568867016e)))) (q (q (q (w 0x15dc1148bf10709 0x2a3444480391012 0x219c601811d0b76 0x2b7c30180b7015a) (w 0x36c408f888b0a82 0x6426440ad9082 0x5d62bc8e1a823b 0x222c2a085bb015a)) (q (w 0x2b64208db1023e 0x259a08fc64702e9 0x64c53f88851b1e 0xa1c43387af06d2) (w 0x2b413b803d050a 0x281c54741758af2 0x2ccc49a82730066 0x6f40ba85bf197e))) (q (q (w 0xce0568277037e 0xaec64f89690375 0x1044b741758c0a 0x1ebc5f481751012) (w 0x16fc05682770526 0x36c4019817310ce 0x3662019c0b71082 0xd8c43340418eaa)) (q (w 0x9dc019803d050a 0x82c6fe4033815a 0x14ec15d8033065e 0x300c2a0888b014a) (w 0x390c2c340ad816e 0x19144c989d304ee 0x180464241738b42 0x47c5464175911e))))))) (q (q (q (q (q (q (w 0xd3c16e411f8a82 0x14e446b84230b42 0x1894442888f0956 0x1b6c39287831b16) (w 0x222c62b86e111aa 0x21dc4038887023e 0x161a0dbc57903d2 0xd2c1a78a2900aa)) (q (w 0xf40f485a102e6 0x14ec0ba864513a6 0xf47048cbf1116 0x6f418f8887036e) (w 0x5ce65f803c80ab 0xcc05b805510cd 0x222c6e287ae80ab 0x47c44782770542))) (q (q (w 0x15e402a8d8b06c6 0x5bc56540558066 0xd8a08fc0331762 0x47c447860114d6) (w 0x359c1b1411f9116 0x15042dd806d0452 0x15440480b7023e 0x180c660411f815a)) (q (w 0x8a456f803917e2 0xe62a08a8d0b76 0x19642e187411be9 0x2afc1a589ab062a) (w 0xa145658c570c8a 0x22c45cd858082df 0x123c1fd86011112 0x2940b7888f0f16)))) (q (q (q (w 0x47c43380391116 0x201c44380b71056 0x8ec01988891082 0xe605680551012) (w 0x123c4458dc5111d 0xa5c12a87af12f6 0x35fc1108ae504ee 0x202401c85bf12be)) (q (w 0xcc44480ad00aa 0x236c4774039816e 0x1fe42b64055850a 0x75c2df8aa7040a) (w 0x2b612a8d3a814b 0x2e3208fca330a6d 0x381447c416f89f6 0x247c1648885017a))) (q (q (w 0x36c6c786b10662 0x50432082030252 0x2e3c10583cd120e 0x1ebc14383630682) (w 0x2dc01c882b1112 0x6de105814082eb 0x5d41b281931409 0x32c16441758066)) (q (w 0x201c44381128197 0x219c142803310ee 0x14da0bac82b02ea 0x12ac0b841d5884a) (w 0x7a601c888c82e3 0x2022101c03311a9 0x82654786211472 0x824150c1c1171d))))) (q (q (q (q (w 0x82605b8175045e 0x17d431883590975 0x82444585a10c42 0x80c3c1875710ce) (w 0x5c40f485cd111e 0x2dfa0f4c2030e4a 0x106c29c853d074e 0x221c27a85070a16)) (q (w 0x1c940f4875710ee 0x219c42083170406 0x80c3928885171a 0x27d42e542098fd2) (w 0x34cc1258885084a 0xbc3d7829306be 0x189c0b8820902ba 0x1b4c392875703d2))) (q (q (w 0xc5418987cb0406 0x21044038887062e 0x7a643380b7063e 0xcc2101c4fd09b1) (w 0x256c18082a71672 0x7a43ca88f10cb6 0x7a605b88410066 0x8262128ce703a9)) (q (w 0x321414c860d1011 0x279215cccd306c6 0xd8c13b829d1876 0x221444582b9111e) (w 0x5d401986451356 0x2faa0f4c1e90573 0x7a4173c0331b4a 0x335a0f4c0b702ea)))) (q (q (q (w 0xb9c0ba43bf9bf2 0x347215cc2b9016e 0xb9e3f4888f0a1a 0x5d45c782211c81) (w 0x32120b8c171016e 0x5c4234c1c10c1a 0x235a01cc0390afa 0x12e429c411f823e)) (q (w 0x1c9401c41718846 0x108e1498ab28073 0xa2c08f817105b9 0xc5c66286bf0522) (w 0x108c3d7802f0f96 0xe444782e70b42 0x210443b8807110e 0xae443381e90066))) (q (q (w 0x1d5c39286d30afa 0xcc46a88850f06 0x2afc1788798805f 0x16f4117826f04ee) (w 0x219c017888b0392 0x2dc0ba81e90572 0x23c2017c8410066 0x343c41e40338dfe)) (q (w 0x2de53186348073 0x47e25684b10dd1 0x5c620b84110dd1 0x2da0bac1350405) (w 0x150403b40b7867e 0x7a61e387a280ef 0x80e2df8c4f19e9 0x17c13a80870549)))))) (q (q (q (q (q (w 0xb7634c8ce28573 0x122225dc8c30309 0x1f8a241c4830492 0x29c2274c7eb153a) (w 0x3852280c615055a 0x10ea283cbaf025a 0x10ee244848b08a6 0x2dc318845b0bf9)) (q (w 0x114e46a8783067e 0xc5419d82f7030d 0x264c47080e90626 0xbde3708799157e) (w 0x171a244ce2f06bd 0x1ddc1ed448b932a 0x2f9a2c9c01302a2 0x247c29b45cb862e))) (q (q (w 0x48c04e81208d7f 0x1b8e3b185c8813b 0x1222383cb071149 0x125408e44898526) (w 0xa8c5488194823b 0x1c6e5ab836306ca 0xc1c15f83bb0265 0x1cee5d38bad006e)) (q (w 0x55238dcd4d0e35 0x2eac5b4875d1612 0x1dde07d852e8eab 0x22143d7c6130f31) (w 0x184c02047e79146 0x2f8c3f38799003a 0x34ac11487550eee 0x15bc09985790a7e)))) (q (q (q (w 0xafc32389a70e76 0xc1c06d82b3057a 0x1065d6803701f6 0x744bb861305cd) (w 0x53c25d878315a6 0x20842dd8b610252 0xafc15e864901b6 0xb9e0208bad01f6)) (q (w 0x18e225dc4b30f39 0x13b427789d90b1a 0xccc2ca84f28b1b 0x16362c68d5b089e) (w 0x160431b84e31a91 0x18fc576863c89c7 0x138e2c6832d09c6 0x1d743fb8b5b0c7d))) (q (q (w 0x138c29f856b0aee 0xafc4d3864905ce 0x3ec0798307057a 0xb9e5d68041006e) (w 0x1c2446b8cf7090d 0xa144f244878f2a 0x1636309801c89c7 0x3ec15f80db0fcd)) (q (w 0x338a173c2e7175a 0xb9e173803d0082 0x1a2444586fd178d 0x16563cc81890b1a) (w 0x1f34441823f10d1 0x165444988791016 0x3cc32482e90b76 0x2eb407d804105ce))))) (q (q (q (q (w 0x36c3f382bf01b6 0x1e245d682bf01f6 0x31bc1b140418082 0x12ac3b28aea847f) (w 0x16340c48b3b0d0a 0x22143e788910866 0xa9c01e88211146 0x3ec15f82e701b6)) (q (w 0x1044d3823f01e6 0x10615e82b3175a 0x3fa0f7c3ef03dd 0x358a11fcb911736) (w 0x3392173cb771886 0x1aa22cac86b1ada 0x118c22846a986a2 0x10418382dc88c7))) (q (q (w 0x6406b42dd807a 0x148402d470982fa 0x52c5f98a8f047e 0x4ca02dc9a7001a) (w 0x1464620873b8c36 0x1cec31e475586fe 0x3411f8a930eaa 0x16c4547876a8e77)) (q (w 0x182c66089a70566 0x16c39d86250c42 0xaf41838041134e 0x1c4a3aac63f057e) (w 0x297c44847138466 0x1fa629487779142 0x2a3c3b5825904ee 0xccc094815300b2)))) (q (q (q (w 0x1c4c27a86250ae2 0x269c39d86210c6e 0xacc02d8755060e 0x18de15f8041057a) (w 0x18dc1968a8f17e5 0xaf415f805b0e76 0x16e4d38041060e 0x54c62684911549)) (q (w 0xf341994637801a 0xafc5e089a7040a 0x1c4e020814b0566 0x2d2c12cc22704b1) (w 0x47431b85270e26 0x119c1f883fd07f6 0x2ddc310823f0776 0x269c020800d057a))) (q (q (w 0xacc5e082dd04b6 0x35a08ec2bf00b6 0x5ec310811708d6 0xacc15e82e702fa) (w 0x16c1598d74822f 0x127c2b7423f857e 0x16d2173c64718fa 0xd8c12c81970b66)) (q (w 0x1644d687e904ee 0xccc094805d02a6 0x966113857101ee 0x1e842c68d790665) (w 0x36c12c80ff0fce 0x96600682271782 0x9640a58075022d 0xafc08e823f0ed6))))))))) (q (q (q (q (q (q (q (q (w 0x269c02082b3057a 0x170a03ac05b05ba 0x60434481179356 0x81c1b1842f0b6a) (w 0x16ec3b5801907c2 0x269c06d8579151a 0x167c652857104b6 0x4a402e80651a92)) (q (w 0x2f0403a82330666 0x3415982bf00b6 0x21d2020c2dd0082 0x118c310405b850a) (w 0x261c20540758d6e 0x106c686411d8312 0x81e1db84268303 0x191c11989cb0665))) (q (q (w 0x9660f08698847f 0x35aa16ec041061d 0xeee02083b7934e 0x30643b1841b0b29) (w 0x26c01e8285010a 0x2f04020803d0ae2 0x652213c2b3057e 0xd941b180191a9a)) (q (w 0x2f042ac823f084e 0x70c15982bf0392 0xc3c12c83bb1636 0x163450d423f8082) (w 0x9664518891110a 0xf40f288211021 0xaf4020823f061e 0x1c6c1b1442799a6)))) (q (q (q (w 0x334c00c81c3037a 0x8bc1574427884e 0xeee21383ba855f 0x7160e281d30555) (w 0x294c1198b230375 0x269c0e282ab134a 0x25941858ab103b6 0xa20ddc3bb0612)) (q (w 0x2d20e2c6471a4a 0x2d63cb85ed09ba 0x10220e9c29915d1 0x38343fa423388f2) (w 0xa5418243bb90c6 0x119e0f488a0884f 0x165c10583c110a9 0x1f9a235c6470b32))) (q (q (w 0x352429f44dd8a5a 0x1e0460e806105ce 0x4fc195820b04ea 0x1a1449884dd1122) (w 0x30ac15380db0312 0x364c68981e11a22 0x2164213864703a6 0x17144c642758376)) (q (w 0x3434204838704ba 0x62434489ab0dfa 0x36c13a859f0f66 0x97414e830484bb) (w 0x13ec493425d9856 0x30ac08a834884eb 0x31743d4411583c2 0x1cac33089ab0656))))) (q (q (q (q (w 0x106c09485390e62 0x13241bf808302fa 0x18842c085770956 0xdc105898d0ae2) (w 0x6ec07f84971232 0x9dc6c1825d084e 0x344417082e3054e 0xa746158115032a)) (q (w 0x20e0f08647060a 0x20c08ac4950691 0x20e1b28c2b03c2 0x109c4d381d30555) (w 0x179c56a40838106 0x81433483090c3e 0xaac323836303fa 0x125454741d3934e))) (q (q (w 0xaac09581d284bb 0x1fb20e9c9a70376 0x190450987b30426 0x23ec448852d110a) (w 0x1b1c36486af12b6 0x643e7821505be 0xf8437e8b4c8557 0x34340c483630d12)) (q (w 0x14b444280e30c8e 0x109e04180190f9e 0x109c24bc29f06c5 0x137466c889089bb) (w 0xf442c82ab1142 0x2aaa155c1bb0106 0x335445285e70c5a 0x13d40e4863f0612)))) (q (q (q (w 0x26ac3578a9d04c6 0x1a1434483c11306 0x2b0c47d83e10b32 0x93c12a82770c8e) (w 0x6ec041803d10b2 0x2e721f0c1d306c6 0x109c44288a10e22 0xa7c1f088910a5a)) (q (w 0x21640e9803d06c6 0x20c00c87cf0376 0x125c45c89a2853f 0xc240e48083007a) (w 0xaac153830b01b6 0xf441081d3053e 0x1e143f641d38106 0x216444888a1114a))) (q (q (w 0x1684438429f935a 0x170402d82850557 0x2fe4580405b8b92 0xf8649588c3025e) (w 0x353c15f80630759 0xa145da87e31066 0x109e1f086d2875b 0x1db434781110ff5)) (q (w 0x93422e854b0bfa 0x59c5a78bd70c6a 0xf8433d878302d2 0x140c3098617025e) (w 0x28941a8835f03e2 0x1cb442a885082d3 0x2cac2a0820b0782 0x167c2fa82ab12f6)))))) (q (q (q (q (q (w 0x93628186350c66 0x15042fa8b1510e1 0x55406480c70be2 0x214415f883308de) (w 0xf843c1824d068e 0x140c2138169107a 0x132c2c6861702ba 0x5a61c387dc82ab)) (q (w 0x21ac126c4fb08e9 0x21446a98d3e8557 0x185c3f2883d0556 0x6b2155c1550b1a) (w 0x11bc0a3844d1aa6 0xafc26584731066 0x37ac68c41478b1a 0x230c5e443e192a6))) (q (q (w 0xf41d686d30616 0x51c198812907c2 0xafc15581550996 0x1cc45c641478b1a) (w 0x13ec6cc415589f6 0xeb630b8147108a 0x194c01e827d0211 0x2564325895f17ae)) (q (w 0x1c9c02981290db6 0x28bc54f8a490e62 0x39c23e80eb08fe 0xaac42284fb075a) (w 0x8ec0e181bd0b1a 0x51c42387fb107e 0x107c20441478c2e 0x170c1d283548387)))) (q (q (q (w 0x87c2d084e3075b 0x1a7435281d10002 0xd2c0f686650cd6 0x23bc6cd81411346) (w 0x1b4c34489ab050a 0xef2000c1891186 0x23840c487d308fa 0x55630b884502aa)) (q (w 0xafc50a8a8b0899 0xf86492858c83db 0xf843ba85410b19 0x16340f6858d057e) (w 0x132c0a3815508e6 0x15644798d2a828f 0x2aec365415583b6 0x7b615b8a69061a))) (q (q (w 0x26dc1f0ca930ad9 0xc32213c5790612 0x109c547430d8e6a 0x7b40d38579061a) (w 0x20ea0aac15510ba 0x18820d3c6170612 0x170a0f6c58d0bce 0x7fe182827703fe)) (q (w 0x15c40ff80010079 0x216c3ff86171076 0x7fe06d83e10476 0xf8614287510b85) (w 0x30ac186803d0ae2 0x26dc2d081ed03fe 0x1ffc30b883b034e 0x150442f885b10a6))))) (q (q (q (q (w 0x185c41d81550b1a 0xaac0a3858d0996 0x4243a5415588e6 0x216c42987ff1236) (w 0x150442f853b050a 0x5540f0803d0b1a 0x51c30b883b0556 0x1cc40b7885882ab)) (q (w 0x216c42987ff0212 0x20ec488803d050a 0x1ffc1f041a78c2e 0x32220f6c85b10a6) (w 0x16fc63e800d189e 0xf0435541ff83c2 0x1c04240885f0816 0x7b408480010b42))) (q (q (w 0x8ec0ff803d050a 0x69c2b885791002 0x214c42d81551532 0x11cc0a3883b0ffe) (w 0x6155858d0c2e 0x51e1ce83a10b81 0x226a0aac60114d5 0xc9c26c84e9068e)) (q (w 0x362434289311306 0x23dc53741a79b0e 0x64455441ed95a6 0x6ec56b42ab86ca) (w 0xb7616e8308861b 0x13bc1f0c3f30c7d 0xe4e5c8839287e7 0x337a213c0fb15b5)))) (q (q (q (w 0x16fc01e445d82a2 0x1366398874c88ff 0xb7226ec29d06c5 0x14b4671450383b6) (w 0xe4e1c983848b2b 0x2dc22ccc1e505b9 0x344400c45518aa2 0x17162de8c388b67)) (q (w 0x2e5a2fec52d12e1 0x18042f6462d8a5a 0x19962dd8c808c6f 0x2d2334c52d13a1) (w 0x16fc5f440b5838a 0x1a3e2df8bf48cf7 0xaba062c0130189 0x6845be40ad815a))) (q (q (w 0x1a760ae8932855f 0x7ea241c4730905 0x115444841fb8482 0x15ac54986248483) (w 0x11562bc81db061e 0xe22241c6130905 0x13ec0ac43898c26 0x1a9626183b882b3)) (q (w 0x333a363cb911879 0x664093471182a6 0x66623d8188824f 0x1fb223dc3451841) (w 0x85447a4713826a 0x133e4b184ce8e37 0x2512396cd87152d 0xa8c24747358256))))))) (q (q (q (q (q (q (w 0x334c24b8cd506c6 0x1cd416e81c1037a 0x2a4c4c042a385ba 0xc3c1848b47056e) (w 0x1cee45c82628e6b 0x20c66b87351289 0x1cd60958cd303c2 0x1a244d58acd1555)) (q (w 0x2cdc2bb89c50cc6 0x208442c89a70c1a 0x2e423a6c735007a 0x2214312863f0a32) (w 0x3064448858d0ae2 0x343410a80231892 0x9540aa88a10392 0x251454682a3092e))) (q (q (w 0x208442c874d03a6 0x269c0958735007a 0x962151c36304ee 0x13d40948d4f1042) (w 0x54c4a282550c7e 0x9ac18683cd0666 0x7f44d381bb0c92 0x966151836305ba)) (q (w 0x1e9441a89271059 0x125c0a98259105e 0x15942548a8d09ea 0x251412a863f09c2) (w 0xcbc0208d4f0666 0x1924135830d079a 0xb740fe89a70376 0x266212cc2a306c6)))) (q (q (q (w 0x79412c88111042 0x9ac18683cd180e 0x7f44d381bb0c92 0x966151836305ba) (w 0x22845988abd0f65 0x1fb415581d3151a 0xa9c42c80db0a0e 0x229418482dd061e)) (q (w 0x9ae12c803d1042 0x1cec1098baf0fd9 0x191452c86af1262 0x157c25488850b1a) (w 0x283442c81d3002e 0xc1c16082bd056a 0x208445289a7054e 0x31540e48259007a))) (q (q (w 0xc2c06d8dae83a7 0x76c0f2881103a6 0xf4410826b0392 0xa8e2d08b8083a7) (w 0x20c67142ab8836 0x1e8a0e9c1d30107 0xc364488d8d027e 0x1f7a24bc3c710ad)) (q (w 0x1d7c62e44e18ae2 0x1cd642c87b31122 0x2efa041c08304d5 0x18941c38aa9119a) (w 0x1bfc2b884090c3e 0x1ac39d86b11832 0x22940e488b91a1a 0x20c0f0803d1042))))) (q (q (q (q (w 0x197c706406b84b2 0x21640358abd0fda 0x7240f0803d1042 0x28aa035cbb10106) (w 0x6ec0e489a301b6 0x9dc12c81e1007a 0x74c041836308de 0x2b9c428406b80d6)) (q (w 0x3e40dc408390d2 0x180c21c40fb81f6 0x26b45c6829e8377 0x362446187251706) (w 0x227c29141d38086 0x18ca12cc86910d6 0x36841a382a91582 0x1fac421840f096e))) (q (q (w 0x9ae1d188790f9a 0x50c1a38a5f0fe1 0x34bc29b853504d6 0x9044c189590e4a) (w 0x362403586851186 0x361c4d685cd04b2 0x11dc677884a8287 0x2424421426b946a)) (q (w 0x2384135829f8f9a 0x14d4392892b0e62 0x21a41a88d3884d7 0x10e6296872712b2) (w 0xd441f4810502cd 0x4bc23b87d510e2 0x9ac0358439146a 0x24ac39886810a5a)))) (q (q (q (w 0x1cc2082c5350e4a 0x291c6c541679c56 0x59c44d8a850b3e 0x1cac4d581c50a5a) (w 0x1f82082c535020a 0x2a7c2168dc11212 0x1eec3f583c709d2 0x238429681050fe2)) (q (w 0x14d4392892b0e62 0x359c635876a820b 0x27344bd8c7104aa 0x25440d581d70462) (w 0x112424c85ef0e92 0x34040e28b410a82 0x23ea0b3c6470a5a 0x210a135c33f0652))) (q (q (w 0x34ba194c7cd01c2 0x1640bf43e993e2 0x1220abc15b02ae 0x48609181210326) (w 0x1292091c6470641 0x1d1a190c5ed0c36 0x191c2b38321091a 0x10e616182bf01fa)) (q (w 0x26b4294828504b1 0x1ce40ca446f807a 0x1a64237836306ca 0x18dc31285710abe) (w 0x48c21c84930932 0x2c8447f838514ee 0x10fc29686470236 0x12462544398a9e)))))) (q (q (q (q (q (w 0x398c024812688df 0x334c3238a770f0e 0x1932024c76b0032 0x24dc2d0841b09f6) (w 0x15c40248733101a 0x17b431b85f51226 0x191c59082c30a5a 0x46c3b580ad0986)) (q (w 0x12621c80190a9e 0x29dc3c3899b08dd 0x12424d88ff0202 0x46c59084c30ed6) (w 0x642a7843f0c8e 0x81455340498872 0x1e1c3a141278d1e 0x49c3b58a77015a))) (q (q (w 0x14b43238019045a 0xb0c02488110a9e 0x21ac18b8366815b 0x48c45041278202) (w 0xe4420583851b1a 0x1b4c0938c31070e 0x61434488c30dfa 0x1dac53b8227133a)) (q (w 0x153c21f852d0c8e 0x1f3c07082c31022 0x12415f8845015a 0x24243e740498236) (w 0x9dc1b1886a815b 0x1abc17f8263062e 0x2b434386890cb6 0x48e42287cf01c2)))) (q (q (q (w 0xd8c434896b160d 0x196c37e82ff062e 0x268c343868904ee 0x14b407082a70312) (w 0x49e323856f0392 0x1f84054c07b0151 0x103420e802d0f4e 0x82c03b8d951096)) (q (w 0x1bf4131826504ee 0x1a1434489830d5e 0x4a462342ff9086 0xbfc60481870fc2) (w 0x71429681271086 0x191c2b781c9057e 0x94459c8332824f 0xbfc59c817c85ff))) (q (q (w 0xbfc60487ba85ff 0x1034054879c85ff 0xb42038b590f76 0x82c03b87d5078e) (w 0x1bf4131826504ee 0x1a1434489830d5e 0x71409387cd05fe 0x10fc06b8c4f001a)) (q (w 0x1dac091802b0586 0x15bc0e4854f03ba 0x6401e8647072e 0xa9c15f80490e92) (w 0x1f7c383402d8a5a 0xf1c26d87170dfa 0x12619881290ae2 0x15c402487df1135))))) (q (q (q (q (w 0x1b142b984d68093 0xcc40948049112e 0x12447187628093 0x159c198812912f2) (w 0x17cc21686470932 0x349c31f40498a5a 0x272c11480768153 0x373c19741238c8e)) (q (w 0xf1c26d871713a6 0x22444528b951142 0x4a405481230092 0x15bc1008a650662) (w 0x17cc21684990ace 0x7142968647005a 0x10a4200402d8a9e 0x164572829704aa))) (q (q (w 0x330c0ad8c310446 0x29d43d840498232 0x1663d487ab0f72 0x27c436285a10915) (w 0x106c02c87a31362 0x253c1388277052e 0x21a208cc3c100c2 0x2e7c27d88570cba)) (q (w 0x106c4f8864d0d8a 0x1a244d58a508247 0x167c1b18123030e 0x9a404384290802) (w 0x1e4618811900d2 0x8045328571001a 0x1c1a034c56f0ace 0x1b1427d86fd078e)))) (q (q (q (w 0x1e60c38d610d12 0x1a2444b8a271135 0x25e42b8818700f2 0x215c194871a80f3) (w 0xfdc42f4119912e 0x106c08c813f09f6 0x1e64bc807913e2 0x1d2451b80690371)) (q (w 0xc2c02489790bea 0x2c841c2849b0bde 0x159c1008a65087e 0x112424c856f0a9e) (w 0x14b40e2802d0be6 0x1e401e40698c8e 0x72421680690032 0x15bc2b3849b0616))) (q (q (w 0x14b401685f30932 0x365c3be40698c8e 0x10bc0be8ab50a4a 0x313c01580d70106) (w 0x6a400c803d06c6 0xf541058225049e 0x2fc41e083ef07ea 0x15c421680690d56)) (q (w 0xc2c02489790392 0x10fc59083850936 0x153c2b3820114ca 0x17cc22484990ade) (w 0x191c29681c5005a 0x89438487ec8057 0x2fc42d7846b07ea 0x105c36f40698d56)))))))) (q (q (q (q (q (w 0x26ac4e985c11236 0x7d426d84ff0e2e 0x1a45ca88a11b1a 0x224442c88a5027e) (w 0x124015889d10f6 0x25e41c2830b07be 0x71429685cd1642 0x126c216802d087e)) (q (w 0x15c42f785f50892 0x153c2b3820114ca 0x191c2f984990ade 0x12609f8d148057) (w 0x331c034c48d0c41 0xc3a03cc02d0056 0x20e323856f093e 0x35e249855f0c49))) (q (q (w 0x35c091c3210acd 0xac3238083060e 0x1e431b408380f2 0x48e3238122824f) (w 0xc9412086bf0d91 0x218c0ac885e82b7 0x5660ad885910ae 0x9620adc22500ed)) (q (w 0x26b40ac88e51322 0x284105836502ee 0x274200826f081a 0x271c045807f052e) (w 0xf740e28647195e 0x14b40e9407f8a5a 0x2040be40a1838a 0x71403f803d0142)))) (q (q (q (w 0x241c0d38a9a80ff 0x12c21789ad0b6a 0xf4046836302fa 0xfd4105824f0032) (w 0x1dc0ad83c1040e 0x35c2b4807f0d56 0x1dac1c281230926 0x30c093811b1642)) (q (w 0x3c00980c7017a 0xa9c03c8083183e 0x191c2a7802d0056 0xae21f81c50a5a) (w 0x1c943178b8d1149 0xb634288c312b2 0x23f2025c1fd061d 0x9ac4384079919e))) (q (q (w 0x216203fc89710be 0x35b2041c8a1061a 0x230c0168725171a 0x3c009808a805b) (w 0x22e664889a801f 0x277c1b1408d8e0e 0x106c3d140a18c7e 0x35e2338890817b)) (q (w 0x22841e38d0d0f45 0x354507411b9122 0x7a444d884310d2 0x1b1454040d58d16) (w 0xafc16180d51152 0x153408d841b04ee 0x4042a08d2b052e 0x34ac29686471a52))))) (q (q (q (q (w 0x71401585e70c7a 0xaa06ac3330252 0x138430e41018a82 0x14e429b84ab0d8a) (w 0x230c04589ab0e4a 0x106c0c387a30d12 0x49405641238a5a 0x229442288a1024b)) (q (w 0x14b409181279122 0x4a406a80190202 0x18f415f853b0666 0x3560e2802b0bce) (w 0xca45c684fb0119 0x256c37f891f0312 0x106c5ab805a8247 0x9940e4856d0ae2))) (q (q (w 0x191c09186b10ec2 0xf41cb81270a5a 0xcb411381a90032 0x35410582290442) (w 0xb0c695853b0a5a 0xac2f3863d057e 0x2e2408240d5838a 0x17d40168186820b)) (q (w 0x4a400c8105005b 0x71405489ad0202 0x34ac06a83310a5a 0xb42f841238056) (w 0x48c6f581ad0892 0x2a44d681010252 0xcc42968c9d038a 0xb60158d2b01aa)))) (q (q (q (w 0x61434489ab00b5 0x129420080db081a 0x15dc2f28603070a 0x71431286210ae2) (w 0x7242e7405b8a9a 0x186c29c856d0e62 0x123420085f1081a 0xf402d84ab1722)) (q (w 0x82c110825304a2 0x35641ee832f072e 0x1534323802d1636 0x2a429683310252) (w 0x4040e28d2b01aa 0x34ac06a89650056 0x64092402d8056 0xcba02dc8a11122))) (q (q (w 0xac29d805b0442 0x71405488a50a5a 0xac695802d108a 0x1dda016c10101aa) (w 0x27f46ac89ad1c76 0x14b41988129005a 0x71469580d50152 0x34aa016c02b0202)) (q (w 0x1ea202dc02b19a6 0x1e9c3ce87b51432 0x249c09f885e8153 0x1e8a054c0a91502) (w 0x13ec1e38cfb13e2 0x6ac0a90d8a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112739684938604602),(1,4206339583997645340719),(3,3874194599633979097127),(5,1338782651207984607975840436797446),(7,9866182799),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,14966702233),(14,16241320050),(15,15238852613418789494818),(17,3948013103324359688239),(18,15532473782929555783687),(19,70427603630808318149271692),(20,133605495619799),(21,1094498969232007348),(22,8966122040749796524200),(23,14362787926),(24,589330187723269991831885373575),(25,2744438),(28,13577668429443907780662),(29,10035389077813222014983),(30,1425454),(32,102816619585687),(33,1053962172055650362),(34,1053959972763656298),(35,15975330764083454926882),(36,1558304301049856059),(37,100617193595030),(42,35737886384170),(43,139104530284725),(44,5111707020012651551503861705736208),(45,73450471757825631661187240),(47,1071953480082833547),(52,134155385626835),(53,1581239),(54,16980533483),(56,134155654070471),(58,133055538421906),(59,8966176088345451774090),(60,1860045473935917103),(63,601709589296787478936485183585),(65,1053962172055158864),(66,1950159254032089135),(69,1135035763588563019),(70,1504340829712105596),(77,1004408282301333551),(78,7969682573058819367055),(79,8781474434036165386382),(80,1657463765858787408),(81,7919558681),(82,1504298494219067472),(84,579412160151469518054398591067),(85,3407841001077535926276414782881841),(86,157240364105783),(89,842269349062525062),(90,1099011914909606109),(91,4612217502563220070459),(92,601707171592830304607492587702),(93,193528878342224),(94,6510166042),(98,8634076146022420242579),(99,133605830647955),(101,1089987120515678387),(106,5111746641951926682334774818512987),(107,1053962166015229978),(122,1292601816894627896),(125,968374536809668746),(128,1094503917034332340),(130,4949509652880488941929103461458012),(132,130869909619371662828232738),(135,98968060395688),(136,175934141898812),(137,35667001324719615320121378),(138,8228216231411806683287),(139,233653469511728),(140,579421831705735500063870148646),(141,1053962169236586522),(142,4966629398),(143,123314123386405015691821122),(144,534850550383464911527149207686),(149,139100704661673),(152,531478088451285017),(153,133056477839526),(160,26391433527318),(161,623995230677431344258466971707),(162,1825580289944514897476308764278790),(163,202317387866183),(170,139104530284721),(171,66498963696978243997565074),(175,123314123386405014953541657),(179,9003105611887295520943),(180,13355270170),(181,486442092244508719),(183,193522435891291),(184,1837523629186359362),(185,15167987758),(186,12765583798203610259485),(192,1179729),(193,436899746758737942),(197,8966189605741135184006),(204,6510166038),(206,7932789071164753059932),(212,94018043199622),(213,98416089710726),(214,124804368777350),(216,202334299201581),(218,14905419600110310195234),(219,94011465785366),(220,95117554827398),(221,1094493471002738887),(225,22414934033),(226,133605629862103),(227,23757471843),(231,1324083581899038743),(232,1324087979945549830),(234,193520556802065),(236,8412557571358731853959),(239,3547158),(243,819750800968704134),(244,58829979648026),(246,824223607021854746),(247,129206643695786),(253,7383589410300383460056998363914283),(255,8338892193903838355629),(257,1017914132845117575),(260,13578389044413795270673),(265,106114483200145),(268,4612167957470096621659),(269,1288131758210367543),(270,14351864157160289263626),(271,10994736881380184383498),(277,1044952774650290342),(281,1504267702457000016),(282,837765199746654346),(283,1053937981860438154),(284,963872585039691799),(287,9298163418683137220747),(289,71939720181063231424790694),(290,25942769225122153660684405521167855167062856146970),(292,981902378725490711),(294,563003285842878523),(299,981883686357368922),(302,122609976287383),(303,117660630597718),(309,8965680623108684783675),(314,563008783803703313),(319,68726658129949),(326,193520556793933),(335,1288149352410447962),(336,1089973926376087722),(337,4612167956919199686685),(341,563008783803441181),(343,262473513392659557448776220682),(344,481938492549980189),(348,589317493596317651456383828107),(354,837769598330101906),(355,86744818175206151246241818),(356,1089971177462849682),(357,1089973376486105234),(358,1558304301049856011),(360,133053390708905),(361,118210050842771),(362,76473229064760865743806621),(365,238056548728879),(366,12550856870),(367,11585037196439035723823),(371,1017936122473537670),(373,921139219441961295988102955058),(379,292184074852103094750285266978),(386,12282364079),(392,64986515114354248252702858),(398,535964093476372527),(401,4612167954171158822938),(404,981884784526180375),(410,4612167956920005042223),(411,102816619511955),(416,99517682008208),(420,118759538204838),(422,837769592356388891),(426,3874140545991747928098),(429,1010270902270508675781376770098),(437,12323713192791696400464),(442,133606435119305),(443,1860108706391973968),(446,9335151499467443331228),(448,1058467422225785007),(449,59380608016476),(452,563013182521303127),(453,1558296054712647739),(454,1288115265536188444),(455,1468220762355195910),(457,68916963040793071808077959),(458,292766964819116057),(460,1004423126850265222),(461,20771581006080498721295233621917253666),(470,911156512899798751023703883810),(472,130857051955366),(473,62871485144761566481203340),(474,66496823744058005826723980),(475,102816619528342),(476,1094495120471548039),(477,1288168044376588412),(478,6510280774),(479,8670933587779829063819),(484,202866405605456),(486,1026919682966642856),(487,12175328519691929477130),(492,121510666264714),(493,8634076146023963771018),(496,139102986543307),(498,1071953480082743435),(500,104581381609640745281486940),(505,9335052421375286943898),(507,481935743771099216),(508,4353913518994531672090),(513,14362787936),(528,76473561092578515802923055),(529,13577366647034033479697),(531,14429905031),(532,1712272),(533,73148424621736776397291639),(536,59380608016472),(539,12470404365078758055954),(541,6937420967582946143707958096347154),(543,133605831139541),(544,999917329071677587),(550,8966135553199758000274),(553,921065172514130952817622868020),(554,15168102569),(556,4612122915974116933661),(558,120409074098323),(561,1103514964244193426),(564,16980459701),(570,436899747497435195),(571,436899197539819542),(573,14020088509751536082989),(575,1957934),(577,103371201177185291808202822),(578,123615100178949695544049670),(579,549711571813461395793318174742),(580,35738154647569),(581,59378997215280),(583,16980533484),(587,981886980529414202),(605,5608458770086332391440),(607,48384350666807),(614,7919591483),(615,1139513522142937256),(617,133604757168309),(618,8412557571358933221526),(620,237501021814832),(622,12953444497),(624,1657452764366463073),(625,13577366647032892629039),(628,104580127014836859749089308),(640,517946396431958042),(641,12550856873),(643,562982392370012182),(648,2028478672963555933725056765018140),(655,1646745),(659,138553297944732),(660,57181114957872),(665,53332488413209),(670,247614909629780805311978291224),(671,16242262243),(673,7919452230),(680,130304208887976),(681,1504267153238089755),(698,197919140020264),(701,1135024766056366199),(704,134155251400856),(709,1585335794821455960),(710,16241320023),(713,1053964373293752467),(714,14698602671),(716,12550856839),(724,307042076882487431396084695084),(729,122607828877465),(731,4612167956918193053743),(732,9298230999063343480966),(738,1058470171944280203),(741,35737819283481),(747,1089995369269092553),(750,517946946456313882),(752,1004403334030155942),(766,986407080079843475),(767,289712427452832603640900894772),(771,1139544312226996437),(775,1504253408939999259),(776,1441220604597755933),(780,1751965683640090678),(788,9335147005764158841032),(790,1094495670428688586),(795,139104530219218),(797,23624220769),(800,166029410254865),(801,563014828969910319),(802,3473526),(805,14351864145614343323654),(807,14499438098204019736582),(808,27649646680),(809,14315123789751604543522),(810,6510272537),(811,15089733908562725388294),(812,15089887040847405711394),(814,4612167947572344217617),(816,3547451),(817,157244793290811),(818,133606435258534),(820,990912328974688403),(821,14647165183078376472610),(822,2957581),(823,3350797),(824,3481873),(825,3514641),(826,3547409),(827,3449113),(828,16980025437),(829,96768768483463),(830,3416349),(831,3514653),(833,7919640667),(837,966682),(838,3547287),(840,14499591248083033849922),(841,539769061058762446553242501160),(842,1765476482522202166),(843,1837534076560130102),(844,1004405532986228875),(845,3186983),(846,8043343424918617710621),(847,3350823),(848,1058473470210654343),(849,3219755),(850,1094495120403931271),(852,4612167954169413885981),(853,133606435012781),(854,202324635680816),(855,3481903),(857,65425304379439),(858,11806479192865622130736),(859,1089990971155439762),(860,157786428899408),(861,3547447),(862,66498483964537087903039633),(864,16980213913),(865,3383611),(866,9298212975316300472413),(867,8966144560948835942604),(869,16309223605),(870,1139475583420989488),(871,3350845),(872,80273610948709),(877,3547457),(878,139104530235549),(880,3539062),(881,237501491576880),(882,3187015),(883,14942313105852063088706),(884,15052993570294320398402),(885,3219811),(887,3318087),(889,68916815340722098231640220),(890,3187019),(892,3023183),(894,3481935),(895,3514703),(897,3187027),(898,7919296537),(901,3514711),(902,12282355735),(903,58830046847005),(904,986391134678147211),(905,702614324535320603),(906,1292583126337929242),(908,3514715),(911,2515266406971510306941989988876316),(913,1089951383434608754),(916,819738705199775883),(918,981886983817371675),(919,139101979648157),(921,1053922586415644778),(922,65893320006368237363527702),(923,10552406893410900508731),(930,13577875619213606658119),(932,124259243778183),(940,53332421509149),(942,1139536064883155144),(946,3416435),(947,3449203),(948,123314123386407213708361757),(953,1441187618846343197),(954,1053945129088696492),(956,64875548606520),(957,13651694112460170485810),(959,486432744583692336),(960,8781474434036232544391),(963,8781492448434943303819),(964,1818670),(965,16980533468),(967,64877696352336),(968,563014831117656144),(969,202317119627312),(970,3440758),(971,133605831188693),(972,966678),(973,64877696352273),(977,5369315354),(982,11585037213481465954351),(983,7718232086),(991,810742502202212376),(992,9335147001365508333783),(1006,4966629402),(1007,1657393389530579041),(1019,1139536064815923400),(1020,22415990864),(1022,819735405792378934),(1026,864771402066083904),(1028,963869287847886934),(1030,981864992377716826),(1032,80273610948704),(1034,15090724729621026455562),(1036,123617277192009961460531234),(1038,2028456387322249135360833805762570),(1042,1094498968963309715),(1048,9335115476168116633800),(1052,15090724729621026455581),(1098,202325776670768),(1112,16980533464),(1117,13429788191944845393964),(1119,183624952004678),(1121,3383583),(1122,2629919),(1123,133606435135689),(1124,157784281120816),(1125,102261024579611),(1126,133606435258566),(1127,3383599),(1128,119303521927194),(1129,2891798),(1130,3383414),(1131,64877696352344),(1132,64877696319568),(1134,29058883643),(1135,563014831788851280),(1136,3547423),(1140,133603213631638),(1141,100617059246215),(1142,4612167947571941474351),(1143,175926222979119),(1144,3506294),(1145,16309354677),(1146,25841342136342),(1148,193520556769297),(1149,19193880635),(1150,1360145915297792047),(1151,1094477525801844870),(1152,109962371203209),(1153,12953264273),(1154,999917878961954969),(1155,26391433527322),(1156,19193585689),(1157,23690174523),(1158,2629947),(1159,4611978784842518511658),(1160,127558516924591),(1161,15571017881),(1162,139104530088114),(1163,2629654),(1165,1630371791766306907),(1166,963850593868234838),(1167,3514721),(1168,76472786324873304572575912),(1169,176478126571600),(1170,133603213631663),(1171,481938492617351185),(1172,707150362641645626),(1173,3383643),(1174,2892123),(1175,64986847178252377344000064),(1176,3416379),(1178,13288988841),(1179,1134987379708313724),(1180,9298122867041077305433),(1181,1071957328440713386),(1182,1094495120471548102),(1183,35737886384166),(1184,100615112966278),(1185,4353949565386287144982),(1186,100617394946216),(1188,106114214764689),(1189,963875885588340800),(1190,3547439),(1194,76472970805842434749710536),(1195,486442091975933969),(1196,3416445),(1197,3514655),(1198,16376324249),(1200,14315123807345938333762),(1202,106115422896301),(1203,6510280726),(1205,73451025056554050428428352),(1206,864774697849118784),(1207,8781492448434943303822),(1209,8781708627814328426662),(1210,1062978718233223343),(1211,1089988770453708864),(1213,133606502391978),(1214,292766964349526054),(1215,3383631),(1217,3416411),(1218,139104530268376),(1220,19260899398),(1221,65427452125264),(1222,127556637876399),(1223,139104597393589),(1224,1134992872366907451),(1225,64875548606512),(1227,35737886392342),(1230,119857237196827),(1231,864770296446795802),(1232,8781492448984833335435),(1233,26391433494550),(1235,229),(1236,102816619372691),(1237,3481969),(1238,138553096110173),(1239,3383659),(1241,986388934245441670),(1242,292764765326270502),(1244,1071980969417171119),(1245,16040788135),(1246,1071985919098724522),(1247,2170465435547780508135207559380998),(1248,1360145915297783846),(1249,292766964349526058),(1250,1139544861445939400),(1251,71939720181062681064751242),(1252,1089973376687399081),(1253,1071985919098314891),(1255,23623114840),(1257,3481963),(1258,8781668110813193617559),(1259,3416427),(1261,16980344941),(1262,1384537),(1264,1711436585058926652),(1265,1094495120404332698),(1266,1657393389530382384),(1267,7084252354570109820987),(1268,1026942225639629000),(1269,15571026037),(1270,864790646137094288),(1271,7084387452663326171179),(1272,1135026965348057115),(1273,14496473193),(1274,1769577),(1276,9335147005763823296690),(1279,837748701635239952),(1280,1094477526070542490),(1281,1022435325195247754),(1284,8966117539351138853014),(1285,4612154436773462106160),(1288,999919527894032538),(1290,1094498968359362743),(1291,100617461899411),(1295,13024374162285180715088),(1296,1089950282312065105),(1297,8634076146574324023435),(1300,1630371791766306890),(1302,157236270161942),(1304,12953297049),(1306,1558304301117038621),(1309,157786428866640),(1310,53332220182554),(1311,53332219740177),(1312,157234122432534),(1313,68916704768357243251392650),(1314,12765709907790813421594),(1317,9335124487216131956941),(1318,436897547735875654),(1319,436897547735482390),(1320,202317388120161),(1322,16913416361),(1323,68916963058801972490772634),(1324,3407990),(1325,563014831117631517),(1326,133605831123154),(1327,58830046847002),(1328,563014831117656152),(1329,3121270),(1330,1026919682631073959),(1331,1441187618577834009),(1332,133604757135541),(1335,531457745338384410),(1336,531457194978525210),(1337,23689642006),(1338,37782510941179012280967216),(1339,8412557569709195894923),(1340,15089887047994768236578),(1341,166037933129766),(1342,16980345013),(1345,1657384043010334767),(1346,139104530301148),(1347,190771777732688),(1348,157236001693722),(1350,1925342),(1351,1769641),(1353,14564253847),(1354,16241279057),(1356,133605830877365),(1357,981886983817609243),(1360,19193847863),(1361,53332488618058),(1362,8191340772507713495179),(1365,202326515654764),(1366,1071986469458690123),(1367,53332153073686),(1368,12282380423),(1370,95667175825457),(1371,1558314197728321565),(1372,122060220588185),(1374,12953297041),(1375,64875548573744),(1376,35365286459720864111280180),(1378,468427693466443793),(1379,145657470096019569166547312004427082432546),(1380,134155653800114),(1381,563014831788654640),(1383,999920078252826651),(1384,999917328870326407),(1385,7919058966),(1386,1071980968410489001),(1388,22415990858),(1389,12282151047),(1390,1053959970750283865),(1391,1099011915513610422),(1392,7084247865269100265536),(1393,8966117539350199099539),(1396,1004403334030155945),(1399,563014832392855612),(1400,1657393389530579024),(1401,16980312277),(1402,999920078253801499),(1403,100067437764751),(1404,12282175623),(1405,999917324843294803),(1406,1711486614045950012),(1407,468418346074177583),(1408,1558314196654506013),(1409,66498742309027761852973196),(1410,1765458337761648646),(1411,22415155274),(1413,7895909108658951888924),(1415,486442090432528431),(1416,64683287418149527574257753),(1417,202317119365137),(1418,1711436585663029340),(1419,999917878961135687),(1420,73148203422957272563351750),(1422,1558361475721682970),(1423,11437499272096421175334),(1424,130857052070089),(1426,6510280778),(1427,3874140543242431954978),(1428,601707171482019217629267410998),(1430,12282306710),(1431,183624683593798),(1435,16980443317),(1438,999917328870596743),(1439,1441220604597854264),(1440,134156727967954),(1441,8670811983992216232071),(1442,4612208489316651565116),(1443,16980312245),(1444,111829918476942290041921591),(1448,1585335794821431325),(1449,1657384041869484049),(1450,999917878961684615),(1452,183624952004625),(1454,130857051168839),(1455,6369280803736230665563365718851643),(1457,139103053611165),(1458,563014828969910320),(1459,535981687810162711),(1460,129205167038618),(1461,8929224050653963935945),(1463,999920078253408331),(1465,133603213631654),(1466,3579078226249758760989),(1468,197919140020273),(1469,1026942225773822109),(1473,139102986543277),(1475,122060220735638),(1477,1053939631262097546),(1478,23623114844),(1479,1089973926376145066),(1480,125358889951436),(1481,999917878961954951),(1482,128651249950816),(1485,125358889861273),(1486,19193847833),(1487,9298140877039728304144),(1488,7919640664),(1489,14563590241),(1490,125359158403281),(1491,1769673),(1492,63228428910679),(1493,139103993299117),(1494,842273747645841542),(1495,1414199006430904349),(1496,1581105),(1497,972846246170206300),(1498,1441220604597854256),(1499,589328073173028348253332357271),(1500,531488535422451794),(1501,1504251209648308247),(1502,22415155270),(1504,138554707345588),(1505,102816619602074),(1507,183625623281755),(1508,19194372122),(1510,864791191932821568),(1511,53332220239897),(1513,981884781506158646),(1514,15089733922307694616582),(1515,14020966716625669070901),(1516,117269494144196338226946082),(1517,14942272563556993163270),(1518,1441187618846318617),(1519,1932093174248505367),(1520,819754099772031030),(1521,120409073991837),(1522,1504261105924137030),(1525,129205167055002),(1526,133606435135701),(1529,8412557571358463312011),(1531,133603213615274),(1534,842273745968119942),(1535,8117409665079062012051),(1536,990879889489027212),(1537,133605830910133),(1538,968374537145409671),(1539,12550750355),(1540,19193880605),(1541,8006855301971831169081),(1542,76472970805842434749694106),(1543,166037463367727),(1544,468427693466714160),(1545,5792966772361025167496),(1546,1103514961828012178),(1547,64874407649322),(1548,468418344933253158),(1549,8966144560948835467414),(1550,98416425255046),(1553,1094498968963571890),(1554,73450582456316567458594962),(1556,102816082509963),(1557,12282355862),(1559,8781438389294415822982),(1561,102816082534539),(1562,1441187618846277661),(1563,1071980970557882503),(1566,73450656243293413999018188),(1567,9335052420824926757018),(1570,1666396741031313443),(1577,8117346603139205382289),(1579,64875548606511),(1580,11585118260682304167978),(1581,64877293428758),(1582,202317119225873),(1583,981902378725728346),(1584,6862891416342430941211),(1585,4612217478921505357866),(1586,819714512789372982),(1587,8929021365024385925136),(1588,1089970077414260850),(1594,1026919682631098536),(1596,864790096045736000),(1597,824256600088977543),(1598,1071980970490773638),(1599,1094505567106941094),(1601,9335151482422194176171),(1602,139104597393580),(1603,139103926132907),(1605,102816082665626),(1606,9298023790046486437952),(1607,837755298839748666),(1608,34458075653716626754568226),(1609,1504261105521393734),(1610,183625623232592),(1612,8670987648018593210506),(1613,129208187142310),(1614,119857237680263),(1616,67103352950441142543122578),(1617,8781442908838773792903),(1619,1071953480082710663),(1620,999919527894007901),(1622,8670969634721742692491),(1625,126039482375448200147902523),(1626,16980476085),(1627,1558304301117038618),(1628,8191345281055680061597),(1629,1139544861982810317),(1630,13355929156955920621615),(1631,15168037033),(1634,531460493849002009),(1638,1058458625931436205),(1642,1089973376687440038),(1643,15772401839),(1646,100613233180719),(1647,102816619380883),(1648,842269347921715334),(1649,1818799),(1652,8191345281055344517259),(1653,139104530170037),(1654,139103993299149),(1656,999917328870203415),(1657,13355924648406880313391),(1658,100617059385486),(1660,391843407372607530),(1662,702640713217220636),(1663,71939831077705953421156518),(1665,13023964324822746890269),(1667,7919558711),(1668,136125575894832257351907518491613175422997),(1669,14020088504802727174173),(1670,9664462929),(1672,12282380463),(1673,133602945179823),(1675,1630361895557619754),(1677,8781442908838572515472),(1679,460568706052179229900936847414),(1680,1414215499172503602),(1681,118209782366361),(1682,15973703895),(1684,1071959527463968941),(1685,124806650757288),(1686,8412557571359201657000),(1688,133050571571281),(1689,2515266397298923014271456770277404),(1691,12953444521),(1693,129205167063215),(1694,6899902035468321898550),(1696,123615100178949695544115210),(1697,8191345281055143190685),(1700,129758144315562),(1701,129758144053323),(1705,133603213631623),(1708,1022419930287661190),(1710,940905160060981640721525850171),(1711,12282093703),(1715,9298230999068712509610),(1718,138554169466976),(1719,8228225221566617763974),(1721,71939166783244619765596315),(1725,531488535422320690),(1731,119857236893723),(1733,16980533480),(1734,119853948862539),(1735,117659959230487),(1736,8633913996085943459883),(1737,98967590600800),(1738,12323478983612450865206),(1739,409860004905345066),(1740,6510313494),(1741,175926223011887),(1742,1441187618913443865),(1743,14351864159359312551942),(1745,197919140020263),(1747,134702725259445),(1749,35737282330646),(1756,166030618255402),(1758,21542690875),(1759,13356005718149585920047),(1766,122408351372412926619615298),(1768,289712427268365154106437148706),(1770,4612122917624391098390),(1771,123315045737123898500644930),(1773,837770148085809267),(1774,139104529817773),(1775,12282150958),(1776,102816485163155),(1777,1657518184167383113),(1785,5903665253400882323595),(1791,212947450041573385342862573574),(1795,563014831788802090),(1797,11677474865),(1798,19193618461),(1799,5838921754),(1800,2842742),(1803,5838921750),(1804,106114684526737),(1805,1071984269831356585),(1807,712759),(1808,27649646684),(1810,563014831117565981),(1816,35738087718941),(1817,12988012187403739127888),(1822,63228428869712),(1823,10884029392041627942946),(1832,76473561169208987493032109),(1841,134702188167317),(1845,7919640663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b94037803b071d 0x12e40af89610cde 0x14e41e583c50a0a 0x1c945ac84090a6e) (w 0x1a2446186710dfa 0x1ec43e68909083a 0x224c44b889b1086 0xee11d80d510f2)) (q (w 0x85434289d71a2d 0x224442c88a10cc6 0x49610a8d168247 0x49609288dd0e95) (w 0x1ac021821301a9 0x2a410981428087 0xd5c02181250d8a 0xea021c12300d6))) (q (q (w 0x215c34e81430426 0x48c02188971136 0xee03583570a76 0x13344ad821b1075) (w 0x150401d404391e2 0x11cc02d8019007a 0xb40158d2b0a5a 0x1e2a01dc1c50f16)) (q (w 0x197424b405b838a 0x16403f85a10916 0x4fc08d40598836 0x7a206ac89110b2) (w 0x21444348871027e 0x27c40f488b48237 0x46c02c81259136 0x9dc14b80d50836)))) (q (q (q (w 0x21a432e87b080b3 0x7a2093c89710ae 0x217a0a1c92713fe 0x1c9c08d81431966) (w 0x49409384fb0a6e 0x29e206ac0d50836 0x1ba45da8b3f0626 0xc8c3a584ff0db6)) (q (w 0x35b42c284170822 0xf1c407887b113a 0x35c452833f1142 0x211442c886b027e) (w 0x634629411b9122 0x32dc1e384e90252 0x32cc4384125956e 0x1c9c495812510be))) (q (q (w 0x49627d85370e4a 0x14dc39389591ab9 0x5ec1f281ac824f 0x50e0c6807b1802) (w 0xfa4092812710ad 0x106c29b87251256 0x50c4d680d50236 0x16429d80d50cf6)) (q (w 0x6402d81c50c8e 0xac695802d0076 0x2c1c68640d58a5a 0x150406a4125880e) (w 0x172c3e740d58056 0x27c404580bc8287 0x62418b80f4817b 0x215c19487cd10d2))))) (q (q (q (q (w 0x13ec10c40f59086 0x2f403f80f502b3 0xb429d811b02b7 0xac2a080d50076) (w 0xcfc1ca40d58a5a 0x215c0ac885e8237 0x7143c580d482b3 0x1e3436d811081ab)) (q (w 0x5f619f826b1aba 0x21a4438813f14bd 0x1642f0417d82fa 0xf20d3c52d03c2) (w 0x13ec43481a70b6e 0x564296817d0d8a 0x2f42a0853b0a5a 0x2eda0acc5410a5a))) (q (q (w 0xf461581e100b2 0x16c2a081590246 0x35429d852d0c8e 0xac695802d0076) (w 0xa6c3238ca28057 0xee0a18844805b 0xaa02cc86b050a 0x356015825d165a)) (q (w 0x210c42580031075 0x3841e381988247 0x50e43488710f8e 0x56649a84930c49) (w 0xef20bec02b0af2 0x50c41e41a793ba 0x1f443de81128287 0x74e14285cb0d66)))) (q (q (q (w 0x211c6ca81090e01 0xa140e988430ff6 0x14b402c81430836 0x40401581a706da) (w 0x5f400c803d00b2 0x7f41b1405981aa 0x15e454784930ada 0xae02c802b0c8e)) (q (w 0x181402cc0690be1 0x46c43540698056 0x3842b8873481ab 0x1fb40c888450f9e) (w 0xd8c1b282770a0e 0x4fc3e780e101aa 0x2164422895d0c3e 0x1a415382bb056e))) (q (q (w 0x2244302805b114a 0x1fd2034c02b0a5a 0x28fc23b87b90322 0x1f641b289f101c2) (w 0x12ac24684c309a6 0x16c365889b109e 0x16e034802b0a5a 0x2a2080c6050055)) (q (w 0x13ec5a081050322 0x1b2c246836509a6 0xac034805b0202 0x225c2d084308153) (w 0x15c425580a91682 0x404365848d11e6 0xac296806900b6 0x218a02dc10112ba)))))) (q (q (q (q (q (w 0x2a64c887e306a2 0x2d04080c4990add 0x17b2082c6470a82 0x56a080c6470202) (w 0xb8c08281010a76 0x1a402d825b0032 0x7140158ceb0576 0x1acc02141018a5a)) (q (w 0x1dc09181190286 0x7240f3800d046a 0x173412d80190202 0x1a40e081bf0a5a) (w 0x10e01582bb00b6 0x13ec2f6842d07ed 0x106c29d80f500fe 0x1a4296815b017a))) (q (q (w 0x59c15d81c519d6 0xb8c02d8043007a 0xac171895d0056 0x16e0ab81788087) (w 0x162034c48d0d95 0x10e01586050086 0x10c53480690055 0x15442ce402b8056)) (q (w 0x23ac4a040438b2e 0x14646764059942e 0x97c035802e80d3 0x1fe4d3875c80ef) (w 0x2f63028a9915bd 0x375a07ac2310571 0x40629a8539082a 0x18d45eb82470ca5)))) (q (q (q (w 0x4161af835d03e2 0xc94028823d055d 0xe8c1224119864e 0x48e7088cb68237) (w 0x2a6a0a1c06107b1 0xd3442141579b0e 0x59e64e833282b7 0x171a0bec41f16a5)) (q (w 0xb7403b41a7850a 0x278c01441c58b1a 0x21ac718885883a7 0x58404a41dd8fda) (w 0x1094339891f03aa 0x7562dd8c7e82c3 0x23a20f3c815023d 0x2a840c4883d01b6))) (q (q (w 0x81e4bf8c9483eb 0x8665f688c70709 0x42210dc13f09b5 0xa1460842238506) (w 0x8f61428abe846b 0x3242120c1bf13d9 0x36fc47e827b0502 0x17246d18262848b)) (q (w 0xa4c4384247850e 0xcfc16342518f6a 0x976301862084b3 0x24dc39985b71009) (w 0x9a6015864884bf 0x1282038c0710941 0xac5c883850376 0xa0e2df89b884d7))))) (q (q (q (q (w 0x2282157c6f918b9 0x1dc422941238246 0x318c53c85d50573 0x274c2d08c590b0e) (w 0x2bbc37086610c8a 0x29e415c42bb867e 0x17542ff85c28573 0x31642c38c630576)) (q (w 0x198432289d31356 0xcfc577845b0dc2 0xaee2d080b707ce 0xf9c15d83a5158d) (w 0x1ad456585c3062a 0x1b8436d86451356 0x2dc19f8aef08b6 0x359c69d40b78b42))) (q (q (w 0xcca15dc22f0b7a 0x743cc41b7836e 0xd8c13b81b68587 0x1ac426883701c2) (w 0x241c0b086b0836f 0xccc10582870c82 0x64c0c787b70fe6 0x6dc3eb88a306ca)) (q (w 0x743454161906e 0x5860b08129036f 0x115c1f1839f12c1 0x2e845838b8d0812) (w 0x3a40c38d9f0836 0x1e644ad86ff123e 0x22ac43f881b11e2 0x2184035884d003a)))) (q (q (q (w 0x18ea0b0c8a302c2 0x1ba2163c571123e 0x235c46c84f7082a 0x23c448f828d02be) (w 0x206c142811285ff 0x20dc00e88ab10fe 0x2a8a089c16110e6 0x13cc27683c109ea)) (q (w 0x1c9405d84ea82c3 0x61c3d188c30782 0x46a05dc1610252 0x296c71287790cfe) (w 0x1b3208dc50d11e2 0x5861498425003a 0x228a183c41b1c49 0x2e34451416182c2))) (q (q (w 0x5dc27a88d6861b 0x304c04e80990956 0x6dc094801d01b6 0x1c8c067818d1146) (w 0x2660898089010e 0x44c00e82710f32 0x37cc02c409d8c8e 0x27c1858c6905c2)) (q (w 0x27e0c686470226 0x21841178bc71165 0x22342968899099a 0x1bf404f884d01da) (w 0xb0c06d80990c8a 0x4a4089801d013a 0x2663db88a3036e 0x26a404ecd071099))))))) (q (q (q (q (q (q (w 0x268400e802d0e46 0x14b444686470226 0x4b4430812f1132 0x16404e409f836e) (w 0x2684446809f18d2 0x4b444c88610a5a 0x1edc04c87f3025e 0x6dc3238113003a)) (q (w 0x2d64268879a80b3 0x3b4446852d1132 0x191437e81b70586 0x62204cc01d1146) (w 0x26442684d501b6 0x256c02c8113115a 0x223204cc01d11e2 0x22642968a211c66))) (q (q (w 0x256c04c8861027e 0x191447887250dfa 0x228c0db801d11aa 0x1ab202cc059011e) (w 0x12ac46a875704ee 0x164451801d11b2 0x35bc3104059952a 0xb84172830b1562)) (q (w 0x66c426817901a2 0x1f5c00e8357198a 0x276484884c8133 0x256c3eb887300d6) (w 0x1e3a04fc01d11e2 0x34600e88a31a62 0x31a40fe82dd1391 0x13d40b187f30132)))) (q (q (q (w 0x264c662884d01a2 0x44c00e808f013e 0x1643eb81b70252 0x2f0c430408f84ee) (w 0x19e41864099976a 0x213404c88b7013f 0x319c14d8cc518d2 0x1b4c392808f0f6e)) (q (w 0x44c00e827711aa 0x1643eb81b70252 0x2354392809e811f 0x28c4464099803a) (w 0x1f5c27d88990a5a 0x22dc5c688a3003a 0x7446a87250132 0x27204cc0591146))) (q (q (w 0x74478895b15d2 0x23c02c87d70226 0x2eea02cc09918d2 0x22345d0808f8836) (w 0x218409f88990a5a 0x44c32380591a52 0x228c32286fd036e 0x26600e8799003a)) (q (w 0x21845b28161116d 0xa5c43983330f6e 0x26413b8295049e 0x740db812900b2) (w 0x12140af401d8226 0x74671811280b3 0x8140fe8c9a803b 0x2760f18b428133))))) (q (q (q (q (w 0x2b8204fc1e105b9 0xad466a40d180ba 0x44e04f8d1103c2 0x170c192862b0bbd) (w 0x1d5c330876506b6 0x23543708a5917aa 0x82c2b8853b14e2 0xdc3c081330ade)) (q (w 0x3d413b88050036 0x6fc0e082cf060a 0x200c08982cb061e 0x15f42df81e110ca) (w 0x7468882a710a2 0x209c0358977013e 0x9544bd411380d6 0xc1410283cd18f2))) (q (q (w 0x1ac4378665056e 0x30720b0cd1103c2 0x7841878d5f01ea 0x58e0358d110b7e) (w 0x70414b800f0595 0x27246888cf502c6 0xc3a0b1c09f02c2 0x8c41e682b5125e)) (q (w 0x1ac43789c902c6 0x584688809f03c2 0x209c0b08113060a 0x99c182409f80d6) (w 0x21a2089c06b104e 0x21ac279841b1baa 0x2a4c24e8b4710ea 0x7840358c7d05ce)))) (q (q (q (w 0x14fc06d82830b7e 0x340358827013e 0xf340318067061e 0xb440898273138e) (w 0x16fc0f0886f10a2 0x44e0358827013e 0xc3c6708ad5194d 0x44c110832d1a5a)) (q (w 0x14fc2df81e110de 0x34440358827013e 0x31f2089c06b104e 0x3e62df81e101f2) (w 0x21c3d582af0385 0x24442b880f9100a 0x14fc1018283070e 0x9bc13b8cf5013e))) (q (q (w 0x209c2df81e10226 0x1ac4138c2b00d6 0x2940ef870081f3 0x99c61580db083e) (w 0x1ac41387ab060a 0x23e423c8866814b 0x1bf439289e30386 0x25ac34488c310d2)) (q (w 0x21ac0cc87990312 0x34403080a518f2 0x357c4a082b701b6 0x16fc0078d111856) (w 0x1ac3d580f9104e 0x179c5498622801f 0x12c102898d1a22 0x93c07c82a515aa)))))) (q (q (q (q (q (w 0x784007827319ea 0x3e03588270b7e 0xa5c14d8d1318f1 0x3c07c806b104e) (w 0x3e0358827060a 0x3442025c5bb0315 0xcc64940a5854e 0x3e619f8afc81a3)) (q (w 0x2582089c1d50039 0xe120b0c4f709f2 0xe6a0b1cb9104ba 0xaa41224177842a) (w 0x5dc4a689d3055a 0x1b1a0bbc6e10c8a 0x720c5c51b0a2e 0x2b3c6bd41b79846))) (q (q (w 0x8220e1c2ad0a02 0x320a0eac7570e4a 0xa542678bf70c12 0x2faa0efc3630532) (w 0x137c5464203877e 0x301c10181ab02ce 0x2fac117816d065e 0x18341b2863d190a)) (q (w 0x59e1b18299099e 0x77c0b382210541 0x93c1b1416780d6 0xd8a0b6c06b0542) (w 0x32120b6c16d1bba 0x77e0b6860100da 0x189426483af0131 0x133c1b1820508da)))) (q (q (q (w 0xb22101c60d02da 0x80c3ba82370026 0x59c035860d171e 0x80e2c081df02da) (w 0x8262c785910ad1 0x2e3c31f81670eea 0x7f410281df00d6 0x80c53e84cf06c6)) (q (w 0x82411b422f82da 0x7f41178c150026 0x133c5c78363040a 0x80c31e863f14fa) (w 0x5b40b3806b03be 0x59c00c86488027 0x77c5c7416d8026 0xd940c9834100d6))) (q (q (w 0x77e009836302ce 0x77c03185bb1715 0x18e0b6836302ce 0x5b632088cf03a9) (w 0x21120eaccf90f4d 0x7540a080ed02da 0x82c13b803d00d6 0xd940c980630666)) (q (w 0xbc0b3801306c6 0x17cc00e401380d6 0x5560aa801c80c7 0x720b6c8e11481) (w 0xa454241d5922a 0x266249809883bf 0x2d1a036c06d0039 0x256c0fa41fd9722))))) (q (q (q (q (w 0x1a2c096885111e2 0x7d601588670fca 0x252c101c09b001d 0x7d601581f50413) (w 0x24ea117c29d06d1 0xcfc19342378c8e 0xc4c08c4245827e 0x7208cc1f1055a)) (q (w 0x150405e41f192f6 0x93e222801c817b 0x7212ac2b70039 0x182400e425d8c0a) (w 0x9be2f7801c84cf 0x72138c5ed0039 0x150400e42738be2 0xa5647f801c8507))) (q (q (w 0x7214cc5cd0a7d 0x173416442a58bd6 0xabe2e684508553 0x7215ac6010039) (w 0x173422742b78886 0xb26225801c8587 0x72165c4490039 0xafc00e42d18bd2)) (q (w 0xb86301801c857f 0x25da160c2c10039 0x285400e42e78b9a 0xc862e68b18861b) (w 0x72196c8cd0039 0x181c00e43418f2e 0xd5e21f801c869b 0x2daa1adc3750039)))) (q (q (q (w 0x24f400e43678b9a 0xdd63e0801c86d3 0x721cacb5f0039 0x2b8c00e439b8d96) (w 0xe962e685d68747 0x721d7cc250039 0x300c00e43bf95be 0xf56594801c8797)) (q (w 0x721dcc3b90039 0x2dcc00e43d99aa6 0xf96247801c87bb 0x721f3c5cd14a9) (w 0x18a400e43e99b16 0xfde60d801c87df 0x7220fc78b0039 0x1b7400e442f9162))) (q (q (w 0x10fe54c801c8873 0x72221c44d0039 0x17345c7444593f2 0x10ae2e6842a8893) (w 0x72225c6ab0039 0x209400e405780ae 0x31e063801c889b 0x72014c0290039)) (q (w 0x18b400e40b98172 0x114661e801c889f 0x72099c5cd0265 0x18dc00e44539402) (w 0x11ae4c2801c88cf 0x72236c9250039 0x2d400e446f8cca 0x11de2e68bc0816b)))))))) (q (q (q (q (q (q (q (w 0x7203ac5cd00e9 0x173435b447991d2 0x1236352801c890b 0x72231c5cd08c5) (w 0x173415041bb8376 0x123e52e801c8543 0x720e2c5cd0389 0x33ac00e41d383a6)) (q (w 0xae015801c892f 0x7210cc2190039 0x9ac00e426984d2 0x1266504801c84d7) (w 0x72065c5cd0195 0x58c00e404b8096 0x62e0c5801c82c7 0x720efc1df0039))) (q (q (w 0x2f400e41f583ea 0x21443d68870803b 0x81c39240bd90d2 0x2114421884b0a6e) (w 0x93c1ed42078c2a 0x127e21680488937 0x2e821d6c3ad0b8d 0x129642c883b0c2a)) (q (w 0xfe2267cbe51095 0x82c6a443f9855a 0x13562fa8aaa89a7 0x16846858b15107a) (w 0x213c2968a8d1096 0x256439589ab0a4e 0x13d43f085350e4e 0x212a26fc8450956)))) (q (q (q (w 0x14d4392892b146a 0x2641b144e98956 0x82c6dc883d0c92 0x16ec6a4803d0856) (w 0x235c2748381199a 0x137c28c8cb51086 0x211429a8731129a 0x13d45c883fb07e2)) (q (w 0x2663f088490956 0x24d45f082210541 0x16fc53e86490926 0x1ff433488428543) (w 0x24ac4d0867b1602 0x2d1439287a70ba2 0x14345a882770526 0xa84427835108b2))) (q (q (w 0x1f842558ba30b7e 0x11221c0c8450132 0x18fc53e8d370aa2 0xd9426e819489bf) (w 0x6562618381107a 0xaa431f85b10ee9 0x2e445468a7d0cd2 0x13a2154c52d1092)) (q (w 0x210c27e863f0b56 0x2e440ca80990552 0x2663f088451092 0x1684154c4d51629) (w 0x210c2968a8d1096 0xf4308883d1812 0x1b6c47089ab12b2 0x2d44398872b0e4e))))) (q (q (q (q (w 0x211404c884f0a1a 0x2660ca87e10956 0x32f20cacba31089 0xfca1c0c9af13b6) (w 0xe042ec832b0252 0x273c39887250cc2 0x1d74671803d1b22 0x212c41d84ab1092)) (q (w 0x340c5a843818a5a 0x12ac1c0884f068e 0x1f8442280991076 0x65426088491722) (w 0xac442143819096 0x26441d884b0702 0x352a158c7e1108a 0xcac0ba83818416))) (q (q (w 0x1cc439286611256 0x2dd427e85db0a6a 0x1a44214135826a 0x20ec25585ab026a) (w 0x2e443f088450132 0x1a615881951092 0x2d1433085d3175d 0xd1c5a8850d0e62)) (q (w 0x12ac0ca8069109e 0x211404c883b0fc2 0xbc3098ba280d3 0x250a034c84500d2) (w 0x2e4416140998c26 0x5ec0bc83f5017e 0x117c034814f1092 0x363c3098486826b)))) (q (q (q (w 0x4d465c4175805e 0x2dea09ac0691a86 0x21240ba81350982 0x1a40a788450956) (w 0xed20bac4c3026b 0x146c52b82c307ea 0x2e6c26384c51422 0x21240a7813502ea)) (q (w 0x16ac425413580d2 0x584325863f059a 0x235c1ce884f09ea 0x211c5cd853914c2) (w 0x12ac424883f0ff6 0x1c6446a8725108a 0x39c385848311e2 0x10cc04c88f101d6))) (q (q (w 0x210c255802f0c26 0x184c09840998986 0x29f41ff8b028263 0x2e4425e85210c7e) (w 0xbc034884902eb 0x4d442187c30262 0x108c69e4179908a 0x1e9c111803d0482)) (q (w 0x213c41f87fb108e 0x1ff2111c365107a 0x4a40a5818519e2 0x1214111807d02f6) (w 0x1cc4470806917fe 0x2e442c5872b1356 0x12ac09a8843109e 0x2f820a5c849108a)))))) (q (q (q (q (q (w 0x52c581808107ce 0x12f44248b9100d2 0x1f0c098802f02f2 0x20642281351086) (w 0x1e9c0e480270265 0x1904132838704ee 0xf4105840904c2 0x106c10389751a92)) (q (w 0x2e941fd83f107fa 0x25344bf8b910102 0x162c53087310e4a 0xbc0bc884f09f6) (w 0x210c04c87c30262 0x21142558849026a 0x2e742598a3a804f 0x8e011884a8103))) (q (q (w 0x2662d083c70915 0x2d2098c2a704e5 0x15c401c41338506 0x4d64ac86308073) (w 0xa0c15d414b8daa 0x88e3ab85c282f3 0x2242139c52d0941 0x73c18042b18e26)) (q (w 0x15dc23541cf8606 0x36405f80628577 0x36623882e51cc6 0x366c14281170dad) (w 0x31c06183f6822f 0x119a061c3af036e 0x29cc5a840c7849e 0x1f8409480c7109e)))) (q (q (q (w 0x12a406d8cb909da 0x2114255824f0056 0x31e42480c306d2 0xac5088b9108a1) (w 0xee2161c849049e 0x4a40a983d511a2 0x13d442480c30586 0x2932161c8450682)) (q (w 0xee425588450836 0xf040a9838707aa 0xb0c22784ed018e 0x93c01588490186) (w 0x93c0158ad0818f 0x230c32888448587 0x12ac16180db030a 0x93c27681290772))) (q (q (w 0x5a425442c38056 0x19416187fd0182 0x113c27683c10252 0x4c2032c24f0056) (w 0xd1c5a283270bea 0x60a098c84f1076 0xe8c0a981ad19e2 0x1f840e981290262)) (q (w 0xac5bd875d13d2 0x106c27a80c7049e 0x21144e787310cc2 0x1304255884900ca) (w 0x5a614180c68263 0x13d4319816d0f19 0xd1c015849901b6 0x1d744278b7b0fc2))))) (q (q (q (q (w 0x212409883690722 0x155c41d89eb00ca 0x1960988369018e 0x1ff455283c10239) (w 0x93c0b48065018a 0x36c1b483870772 0x19601581310932 0x21243098b91005d)) (q (w 0x106c42240c7832a 0x5a65d088448263 0x92c0fc82d91a65 0x2a0c4778d9b046a) (w 0x26ac39886db0836 0x6520b6c9cf0e56 0x28f20e9c02f0c26 0x7e64248a570252))) (q (q (w 0x7e2161c52107c1 0x1a425582c30836 0x213c0638379108a 0x14e20fcc1d30a5a) (w 0x210c098c1311216 0x2114255883b03f2 0x20f44d580a083f3 0x106c4e7816d0e56)) (q (w 0x213c18f87fb108e 0x12ac0ae88451046 0x213c034852103f2 0x2af441e40a1818e) (w 0x7e62558571046a 0x724132820b03dd 0x25342dd88230ada 0x7e43fc89cf0e62)))) (q (q (q (w 0x208c06380690852 0x273c392897f0836 0x15b20f7c4ab108a 0x29e1d980a71202) (w 0x15b457b8901015d 0x29e05383bd070e 0x29c0c880471079 0x1fec423807d03f2)) (q (w 0x1cc420d8379107e 0x91a023c4ab139e 0x169c027806f0cda 0x25404b8b590756) (w 0x1e9c562828712ae 0x25fc4d581ef008e 0x1c94395894d0cea 0x12ac20d89cf0e62))) (q (q (w 0xf7c422806902ba 0x130c0508823018e 0x6542dd8613005e 0x20f470c87a6808f) (w 0x27942718277050e 0x11c395884b1356 0x1a4255841b139e 0x11e0508823108a)) (q (w 0x212a027c52109bd 0x28fc13a812917d6 0x338c296884300df 0x6443d3804f109e) (w 0x2746ac404f908a 0x159a04bcc9917d6 0x25c425829909c2 0x162c3958c331356))))))) (q (q (q (q (q (q (w 0xa8204bc8430c8e 0x124c04b884f0a42 0x211403484ab0a5a 0x338c04bc047018e) (w 0x12ac264804f0336 0x31c1bf837900d2 0x109446c404f808e 0x1e9c261802f0c26)) (q (w 0x1a4255804f031a 0x1bc3d3404f908a 0x14b404b884f1086 0x12ac0e984c302ea) (w 0x11c42280691092 0x1ff2013c04f004e 0x4c2027c149029a 0x9c41d88450956))) (q (q (w 0x11c2ca81d2804f 0x2112013c0271086 0xa62023c8911692 0x1a66178c7d0462) (w 0x18fa037c4bb0f65 0x279c43a40978286 0x298c4f0409d8152 0x28b409f87148143)) (q (w 0x2740548850814f 0x226c0538862813b 0x1ea41c587b0814f 0x214415188748153) (w 0x2be3f2886b10e2 0x210c41d8dd5109d 0x269c1c240c7908a 0x50e4d38a428263)))) (q (q (q (w 0x5200bc9a7002d 0x269c0084015934e 0x5264d388308023 0x1fda0bac9a71721) (w 0x269c1ba4191934e 0x66e4d38b7a832b 0x25520e9c9a71735 0x269c60641ef934e)) (q (w 0x91e4d38d2c83f3 0xfba0ecc9a703b1 0x269c1fb4287934e 0xb0e4d384388543) (w 0x10aa166c9a718e9 0x269c52b42e5934e 0xc0e4d38bf28603 0x11421a3c9a714ed))) (q (q (w 0x269c4e24375934e 0xe2e4d386f2870b 0x29921cec9a70799 0x269c1c943a3934e) (w 0x8664d382188727 0x58a135c9a704d5 0x269c0c54163934e 0x7f64d381fc8317)) (q (w 0xba061c9a70185 0x185430b85bf04d2 0xebe69288908757 0x2b2a1d9caa1005d) (w 0xd8c13b829d0302 0xeaa14ec8a51142 0x137409243ab80d6 0x14b44788d8d0dfe))))) (q (q (q (q (w 0xeac14e816719c6 0x59e450806b108a 0xeba14ec06b0805 0x1f3a1d5c85918b6) (w 0xeac4ad80e10e6e 0x2164035884511e2 0xeac30a82688757 0x1ac4228167053a)) (q (w 0x37420b3c5bf06ca 0x2843bc899308b6 0x302c20140a195de 0x2902134c86b085e) (w 0xa760768773118a 0x33fc19e81170079 0x167c42c806b10d6 0x185c09141178fda))) (q (q (w 0x15642aa8117108a 0x4c444282b10682 0x15dc0aa816316c6 0x216444883e90ae2) (w 0x107c1f283fb09ea 0x48e127802e822f 0x10ba0aac81906b9 0x76416e41638956)) (q (w 0xbf41788abe83b3 0x185c01588768563 0xdbc10d42f18c2a 0xdb42a1421b86e2) (w 0xdb4205434186de 0xeae4bf837186de 0x15c42e4841b10f5 0x3b408e43af9226)))) (q (q (q (w 0x299c3e483af10ee 0x1b4c142836f06da 0x219441483ab0eae 0x14640ca83748757) (w 0x167c31c81df069a 0xdc437d89d70b0a 0x77e1b9836f056a 0x275c51485bb10f9)) (q (w 0xdc41b9836f0df6 0x16ec0ef887c869b 0x220400983410c2a 0xbc432441df869a) (w 0xeac0ef834105e3 0xa0c679887c83bf 0x275c10d88790186 0xdb420586fb1306))) (q (q (w 0x1854429837306de 0xd04174882903be 0x21dc30b834083bf 0x1b40bc41df83be) (w 0xd042df82f082f3 0x14540c841df83be 0xbc615b848e8437 0x2120cac195085d)) (q (w 0x50c2764085850a 0x66c1eb814387a2 0x1c021a0cb870602 0xdbc1b6840b010a) (w 0x77c41f806b10ca 0xdbc1b6811c810b 0x22fa042c08501b6 0x21ec1b7836d0e02)))))) (q (q (q (q (q (w 0xd363868188823b 0x21441481df107e 0x822042c11d11c2 0x20f208ec6150056) (w 0x61a08ec11d0406 0x3746a0413d827a 0x4f43cc81df810a 0xdb62bc84768413)) (q (w 0x26e04f809b1519 0x841d080531bfd 0x259c1de8a3d0162 0x27e042841b164a) (w 0xdbe3e780e115a5 0x61a1b8c02b0a5d 0x10f409843739192 0xebe2bc846e8757))) (q (q (w 0x15b21dac64712e5 0x15e432381db0456 0x79430d83be8457 0x2d541cb832d0226) (w 0x2a32196c2830056 0x211c08443bf8056 0x1e64131819f0562 0x21432286af0dc2)) (q (w 0x2cc6f0810e879b 0x2ce19883331916 0x4c21eac42f0d89 0x2e9c09843e187be) (w 0x178413b8e3087cf 0x185c42281e1001e 0x1dc345801904b6 0x1fb442c812d0a5a)))) (q (q (q (w 0x14e411986e087df 0xfce38081810467 0x1da119c7010465 0xfce1f7852d07e6) (w 0x33f420e8e0d0f51 0x4ec0f3853887eb 0x1fbc3f187db030e 0x14dc1dd850d0a12)) (q (w 0xfbc296807707ea 0x79e04283f311c2 0x193c0f98667007d 0x4ec07580950126) (w 0x61c0c483ed0162 0x1f8c3ed879f0e3e 0x238408184cb0fde 0x79c31383f30cea))) (q (q (w 0x14e425684b10a6e 0x214296807707de 0x1ffc41c811e807f 0x142c0428e0d10b6) (w 0x1dc29c8537007e 0xfcc47083ef0a5a 0x20ea01fc3ef0836 0x2a8470680db1856)) (q (w 0x1cc447080190312 0x24e2968077007e 0x2a8406d8c2b0fc1 0x1cc447080930312) (w 0x14b403b8019007e 0x6247068238807f 0xfc2968077071a 0x25625985388127))))) (q (q (q (q (w 0x79e0358e0f1089 0x79c435829303b9 0x1dc04a8859025a 0xa3c684816483e7) (w 0x30d45ee80910512 0x1b4c342867d067a 0x21aa048c0851186 0x2164096809103ce)) (q (w 0x1064209880f113a 0x1c9403b81f3083a 0x107411940919186 0x1c9447080910f9e) (w 0x1dc01f80931186 0x2543dd40918a5a 0x1c9404887ed19fa 0x14b403b80931186))) (q (q (w 0x6045274091807e 0x1ea43cf812d01c6 0x2443d9806f0f3a 0x1be2968077007e) (w 0x8ba048c61711b1 0x8740b040938326 0x235c4ad8415027a 0x25604288f111b2)) (q (w 0x191c64c89cb1851 0x189410082dc82cb 0x193c20a8b048327 0x1bfc07484070816) (w 0x79e04288f10f32 0x44a0f9c0851039 0xd61968035072e 0x2eb2019c0330811)))) (q (q (q (w 0x18543454201847e 0x8e6296849a845f 0x2a8211fc4c106e9 0x248c59f428992b6) (w 0x3c4251428f89f6 0xe3604289be865b 0x1c7a1ddc0850cad 0x21437343ed810a)) (q (w 0xfce042896087df 0x1a421fac0850dd1 0x21432543f7810a 0xffe0428ac087fb) (w 0x2f6a201c0850a21 0x2145ea4413810a 0x10660428dcc882b 0x872211c0851bad))) (q (q (w 0x2146cf421d810a 0x10a604285a8884b 0x512215c0850ed1 0x21441c4145810a) (w 0x42604281088867 0x7a0afc08502bd 0x21417b401f810a 0x10e6042853c85ef)) (q (w 0x5c208fc085023d 0x2140804171810a 0x2de04280b68203 0x2a17fc08505fd) (w 0x21408d400b810a 0x5de04281768237 0x1620b0c08502c1 0x5743964059810a))))))))) (q (q (q (q (q (q (q (q (w 0x5762968498810b 0xfe2101c06b0405 0xc412143f98c2a 0x2e601580b88063) (w 0x1e9a07ac5bd01e9 0x347c2bd44518cba 0xbc30b894b008a 0x20ec228884e88bf)) (q (w 0x2112228c84b107a 0x20ec3f0884f0546 0x1a412a42a39096 0xc142d980ef073a) (w 0x7841158af91856 0x64296864719ea 0xd361a6801880d3 0x1a244c689ab1129))) (q (q (w 0xc141a6839904ee 0x6445288eb0a3e 0x3b42bd87988733 0x14b4447884f08cf) (w 0x1f6449c8bce88d7 0x14b4447846b0732 0x93c2764399914a 0x10b407080a688d7)) (q (w 0xe5c26184a90fb2 0x2cf2237c84f16aa 0x30143a4802b054a 0x93c045846e88e3) (w 0xac23883970952 0x93c04580a6872f 0xf6c4f8446f885a 0x229420d8a4f0252)))) (q (q (q (w 0xdc23784a10956 0xac006839701b6 0x7940e2400d806a 0xc9402883268057) (w 0x29bc1768ad2806b 0x14630a84cc806f 0x194a176c9ef10e1 0x106c05d432587fa)) (q (w 0x13ec35c88fa864f 0xd4408d8992872f 0x29f429081fc8237 0xb641d3835483fb) (w 0x1c941af8361139e 0x2c840c843518da6 0x15641da43db8532 0x8140ac416582ca))) (q (q (w 0x11be0f08dda82b3 0xc4207ac0f51405 0x784110822d048e 0x56407a422d846e) (w 0xa6403583051856 0x3d6296837103c2 0xc3c6ed869901f5 0x3ee0e0852d06e2)) (q (w 0x1fec42383bb05fd 0x1e6448480df01ba 0x376478895b027a 0x23c44ad8103053e) (w 0x8de08a8dda82b3 0xf8c3c74247861e 0x23c437f840f080e 0xc460298b06853f))))) (q (q (q (q (w 0x37c405889300b2 0x2354392829f139e 0x1e6429688f10dfe 0x11c6478895b030e) (w 0x826478895b0411 0x6940d7816f05d5 0xfbc3b782090346 0xa343ca876705fe)) (q (w 0x12e425b88d50e4a 0x37c47d800a8413 0x177c5dc84350f32 0x152c2a281b31026) (w 0xba43ca87670412 0x273c478895b027a 0x2354392815908e2 0xf6a005c52d06e2))) (q (q (w 0xdc43238bab0e5e 0x140c09541598a5a 0x28f20d9c36d0257 0x1fc2097c41b025e) (w 0x6cc1668229192a 0x55c19883330566 0x25fc20d8a3d0252 0x2ff20abc9cf0e4a)) (q (w 0x15bc5e1834703ca 0x191c14c885f08aa 0xace5b483b68413 0x165c2cd822501e9) (w 0x51c6dc859f007a 0x1a9c1c781b1043e 0x104c08886f10e82 0x82415987ff03be)))) (q (q (q (w 0x36c06f83c1070e 0x6245928409192a 0x14b41b8864708e6 0x106c005806b023a) (w 0x1c944bf894d0db6 0x238409e872b1356 0x4fc09489cf0e62 0x14b41b8812f02ae)) (q (w 0xd4a07ac41b147a 0x57c02c86cf035e 0x16606f84fb09f2 0xe3c1e186e507e5) (w 0x1c944bf8409080e 0xd7414580590a6e 0x62406f810706c2 0x1b6c470813d11f6))) (q (q (w 0x106c3ac84b9096e 0x15d42148a5080b3 0xd42097c2910516 0xd7c2e485c70496) (w 0x230c00286d3025e 0x1b9439e8187071e 0xfcc1fb84fb09a2 0x101c64a828d0a6e)) (q (w 0x1c0439887630812 0x106c25c84b700b2 0x4f40ef8184800b 0x47400280f480b3) (w 0x3d6005847300d6 0xf407c81651075 0x1c9c13b828512b2 0x13ec29b8529040e)))))) (q (q (q (q (q (w 0x106c30a8027109e 0x1d643f0412f8ae2 0x182c5f081310e5e 0x15e40978157968e) (w 0x106c31086250aee 0x2c30a80f5004e 0x18820b2c52d06e2 0x2ec4294415782ae)) (q (w 0x106c0ab884f09f6 0x2a3c31285710aee 0x59408e8157804e 0xdc4005861501ea) (w 0x12e421440f58a5a 0x273c29b8a83096e 0xa1408487310ec6 0x25c6a441658836))) (q (q (w 0x59401e822519ea 0x8ec313857d0b5a 0x3ee0f080fa812f 0x1d8c2048b5d0b91) (w 0xf414281090e02 0x191c04b829901f6 0x3d442182031016 0x14b41b8800b0c2a)) (q (w 0x8d401e40978836 0x12ac24a85711856 0x25c12b8b47166e 0x210c09582030836) (w 0xdc400580f50c2a 0x11dc1b840978a5a 0x6be0e0852d012e 0x106c14281090dc5)))) (q (q (q (w 0x202c01e81af0ae2 0x185407a88430406 0x3ec29683710016 0xdc400586151086) (w 0x8da07dc0f50a5a 0xdc40f08c2b05ba 0x45418741af8a5a 0xcfc142897c822b)) (q (w 0x36aa103c3b710ae 0x4540e4820701b6 0x14b40d7803d0406 0x4540d98256822b) (w 0x210c04b889b01f6 0xdc4005861501ea 0x4436840978a5a 0x560d98017002a))) (q (q (w 0xdf200bc4fb02d5 0x22bc5a381fd0c1a 0x15240d7803d002e 0x25c42382031126) (w 0x14b41b8800b0c2a 0x151c2558430802f 0x1fba07ac0970a92 0x106c09887590e5e)) (q (w 0x189431085770c16 0x5c00a889301ea 0x25c0058615108e 0xe0a005c52d06e2) (w 0x224c00588af09f6 0x14b404b85470a92 0x560d780188017 0xa145c681090e61))))) (q (q (q (q (w 0x14b43e6820309f6 0x2c00a87bd0fa2 0x56200bc1af007a 0x7f429b87bf09ea) (w 0x1d6408487bb0e62 0x14b43e6841b050a 0x4ac00587bd0fa2 0x6bc01e80170fb2)) (q (w 0x5600580150406 0x5e434813f10a1 0x1f0c3e686150d05 0xfd402983ba812f) (w 0xa7c20380e901ca 0x23c437f84570f32 0x1022029c78f11b2 0x236402980f5873e))) (q (q (w 0x256c0c388f10dfe 0x183c0c3405391e2 0x14b400a80531086 0x1e3c47886ff12b6) (w 0x177c2fa895c80a7 0x14b41b881a3034a 0x151c2a48a5081f7 0x1d9c07d8053022b)) (q (w 0x25c46a87950eae 0x14b41b8800b002a 0x25e5d5884a80a7 0xe7c5a38c9317c2) (w 0x115c27d8439109e 0x14dc29c828d09ea 0x1a2446186fd0e4a 0xb5441d40fb908e)))) (q (q (q (w 0xe940c38299027e 0x1d643f0815916c6 0x2a3c07d8b4717c2 0x14c30a8843004e) (w 0x11cc29683710016 0x4bc41e400b802a 0x9c005862502ae 0x5402986151086)) (q (w 0x2e20d852d06e2 0x216402881af1089 0x2c29683711122 0x98c0e48246802b) (w 0x1a243578051108a 0x216400a803d0cc6 0x2c29683711122 0x21ac00a803d050a))) (q (q (w 0x2164028884500d6 0x14b4005889106e2 0x14e1168e0a802b 0x1ac43580150366) (w 0x3ee005852d06e2 0x5407d81bf00a5 0x14e005806b10d6 0x204414c81e5186d)) (q (w 0x364c19983470452 0x191c19882bd0366 0x2c4ce8bc306e2 0x3ee00a81290a5a) (w 0xb7418281c914f5 0x3ec0c386890d5e 0x2ca029c01500a6 0x2b62059c1d703c6))))))) (q (q (q (q (q (q (w 0xa64450856f078e 0x4a432380b3076a 0x256c37f803d030e 0x2244422861511e2) (w 0x242400c87ce8167 0x23c44ad80b304b6 0xdc402988450c2a 0x14e00a800b0a5a)) (q (w 0xb72059c6150e09 0x61c34486af181e 0x1f3c059884501f6 0x2c1b8803d0032) (w 0x14c13b80150a5a 0x8bc42240b3835e 0x14b41b8800b0166 0x814171839c81f7))) (q (q (w 0x244c199833112ba 0x14c00a80fb0252 0x1854478895b015a 0xdc400580b3108a) (w 0x130c5a3400b8a5a 0x14e1c88130802b 0xc02054cb9f0151 0x260c02440ad87a6)) (q (w 0x10ba059cc930df6 0x32435e40fb8986 0x33c22084a30262 0x2412064c00b01e2) (w 0x42437040cf8016 0x143471040f1850a 0xd940c787f106ee 0x130c21788b50836)))) (q (q (q (w 0x212c30a80450016 0x9dc3c9412f80d6 0x23543ab857106c6 0x55e2618625025e) (w 0x222c076812f0f31 0x4be035884b02ae 0x2e820abc4f51445 0x4bc035804515ba)) (q (w 0x1ac382884a82b3 0xc9a0b5c12f0faa 0x2c0b58615049e 0x566035884b02b2) (w 0x14cc4b384ab07a9 0x1ac42580e102b2 0x212c30a812f0faa 0x56444b80dd00d6))) (q (q (w 0x37609787d500d6 0x1e3a097c41b0f9d 0x1f3c00587cb0c26 0xad409784f502b3) (w 0x171c5bc85c082d7 0x18fc2cf88d50eae 0x56427c83ef0e7e 0x12c425687d10f9a)) (q (w 0x4bc3e586130f9e 0x5660b5800b056a 0x5ae3e8829f07d9 0x256c0b584330855) (w 0x56426588f10f1e 0x12b43de87d1025e 0x24e415a86130962 0x4be00587cb0f9e))))) (q (q (q (q (w 0x18820acc00b0a5d 0x1882097c4ab025e 0x2ea43e5416b9b4e 0x1e620c7c00b0f9e) (w 0x1bfc0c785311776 0x1f3c3e5861311e2 0x245c088418f8016 0x2c3e5847d0347)) (q (w 0x4bc03587c7067e 0x2eec381843a835f 0x142429883f303e6 0x1e0c09d813701f2) (w 0x23540f686ff0e16 0x1f1c19f81af11e2 0x1ef43e884ab00d6 0x1f2c3e784b1095a))) (q (q (w 0x63c0ac84cb025e 0x385a07cc7c50016 0x3e40d7c7c31b1e 0x60a07cc00b0f96) (w 0xcc4094814f1622 0x1f3c3e5847d0836 0xafc0058159025e 0x46c58541b3831e)) (q (w 0x2c1988129029e 0x1ac3e381b3057e 0x4bc3e787bd0fa2 0x6bc07c818f02b2) (w 0xba07cc00b0f96 0x46e005807702d6 0x2b6a097c1530605 0xaf4097891d0082)))) (q (q (q (w 0x64c0ac811b1242 0xbc03b89390956 0x5ae00580f90966 0xcc40a881530371) (w 0x6ce2cc818f8402 0x20240ac816b0c4e 0x1dc255811b0326 0x2c07c84b3005e)) (q (w 0x5ae13b83048237 0x2c44280a301f1 0x46c00588850c26 0x63e1ec818e8327) (w 0xfba0dfc19306e1 0x6d42bb82e107c2 0xc6c18c86250c42 0xe6448b8b3e83c7))) (q (q (w 0x364c11d81e3085e 0x12ac035839b10d6 0x12d444e880f0326 0x3e40df80e3095e) (w 0x46c42c800b110a 0x22140718e1683c7 0x2a3c0f141ed8016 0x3e425581ed108a)) (q (w 0x385c42241e38236 0x38c2178d93031e 0xe6c08d888501f2 0x2c0df819303c6) (w 0x3e62558a8f0956 0x1fb208dc33b06bd 0x3e44b341938a3a 0x2c3098885037f)))))) (q (q (q (q (q (w 0x1dc1db802e83c7 0x24840158bac83db 0xbc0958159025e 0x36c0f681c100ee) (w 0xae005861303c6 0x7b401581b302b1 0xbc03b81e301b6 0x2e82015c00b0c26)) (q (w 0x2c442812b81f2 0xae01580a30056 0x394423c81d901fd 0xad40ea84450592) (w 0x2c0178077057e 0x11b447a803c8367 0x72407f83370416 0xafc0ec82dd0616))) (q (q (w 0x63c005802f00ee 0xbc03b81590366 0x36c23c40ff8016 0x2c017807701fe) (w 0x160420f40ff8056 0x2b220c7c00b056a 0x251412e843f04aa 0x86424783e68367)) (q (w 0x112c0eac3d109ca 0x3e45e741d98506 0xcfc0d141e381fe 0x3fc07181e310b2) (w 0xac0c7811d0732 0xf640d640e382b2 0x544273815300c6 0x56407182bf0662)))) (q (q (q (w 0x6fc422402b8056 0x185c32a884481c7 0x386a015c02b01fe 0x2c32385790506) (w 0x3fc01580a2823b 0xa0c0ea80428057 0x38a051c647023a 0x363c017861700d6)) (q (w 0x1e64015806b0016 0xac035800b1b1e 0x37606e88a08057 0x1f2c309812b0f9d) (w 0x1f62071c02b0016 0x38c1b840ff94c2 0xf469487c4823b 0x2794271833f04ee))) (q (q (w 0x1cac36d89ab0222 0x1f6420d89cf0e62 0x6cc0ec87d5031e 0x3e400586470456) (w 0x47407187c70f9e 0x2c3e581af0056 0x385c3e140e38056 0x1ac0058d8f0f96)) (q (w 0xd34015c02b01c6 0x7840e288f112b6 0x38e01580190016 0x2c07cc7af005d) (w 0x184c47886ff011e 0x2112047c00b005e 0x23c44ad808f1542 0x2c071802f0c26))))) (q (q (q (q (w 0x4764658890811f 0x3e600580e301f1 0x184c07c80ed02d1 0x23c00580e3005e) (w 0x2cfc1ac8118811f 0x24c446a86d316ca 0xe2442140e394b2 0x190c07140f99096)) (q (w 0x6840cf82648233 0x441d18c7c8257 0x546518802a8023 0x4600586470021) (w 0x23c0f082550611 0x1f8427e8474831f 0x185c62f88451076 0x4cc02b41a380ee))) (q (q (w 0x15e047849704ce 0x1cbc5b181d30575 0x4ce047802b083e 0x228419f86170141) (w 0x203c44e8845114a 0xcfc05041af90d6 0x60422f88d88143 0x31946308e0e8367)) (q (w 0x185c3f041bf8ae2 0xa8a0e2c4591326 0x1cc200840d0122 0x2d427282c90356) (w 0xc42ac827104de 0xe640e282770486 0x6fc2cf8287013a 0x12ac26381d30c3e)))) (q (q (q (w 0x63c00e839b04ba 0x1dc00c86470382 0x7d4015803f0016 0x42018c159011e) (w 0x14640e940119a56 0xac039c42f083e 0xaac4254091811e 0x1da04ec83b0fc2)) (q (w 0x27400580b59c3e 0x28c18280910732 0x640188011052e 0x564047802b007e) (w 0xb402582428063 0x191c0de81d70536 0xac00c808f0016 0xa7413481ae805b))) (q (q (w 0x640c78845003a 0x23c0fa800b00ee 0xb401887ed10b2 0x12e0ac802b007e) (w 0x28c1828091035d 0x21640258d93052e 0x23c01f802d0062 0x1dc0ac802b0032)) (q (w 0x1f40bf40318016 0x15c0cd81b3031a 0xe6c25584c703a6 0x34c0ac800b003a) (w 0xac00c818f0062 0xae4111403f811e 0x35b446a85710732 0x7412e861f00ae)))))))) (q (q (q (q (q (q (w 0x227442c88450c2e 0x63c01f886b101e 0xac00c808f059e 0x76005807702b2) (w 0xa944d9806109e1 0x16cc0cd82c10356 0x2be428f81ff00d2 0xac00c808f0016)) (q (w 0xa24228403f82b2 0x1dc0c0845f11e2 0xfc09980a30016 0x740088031011e) (w 0x74c50f404b82b2 0xac27a851b0a6e 0x13c2d0841b02f6 0x6340058617008a))) (q (q (w 0x15e0ac807b0056 0x1fec41d80a11095 0x256c550883d108e 0xa5c33d805711e2) (w 0x28c00580770096 0x4cc1cc802b0032 0x44018808f007e 0x6ba025c159003a)) (q (w 0x4cc0258859011e 0x7400880a3007e 0x2c03b8159011e 0x12fc22840118062) (w 0xfa41c384ab0302 0x8ac2bc8935151e 0x440eb802d075e 0x1dc0158019011e)))) (q (q (q (w 0x107455740118016 0xc342738452803b 0xb604781ad0352 0x31ec01680ef08f1) (w 0x6404782bf0e22 0x73a016c1590056 0x743d340319c7e 0x341c017401d8c2e)) (q (w 0x12e005802d007f 0xb4017801d0f31 0xcc202bc0110016 0xa5c0448d73052a) (w 0x191c110878712de 0x5640158019011e 0xe6c5478be080c3 0x12ac4b34069811e))) (q (q (w 0xbc30b806100d2 0x15c3cc800b005a 0x2f7c46c40578022 0x10745b3807b91e2) (w 0x2d9a03ec0ed0f4e 0x1a425581690836 0x15c076807d00c2 0x44005802d005e)) (q (w 0x211430b804a80af 0x44016802f00ae 0x2d9c00e40118016 0x389402587e0803b) (w 0x5e41cc8167003a 0x24c03781810026 0xac00c808f02a2 0x44035802f02b2))))) (q (q (q (q (w 0x127c251400b8016 0x4600580271096 0x6642c8a4510bd 0x1a1449880a50489) (w 0x1da015c70d145a 0x194a016c0ed077e 0x119402d404b843a 0x128c1b380c9055e)) (q (w 0x376a02bc00b031a 0x784182805b8482 0x106c1a885c880c3 0x29e408f869680d3) (w 0x44419d833900d2 0x230c27c89ab0da6 0x28b40c18a4f0d12 0x1be20d813f05d2))) (q (q (w 0x1f617480031bbd 0xeb4105859f03e1 0x23bc19d833904c2 0x26ac35786d30222) (w 0x22614286891186 0x23e20785090a6d 0x1964048c15f0201 0xdaa04ec08f0632)) (q (w 0x236447086ff0956 0x28e00586e111e2 0x2c65681430601 0x46c3ab8068814b) (w 0x2b41d540698da6 0x2b6005814d09da 0x28a064c49d061d 0x1d1459740d3883a)))) (q (q (q (w 0xdc3b9410187d6 0x2354369812d067a 0x46e12c8184806f 0x47e01e82850211) (w 0x338a099c00b064d 0x3a40c441438016 0x161c29d826e829b 0x84423d85a30bea)) (q (w 0x3a407283ba82a3 0x1ffc07841598f32 0x224c329416990b6 0x3c20bcc13f084a) (w 0xd720bdc89d101e 0x13bc00b414b8296 0x2e320bfc00b0252 0x1fb20c6c41b0c1e))) (q (q (w 0x6aa0c7c00b187e 0x18e00580631446 0x1a120d4c3d103dd 0x2bec2c54135826a) (w 0x230c4c1872509ae 0x6ae00584fb0d0a 0x2a320d9cb6319d9 0xddc3ab41bd8016)) (q (w 0xe60058039037f 0xa4c12880d10f61 0x71646a87570b92 0x71430a8ddb0071) (w 0x15c419083870abe 0x18845a3860b0016 0x20c3128e3d00ee 0x2c4a0e2c181037a)))))) (q (q (q (q (q (w 0x22743d981090ec6 0xf455a8c11101e 0x4741b741cf8302 0x338c0e741d391b2) (w 0x2c0e284ab0ae2 0x2534095810883ab 0x14e40d981dc83af 0x73c2a381d70e62)) (q (w 0x6ce0c0803d156a 0x74e013861503a5 0x13040ba8cd70365 0x6ce00581c50956) (w 0x23644ad811d030d 0x151c0eb41d991e2 0x2ad40e7873103bb 0x20c4888539007a))) (q (q (w 0x9c03b81b30532 0x7540ec86150c26 0x20e0c081c50956 0x784615805b1a35) (w 0x2ad40df85c880b7 0x28a0d9c00b0302 0x6cc02d80390c2a 0x122201cc5710302)) (q (w 0x4743d988a5067e 0x16fc0d941bf90b2 0x38f403b85710072 0xe60c08083037e) (w 0x20ea02dc5bb00b5 0x7164278843072e 0x23c44ad86ff06d5 0x41c4d141d58016)))) (q (q (q (w 0x115c0038439136a 0x14e429b83eb074e 0x75c3988763034e 0xf455a81b30a8e) (w 0x69e0c081bf00ee 0x16c0d9c2991221 0x18540e281a700b7 0x38f403b803903aa)) (q (w 0xe60c08083037e 0x18540138061039d 0xe40c084ab03b2 0xf455a81d680c3) (w 0x1842a3857100b6 0x14e430a8731004e 0x6fc01c84ab03b2 0x7ea01cc1810106))) (q (q (w 0x170c02dc66b0e9e 0x1d8c18d83190da6 0x241c08483731186 0x11bc01e8663050a) (w 0x33c6c987cf0476 0x21642bc8571168e 0x18608e889d101e 0x184041c0511089)) (q (w 0x106c42c88910822 0x106c08e868a80c3 0x18603080770c26 0xc6c18c805b0759) (w 0xdcc4d586d3041a 0xa1434488c3120e 0x4743e788fb0822 0x2164407889d1122))))) (q (q (w 0x130c0a1803d0836 0x5ea0d3c06100b7 0x9c615803d0836 0x184c3cc80db01da) (w 0x18603081a700ee 0x69e0058cd70365 0x22420d9c0610c49 0x6ca041c8590106)) (q (w 0x106c331405b80b6 0x256c0d3803d02d2 0x69e03b861311e2 0x106c2fa804710b1) (w 0x184c3ca87670c3a 0x9a023c1a700ee 0x184c0d380471a0e 0x11e030805b00ee)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084112739684938604602),(1,4206339583997645340719),(2,30226724568592529150713881),(3,3874194599633979097127),(5,223),(6,76170259573439080132739186),(7,12281446446),(8,7018293143788341619386722283905078),(9,139102583791803),(10,139102650802329),(11,981890284365807643),(12,104580717310630175957270554),(14,6715263426604070264912),(15,1860211499453505570),(17,579410947868018176104784592943),(18,15532473782929555783687),(19,119309226369078),(20,121510666362994),(21,6752296529638069903419),(22,1058448174664310807),(23,14362787926),(24,421969743123281148477925555645135582461986),(25,7919501382),(26,1414163272303001611),(27,531460494117494813),(28,8043645209530065641537),(29,819738701508124720),(30,1425454),(31,117659958951991),(32,102816619585687),(33,8781708649256550039720),(34,1053959972763656298),(35,9335034388278099451969),(36,1558304301049856059),(37,247604632505755320172889169930),(39,8080493645739030790198),(40,63228025987127),(41,118211728736455),(42,35737886384170),(43,36558191984233866165991624417209360499),(44,15090724731817902161945),(47,1071953480082833547),(49,579424250811919991410277793906),(50,986406528108871734),(52,15200554001638613188642),(53,1581239),(54,16980467826),(55,30408504292603340823090318237015228438),(56,9003033547145962250450),(57,139102919008370),(58,119860928594035),(59,14362820694),(60,1860045473935917103),(61,531478088182792215),(62,6752183933601145643067),(63,139103053766856),(64,53332153073689),(65,981886985562906720),(66,119859249913883),(68,710648613693732414329415131170),(69,1135035763588563019),(70,1504340829712105596),(71,193522435891277),(72,123323420671525002857250841),(73,106114617385105),(74,292184075995918336853507588119),(75,9335043393282223456310),(76,563008783400960048),(77,129205502664768),(78,58488567363354081573105672748999655449),(79,472931293094133794),(80,309520677339363289231285248034),(81,118205419626576),(82,71032509456158425533882522),(83,76170370253875481286361110),(84,856730677555737036707603300368),(85,3407841001077535926276414782881841),(86,8117553798961519894667),(87,76170960576741527582801984),(89,3948013104425280782395),(90,14362820663),(91,20771581023421935362136227850628759586),(92,68312278770055771986509938),(93,999919527893147728),(94,777497074875311477968066723887),(97,8338914727845095194738),(98,8634076146022420242579),(99,76170370253907366989185046),(100,968389931717550246),(101,950359589014364275),(103,118761685704857),(104,531483586009366598),(105,118205419626513),(106,58033051459898631285587993),(107,1053962166015229978),(108,1103506163989913714),(110,15705055338),(113,2535593389066258626798198626639918),(120,531479735973568546),(122,183624415182921),(124,70730204047595803461214262),(125,139102650572914),(127,76167934977398134161473560),(128,111233498901568084691886157),(130,7870515857365382719099762832277538),(132,15975330763532558262306),(135,98968060395688),(136,175934141898812),(137,129205905178738),(138,24696889441),(139,9335106463469088424032),(140,309520677376252273779076980791),(141,37783322480813119646154774),(142,119859250462747),(143,1950154302874460194),(144,534850550383464911527149207686),(145,986404329085616214),(146,22415540298),(147,4746623647144670769423888023158843),(149,20267261987),(151,986391135013634187),(152,14228750536),(153,14698561633),(154,1292601820317581372),(158,19193880587),(160,26391433527318),(161,175),(162,222846737750257574251306500102),(163,202317387866183),(164,1139540462795325640),(165,4612208495362153349176),(166,19193585671),(168,940943844211168035737010921517),(170,1012731670813146649329471389730),(171,8634076146023963648093),(172,1842037122471837706),(173,981886985562406939),(174,986407080079573106),(175,15052993577442018426905),(176,14315123814493904920648),(177,16979476569),(178,2515281264367860084663584049872921),(179,128655813894240),(180,837734406239502383),(181,12282355761),(182,2515266408180362254002034122702876),(183,193522435891291),(184,224307083640913),(185,15167987758),(186,14564384972),(187,309520677081077324461300375586),(188,539759690702924679678257225734),(189,64877629022255),(190,202317387800593),(191,8117477225122530590747),(192,1179729),(193,436899746758737942),(197,995415928601813106),(198,1585450693786558491),(199,9335038905074483724316),(200,139102986535112),(201,1139532216457232412),(202,139102919516274),(204,6510166038),(205,121510733349021),(206,7932789071164753059932),(209,8043744288724418265207),(212,76473229060259466683457736),(213,86748360332910008484978714),(214,124804368777350),(215,623992509044648556471134117947),(216,202334299201581),(218,14905419600110310195234),(219,1017933926738837618),(220,95117554827398),(221,972894631594877042),(222,235),(225,4503239691820998979420370822946858),(227,23757471843),(232,1324087979945549830),(233,539807448217148427611482554448),(235,1950113618595282991),(238,1950116367374352431),(239,1841990940970115082),(243,292183168895648676922999848970),(244,58829979648026),(252,9335052420824927109274),(265,106114483200145),(268,129207180558450),(269,1139531116543836360),(271,10994736881380184383498),(281,1945748559580815440),(282,3837359664879322538031),(284,8634062633022300176498),(286,64875548573743),(287,8080642294766592663666),(290,11585118278275161350194),(292,981902378725490711),(294,563003285842878523),(295,120410953375858),(299,981883686357368922),(300,86745039779332164417937434),(303,5111746634092432917145506055413807),(309,968389382297419890),(313,986407080080064710),(314,563008783803703313),(319,68726658129949),(321,15772442738),(327,37782510941179012280967224),(330,842271545871089778),(332,15705333875),(335,7919640653),(336,986406526230118514),(337,76170960549717730795323446),(340,114861530536291476634951772),(344,292764215570391063),(346,16980549746),(347,120410819158130),(351,102816619585650),(353,16979828850),(354,837769598330101906),(355,28790562913),(356,120410684416114),(357,118211661160562),(360,134704335839346),(361,118210050842771),(365,238056548728879),(366,12550856870),(367,11585037196439035723823),(368,16443416690),(370,6715425585332478730355),(371,963875881360449600),(374,8633941019883402027051),(376,124259512524914),(379,35667001320212717627637794),(385,842273746907775115),(387,68727396376605),(392,183624951619595),(398,535964093476372527),(400,67103426741923787801411699),(401,4612167954171158822938),(402,247603725516224686323537100806),(404,981884784526180375),(406,8191327264458147045523),(410,4612167956920005042223),(416,71032583243134717486383254),(420,118759538204838),(426,3874140545991747928098),(427,124259244089458),(429,129207046316146),(435,8191336272207493537907),(436,986407080079966322),(437,12323713192791696400464),(441,35737886392346),(442,8080646800016024371314),(448,129758143275051),(450,139104597270728),(453,8043622688235273388188),(454,264949393471234821048244518918),(455,1468220762355195910),(457,8191322759208849825927),(458,6369280797389296321101713841291323),(459,563003285842821179),(461,14496997490),(465,98967590600871),(470,111225160157999574620143650),(472,130857051955366),(473,157244525559863),(476,986407080079450226),(478,6510280774),(479,15772344434),(484,202866405605456),(485,124257364779122),(486,819720007729938479),(487,12175328519691929477130),(494,102816619479154),(498,16980476018),(500,16980443250),(505,1747451636638908488),(506,1837523629186318408),(507,1769969634775760968),(508,4243233054552609906714),(510,1751918947952836614),(511,4317051569790144544820),(513,247617025508246573941046968348),(521,1824007879146037254),(522,1842004685469474822),(524,14942425704640249831496),(527,16980344946),(528,76473561092578515802923055),(529,15053106169082507141192),(531,14429905031),(535,16980312178),(536,59380608016472),(539,12470404365078758055954),(540,30226429398166602210934808),(543,124257096343666),(545,8338910223695174844530),(548,842273197957398643),(550,1017933924591100018),(551,990912328974811250),(553,842273747041992818),(554,15168102569),(558,120409074098323),(561,1103501769634365555),(563,9298122883533751640119),(564,16980459701),(565,8191345281056015335538),(567,837770148085882995),(572,102816619348082),(575,1957934),(578,981904029939548275),(582,986406526162886770),(594,837769593967280186),(614,7919591483),(615,100953939833756496760979510),(617,129758144315435),(620,237501021814832),(625,13577366647032892629039),(640,517946396431958042),(660,57181114957872),(665,53332488413209),(681,1504267153238089755),(698,197919140020264),(701,1135024766056366199),(709,1585335794821455960),(713,1053964373293752467),(731,4612167956918193053743),(732,9298230999063343480966),(738,1058470171944280203),(750,517946946456313882),(766,986407080079843475),(775,1504253408939999259),(780,1751965683640090678),(797,23624220769),(812,15089887040847405711394),(814,4612167947572344217617),(816,3547451),(817,157244793290811),(820,990912328974688403),(827,3449113),(829,96768768483463),(837,966682),(838,3547287),(841,539769061058762446553242501160),(842,1765476482522202166),(843,1837534076560130102),(845,3186983),(847,3350823),(848,1058473470210654343),(849,3219755),(852,4612167954169413885981),(855,3481903),(857,65425304379439),(861,3547447),(864,16980213913),(865,3383611),(877,3547457),(880,3539062),(885,3219811),(887,3318087),(890,3187019),(894,3481935),(895,3514703),(897,3187027),(902,12282355735),(903,58830046847005),(908,3514715),(916,819738705199775883),(932,124259243778183),(940,53332421509149),(947,3449203),(954,1053945129088696492),(956,64875548606520),(957,13651694112460170485810),(959,486432744583692336),(964,1818670),(967,64877696352336),(968,563014831117656144),(970,3440758),(972,966678),(977,5369315354),(983,7718232086),(1006,4966629402),(1007,1657393389530579041),(1020,22415990864),(1022,819735405792378934),(1026,864771402066083904),(1030,981864992377716826),(1032,80273610948704),(1117,13429788191944845393964),(1119,183624952004678),(1121,3383583),(1127,3383599),(1129,2891798),(1130,3383414),(1132,64877696319568),(1135,563014831788851280),(1136,3547423),(1142,4612167947571941474351),(1144,3506294),(1146,25841342136342),(1149,19193880635),(1150,1360145915297792047),(1153,12953264273),(1155,26391433527322),(1156,19193585689),(1158,2629947),(1159,4611978784842518511658),(1160,127558516924591),(1161,15571017881),(1165,1630371791766306907),(1167,3514721),(1172,707150362641645626),(1173,3383643),(1174,2892123),(1176,3416379),(1179,1134987379708313724),(1183,35737886384166),(1184,100615112966278),(1188,106114214764689),(1189,963875885588340800),(1190,3547439),(1196,3416445),(1197,3514655),(1198,16376324249),(1202,106115422896301),(1203,6510280726),(1206,864774697849118784),(1214,292766964349526054),(1215,3383631),(1220,19260899398),(1221,65427452125264),(1222,127556637876399),(1223,139104597393589),(1227,35737886392342),(1230,119857237196827),(1231,864770296446795802),(1237,3481969),(1238,138553096110173),(1239,3383659),(1245,16040788135),(1246,1071985919098724522),(1248,1360145915297783846),(1249,292766964349526058),(1255,23623114840),(1258,8781668110813193617559),(1259,3416427),(1264,1711436585058926652),(1266,1657393389530382384),(1272,1135026965348057115),(1273,14496473193),(1274,1769577),(1285,4612154436773462106160),(1288,999919527894032538),(1300,1630371791766306890),(1302,157236270161942),(1304,12953297049),(1317,9335124487216131956941),(1319,436897547735482390),(1320,202317388120161),(1338,37782510941179012280967216),(1340,15089887047994768236578),(1342,16980345013),(1347,190771777732688),(1348,157236001693722),(1350,1925342),(1351,1769641),(1360,19193847863),(1362,8191340772507713495179),(1366,1071986469458690123),(1372,122060220588185),(1375,64875548573744),(1385,7919058966),(1399,563014832392855612),(1400,1657393389530579024),(1401,16980312277),(1402,999920078253801499),(1407,468418346074177583),(1411,22415155274),(1415,486442090432528431),(1418,1711436585663029340),(1419,999917878961135687),(1422,1558361475721682970),(1423,11437499272096421175334),(1424,130857052070089),(1427,3874140543242431954978),(1435,16980443317),(1438,999917328870596743),(1439,1441220604597854264),(1443,16980312245),(1450,999917878961684615),(1457,139103053611165),(1459,535981687810162711),(1463,999920078253408331),(1473,139102986543277),(1475,122060220735638),(1478,23623114844),(1481,999917878961954951),(1482,128651249950816),(1488,7919640664),(1491,1769673),(1493,139103993299117),(1495,1414199006430904349),(1496,1581105),(1497,972846246170206300),(1502,22415155270),(1508,19194372122),(1510,864791191932821568),(1513,981884781506158646),(1515,14020966716625669070901),(1516,117269494144196338226946082),(1520,819754099772031030),(1521,120409073991837),(1541,8006855301971831169081),(1547,64874407649322),(1548,468418344933253158),(1557,12282355862),(1570,1666396741031313443),(1579,64875548606511),(1580,11585118260682304167978),(1581,64877293428758),(1583,981902378725728346),(1603,139103926132907),(1606,9298023790046486437952),(1607,837755298839748666),(1610,183625623232592),(1616,67103352950441142543122578),(1620,999919527894007901),(1622,8670969634721742692491),(1627,1558304301117038618),(1629,1139544861982810317),(1630,13355929156955920621615),(1631,15168037033),(1643,15772401839),(1646,100613233180719),(1647,102816619380883),(1649,1818799),(1652,8191345281055344517259),(1667,7919558711),(1680,1414215499172503602),(1681,118209782366361),(1685,124806650757288),(1697,8191345281055143190685),(1718,138554169466976),(1734,119853948862539),(1735,117659959230487),(1737,98967590600800),(1739,409860004905345066),(1740,6510313494),(1742,1441187618913443865),(1756,166030618255402),(1758,21542690875),(1770,4612122917624391098390),(1773,837770148085809267),(1777,1657518184167383113),(1795,563014831788802090),(1797,11677474865),(1798,19193618461),(1803,5838921750),(1807,712759),(1822,63228428869712),(1845,7919640663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570532 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ffc3e2800502d9 0x2bcc190405b90b6 0x1a2437e8409070e 0x189c3ac805b11f6) (w 0x16e00580cf08e6 0x59408382150281 0x8ec11a8aff050a 0x202c44982570f9a)) (q (w 0x2a3c313805b10ae 0x16e4fa80cf168e 0x16b41e084d31b2d 0x364c06b87a3050a) (w 0x16c42c8891023a 0x2a3c5a3846f007a 0xa140ee823480b7 0x18625585390e62))) (q (q (w 0xa146cb85ab0701 0x4740ba80d70f46 0xf403088591122 0x1da02dc05b0286) (w 0x1dc309817b1c7a 0x16e005805b0f12 0x36c07080570f89 0x13d4647860f030a)) (q (w 0x23c43c7895b0dfe 0x35e42b883b0c2a 0x115c390829f0a25 0x23643c78159020f) (w 0x4ec09f86151016 0x25a042c08502b6 0x1e8c3f083c716c6 0x5417280978eb2)))) (q (q (q (w 0x11cc30a80050f86 0x235200ac4cd0af2 0x45442387570c2a 0x155c55684da82cb) (w 0x128c2538011085a 0x1c9406d859f1256 0x14e452784310c2a 0x15c42df801511b2)) (q (w 0xca2008c00b02ca 0x1fac27a80db00ae 0x185401b878f0f32 0x35c04280111086) (w 0x2c1b3805b0c4e 0x4601c80470c4a 0x185442180231075 0xf41428a8d079a))) (q (q (w 0x11c02d80830022 0x130c0e940118016 0x11c02d80110956 0x20ec0c68a888023) (w 0x1334421401590ae 0x2a2201cc6130047 0x1c9400a8039010a 0x23c437f895b11aa)) (q (w 0x4403b80830c26 0x46313804700b6 0x229419f8dbd0221 0x172200ac8591122) (w 0xa441b0403982d6 0xe9c1aa8b27008f 0x4441a787ff0072 0xe62b8803880af))))) (q (q (q (q (w 0xe44c683870779 0x25645eb811f00ae 0x1cac39386db1356 0x218c27d85370e62) (w 0xe642d87ff10ae 0x1f6202bc70d149d 0x15c2558005019e 0x4fc239802b115e)) (q (w 0x230c40f8068800b 0xf414288fb14ea 0x77c0c44005800a 0x2f2461540578276) (w 0x33c3e6815f00ae 0x15e25588931016 0x102450583a10845 0x15c01e8285003e))) (q (q (w 0x247c29c8537011e 0x1b4c36c88c312fe 0x224c44d833f0222 0x1601c80051016) (w 0x4443c8833f10ad 0x235434586d313e2 0x106c00280770c26 0x18543c84005802a)) (q (w 0x7e42b88631076 0xe644d8051109d 0x1c94251892b1639 0x1dc29b80db004e) (w 0x93427d8dd50bba 0x5e202bc00b027e 0xa2c074805b8626 0xbdc3cc87790522)))) (q (q (q (w 0x202c42186150bba 0x59401c833f00ae 0x14041841b003e 0x22445040058022) (w 0x203c44888fb0006 0x10ba00fc2e910b2 0x7c01cc41b00c2 0x45a00fc143007a)) (q (w 0xa420f405780da 0x20e41d80b500c3 0x1c94240897f099d 0x236429c8a4f0c2e) (w 0x18403b842f0956 0x1e62041c083027e 0x184042cc5f0492 0x1b402b841b0106))) (q (q (w 0x15c4488401f803e 0x36e41418529007a 0xd3c10f885f14f2 0x44409e891b17ae) (w 0x253447089af12b2 0x1c9439381c70db6 0x14dc37586a30e62 0x13ec00086950d2e)) (q (w 0x216c3ff88630f22 0x12e40b0405785d2 0x293c0c187d9115e 0x4fc06d80f71baa) (w 0x1f41cb88b480c3 0x1a2c30c8061077e 0x186239813f05d2 0xae0158e0b14e9)))))) (q (q (q (q (q (w 0x1840378b6700ed 0xac457881f0d16 0xfda015c057027e 0x8cc34a405781ea) (w 0x14dc047850500ae 0x25fc46a891f0a72 0x44436986d90db6 0x215c449889b067e)) (q (w 0xba400a841b0056 0x11a00ac005003e 0x6c4082402b862a 0x104c1fe873f036a) (w 0x60a023c13917ae 0x5340238019005a 0x26ac4ac813d0056 0x1c9c36d88e11256))) (q (q (w 0x14dc39887250e56 0x1ffc431883b09f6 0xefc425401990b6 0x93427d832300ee) (w 0x11e09f884f067e 0x1e4414782f51ba9 0x26f4118893680c3 0xd5c05c81310596)) (q (w 0x1be2df828306b6 0x22c0538b170809 0x1bf401e800d00de 0x316c34484ab0d66) (w 0x18409f8a2d149e 0xe1c059400d8016 0x130c25184a7085a 0xb407088b50fb2)))) (q (q (q (w 0x2c030800d01b6 0x342338076801b 0x106c00c804700c2 0x943ad400d803e) (w 0x5e41cf83a91bc6 0x367418982f30872 0xfd200cc33f167e 0x26ac0a68de3082a)) (q (w 0x6436986d71186 0x53402d40198a72 0x1cc436d88e1167e 0x1424282811b0032) (w 0x1dfc148828b024e 0x1e641df88970b42 0x215c19f88931016 0x157c30e401988e6))) (q (q (w 0x17d4105808704da 0x9dc0a5890f101a 0x1ec417a82fb0596 0x128c253877f007a) (w 0x16dc32e80a116aa 0xca444b84c30b42 0x202c00c80db005a 0x215c19f88431126)) (q (w 0x3444d80850016 0x54002801f0836 0x28b412c8c5a801b 0x2cfc48682448033) (w 0x228405082f505f6 0x22944228019005a 0x203c44e8891023a 0x7c00a800d10b2))))) (q (q (q (q (w 0x2c66b4005800a 0x237c4f98aee801b 0x23841b54015867e 0x2c392897f0e62) (w 0x7e0f286a08033 0xf4142810909b1 0x2c3ff885b19c6 0x16ac65d40258836)) (q (w 0x34aa023c1750c36 0x1fc0238b471756 0xc3a023c5770af2 0xa1460c81c913aa) (w 0x16e0058ce3007a 0xc3c24883491bb5 0x106c05d805b0aba 0x6f414c80050ae2))) (q (q (w 0x2c324405b8016 0x1be260862480c3 0xe8a03ec5650191 0x18403e856b1706) (w 0x1fc0c8841b0176 0x115402d8b3700de 0x2c00281bd0532 0x22bc0eb876280fb)) (q (w 0x20e1428a0b0b92 0x20c042c1430079 0x2ea043c5710836 0x2c0f0898d0192) (w 0x115c37a83f28113 0x14dc1cf83e3079e 0x13420484070a72 0x75c2dc87010e62)))) (q (q (q (w 0x20c0998547088e 0x106c044803d050a 0x942658087003e 0x142dd857d00fa) (w 0x1c0434684a2810f 0x106c1de84090956 0x1cc431d40898016 0xa14041854703ae)) (q (w 0xa64488803d0836 0x9403e808700b6 0x1dc3098e6a80b7 0x4ca02dc05b00fb) (w 0xdec11f4087849e 0xadc0dd408b86f2 0x79408983b10262 0xf5c10c842f0b72))) (q (q (w 0x113421f804307a2 0x10e2dd828308aa 0x12ac15a807f0841 0x29e0a1803d085e) (w 0x29e053857707d1 0x151c0eb87310465 0xf420d82850106 0x21c05380770286)) (q (w 0x96002802500b6 0x64c2238cad1021 0x4a4096818f0fda 0xf7c45d405b8016) (w 0x19641d681750ea6 0x83418c831b0c4a 0x7c02d890706e6 0x75c3b18627101e))))))) (q (q (q (q (q (q (w 0x338c01e889d050a 0x52200fc00b0afa 0x11c2e18a4b0b3e 0x16ec00f85710aee) (w 0x227414281d70ec6 0x7e0058ce3007a 0x4ec09b80df0649 0x50418c831b0676)) (q (w 0x85402a89c3120e 0xa143e7801f1142 0x203c671803d1572 0x5c200fc00b113a) (w 0x17e457885c314f2 0x244431885710bee 0x3445082991ada 0x1b544ac889d101e))) (q (q (w 0xcfc08886d71356 0x2164002801f114a 0xd04450400d804a 0x23f406d81290fda) (w 0xa140c481871c1a 0x230c467800d007a 0x229419f81110da6 0x9442c8005003e)) (q (w 0x3c43c4400d8016 0x3403b8613003f 0x2c012889d101e 0xfa42bb8384801b) (w 0xb5c5d74047856a 0x105c20883ff0806 0x17c408405588b6 0x16e2df81e10cf6)))) (q (q (q (w 0x9dc02d84e30079 0xe54164805513ca 0x5f427a85f50f66 0x25644d589e10c62) (w 0x1b4c36a86d70d86 0x22946b6833f0222 0x132c02188a1008e 0x34005889d10b2)) (q (w 0x22d2006c005004a 0x212012c8a701c6 0x3441d861502d2 0x11e57981308087) (w 0x1560058a8d0531 0x16ec5258b21008d 0x2d1c5c182e4808f 0x32fc590807f0322))) (q (q (w 0x185401380550b7e 0xa1403c806880b7 0x11c425805b007a 0x18543fd802700aa) (w 0x211c3fd801e808f 0x1c200fc00b008e 0x6a40ba405b8016 0x17d4216805b0982)) (q (w 0x14ec14c85df0bc6 0x10540c3405f8016 0x1a6478895b029a 0x1c0c00484371889) (w 0x144c38e872100d2 0xf7c5d08b8d08ae 0x16fc590807f0322 0x1c9423986270996))))) (q (q (q (q (w 0xab402f803711aa 0xf32004c7950ece 0x2401e805f850a 0x340218047003e) (w 0x41a004c07d000a 0x1c945d08b8d00d2 0x1a00fc03711aa 0x16945c683a70a0a)) (q (w 0x2c3c00c809f12fa 0xcfc2398083050a 0x16e42238132800f 0x111c3fe40438b8a) (w 0x66c02780ad09da 0x2c843a480430546 0x1c01e85bf00aa 0x1fec013884f0836))) (q (q (w 0x3400480051076 0x36c5aa40078016 0x294094892915a6 0x2e343f184f5174e) (w 0x218c25283070956 0xa6446a87250996 0x32a2023c00b0c2a 0x12ac0ba853507a2)) (q (w 0x178c2fa842d00b6 0x235439282ad0bbe 0x14ec30a87950ece 0x11e023800b0532) (w 0x217c46f83a70ae9 0x1d2402b873d0086 0x2e3401e85050b7e 0x106c0b4808f0056)))) (q (q (q (w 0x1b4c42d8863094a 0x23c437f88d50e4a 0x140068009008e 0x7a015c0070c2a) (w 0x15f40b28119103e 0x92021c6150996 0x1854078801f002a 0x207a00ac1650836)) (q (w 0x6840d288171c0e 0x7c2558014803f 0x132c01580431742 0x3400480070c2a) (w 0x6b2003c07d000a 0x4a4060818302ae 0x188c17083751422 0x5741b480db0aae))) (q (q (w 0xee40058283049e 0x28443308d20802b 0x52c1ba878d05de 0x188c2fa82e10c62) (w 0xcfc12783690aae 0x21c002402b8016 0x262c03b4043800e 0x11e03b8e6b0836)) (q (w 0xe7c34940438086 0x54429c853708ae 0xb146c68c95078a 0x101c1c384a10596) (w 0x472027c00b0812 0x72c027832b0836 0x8544e08c5905f2 0x1bf4392808d01ba)))))) (q (q (q (q (q (w 0x24c44eb89590d5e 0x62434286891186 0xe6c0358ce3007a 0x5e2027c3bf0016) (w 0xcac16f8c59068a 0xbe40e681cb011a 0x23d449886fd033e 0x62410a86850d12)) (q (w 0xf44b3816680ab 0x12ac1df80dd00aa 0x2ef4331404f809e 0x2704358895b0dfe) (w 0x36c25383870f12 0x273a02ac00b01ba 0x4fc27d8cb7125a 0x130c19487cf0fb2))) (q (q (w 0x37403580550956 0x13c01680e105fa 0x162a027c029083e 0x3745d984ab11a6) (w 0x107c431885709f6 0x2c54688590052 0x3740ce87c480ab 0x13ec02a802d01c2)) (q (w 0x107c42c885710c6 0x155c06c40558052 0x1894090895d0426 0xca412b80d30152) (w 0x129c21680491122 0xe6c54784a316aa 0x2e1c478871900d6 0x1f3a024c00b01b6)))) (q (q (q (w 0x12ac261832901fe 0xb407080dd0092 0x107c02a804f0f32 0xb605a806b0052) (w 0x126422841b018d 0x338c42580030079 0x20ec421804900da 0x1f0a024c00b00d6)) (q (w 0xf402c87a70126 0x213c00181ab04ea 0xefc34b841f1096 0x56c42184730052) (w 0xe03587fb1076 0x68c12682c3109d 0x210c422800300ee 0x12406d806b1076))) (q (q (w 0x210c41d84cd005a 0x129a001c06b005a 0xb620d84c30ff2 0x1ac02888910652) (w 0x185406d88f10dfe 0x1e6407680770016 0x1d2024c0030c2a 0x128c5aa8121017e)) (q (w 0x1f142558b87151e 0x3b4070809500ee 0x216442b879901b6 0x1854024885b0ffe) (w 0x20ea024c00b0006 0x23ea011c06b0046 0x129c1c3841b1312 0x2c03580271086))))) (q (q (q (q (w 0x25c53e8be0809f 0x106c063818309ea 0x1dc1b3804f01b6 0x9c54780230c26) (w 0x2114421815b1076 0x2c03580030092 0x2e3422b85128007 0xf3c0b281771742)) (q (w 0x4ec37b872103ce 0x1a2c14f8e0d082a 0x1fc5b740238256 0x2c1c383910816) (w 0x129c21e80528093 0x128a027c00b0946 0xab4261895d0ef6 0x2c30a88590f9e))) (q (q (w 0x50c011803c80a3 0x235439284cb00d6 0x256c0a686e1129a 0x1f12011c61511e2) (w 0x1dc0288023005a 0x36c07680e501c2 0x1d9c47886ff0006 0x1e6400586150f2a)) (q (w 0x2243e740238c2a 0x57425484c3070e 0x3b40708077049e 0x2c011800301b6) (w 0x22945ca8cbc805b 0xa0c06e813310b2 0x93c06181950a76 0x185c342807713ae)))) (q (q (q (w 0x1ac01687990312 0x8c0018ce3007a 0x2bd40c340238016 0x1c0429b88e109ea) (w 0x1ff41e984090032 0x129c2518387088e 0x106c0358b55009e 0x184c03d402d8016)) (q (w 0xc06d802d00ee 0x1ac422841b004e 0x6c07e40518046 0x111c3768103071e) (w 0xf8c13983f70872 0x10242038387073e 0x14dc29c86fd08ae 0xb40c480190d12))) (q (q (w 0x9c423800308e6 0x8c03588450836 0x1ebc03b402d80a2 0x11a016c051005a) (w 0x8c422802d00ca 0x61a001c06b0006 0x111c19640238622 0x58c5d0402d8016)) (q (w 0x1462b08368808f 0x12a2029c00b094d 0x2c25040558016 0x16600584ee80af) (w 0x128a02dc00b09e5 0x2c50840698016 0x1c60058b3c80db 0x2e4a03ac00b16a9)))))))) (q (q (q (q (q (q (q (w 0x2c55240798016 0x1f600581f880f7 0x33a2041c00b1941 0x2c6a140898016) (w 0x25e00580c48127 0xe4a052c00b0b25 0x2c19040a78016 0x2ce00580ba8153)) (q (w 0x2ae205ac00b0385 0x2c23540b98016 0xf63a4803c8017 0x32da05dc25b0ee9) (w 0x15142ef40bf950e 0x67c01840c18a96 0x2c7c19d833903d6 0x1b8435d8779157e))) (q (q (w 0xab43ca87670182 0x216400180068063 0x16a062c00310a2 0x14042f18129085a) (w 0x18543ca8767055a 0x2384011815880b7 0x31e47886ff0dc2 0xc428804310b1)) (q (w 0x33e1bd821a8193 0x21a2069c4c30059 0xf042c1857f00b6 0xe7c52888bf01a2) (w 0x1bfc46a8757074e 0xfd202dc61511e2 0x115c080805b018e 0x21ac20d89cf171a)))) (q (q (q (w 0x1c94436880308fe 0x23c437f88d50eae 0x21c442882990c2a 0x364a02dc1bd0006) (w 0x2d1c01680ad0372 0x1fc60587cf0fda 0xc0088007006e 0xf418b861505d2)) (q (w 0x1854018847f1642 0x3140de829902e6 0x238417483b300b6 0x12a008c6150dc2) (w 0xcfc3cc828b006a 0x10c40788a5016e 0x30437086610006 0x18543ca8767055a))) (q (q (w 0x6f401283150626 0x16c30a80310022 0x17d405a4011818a 0x21d43f2851d0c7a) (w 0x8541fc812d017a 0x21b443882ad02ee 0x198400188511006 0x6f430a80110dc2)) (q (w 0xc004817a804b 0x2630a8011004a 0xab4060801f01e1 0x31430a87950ece) (w 0x940de80110012 0x16841a783ac8013 0xd3c3ab83ac8023 0x8f462b88d50626))))) (q (q (q (q (w 0x11c435401f850a 0x3842558a4e804b 0x106c07d87c7085e 0x944a58195002e) (w 0x24174800310d6 0xb60018042804b 0xc0028195007d 0xc6012800905d2)) (q (w 0x185c01781950009 0xba400180250062 0xe9c1fa40258012 0x1f7c04780c70a0a) (w 0x21b44018ba1171a 0x1c94435887510e2 0x6f401288d50eae 0x38452740318006))) (q (q (w 0x12ac26181290f8e 0x30c0c580150016 0x2fa00ac00305d2 0x54434801709f6) (w 0xc44a5841b015e 0x6f4438800905d2 0xc435802510ea 0x352016c02d002b)) (q (w 0x5d43e7806d0252 0x30c127802b0986 0x6bc050802f000a 0x22744508d6d114a) (w 0xba4001802d101e 0x6f401280c90012 0xdfc0674005802a 0x5600182ec8013)))) (q (q (q (w 0x2042008c2d90021 0x1c422402584be 0x1e0028003107a 0xc41e80431089) (w 0xc04d4005800a 0xe1c02980768057 0xcc73580db0956 0x12016c7991742)) (q (w 0xc002800d0056 0xc62bb806e8057 0x241c4cf805d0155 0xf4c0cb817f00b2) (w 0x111c00a8805015a 0x4c403f886b0266 0x109c001802b0012 0xb9c01880b908aa))) (q (q (w 0x21ac007841b005a 0xac14c8003000e 0x5c0f48868802b 0xd0c09a40178006) (w 0x77c32c81890bf2 0x57c00c808e806b 0x27c21840378956 0x13401a8036807b)) (q (w 0x2e403c80250f8e 0x9ec01e84ab0bfa 0x21d42d088ed0502 0x262c1738017002a) (w 0x21c420d800f005a 0xc401886d10d6 0x3401580c5000e 0x1da003c003000e)))))) (q (q (q (q (q (w 0xb44c58017010e 0x3443588710836 0x1c002802b0006 0x1604780908007) (w 0xa003c31f0005 0x54c001400d852a 0x560a78002801f 0xa00bc32f0005)) (q (w 0xafc00140258662 0xb611380028057 0xa01ac9650005 0xf2c001403780f6) (w 0x10e1998002807f 0x512023c3dd0005 0xc0c001404b800e 0x1661698002809b))) (q (q (w 0xa02dc0890005 0x114c001405d8126 0x1be1c5800280db 0xa03bc4490005) (w 0x2f8c001407b812e 0x23e66f80028113 0x2048c0a50005 0x19a40014001800e)) (q (w 0x24e16e8002800f 0xa020c0410005 0x1174001409788f2 0x4e00980028137) (w 0xa04fc0bb0005 0x13d402e4003825e 0x1bfc2a940a18782 0x3e442740a591e2)))) (q (q (q (w 0x15ec0008c5e8157 0x185c00e88448003 0x6000802e815b 0x2be4a48213021d) (w 0x70404f82e3131d 0x1cfc0d881b4813f 0xca404a87ce816b 0x1a403e84ab0986)) (q (w 0xa9c06580310182 0xbc094809f004a 0x384076812b030e 0x2534470876701b6) (w 0x21437087950f32 0xac413140258c2a 0x1245e9840a80d3 0x4a40098053070e))) (q (q (w 0x1a2c37f80db107a 0x1fec478879901e2 0x1f82024c085108e 0x14645b188430e1e) (w 0x321c31f813109ea 0x2a3c5f0807704a6 0x184c0178031013e 0x212c01380850092)) (q (w 0x21aa012c1bd004a 0x14c1c380330836 0x1a2019c7c70986 0x2ec460b4049850a) (w 0x12401980430416 0x2a8401781870252 0x36c07088f112b6 0x1854370894d0f32))))) (q (q (q (q (w 0x8c0254033810a 0x1bfc4ad8307014a 0xe34132402391e2 0x13d402e87e08087) (w 0x2c1c5c6850d0782 0x1022024c7310e02 0x23c401186ff0042 0x13d402d40218162)) (q (w 0x13c00c87fd0a6e 0x184c017844700ea 0x6240c380db0042 0x106c099804911c2) (w 0x8642287fb004e 0x106c024c01902dd 0x210c055802f108a 0x6f442780270042))) (q (q (w 0x28a010c0250066 0x76c04940258836 0x21ac7358866804f 0xc03c88048067) (w 0x273c43484ab0136 0x21c43808731192a 0x109c402404b80d6 0x61c094808f009a)) (q (w 0x12e035804b11c2 0x12a026c2e70065 0x21ac20d804d004e 0x26ec049402780d6) (w 0x29a025c9cf0956 0x2403f88111706 0xe2348d930006 0x2a423184610c79)))) (q (q (q (w 0xb400b400980ae 0x1c402a81b90082 0x102c1c38009090a 0x11a46c980031b1a) (w 0x1c04398804b1142 0x18414c803108aa 0x21414282db00b2 0xe0de8021004e)) (q (w 0x221c02581d70e61 0xa1466e8613110a 0x9c03080030013 0xe0428021037a) (w 0x17404480671009 0x13d46468869000e 0x1e400c8b8d02de 0x106c2d0803d0956))) (q (q (w 0x21d4401887110d6 0x1ac2003c47300d6 0x7241318c19058e 0x9e142841b0126) (w 0xa144be8011127d 0xb40e48092805b 0x228445281d70ec6 0xa14013880f113a)) (q (w 0x240304007800e 0x1e0358007009a 0x8f462b87570021 0x1c010400991aa) (w 0xe00181bd010a 0x9e413e809d02a9 0x1e3698725000a 0x77c0e8821704c9))))))) (q (q (q (q (q (q (w 0x10a008c0df0d3e 0x9f45ec869b03a2 0xc641a5835c8043 0x1439886db0042) (w 0x2c406f827d0022 0x1c46181870312 0x1aa2002c007119e 0x36c04b40078a1a)) (q (w 0x21aa008c0030312 0xda4434402192da 0x14e464a83870956 0x9e001841b0812) (w 0x1a2437e81bd10e2 0x20f448488c30e4a 0x84017402d8f8e 0xea016c86b005a))) (q (q (w 0x21400182850072 0xc0ca4031805a 0x10602f80848077 0x19420d80991085) (w 0x1acc425884f108a 0x1040428003050a 0x8e403d87288083 0x6f402040438542)) (q (w 0x272020c031005a 0x504392831b041e 0x62400288c3132e 0x1fec42387c3108a) (w 0x1e642bd80450c2e 0xc4020802f1b1e 0x160168085037a 0x1c9434486fd004d)))) (q (q (q (w 0x219a013c0111186 0x21ac43880270042 0x11a010c005037a 0x21414282630392) (w 0x1a2435780210006 0x138a002c0050022 0xec01440118792 0x140098003083e)) (q (w 0x113c27a82a88027 0x8600187dd0782 0x4342fd81f70169 0x33458a89e10216) (w 0x1bb437783f70a1e 0x6c0108147071e 0x22744528d6d0956 0x20c3f6881107be))) (q (q (w 0x54007826b0266 0x244045824f0252 0x1a144ac806b0086 0x4ac4d586870cee) (w 0x3740c486890d5e 0x4c0de808508e6 0x15d200dc003000a 0x10642e3873f0502)) (q (w 0x45420d87df1bc6 0x1c9434489ab0a66 0x168407081891186 0xfc05780168043) (w 0x9fc29d820b0fda 0x22440928a290b12 0x2342d080211b1a 0x275c00180130036))))) (q (q (q (q (w 0x62434486fd0d0a 0x6f406e80e1010a 0x385c0174017800a 0x384002806b002e) (w 0x5bc04387cc802f 0x11cc01e84ab0032 0x6e20d87bd0006 0x6c01786171cd5)) (q (w 0x16843e7800500d6 0x4c00b87d90faa 0x1244214017837a 0xbc01e80650956) (w 0x1fec001841b0102 0x213c42585a1108a 0x4c03580170f86 0x3662002c005037a))) (q (q (w 0xc0394013991a 0x48c0594017800a 0xc009841b01da 0x62c0054013802e) (w 0xcc005c0150006 0x21ac009800b1296 0x4e00180868017 0x4e0098e1f005d)) (q (w 0x35b445286b3003d 0x5c0098015901e 0x2840cc4013810a 0xfc4295401b9b32) (w 0x6dc0068063006e 0x14246824f01a6 0x2a006c00305e2 0x1f82005c1bd0026)))) (q (q (q (w 0x1e04280070036 0x1c23e841b0021 0x5c142884f0012 0xbc042884b0ff6) (w 0x211441e800300ca 0x1b02003c1bd0016 0x1420f83e507f6 0x6429b40098006)) (q (w 0x2e00284c30836 0x2c01780011799 0x21ac434887509f6 0xc74012400b800e) (w 0x341a008c085050a 0x24008802f0002 0x214004800b002a 0xe2000c007037a))) (q (q (w 0xcd2005c0850006 0x20f4005884f09f6 0x2140de884b1086 0x60038001108a) (w 0x2504105800f00d9 0x36c07981c911ea 0xac002830b0126 0x1e0488003010a)) (q (w 0x3bc221856300c1 0x1418580931a46 0x400180070056 0x1440064001837a) (w 0xc51880610986 0x1e0048001000a 0x2e00289030001 0xbc0c080ad0d15)))))) (q (q (q (w 0x213a006c00100d6 0x39c3fd88450046 0x2b43cc80ed01d6 0x1ac003802f001a) (w 0x2c0c081bd0012 0x267434540078002 0xd2007c9ad0f1e 0x156c037805705a2)) (q (w 0x244c4ae839b151e 0xc0308a310986 0x2672001c0050002 0xc017800d003a) (w 0x1ac0028a31001e 0x60400480070002 0x16 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h56 h61 h64 h79 h92 h94 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2570532 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3986,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1000 82),Z1955,(R u124 Z2992 124)⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,(R u56 Z1189 56),Z2190,Z3458⟩,⟨(R Z564 u79 79),(R Z1363 u31 31),Z2337,Z3688⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1740 98),Z2707,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,(R u56 Z2025 56),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z388,(R Z4136 u112 112),Z388,Z388⟩,Z1225,(R Z2217 u123 123),Z3517⟩,⟨(R Z614 u92 92),Z1453,Z2375,Z3749⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R u56 Z2755 56),Z3898⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R u18 Z1083 18),Z2094,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u65 Z443 65),Z1277,(R u124 Z2257 124),Z3585⟩,⟨Z637,Z1506,(R u115 Z2525 115),Z3800⟩,⟨(R u82 Z910 82),Z1852,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3922⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2148 98),Z3339⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2309,Z3633⟩,⟨Z680,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u115 Z2632 115),Z3831⟩,⟨(R u115 Z961 115),(R u34 Z1906 34),(R Z2935 u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1021 u92 92),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z2998⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1196,(R Z2195 u47 47),Z3464⟩,⟨Z585,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2343,Z3719⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1058,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3194⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,Z1236,(R Z2222 u123 123),Z3525⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R Z2379 u112 112),Z3760⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),Z2778,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1093 18),Z2106,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z450 65),Z1285,(R Z2271 u112 112),Z3595⟩,⟨Z651,Z1512,(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z917,(R u39 Z1867 39),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z244,Z4069,Z244,Z244⟩,Z1161,(R u98 Z2157 98),Z3355⟩,⟨(R u15 Z529 15),Z1341,Z2317,Z3641⟩,⟨(R Z695 u16 16),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R u115 Z2642 115) u123 123),Z3841⟩,⟨Z970,(R u34 Z1918 34),Z2948,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u56 (R u39 Z2014 39) 56),Z3016⟩,⟨⟨Z369,(R Z4124 u112 112),Z369,Z369⟩,(R u56 Z1200 56),Z2200,Z3489⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),Z2351,Z3729⟩,⟨Z817,(R u115 Z1780 115),Z2733,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,Z2228,Z3542⟩,⟨Z624,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2446,Z3764⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2799,Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4050,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),(R Z2115 u97 97),Z3321⟩,⟨Z491,(R u18 Z1290 18),Z2285,Z3613⟩,⟨Z663,Z1516,(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨(R Z941 u51 51),Z1886,Z2915,Z3932⟩⟩,⟨⟨⟨Z275,Z4074,Z275,Z275⟩,(R Z1179 u95 95),(R u98 Z2163 98),Z3395⟩,⟨Z542,Z1349,(R Z2327 u125 125),Z3651⟩,⟨Z704,(R u34 (R u1 Z1668 1) 34),Z2647,Z3849⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4008,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,(R u39 Z2018 39),(R (R Z3042 u51 51) u60 60)⟩,⟨⟨Z380,Z4130,Z380,Z380⟩,Z1213,Z2207,Z3496⟩,⟨Z606,Z1406,Z2363,Z3739⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1794 u97 97) u103 103),(R Z2748 u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z2088,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1267,Z2241,Z3575⟩,⟨(R u15 Z631 15),Z1501,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),(R Z2805 u120 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4056 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1126 u94 94),(R u34 Z2132 34),Z3328⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨(R Z668 u79 79),Z1617,(R u115 Z2624 115),Z3827⟩,⟨Z951,(R (R Z1900 u97 97) u103 103),Z2927,Z3939⟩⟩,⟨⟨⟨Z283,Z4083,Z283,Z283⟩,Z1184,Z2178,Z3445⟩,⟨Z554,Z1356,Z2331,Z3680⟩,⟨(R Z720 u94 94),(R u98 Z1735 98),(R u124 (R u115 Z2682 115) 124),Z3855⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z2972,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3987,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1008 82),(R u39 Z1959 39),(R u124 Z2994 124)⟩,⟨⟨(R Z296 u66 66),Z4114,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1190,(R Z2191 u47 47),Z3460⟩,⟨Z565,(R Z1364 u31 31),Z2339,Z3697⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1742 98),Z2710,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,(R u56 Z2028 56),(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨Z393,(R Z4138 u112 112),Z393,Z393⟩,(R Z1231 u120 120),(R Z2219 u123 123),Z3519⟩,⟨(R Z615 u92 92),Z1455,(R Z2376 u112 112),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2762,Z3899⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u18 Z1087 18),Z2096,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z446 65),Z1280,(R u124 Z2259 124),Z3589⟩,⟨Z638,Z1507,(R Z2539 u97 97),Z3801⟩,⟨(R u82 Z912 82),(R u39 Z1854 39),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 Z2151 98),Z3341⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2311,Z3635⟩,⟨Z681,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u115 Z2633 115),Z3832⟩,⟨(R u115 Z962 115),(R u34 Z1910 34),(R Z2938 u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u124 Z3003 124)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4119,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u56 Z1197 56),(R Z2196 u47 47),Z3465⟩,⟨(R Z587 u16 16),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2344,Z3722⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u39 Z1753 39),(R (R Z2726 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3195⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,Z1247,Z2223,Z3536⟩,⟨(R u15 Z620 15),(R (R Z1473 u31 31) u61 61),(R Z2381 u112 112),Z3761⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z2787,Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2109,Z3317⟩,⟨(R u65 Z452 65),Z1286,Z2276,Z3596⟩,⟨Z652,Z1513,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z922,(R u39 Z1868 39),(R (R u56 Z2885 56) u64 64),Z3929⟩⟩,⟨⟨⟨Z249,(R Z4070 u112 112),Z249,Z249⟩,Z1162,(R u98 Z2158 98),Z3366⟩,⟨(R u15 Z530 15),Z1343,(R Z2323 u125 125),Z3642⟩,⟨Z698,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R u115 Z2644 115) u123 123),Z3843⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2958,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4001,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u39 Z2015 39),(R u63 Z3030 63)⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z4125,(R (R Z375 u7 7) u16 16),(R (R Z375 u7 7) u16 16)⟩,(R u56 Z1202 56),Z2201,Z3491⟩,⟨Z595,Z1395,Z2354,Z3733⟩,⟨Z820,Z1781,Z2736,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2076,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4159,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,Z2230,Z3543⟩,⟨Z626,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨(R u18 Z898 18),(R u98 Z1829 98),(R Z2800 u120 120),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4051,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3323⟩,⟨Z497,(R u18 Z1293 18),Z2294,Z3614⟩,⟨Z664,Z1525,(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨Z948,Z1887,Z2916,Z3933⟩⟩,⟨⟨⟨Z277,Z4076,Z277,Z277⟩,(R Z1180 u95 95),Z2170,Z3397⟩,⟨Z546,Z1350,(R Z2328 u125 125),Z3654⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R u56 Z2666 56),Z3850⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z1044,(R u56 (R u39 Z2019 39) 56),(R u124 Z3111 124)⟩,⟨⟨Z381,Z4132,Z381,Z381⟩,Z1214,Z2209,Z3498⟩,⟨Z609,Z1411,Z2364,Z3741⟩,⟨(R (R Z828 u79 79) u112 112),Z1799,(R Z2750 u125 125),Z3886⟩⟩,⟨⟨⟨Z146,Z4034,Z146,Z146⟩,Z1076,Z2089,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1268,(R Z2247 u60 60),Z3579⟩,⟨(R u15 Z632 15),Z1502,Z2488,Z3793⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R u127 (R u115 Z2843 115) 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u34 Z2134 34),Z3333⟩,⟨Z512,(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R Z670 u79 79),(R (R Z1628 u31 31) u64 64),(R u115 Z2626 115),Z3828⟩,⟨(R u115 Z952 115),(R (R Z1901 u97 97) u103 103),Z2928,Z3941⟩⟩,⟨⟨⟨Z287,(R Z4085 u112 112),Z287,Z287⟩,(R u56 Z1186 56),Z2179,Z3451⟩,⟨Z558,Z1357,Z2332,Z3682⟩,⟨(R Z721 u94 94),(R u98 Z1736 98),(R u124 Z2693 124),Z3857⟩,⟨(R u18 Z986 18),(R u98 Z1948 98),Z2984,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3988,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1009 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨(R Z298 u66 66),(R Z4115 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 Z1191 56),(R Z2192 u47 47),Z3462⟩,⟨Z568,(R Z1367 u31 31),Z2341,Z3703⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R Z113 u7 7),Z4018,(R Z113 u7 7),(R Z113 u7 7)⟩,Z1053,(R u56 Z2031 56),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z400,(R Z4140 u112 112),Z400,Z400⟩,(R Z1234 u120 120),(R Z2220 u123 123),Z3521⟩,⟨(R Z616 u92 92),(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R u56 Z2767 56),Z3900⟩⟩,⟨⟨⟨Z184,(R Z4041 u112 112),Z184,Z184⟩,(R u18 Z1088 18),Z2102,(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨(R u65 Z447 65),Z1282,(R u124 Z2265 124),Z3591⟩,⟨Z643,Z1509,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R u82 Z914 82),(R u39 Z1855 39),(R u56 (R Z2882 u55 55) 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2152 98),Z3343⟩,⟨(R u15 Z524 15),(R u82 Z1334 82),Z2313,Z3637⟩,⟨(R Z692 u16 16),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u115 Z2639 115),Z3835⟩,⟨(R u115 Z963 115),(R u34 Z1911 34),Z2946,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,Z2011,(R u124 Z3004 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4121,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u56 Z1198 56),Z2197,Z3467⟩,⟨(R Z588 u16 16),(R (R Z1391 u92 92) u123 123),Z2345,Z3725⟩,⟨Z814,(R u39 Z1764 39),Z2729,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z2064,Z3197⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,Z1248,Z2224,Z3538⟩,⟨(R u15 Z621 15),Z1490,(R u127 Z2420 127),Z3762⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,Z2788,Z3904⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,(R u18 Z1095 18),(R Z2112 u97 97),Z3318⟩,⟨Z472,Z1287,Z2281,Z3602⟩,⟨Z653,Z1514,(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨Z934,Z1872,Z2912,Z3930⟩⟩,⟨⟨⟨Z261,Z4071,Z261,Z261⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3373⟩,⟨(R u15 Z531 15),Z1344,(R Z2325 u125 125),Z3644⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R (R u115 Z2645 115) u123 123),Z3847⟩,⟨(R u18 Z972 18),(R u34 Z1923 34),(R (R Z2959 u123 123) u125 125),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4003,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R u39 Z2016 39),(R u63 Z3031 63)⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z4126,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1210,Z2203,Z3493⟩,⟨Z598,Z1399,Z2361,Z3735⟩,⟨(R (R Z825 u79 79) u112 112),(R u115 Z1782 115),Z2742,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,Z2232,Z3553⟩,⟨Z628,(R (R Z1498 u94 94) u125 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3767⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R Z2801 u120 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4054,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3325⟩,⟨Z498,(R u18 Z1296 18),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨(R Z666 u79 79),Z1526,(R u115 Z2621 115),Z3823⟩,⟨Z949,Z1888,Z2921,Z3935⟩⟩,⟨⟨⟨Z281,Z4078,Z281,Z281⟩,(R Z1181 u95 95),Z2173,Z3399⟩,⟨Z547,Z1351,Z2329,Z3661⟩,⟨(R Z718 u94 94),(R u34 Z1720 34),(R (R Z2671 u51 51) u60 60),Z3852⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),Z2965,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1046,(R u39 Z2020 39),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z384,(R Z4133 u112 112),Z384,Z384⟩,Z1216,Z2211,Z3500⟩,⟨(R Z612 u92 92),(R Z1418 u60 60),Z2365,Z3742⟩,⟨Z830,(R u34 Z1800 34),(R Z2752 u125 125),Z3895⟩⟩,⟨⟨⟨Z150,Z4035,Z150,Z150⟩,(R u18 Z1077 18),Z2091,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1273,(R u124 Z2252 124),Z3581⟩,⟨(R u15 Z633 15),Z1503,(R Z2511 u51 51),Z3794⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R u127 Z2847 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4058,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,(R u34 Z2137 34),Z3335⟩,⟨(R u15 Z513 15),(R u18 Z1303 18),Z2303,Z3620⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u115 Z2627 115),Z3829⟩,⟨(R u115 Z953 115),(R (R Z1904 u97 97) u103 103),(R Z2933 u61 61),Z3942⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1187,Z2180,Z3452⟩,⟨(R Z559 u79 79),Z1361,Z2333,Z3684⟩,⟨(R Z722 u94 94),(R u98 Z1737 98),Z2700,Z3861⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),(R Z2989 u60 60),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3995,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1012 82),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z2997⟩,⟨⟨Z329,Z4116,Z329,Z329⟩,(R u56 Z1192 56),(R Z2193 u47 47),Z3463⟩,⟨Z575,Z1381,Z2342,Z3716⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1746,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3177⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,Z1235,(R Z2221 u123 123),Z3524⟩,⟨(R Z617 u92 92),(R (R Z1470 u31 31) u61 61),(R Z2378 u112 112),Z3759⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R u56 Z2768 56),Z3901⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u18 Z1089 18),Z2103,(R u127 Z3260 127)⟩,⟨(R u65 Z449 65),Z1283,(R u124 Z2269 124),Z3594⟩,⟨Z650,Z1510,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1866 39),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,(R u98 Z2154 98),Z3352⟩,⟨(R u15 Z525 15),(R (R Z1337 u92 92) u94 94),Z2315,Z3639⟩,⟨(R Z694 u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R u115 Z2641 115) u123 123),Z3837⟩,⟨Z964,(R u34 Z1916 34),Z2947,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u39 Z2013 39),(R u124 Z3007 124)⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,Z1199,Z2198,Z3488⟩,⟨Z592,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2348,Z3726⟩,⟨Z815,(R Z1770 u51 51),Z2730,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,Z2065,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,Z1256,Z2227,Z3540⟩,⟨(R u15 Z622 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3763⟩,⟨(R u18 Z887 18),(R u98 Z1827 98),Z2789,Z3907⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4049,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),(R Z2114 u97 97),Z3319⟩,⟨Z486,Z1288,Z2283,Z3604⟩,⟨Z654,Z1515,(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨(R Z940 u51 51),Z1877,Z2914,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4072,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1177 u95 95),(R u98 Z2161 98),Z3380⟩,⟨Z541,Z1345,(R Z2326 u125 125),Z3649⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R (R u115 Z2646 115) u123 123),Z3848⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u56 (R u39 Z2017 39) 56),(R u63 Z3037 63)⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z4128,(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,Z1211,Z2205,Z3495⟩,⟨Z604,Z1400,Z2362,Z3738⟩,⟨(R (R Z826 u79 79) u112 112),(R u115 Z1792 115),(R Z2747 u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z2086,Z3220⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,Z2236,Z3559⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3773⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),(R Z2802 u120 120),Z3915⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4055,(R Z218 u7 7),(R Z218 u7 7)⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3327⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨(R Z667 u79 79),Z1606,(R u115 Z2623 115),Z3826⟩,⟨(R u115 Z950 115),Z1898,Z2926,Z3937⟩⟩,⟨⟨⟨Z282,Z4081,Z282,Z282⟩,Z1182,Z2174,Z3434⟩,⟨Z548,Z1355,Z2330,Z3670⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R u124 (R u115 Z2681 115) 124),Z3854⟩,⟨(R u18 Z984 18),(R u98 Z1942 98),Z2971,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,(R u56 (R u39 Z2021 39) 56),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z387,(R Z4134 u112 112),Z387,Z387⟩,Z1222,Z2214,Z3506⟩,⟨Z613,Z1447,Z2374,Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2753,Z3896⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4036,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2093,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1274,Z2253,Z3582⟩,⟨(R u15 Z634 15),Z1504,(R Z2512 u51 51),Z3799⟩,⟨(R u82 Z907 82),Z1850,(R u127 (R u115 Z2850 115) 127),Z3921⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3337⟩,⟨(R u15 Z517 15),(R u18 Z1306 18),Z2306,Z3632⟩,⟨Z679,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u115 Z2630 115),Z3830⟩,⟨Z960,Z1905,(R Z2934 u61 61),Z3943⟩⟩,⟨⟨⟨Z289,Z4097,Z289,Z289⟩,Z1188,Z2186,Z3456⟩,⟨(R Z560 u79 79),(R Z1362 u31 31),Z2335,Z3686⟩,⟨(R Z723 u94 94),(R u98 Z1739 98),Z2706,Z3866⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R Z2991 u60 60),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
