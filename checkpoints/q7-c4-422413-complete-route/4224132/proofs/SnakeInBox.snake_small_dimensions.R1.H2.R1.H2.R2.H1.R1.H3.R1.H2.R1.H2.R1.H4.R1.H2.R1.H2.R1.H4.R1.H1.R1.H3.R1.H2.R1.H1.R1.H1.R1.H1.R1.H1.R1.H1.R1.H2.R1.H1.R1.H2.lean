import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101167352135830) (lf 136904835915977) (lf 1982578)) (node (lf 936845489248239752) (lf 12953518256) (lf 13724936103172250435636) (lf 936845489248239752)) (node (lf 120409073868939) (lf 132505178546321) (lf 3178789) (lf 120409073868939)) (node (lf 1450125) (lf 119311441764505) (lf 3457393) (lf 1450125))) (node (node (lf 7305658333200028598407) (lf 105565532897432) (lf 1941613) (lf 7305658333200028598407)) (node (lf 1237015) (lf 1646665) (lf 136905574121688) (lf 1237015)) (node (lf 188431) (lf 120410953375891) (lf 3211577) (lf 188431)) (node (lf 1071953480082866318) (lf 121510733439179) (lf 3416479) (lf 1071953480082866318))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 16040911023) (lf 13624270987)) (node (lf 118209782145159) (lf 14698520779) (lf 139104127525053) (lf 118209782145159)) (node (lf 30239724199943) (lf 16443449557) (lf 3342663) (lf 30239724199943)) (node (lf 12953460881) (lf 121510733389981) (lf 136349643374616) (lf 12953460881))) (node (node (lf 122891) (lf 12953559197) (lf 13651140117479000129586) (lf 122891)) (node (lf 972878684850667668) (lf 15906611405) (lf 3187075) (lf 972878684850667668)) (node (lf 163831125205002) (lf 122609976631447) (lf 3391835) (lf 163831125205002)) (node (lf 102266796662930) (lf 1612345848116297798) (lf 138550948364346) (lf 102266796662930)))) (node (node (node (lf 9799024774) (lf 35737953558581) (lf 136355080093896) (lf 136354877866086)) (node (lf 12013707411) (lf 1745097) (lf 139104933028053) (lf 12013707411)) (node (lf 981886983751221386) (lf 131955422724240) (lf 3309861) (lf 981886983751221386)) (node (lf 1941645) (lf 136903762026649) (lf 3506547) (lf 1941645))) (node (node (lf 109960827576454) (lf 32439015923739) (lf 16175177933) (lf 109960827576454)) (node (lf 5838659603) (lf 14564270279) (lf 8389615731) (lf 5838659603)) (node (lf 237585) (lf 981902380739747986) (lf 3522875) (lf 237585)) (node (lf 35737416622121) (lf 999920078253867210) (lf 3441023) (lf 35737416622121))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 13577380161131920359472) (lf 7453250302387237781643)) (node (lf 1253401) (lf 1679437) (lf 139104060407996) (lf 1253401)) (node (lf 127005875364007) (lf 1761367) (lf 3440975) (lf 127005875364007)) (node (lf 1466419) (lf 1135028616763703500) (lf 102266795671606) (lf 1466419))) (node (node (lf 3154239495) (lf 1581121) (lf 134706483716275) (lf 3154239495)) (node (lf 50031738724379) (lf 5436432399) (lf 3350935) (lf 50031738724379)) (node (lf 12550758539) (lf 999917878962176150) (lf 3318163) (lf 12550758539)) (node (lf 7852204085) (lf 128108608413863) (lf 131954281152576) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 66524279136281) (lf 15906660555) (lf 138554706460786)) (node (lf 12013756563) (lf 6912811079) (lf 2039929) (lf 12013756563)) (node (lf 846763051944411276) (lf 63228026216531) (lf 3457327) (lf 846763051944411276)) (node (lf 25841409253391) (lf 51133398278219) (lf 3252619) (lf 25841409253391))) (node (node (lf 2885804043) (lf 11585104750433446281258) (lf 1941709) (lf 2885804043)) (node (lf 5838921751) (lf 15638077641) (lf 8255332411) (lf 5838921751)) (node (lf 532497) (lf 7852433491) (lf 3522881) (lf 532497)) (node (lf 62125695688721) (lf 1810525) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 10537279629) (lf 68723839311925) (lf 8892402629997261095088) (lf 10537279629)) (node (lf 119307280507029) (lf 7315628109) (lf 1949918) (lf 119307280507029)) (node (lf 126456052433063) (lf 1540279456911376406) (lf 3244369) (lf 126456052433063)) (node (lf 32439284424723) (lf 14967070935) (lf 136351656640566) (lf 32439284424723))) (node (node (lf 79174434898054) (lf 4362543153) (lf 134156727894194) (lf 79174434898054)) (node (lf 6107127819) (lf 183623811121166) (lf 3547567) (lf 6107127819)) (node (lf 12550791339) (lf 1777753) (lf 3309923) (lf 12550791339)) (node (lf 1396146674501828646) (lf 1071983720075411622) (lf 1785946) (lf 1396146674501828646)))) (node (node (node (lf 13355835527) (lf 106115288719513) (lf 130857723248810) (lf 13355835527)) (node (lf 86321931657363) (lf 118210990497927) (lf 13872528070709319761976) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 133605092925651) (lf 3424567) (lf 8117414155484147122316)) (node (lf 1360112928808026126) (lf 12765696388745191374874) (lf 3187075) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 103916399648923) (lf 16175194343) (lf 10403029131)) (node (lf 100615582834823) (lf 1663051) (lf 114852675792889672658419772) (lf 100615582834823)) (node (lf 1368103) (lf 14832804051) (lf 3227973) (lf 1368103)) (node (lf 16174686383) (lf 12839352759550854397980) (lf 100065759117336) (lf 16174686383))) (node (node (lf 3154255887) (lf 139101174472891) (lf 1990771) (lf 3154255887)) (node (lf 119309428007061) (lf 13758980237) (lf 8658034801) (lf 119309428007061)) (node (lf 3825606697) (lf 119311441748119) (lf 3490135) (lf 3825606697)) (node (lf 102816619585683) (lf 23757471843) (lf 126456320278586) (lf 102816619585683))) (node (node (lf 792713258540826760) (lf 106115490054320) (lf 68727597867123) (lf 792713258540826760)) (node (lf 102814874558603) (lf 7583965257) (lf 3473695) (lf 102814874558603)) (node (lf 1548459) (lf 66526426767385) (lf 3539303) (lf 1548459)) (node (lf 101717107957927) (lf 66527500754985) (lf 136354072559706) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 136905372803273) (lf 2031736)) (node (lf 3422740499) (lf 630857) (lf 139104933028083) (lf 3422740499)) (node (lf 981870491076804746) (lf 131955422757064) (lf 3195173) (lf 981870491076804746)) (node (lf 1941681) (lf 136903762043081) (lf 3482023) (lf 1941681))) (node (node (lf 84122371432583) (lf 136352328261814) (lf 68727060930637) (lf 84122371432583)) (node (lf 3691192343) (lf 5436416071) (lf 136905574121656) (lf 3691192343)) (node (lf 1812127759) (lf 133605092909203) (lf 3359035) (lf 1812127759)) (node (lf 1071953480082833550) (lf 122610245066955) (lf 3359103) (lf 1071953480082833550))) (node (node (lf 11476885643) (lf 102816283967642) (lf 13577380161132188991568) (lf 11476885643)) (node (lf 819738705199775878) (lf 13758980235) (lf 139104597410012) (lf 819738705199775878)) (node (lf 56628540203047) (lf 16443482325) (lf 3244363) (lf 56628540203047)) (node (lf 16174817457) (lf 139103053766813) (lf 105563585773596) (lf 16174817457))) (node (node (lf 3154239499) (lf 16980123837) (lf 13651140117478999998514) (lf 3154239499)) (node (lf 972878684850667656) (lf 14832738445) (lf 3227907) (lf 972878684850667656)) (node (lf 12550791339) (lf 122609976533143) (lf 3490139) (lf 12550791339)) (node (lf 133053122240658) (lf 1612345848116297766) (lf 119859653066816) (lf 133053122240658)))) (node (node (node (lf 1105927) (lf 35737953558569) (lf 136355549880520) (lf 138553901154406)) (node (lf 14161191059) (lf 1745101) (lf 136355885498580) (lf 14161191059)) (node (lf 1286173) (lf 1728595) (lf 3326245) (lf 1286173)) (node (lf 1062952877965000844) (lf 136903761928345) (lf 3277173) (lf 1062952877965000844))) (node (node (lf 109961364447366) (lf 67623924949035) (lf 1974509) (lf 109961364447366)) (node (lf 47832446984211) (lf 15638012103) (lf 8389615707) (lf 47832446984211)) (node (lf 532509) (lf 1089988771796639890) (lf 3277117) (lf 532509)) (node (lf 62125695688745) (lf 999920078253867162) (lf 3473791) (lf 62125695688745))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 132507057856689) (lf 86321394720907)) (node (lf 5972893719) (lf 5436448843) (lf 1139544861982818492) (lf 5972893719)) (node (lf 127005338427527) (lf 48934106488855) (lf 3457359) (lf 127005338427527)) (node (lf 32439284441139) (lf 995415378645057692) (lf 105565330604086) (lf 32439284441139))) (node (node (lf 385039) (lf 35738222010417) (lf 134706483585203) (lf 385039)) (node (lf 3959644179) (lf 5033746447) (lf 3449251) (lf 3959644179)) (node (lf 1532075) (lf 972895731106496662) (lf 3514795) (lf 1532075)) (node (lf 7852236853) (lf 1071984270166999238) (lf 136352327729216) (lf 7852236853)))) (node (node (node (lf 13355786375) (lf 66524816023593) (lf 16040878251) (lf 138555109113976)) (node (lf 14161240211) (lf 6912925767) (lf 13872528070710125199448) (lf 14161240211)) (node (lf 990878240020267148) (lf 50033618214931) (lf 3506479) (lf 990878240020267148)) (node (lf 1360113478899417126) (lf 51133398278171) (lf 3375481) (lf 1360113478899417126))) (node (node (lf 5033287691) (lf 11585104750433446281242) (lf 16980517101) (lf 5033287691)) (node (lf 47832446984199) (lf 15638143177) (lf 8255135803) (lf 47832446984199)) (node (lf 4362280977) (lf 6241853525) (lf 3547567) (lf 4362280977)) (node (lf 62126769446953) (lf 68725718605909) (lf 105562780467216) (lf 62126769446953))) (node (node (lf 112710479126669) (lf 11658900734477227950108) (lf 1085498367919390896) (lf 112710479126669)) (node (lf 119307280507017) (lf 14027432139) (lf 8658067577) (lf 119307280507017)) (node (lf 126455515504774) (lf 1540278906820018198) (lf 3342675) (lf 126455515504774)) (node (lf 63225878470707) (lf 14967062742) (lf 105565599039546) (lf 63225878470707))) (node (node (lf 95667176464522) (lf 8657575993) (lf 134156727763122) (lf 95667176464522)) (node (lf 6107389979) (lf 183623408467982) (lf 3383707) (lf 6107389979)) (node (lf 11745452171) (lf 66526426882133) (lf 3424615) (lf 11745452171)) (node (lf 1396146674501828630) (lf 1908841) (lf 126458467762266) (lf 1396146674501828630)))) (node (node (node (lf 11208417415) (lf 136902151184567) (lf 130857723052202) (lf 11208417415)) (node (lf 117108525703317) (lf 127008023044231) (lf 136905641238745) (lf 117108525703317)) (node (lf 990895282651824268) (lf 118211795902611) (lf 3473719) (lf 990895282651824268)) (node (lf 792729753094504590) (lf 12765696388745191309338) (lf 3219847) (lf 792729753094504590))) (node (node (lf 13624254603) (lf 103366643826858) (lf 16175194287) (lf 13624254603)) (node (lf 118207768879239) (lf 6107537483) (lf 114852675792889672658288700) (lf 118207768879239)) (node (lf 30239724216359) (lf 16443416787) (lf 3293509) (lf 30239724216359)) (node (lf 106114751783057) (lf 139103053766869) (lf 105563317338136) (lf 106114751783057))) (node (node (lf 139279) (lf 12685107357) (lf 64329148555347) (lf 139279)) (node (lf 119309428007049) (lf 14832771277) (lf 8658034753) (lf 119309428007049)) (node (lf 7046897705) (lf 122610110881991) (lf 3539287) (lf 7046897705)) (node (lf 133603213631667) (lf 16309346531) (lf 131953878499386) (lf 133603213631667))) (node (node (lf 936828446616682632) (lf 106115490054320) (lf 68727597867093) (lf 936828446616682632)) (node (lf 120407060603019) (lf 7583965201) (lf 3490079) (lf 120407060603019)) (node (lf 1400973) (lf 12691760790363645214744) (lf 3244397) (lf 1400973)) (node (lf 101717107957911) (lf 66528037642313) (lf 138553095848026) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 136355549880550) (lf 2064508)) (node (lf 5570453523) (lf 178126521466952) (lf 136905641320661) (lf 5570453523)) (node (lf 981886983818403986) (lf 114912656949392) (lf 3227941) (lf 981886983818403986)) (node (lf 1548429) (lf 119311441666201) (lf 3391859) (lf 1548429))) (node (node (lf 110511187370119) (lf 136351858475160) (lf 200118633341004) (lf 110511187370119)) (node (lf 47832447000599) (lf 5973352521) (lf 136905573990584) (lf 47832447000599)) (node (lf 157231907782670) (lf 133605361344659) (lf 3391803) (lf 157231907782670)) (node (lf 1071952929991475342) (lf 122610245001371) (lf 3383707) (lf 1071952929991475342))) (node (node (lf 13624369291) (lf 1548349) (lf 13577380161132188991536) (lf 13624369291)) (node (lf 963870386017198226) (lf 14698504331) (lf 139104597409980) (lf 963870386017198226)) (node (lf 56628540137479) (lf 14832803989) (lf 3293515) (lf 56628540137479)) (node (lf 16174686353) (lf 139103053717661) (lf 1277980) (lf 16174686353))) (node (node (lf 3154239495) (lf 139101174472861) (lf 13651140116928103333938) (lf 3154239495)) (node (lf 1269787) (lf 8707854109071898132620) (lf 3293443) (lf 1269787)) (node (lf 11745452171) (lf 999917878962176198) (lf 3539291) (lf 11745452171)) (node (lf 133053390676114) (lf 1612345848116068390) (lf 1572928) (lf 133053390676114)))) (node (node (node (lf 1543626759) (lf 35737953558553) (lf 16040960227) (lf 136355548954736)) (node (lf 12013723795) (lf 14228750536) (lf 138554908754132) (lf 12013723795)) (node (lf 121508719730843) (lf 50033618231379) (lf 3309867) (lf 121508719730843)) (node (lf 1433647) (lf 1117012018828214424) (lf 3309941) (lf 1433647))) (node (node (lf 109961364504713) (lf 67623924949019) (lf 16980484301) (lf 109961364504713)) (node (lf 3691175943) (lf 13490512009) (lf 8389615675) (lf 3691175943)) (node (lf 204817) (lf 1089990970819895442) (lf 3350935) (lf 204817)) (node (lf 35737416622097) (lf 999920078253801626) (lf 3506559) (lf 35737416622097))) (node (node (lf 10537246859) (lf 68723570860085) (lf 1085498367919587536) (lf 10537246859)) (node (lf 84122774184073) (lf 6241755211) (lf 25636634746) (lf 84122774184073)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3490127) (lf 127005875298439)) (node (lf 63225610018867) (lf 1135028616763703452) (lf 1490998) (lf 63225610018867))) (node (node (lf 96216999387275) (lf 4362575929) (lf 133605898215603) (lf 96216999387275)) (node (lf 6107127827) (lf 183623811153990) (lf 3482023) (lf 6107127827)) (node (lf 1400971) (lf 999917878962077846) (lf 3162467) (lf 1400971)) (node (lf 1499191) (lf 1071984270166999206) (lf 138551351017536) (lf 1499191)))) (node (node (node (lf 10134610055) (lf 66524816023577) (lf 15235375275) (lf 10134610055)) (node (lf 14161436819) (lf 12027736550504451858438) (lf 13872528070710125199416) (lf 14161436819)) (node (lf 990895282651873428) (lf 63227757748243) (lf 3522863) (lf 990895282651873428)) (node (lf 1360113478899417102) (lf 50033349713947) (lf 3424633) (lf 1360113478899417102))) (node (node (lf 5033385995) (lf 11585104750433446215706) (lf 16175177933) (lf 5033385995)) (node (lf 100615582834835) (lf 14564270217) (lf 2072701) (lf 100615582834835)) (node (lf 1297071878934036496) (lf 7852466261) (lf 3178821) (lf 1297071878934036496)) (node (lf 12953460911) (lf 68725718605901) (lf 1179664) (lf 12953460911))) (node (node (lf 13758603405) (lf 12953559227) (lf 1085498367650955440) (lf 13758603405)) (node (lf 101715094446217) (lf 14832738507) (lf 8658067569) (lf 101715094446217)) (node (lf 126456052375686) (lf 122610110882003) (lf 3424599) (lf 126456052375686)) (node (lf 63225610002451) (lf 1859683) (lf 119859250413626) (lf 63225610002451))) (node (node (lf 95667176464518) (lf 11806492703664571351088) (lf 133605831098546) (lf 95667176464518)) (node (lf 102814874558611) (lf 1712209) (lf 3408159) (lf 102814874558611)) (node (lf 12550758539) (lf 66526426882121) (lf 3457383) (lf 12550758539)) (node (lf 1396146674501730326) (lf 66528037642343) (lf 131956025983066) (lf 1396146674501730326)))) (node (node (node (lf 13355901063) (lf 136901614297241) (lf 129757540335786) (lf 13355901063)) (node (lf 116558434312338) (lf 117661167575174) (lf 136905641238713) (lf 116558434312338)) (node (lf 221207) (lf 133605361361107) (lf 3506487) (lf 221207)) (node (lf 1071953480082866342) (lf 12765696388194831515674) (lf 3375485) (lf 1071953480082866342))) (node (node (lf 10403045515) (lf 103366643826842) (lf 1958119) (lf 10403045515)) (node (lf 118209782161559) (lf 6107521035) (lf 114852675792889672121417788) (lf 118209782161559)) (node (lf 56628003282983) (lf 14295916693) (lf 3342661) (lf 56628003282983)) (node (lf 132504104607919) (lf 121510733455517) (lf 1245208) (lf 132504104607919))) (node (node (lf 3154255887) (lf 16980091067) (lf 63228563054643) (lf 3154255887)) (node (lf 828746454143238280) (lf 15906513101) (lf 8657969217) (lf 828746454143238280)) (node (lf 1400875) (lf 122610110881943) (lf 3211609) (lf 1400875)) (node (lf 133602945163411) (lf 16242229475) (lf 133053390143546) (lf 133602945163411))) (node (node (lf 936845489248256140) (lf 12953551032) (lf 68727597867061) (lf 936845489248256140)) (node (lf 120409073885339) (lf 12396716465226405969936) (lf 3522847) (lf 120409073885339)) (node (lf 1941675) (lf 12691900403601361141784) (lf 3285391) (lf 1941675)) (node (lf 100617327796375) (lf 136905372803303) (lf 1884262) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 1515577) (lf 131957033582792) (lf 131956831289446)) (node (lf 10403094675) (lf 1679561) (lf 139104664576213) (lf 10403094675)) (node (lf 981886983818403978) (lf 131955422757008) (lf 3260709) (lf 981886983818403978)) (node (lf 1941693) (lf 136903762043033) (lf 3424627) (lf 1941693))) (node (node (lf 110511187435657) (lf 1531963) (lf 16980517101) (lf 110511187435657)) (node (lf 3691175955) (lf 14027399367) (lf 136904768684216) (lf 3691175955)) (node (lf 237593) (lf 1089990970954121427) (lf 3506491) (lf 237593)) (node (lf 1450033) (lf 120410684874907) (lf 3408255) (lf 1450033))) (node (node (lf 13624500363) (lf 35738222026805) (lf 13577380161132188794928) (lf 13624500363)) (node (lf 963870385950048390) (lf 119860459298954) (lf 139104597278908) (lf 963870385950048390)) (node (lf 100617059360903) (lf 16443416725) (lf 3359055) (lf 100617059360903)) (node (lf 132504104607889) (lf 139103053652125) (lf 1425454) (lf 132504104607889))) (node (node (lf 122887) (lf 16980091037) (lf 134706483716307) (lf 122887)) (node (lf 3959660571) (lf 5436432455) (lf 3326211) (lf 3959660571)) (node (lf 1433771) (lf 8191327264458147414166) (lf 3244381) (lf 1433771)) (node (lf 4094107701) (lf 1612345298024710182) (lf 126456722931776) (lf 4094107701)))) (node (node (node (lf 9597689991) (lf 66524816023607) (lf 16040960203) (lf 138554572243056)) (node (lf 14161207443) (lf 1630279) (lf 138555110105300) (lf 14161207443)) (node (lf 121508719730829) (lf 63227757764691) (lf 3440943) (lf 121508719730829)) (node (lf 26941189349415) (lf 1794139) (lf 3342709) (lf 26941189349415))) (node (node (lf 1812062219) (lf 67623924883483) (lf 2072813) (lf 1812062219)) (node (lf 5838659591) (lf 14564335817) (lf 8255332443) (lf 5838659591)) (node (lf 532505) (lf 5973385299) (lf 3375425) (lf 532505)) (node (lf 62126769446959) (lf 999919527894007962) (lf 3539327) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 68723570860061) (lf 1085498367919587504) (lf 112710479093899)) (node (lf 101715094462613) (lf 6241787981) (lf 1958111) (lf 101715094462613)) (node (lf 100067236438150) (lf 1540279456911474710) (lf 3539279) (lf 100067236438150)) (node (lf 63225878454323) (lf 1135028616763637916) (lf 131953610063926) (lf 63225878454323))) (node (node (lf 96216999387271) (lf 4362575921) (lf 134156727894226) (lf 96216999387271)) (node (lf 3959644171) (lf 183623811153934) (lf 3514795) (lf 3959644171)) (node (lf 102816082649227) (lf 999917328870719638) (lf 3260771) (lf 102816082649227)) (node (lf 31339772698647) (lf 1071984270166769830) (lf 1753174) (lf 31339772698647)))) (node (node (node (lf 11208351879) (lf 94298575369917379513745432) (lf 130857723248842) (lf 11208351879)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 13872528070710125068344) (lf 7748434236364146507923)) (node (lf 990895282651873420) (lf 12470512453668838203410) (lf 3309875) (lf 990895282651873420)) (node (lf 1360113478899384334) (lf 12765696388745191374922) (lf 3449251) (lf 1360113478899384334))) (node (node (lf 5033517067) (lf 11585104749883086422042) (lf 1974511) (lf 5033517067)) (node (lf 118207768879251) (lf 15638012041) (lf 68727329366109) (lf 118207768879251)) (node (lf 19596214312) (lf 14564368595) (lf 3195205) (lf 19596214312)) (node (lf 11879702673) (lf 68725718605853) (lf 85772107743256) (lf 11879702673))) (node (node (lf 1171471) (lf 106115557187741) (lf 1085497268139327664) (lf 1171471)) (node (lf 119307280490633) (lf 15906480331) (lf 8658067521) (lf 119307280490633)) (node (lf 3825541159) (lf 119311441748167) (lf 3473751) (lf 3825541159)) (node (lf 11289920815357093109778) (lf 23757373539) (lf 1523770) (lf 11289920815357093109778))) (node (node (lf 95667109314694) (lf 106115557171377) (lf 2007157) (lf 95667109314694)) (node (lf 120407060603027) (lf 7583965261) (lf 3440927) (lf 120407060603027)) (node (lf 1450155) (lf 66526426865689) (lf 3506535) (lf 1450155)) (node (lf 1396146124410372118) (lf 62129454243913) (lf 133055537627226) (lf 1396146124410372118)))) (node (node (node (lf 13356032135) (lf 136902151184537) (lf 130857051963562) (lf 13356032135)) (node (lf 116558702747794) (lf 126457260597382) (lf 136905641107641) (lf 116558702747794)) (node (lf 221199) (lf 133605361377491) (lf 3522871) (lf 221199)) (node (lf 8781442908838841073806) (lf 122610379350219) (lf 3391869) (lf 8781442908838841073806))) (node (node (lf 11476787339) (lf 103366643761306) (lf 1958063) (lf 11476787339)) (node (lf 118209782145171) (lf 1486237360156401674) (lf 139104664527069) (lf 118209782145171)) (node (lf 56628540153895) (lf 14832836821) (lf 3293511) (lf 56628540153895)) (node (lf 132503030849681) (lf 139103053766861) (lf 126454038577176) (lf 132503030849681))) (node (node (lf 3154239499) (lf 139100906021021) (lf 13651140117479000129618) (lf 3154239499)) (node (lf 972861642219094152) (lf 14027432077) (lf 3162371) (lf 972861642219094152)) (node (lf 32438747488267) (lf 122609976631495) (lf 3342681) (lf 32438747488267)) (node (lf 133603213598867) (lf 57731273482279) (lf 136351925076026) (lf 133603213598867))) (node (node (lf 936845489248256136) (lf 12953551024) (lf 13724936101522781667380) (lf 936845489248256136)) (node (lf 120409073868947) (lf 132505178579089) (lf 3277089) (lf 120409073868947)) (node (lf 1548465) (lf 136903762043093) (lf 3375473) (lf 1548465)) (node (lf 101167352135846) (lf 132506789404873) (lf 1966192) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18562da81b10b8d 0x143a30bc2af0519 0x186e2b986198b2e 0x18762fe83f50c05) (w 0x8f2298c4f10a61 0x165c2ca461f81ca 0x188607985d68b2b 0xa32311c3db07d5)) (q (w 0xfd42494625870a 0x13cc2d184cc8c4f 0x168e2d285a289e7 0x15d2291c5a50a45) (w 0x168c2c9457589da 0x185a314c4cd0b47 0x13c427e462b85a6 0x18b60a1819289fb))) (q (q (w 0x18be05c81470405 0x13e2318c5ad0999 0x80227cc5110b06 0x2ec1b646338142) (w 0x18de09885b48c6b 0x7c231cc1df0011 0x92c13a463b841e 0xa9c157836c8c7b)) (q (w 0x684020841a8c7f 0x187e122861e8c83 0x190e0bc817d0989 0x14e2322c4270899) (w 0xee414285670b22 0x159e1c384a68773 0x152a323c48308e5 0x19262d5854b8b06)))) (q (q (q (w 0x1532114c22903ed 0x144e289854d8ad6 0x22275c4eb0a31 0x193607b864b81f6) (w 0x193e2ea84ab0bc1 0x1492293c4ef0a4d 0x158a27ac4f50b42 0x97c30245258a4e)) (q (w 0x135c30245278bae 0x194e0bf82808ca3 0x13a429e465584fa 0x133232bc50b050a) (w 0x60c13f45a98b52 0x189232cc2630992 0x5240ce46258702 0x197618f83648cb7))) (q (q (w 0x41232fc4ed0a21 0x1472082c107000e 0x165c2aa410789de 0x13de27584f68a3b) (w 0x41e27d810703ed 0x16aa2aac50f032d 0x144626685110b06 0x13c428a4661832e)) (q (w 0x198e0b281a08a2b 0x98c332c1b504fd 0x19a60a482048ccf 0x167a335c3bf0519) (w 0x13bc27d466d8b42 0x1794107860289df 0x12a425d44fb8b9a 0x19c6131827e8cdf))))) (q (q (q (q (w 0x13a609b84e90a15 0x1292285c03d0349 0x5c40ce46738906 0x19de0b8841a8ceb) (w 0x106233cc48308e1 0x16942a3467b87b6 0x15862d085608a8f 0x169626b84d30bd5)) (q (w 0x17aa33ec4830941 0x180a33fc4d909ba 0x1364301468189a6 0x179426d86028d07) (w 0x1a1e33385c68d0b 0x186428c46898c0a 0x9fa30cc1970a33 0x1a36131868b8386))) (q (q (w 0x8fa347c1490349 0x142e267816f0a16 0xc6e1c0831b06d1 0x114c22782b10811) (w 0x16b62b585ac8d23 0x1152341c6830bfd 0x1602349c2af0566 0xedc2f844ed89da)) (q (w 0x106a34ac5c50c0a 0x161a34bc179030e 0x108422745878b2e 0x5740e4823a8d33) (w 0x1a762c984988d37 0x137a28cc5190331 0x4280869f8b32 0x16842c246a1826e)))) (q (q (q (w 0x138426f80008b0b 0x83410785c089bf 0x13c6278852889c3 0x1672294c14307cd) (w 0x90c2eb45238a46 0x107a2e0c1c903a6 0x107a351c043008a 0x1062352c03f0082)) (q (w 0xd0c1e546a7884e 0xeee1dd866a8d53 0xd9a335c3410915 0x682355c625016e) (w 0x130a356c17902fe 0x11dc26246af8916 0x13c411846b18842 0x1ad60a181f08d67))) (q (q (w 0xeba108c2110bd5 0x165c2b946b7863e 0x165e19f828c8ae7 0x106a35cc4090899) (w 0xce414646bb8842 0x1afe24684a08d7b 0x812360c4070941 0x1a7c29a46c382a6)) (q (w 0x1a8229ac2850002 0x50434fc1cb03a2 0x1b1e13081108d8b 0x89413e46c9809a) (w 0x1b361ea84708d97 0x90a367c1db0409 0x95411f46d183b6 0x195e32b81368da7)))))) (q (q (q (q (q (w 0xf3a36ac3410985 0x90a1e6c3cd0516 0x189431a43cf82d6 0x1b5e1a1846e8c6b) (w 0xeaa33dc43d0cf5 0x11d236cc3af05aa 0x168c24b46db83b6 0x168e23c8497899a)) (q (w 0x14d236ec5610b4d 0xfba36fc2bb057a 0x11ba370c2b1054e 0x61c26146e387b6) (w 0x1b9e1fe84548dcb 0x1ba6189830d0a69 0x20403e800f0055 0x1bb60ed84708dd7))) (q (q (w 0x1bbe23b81c908e5 0x1332378c04b0091 0x167c2d085a78b4e 0x13342d685588b3f) (w 0x107a2d6c3510b43 0xa7c1b546f382fa 0x14f629e82848deb 0x156237bc3d5083d)) (q (w 0x2c42d645598ad6 0x1bee0ba86388df3 0x8dc37ec4f10b5d 0xa7c1b246ff899a) (w 0x147e299851e8e03 0x14ce26681f30b5e 0x761b2801d06d1 0x1c02381c51f03ed)))) (q (q (q (w 0x16ac2664701803a 0x16062c085830b57 0x54a2c1c6290c4d 0x1c160ff82010036) (w 0x131a383c3f507c1 0x14e414246e58dca 0x1c2621e84d08a73 0x1282385c40b07d5)) (q (w 0x120c261470d87fa 0x127e24f82008e1f 0xf82388c21d0405 0x3cc1cd471387aa) (w 0x14ee29d82848e2b 0x11ba38bc2c10751 0x10dc2684719891e 0x158e2b585628e37))) (q (q (w 0x13322b5c101075d 0x2c40f946fd8dfa 0x1ae621b86b88e3b 0x106420b8047058d) (w 0x1bf637e82328e3f 0x1c8614780a106d5 0x1b7626686dd0731 0x1332391c3fd0899)) (q (w 0x6c0ff46498c92 0x11416347258402 0x1ca610d84a48e4f 0x1ada395c089013d) (w 0x136431346b787a2 0xc6e05b831a8c4f 0x2272c4e50001 0x138c00044e789ce))))) (q (q (q (q (w 0x138e28081368003 0x4da280c503026d 0x141c09b45038a0a 0x4de28481368a0b) (w 0x1332142c5370509 0x16642b644cd8b5e 0x14062cd85008a0f 0x2142c59b0509)) (q (w 0x164428140018b22 0x14262c885388a07 0x141229bc57d0add 0x15a429f45058afa) (w 0x14fe2b485448a73 0x14ea272c56909c9 0x14b4273453b8ad2 0x14b626b863c89cf))) (q (q (w 0x15161ba83730a75 0x12522b4c1fb03c1 0x164c22284b904d6 0x169c27984ed0cda) (w 0x440a9426b8b56 0x15be17084528adb 0x15f6002808f0d85 0xe622c8c4f30a5d)) (q (w 0x145a2ccc4bb0c3e 0xce436b451789ca 0x11c419d84748b37 0x187e130827e8b5f) (w 0xca231ec5610b4d 0x25419446c3811e 0x1cb624784728daf 0x1b32397c30b08e5)))) (q (q (q (w 0xa6c1b746cd8392 0x1cce00b80088e63 0x22319c1c90c65 0x108c32b47358176) (w 0x1cde12a827e8caf 0x10ac22747398386 0x15f604a857c8e77 0xdba39ec21904f9)) (q (w 0x99c264473f8032 0x1d0e0bf84528e83 0x1d161e283c70519 0x114a3a3c4af0c61) (w 0xcfc36a4749838a 0xd94047832c8dab 0x15ec212408f86da 0x15ee14b83ea884b))) (q (q (w 0x1d2e15582a70899 0x1d3622982b1089d 0x105a311c43d0c45 0x1d4621e874f87b6) (w 0x11fe24c81e908fd 0x121e243831908dd 0xdb223fc47f0925 0xb341764753817a)) (q (w 0x5e433d42cd859e 0xc8432542cf8992 0x192e1e883a9075a 0xafa3aac0bb06dd) (w 0xce17882ed0066 0x19123abc2d900f5 0x5e420c4645886e 0x1d6e1e8871a8eb3))))))) (q (q (q (q (q (q (w 0x1d3a3aec1790991 0x10f43afc3db0de6 0xfc415583ec8ec3 0x1d9621384c88ec7) (w 0x1c7a3b3c42f0e3d 0x1d3e1ed874f05aa 0x90a3b4c4690989 0x1d2c1b2476b83c6)) (q (w 0xabc15986448e97 0x10dc213874b0c8b 0x1db616286b68e97 0x1dbe213825d0991) (w 0x8fa3b8c4670989 0x243b9c17501f2 0x2ec05b80088eeb 0x1de604c80968eef))) (q (q (w 0xcaa3b8c7710e3d 0x14b23bdc3ad0126 0x1b7a3bec1b30426 0xa4c1a6477f815e) (w 0x84c0d982748f03 0x12ec23e847b0cae 0x5ac20f41b3897a 0x11ee0b5823e8427)) (q (w 0x108c221465784aa 0xa5c047478385ee 0x12c427947858512 0xf041de828c8f0f) (w 0x1bce37984168f13 0xa323c5c1e50409 0xdfc146478d8806 0x10042bd478f8706)))) (q (q (q (w 0xe2c1c4828c8af7 0x1e4610f82808713 0xff438683430d7d 0xcfc16d86168d7f) (w 0x1c363bd83a88c2f 0x1dee21786970991 0x13423c9c21f094d 0x2440f1479587a2)) (q (w 0xf723cbc23b047e 0x161c22f4799887a 0x10bc3a0445f8b52 0x1e6e15c841c8e83) (w 0x12bc2d083110f01 0x127e24f84708b43 0x1e760ed816b0475 0x1e23cfc3b10979))) (q (q (w 0x97c1e547a180a2 0x1e8e241870f098a 0x11c23d2c4330989 0x107236bc46f0dae) (w 0x95413d47a787aa 0xf6c21e857a8f53 0x1eb6214828c8f57 0x13123d7c3fd02a5)) (q (w 0x14408847b1885e 0x1ed621587488f67 0x19ba3dbc7890759 0xa241e5466f88f2) (w 0xfe409f83e28f73 0xfe610d827c827f 0x9fa3ddc2d50b2d 0x82c09b47bd8382))))) (q (q (q (q (w 0xc8c05f83688f7f 0x1f0e242846e8f83 0x1b5414647c58632 0x1af2322c4270c8a) (w 0x14ec2c646bd85aa 0x1b5619b832c8b1b 0x1c2e1f582b30e15 0x7d2292c5250469)) (q (w 0x7240ff40a5814a 0x8d627882348f8f 0x1f2614682e10899 0x12323e5c1a704f5) (w 0xf541f147cd8682 0x1f46159840a8f9f 0x6523e9c0e90731 0x8542e847d582ba))) (q (q (w 0x1f661ed841e8faf 0x198a296c5910a59 0x3bc273459180da 0x6a4271466381d6) (w 0x1c5625987148fb7 0x3c607680f109c9 0x8fa3eec1a9026d 0xcdc23747df81fa)) (q (w 0x1f8e1ed87e18682 0x1f961d680930751 0xb1a361c3370d85 0x1f9e20f841905ae) (w 0x187a2c6c58d08fd 0x21c08d461f8382 0xadc3754087822e 0x24411d46eb8102)))) (q (q (q (w 0xe1c2de47e9847e 0x1a42106c20d09f6 0xb4c18247eb8372 0x1fb636a836c860b) (w 0x11d23f7c08d0011 0xaa414f47f183c2 0x1daa3f9c36f06d2 0x524101476b82de)) (q (w 0x1fde0a783f08feb 0x17323fcc09901c1 0x54c3c5420d841a 0x131417083ca8ff7) (w 0x74c23147fd898e 0x1aee15c86ba8fff 0x7c2400c58508c5 0x70c3d4480383a6))) (q (q (w 0xacc155836c900b 0x20260a183d6900f 0xfc2405c4370de5 0xeb2406c0170032) (w 0x15ae2b5832b0672 0x8c43e3c1390f8d 0x203e28a84f10326 0x17f2408c3390655)) (q (w 0x1a4c3d648138286 0x1eb61f481528d27 0x1342226c4030899 0x1312207c40f0746) (w 0x2540f0842f04ba 0x2056241847108de 0xb5e20c82d7083d 0x101a40bc29305e1)))))) (q (q (q (q (q (w 0x204c2e648198566 0x206e02980809027 0x10c440ec16b0839 0x2540f0828d0582) (w 0x15c0628020903f 0xd342ab854b05e6 0x17f42f783710526 0x1344004843f02a2)) (q (w 0xc2c15c83a3058a 0x1ad42e340c5812a 0x156c28f85cd0aaf 0x17bc1b88293069a) (w 0x314109843f0bfa 0x207c154838b056a 0x1f8418581c9063e 0x206425181e1040e))) (q (q (w 0x316238846f012a 0x17c426a84ab0b51 0x155c27585ff0c0a 0x134421f85cd0bfa) (w 0x81c06286d706aa 0x72440a88190946 0x3163f0847108de 0xd5436b83a30ebd)) (q (w 0x1f842378709087a 0x84c0f040c5818a 0x10dc1aa86d70746 0x2543f080c50e36) (w 0x1062062c47108de 0x8fa1a6c4370856 0x61c20f855b8e4e 0xb5c146831d0832)))) (q (q (q (w 0x11c404a81e102d6 0x18dc2f2431d88de 0x1b5a40fc0810e4f 0x156a207c46f081e) (w 0xc74144840f063e 0xb5c20f8419030e 0x11bc04a81e102d6 0x87c40f431d88e2)) (q (w 0x27408d440f8186 0xc31a81031043 0x61c11f83c9081e 0x95440f440f83c2) (w 0xa1c40a840f0316 0xac415b82ab0512 0x10f43608807063e 0x12940f0816b069a))) (q (q (w 0x1284238846f012a 0x103e18e84cf018a 0x60c0bf855b0839 0xec163455b82d6) (w 0x156c2078189083a 0x10f43608287063e 0x7840b5834d063a 0x314238846f012a)) (q (w 0x10741d3823e881f 0x156e0b58189030a 0x195c11f817f103d 0x2540f0816b074e) (w 0x60c13f881e900f 0x156c403841d030e 0xadc158840f0dae 0xc7421e86c10512))))) (q (q (q (q (w 0x12840f0816b069a 0x11c42378095018a 0x10640c3823e818b 0x92c35984cc863b) (w 0x11040aa440f895a 0x1cca0cdc1a10336 0x156e0d0819d007a 0x58c359c23f0fd2)) (q (w 0x13141a1848a8daf 0x60c20c448b8992 0x10ec0dc855a8e67 0x11c42d7848e900f) (w 0x209621d819c9047 0xa72413c095075d 0xce4194429d8ec6 0x9601280de8653))) (q (q (w 0x1faa0d2c1670349 0x10bc20c47eb8876 0x20ae21f81671053 0x1fca416c427089d) (w 0x51c102482f8646 0x20ce21f87e69063 0x131241ac43d07dd 0x5c441948378906)) (q (w 0x1cbe23b872e9067 0x20e600a801b0345 0x1d1416d83bb0795 0x10fc36b483b8686) (w 0x20fe0c38183107b 0x1292420c1670699 0xeb240cc4a31032 0xc22421c2c501f6)))) (q (q (q (w 0x1112183c307050e 0x21160d7830987ea 0x37a423c46907b9 0x97c3ef4849804e) (w 0x131441d84c88fbf 0xff421c844e9077 0x213621b84529097 0x1f4a427c4370e99)) (q (w 0x10e420447d38966 0xa32204c45308ae 0x1414f48518602 0x188a429c32d011e) (w 0x65a311c2b30552 0x12b42d545138a26 0x215e022810890ab 0x1792340c6810c09))) (q (q (w 0xac420546518ca2 0x11ac04a81e490b3 0xd94155870090b7 0x217e21f84d090bb) (w 0x792430c03f0339 0x218e10181ff011a 0x1902358c6b10929 0x21840d1464182e6)) (q (w 0x128c1a086928347 0xab40144693894e 0x219621684c890c3 0x1972361c3590d85) (w 0x10fc33b465d87a2 0x1c8e21c87228cef 0x20b2337c4d30cdd 0x304418482d886e)))))))) (q (q (q (q (q (q (q (w 0x836134820c9063 0x1902422c4d91089 0x13642c14641887e 0x168e26985a28b07) (w 0x1d2135c4d304d5 0x1e0a039c0730006 0x1c3b5407589aa 0x168e25485a28ed7)) (q (w 0x103a3a7c43d0e9d 0x5439f440f89ae 0x1e0e0a3878a8e7f 0xf92347c4410d1d) (w 0xb4c16348678526 0x794002815290d3 0x21ae14f836c83cb 0x102e1f687630815))) (q (q (w 0x85a436c1670339 0x184a10bc5010a42 0x22280c60b07ea 0xbec2da4147828e) (w 0xa7614e83f085f7 0x802290c42b0fd5 0x1414295460b817a 0x8fc02281028a57)) (q (w 0xfd424a47eb8fd2 0x3fc413823c90df 0x21c618f801c904f 0x1dca439c0fd0759) (w 0x1e6420e487584b6 0x76c11d47998836 0xdbc154859690ef 0xc1c17242a986d2)))) (q (q (q (w 0x12360ed848c860f 0x134c254859f0cdd 0xe6439784ba8b2f 0x18c427985630b3a) (w 0x3fc2ad472f8956 0x128c3e684a681ff 0x21ee0e981f290f3 0xbca43ec1c30e75)) (q (w 0x1d1e3a3887f8a9a 0x65a440c1630fd1 0x10dc353461b8c36 0x220e12c823a8d4f) (w 0x16fa442c2590989 0x16d22dfc1430146 0x50c304412d825a 0xabc32e45d18ba2))) (q (q (w 0x135442a4609854e 0xa4c03582f28cbb 0x221e05881f490ab 0x18ec1f184770d99) (w 0x16542758573092a 0x18ee0b588288b2b 0x1712366c25d0f39 0xae437b48298256)) (q (w 0xf9e149885507ce 0x4da37bc1d103ed 0x1a4a444c15703d2 0x16f2349c84b07fa) (w 0xc443ff488b825e 0x14b626b852c8fff 0x223626e84db0c19 0x9fa447c00703c1))))) (q (q (q (q (w 0x76c23948918376 0x12cc292839a9127 0x12a43148494912b 0x225e12884e88c53) (w 0x107a3efc1710fbd 0x3bc26f441f858a 0x128e1fe84a29133 0x1332212c5030849)) (q (w 0xfcc34c4235846a 0x672281c4950972 0x2b426f46998272 0x13243a687449137) (w 0x604088489d8866 0x22863a683ba913f 0x1202451c01702a9 0x10fc0cf44818662))) (q (q (w 0x131e24184c6833f 0x2262437c4d910dd 0x2296271889981d6 0xf8a44dc0a71135) (w 0x4ec34f48a787b2 0x22ae0af88a98282 0x1a82456c1a70329 0xf6c40a46a18276)) (q (w 0x11842408464915f 0x13a4283858f07ae 0x120609d846589c6 0x17e032805f09c9) (w 0x2132032c09503c1 0x18644014507884e 0x5dc0c1841a8b1f 0x115421a878c8c33)))) (q (q (q (w 0xbfc428443588a6 0x2146028807c8f1b 0x7fc0d188390fdd 0x220d1c1490fea) (w 0xc0422a4839816a 0xa441f043ff87fe 0x75e28b81d688ab 0x66228bc1750011)) (q (w 0x14ac12944f989f2 0x14ae1ed82d684a7 0x14a2458c4310835 0x61c20c45298526) (w 0x61c0bf884a9167 0x22de0b588b0916b 0x17fa45cc2b70051 0x6dc0d048bb89aa))) (q (q (w 0x16e245fc163117b 0x16ea2dcc4e10fae 0xd32108c4e10422 0x160422444e182d6) (w 0x16ee0a186608b03 0x1332330c4270bfd 0xb1420d47d7895e 0xd1c39548c1899e)) (q (w 0x192632482ee8e57 0xd0c22982ff0795 0x133c3d284330ede 0x186c1f2476f838a) (w 0x50c289881687cb 0x186e0af869e8a27 0x1d9234fc1c90df9 0x12b42fd476584ce)))))) (q (q (q (q (q (w 0x133c21987488bf7 0x91c23286008e93 0x22ac2fe8233115e 0x18142e681430276) (w 0x2f438847a58922 0xf442f884b30f4a 0xff425347118272 0x21460e288508f4b)) (q (w 0x40a461c051022d 0x442462c003000a 0x5ee12d823f02f6 0xc163a6830508a5) (w 0x231e00180050211 0x1cee26781c50e75 0x230a464c1c51139 0x21c42b48cb84ce))) (q (q (w 0x26c14648cd85ca 0xef404d8112919f 0x99c1e38864877b 0x17ee25985fa90cb) (w 0xa7a14ac2a30529 0xa8e163836b0006 0x1a6e0f8869b0331 0x1dbe267889d0edd)) (q (w 0xdaa468c5110331 0x38c42d80110f5a 0x159c30584a50406 0x99c41b47ad843a) (w 0xe1c3d6485b885e 0x133c3da47ad817a 0x3e407a80088f6b 0x9bc3ea823e91a7)))) (q (q (q (w 0x14640fb47d5848a 0x96c07e847a8a33 0x11ee09585c507a6 0x49402f87bf03e9) (w 0x147c0e881cb1156 0x133411a86fd09de 0x17e12584d70c62 0x17f430e86b11089)) (q (w 0x12c03d41cb8c06 0x8240a088a48d63 0x1efe29681970416 0x6a444386c50a65) (w 0x147c07787bf04e2 0x1814266805f0a2a 0x1192362c0b10ca2 0x16ec10582090b0e))) (q (q (w 0x13740d785330b52 0x10cc30085ff03a6 0x132425a8491098e 0x221c07788a88f7f) (w 0x14cc277851f024a 0x1a1427d8631099a 0x1efa422c5cd0162 0x1b141e1884504ce)) (q (w 0x1734058812b0b8a 0x10843cf46c580d6 0x193402588c1022e 0x7fc10180b90fde) (w 0x203c0cb815d0272 0x18cc092479f8a2a 0x18ce31884ef0dfa 0x1a4a1f3c4cf07cd))))) (q (q (q (q (w 0xbf2349c21d099e 0xa9417ec5090aa2 0xd441a982cb065e 0x17f41498855102e) (w 0x69c0d785ff0d26 0x2302152c5c700d6 0x80c05c87ef030e 0x1e7c0ae813903fe)) (q (w 0xa9440781970a13 0x1ac10e8633023a 0x4c42f783d30d8a 0x92c09585c50c6e) (w 0x153423d85d70c0a 0x133428a86310ab2 0x171c32884f30b3a 0x65c1038508854b))) (q (q (w 0x1814125852d032a 0x167426685150bae 0x662284c65109e6 0x233a2a8c2310f8e) (w 0x1e2408b811500a6 0x63c1f385fd07fe 0x18cc072855102ba 0x18c42a6806b099e)) (q (w 0x15d426684f10a2a 0x62a0c7c1a70b56 0xffe0ae83e78856 0x4e408880cf0409) (w 0x8c40cc80e50392 0x63c02883ff046a 0x1334278851500d6 0x394092418f834e)))) (q (q (q (w 0xa3424c83bd0696 0xbd417f83f305e2 0x61c229844f0e9a 0x6bc2ff818f00a2) (w 0x180c28481a704e2 0x13bc2a68593054a 0x181431884f30496 0x1b1403584cf0ca2)) (q (w 0x17bc23d85d707a6 0x4ac2e286370b8e 0x4ac3a085c4831f 0xf4c0c781998786) (w 0x1c1a0c7c12b0b8a 0xf0c3a042a587aa 0x181409585c505ff 0x63c25984ad0be2))) (q (q (w 0xbca0c7c47b0bae 0x226c15e82ef052a 0x3942a08295824a 0x9443ea889709c6) (w 0x3c409b434b80d6 0x9d410481ef024a 0x65c0a0813b0696 0x13bc2a685310a2a)) (q (w 0x17c41a48631099a 0x1ac2dd860507a2 0x171c0c785cd0ca2 0xef61fe873a8697) (w 0x50c227c25b0d35 0x147c28a83bd0bfa 0x113a1dec5c7099a 0x113e09585c500d6))))))) (q (q (q (q (q (q (w 0xf9e028816b07cd 0x1f6c29c80f10529 0x140a078c06b0fba 0x5040a180f108fa) (w 0x17141de8603089e 0x1674095826f04e2 0x153428a851f0b26 0x18c426684f309de)) (q (w 0x6bc0d685ff0b6a 0x1944302834b034e 0xf442f88349099e 0x17342e3818f00d6) (w 0x9be370883a81e3 0x11b4301838706d5 0x94c0f581e3092a 0xfbc1f8827507e6))) (q (q (w 0x49405d829b03de 0x1fa411d80e511a6 0x57409c813b047e 0x14542c98195032e) (w 0x13cc2fe84ef0a62 0x133c2dd8631099a 0x149c2e685d700d6 0xc043a241ef8b8a)) (q (w 0x17fc21984c90e92 0x171429381ef09ba 0x7be25a812b0c6e 0x17fc2da825d0edd) (w 0x7bc0d381af035a 0x171c0c783d101e2 0x123425240f18bae 0xf7c1f685fc83df)))) (q (q (q (w 0x125423083f307aa 0x81c10e860308f2 0x81410186010392 0x161c0cb81390d9e) (w 0x13cc2d485150b26 0x194430284cf099a 0x63c05e85c700d6 0x80c00887ae84a7)) (q (w 0x8742b385ff01c6 0x2f434284dd070e 0x874217848a8023 0x57409c88770406) (w 0x14440358195032e 0x12d409585c50a4e 0x2f42eb85c704a6 0x3c60c780f10022))) (q (q (w 0x4ac2e2825b07cd 0x17fc0d685b5034e 0x175c2e380f1035e 0x10bc163841a81e3) (w 0xf44267886502d6 0x17142938773035b 0x12ac30285d70256 0x63c1e885f101e2)) (q (w 0x94e466811681e3 0x1543a8874f05a6 0x1eac3e2828d0862 0x14b214ac3db07a2) (w 0x74c37e430189f6 0x180414a88288697 0x16ec2fe83010696 0x194425982270b9a))))) (q (q (q (q (w 0x3cc03586050496 0x63c1e885f101e2 0x81c31942958b8e 0x1814259824b0a5a) (w 0xf442f880f300d6 0x5e416b43bd8b8e 0x1eac1ed87c5051a 0x16ec1a585fd0c02)) (q (w 0xef42e68301052a 0x12cc2e3806b099e 0x63c1e885f101e6 0x3c4302824b0ca2) (w 0x1bf4056861a852b 0x6a4125805f046a 0x17c4259823480bf 0xef633d86908603))) (q (q (w 0xc040ae83ff0312 0x12e2180c3d1099e 0xed42ce81cf084a 0x11e42cb84f30dfa) (w 0x5e41de41cf8966 0x73c3008301030e 0x17c2e687ad0c06 0x69c0d781a90bfe)) (q (w 0x1944302824b052a 0x12cc11385c7099e 0xf442f880f101e6 0x57c350405f831e) (w 0x65c05380ad048e 0x14540928275032a 0x18c426684ef0a62 0x65a0d4c5cd09f6)))) (q (q (q (w 0x145427885870e22 0x74c26685a90dfe 0x17f40d488af0c02 0x3cc259806b0b76) (w 0x173425a83d10be2 0x73e139858e8353 0x50c2fe826f0e45 0x20dc30081cf0272)) (q (w 0x1a1426e85ff0866 0x173403584cf0352 0x73e13388288353 0x23242ff41a98352) (w 0x4e410182070396 0x4ac31b81970b8a 0x13cc28a857f0b26 0x72e03584cf099a))) (q (q (w 0x10bc137c74f0991 0x72e05e83d10396 0x1e2c04c80910f65 0x65c2e28139040a) (w 0x1f5c28a812b0c6e 0x89c03581cb0c02 0x2f41e885f10966 0x6a43d68011039e)) (q (w 0x63c07882270b8e 0x22742e2401180be 0x6bc2ff84cf0256 0x17c00881cf034e) (w 0x133c3f340118b8e 0x3c6217883680bf 0x17d20c7c14310cd 0x20ea0d4c60f0956)))))) (q (q (q (q (q (w 0x20b428384270562 0x73e215871e8397 0x44a102c8471031 0x133c3ac4273830a) (w 0x11bc0328470852b 0xc063b4823a80cb 0x18ea137c26f0915 0x104418043bd899e)) (q (w 0x1bec16b4301882a 0x4600885e487bf 0x1322187c30f0a69 0x3e400443e7873e) (w 0xffe32a801087df 0x193a1a5c4b10695 0x16ec30344118bf6 0x106c21084470b9e))) (q (q (w 0xae4147815d106a 0x13b417782f1032a 0x13342d5854d0a2a 0x1a5a177c4cf0c62) (w 0xc16267842b060a 0xbd415c806b0c91 0x9fc26787b50d2e 0x12b43084415838e)) (q (w 0x12a42ee44258962 0xf6c212c4250bc2 0x10ac0bc834d0d22 0x133c0e3827f082a) (w 0xc1413f4415843e 0x1a3410f8681082a 0x70c00885c707fe 0x9c18143058022)))) (q (q (q (w 0x105603e807905a6 0xf741d182890e59 0xb4c41a82c70606 0x640f0808110b2) (w 0x1dc0028017001e 0x1a5c14a84150082 0x9fc1318187030a 0xffc10f8305099e)) (q (w 0x4a42da400f8022 0x9fc13084158b8a 0x1aa2007c011001e 0x111e32c84c505aa) (w 0x113e1cf83a5022d 0x54420284b305dd 0x17fc13785f105f6 0x1ac0d386830bae))) (q (q (w 0x133c30c844f0306 0x171c10f81c10302 0x440078277060a 0xbec324426f87fe) (w 0x113c13784110bfe 0x60403582770d06 0x87c0e086190572 0x441ff83050b8e)) (q (w 0x111a137c4cf001e 0x1922223c659073e 0x17fc30282fb095a 0xae413784470bae) (w 0x70403581830c32 0xc14341800f04ee 0x171c26783ff043e 0x95c13f400f8022))))) (q (q (q (q (w 0x3c39c801084df 0xc1612a827c84ef 0x17ca1ffc00f0022 0x174428083f50956) (w 0x14542bf81970892 0xbbc2a785470352 0xa3c2ff82fb05da 0x2ec08d80d50042)) (q (w 0xc040a8840505aa 0xae4163800907a6 0x17c33d807300d6 0x186407a80fd0f2e) (w 0x5ac0c081830382 0x1dcc13781a70cae 0x87c12a8683099e 0x171c007827707fe))) (q (q (w 0x186413f41a98022 0x5ac26787eb04df 0x9dc1d2826e84ef 0x133c12a81a90cae) (w 0xa02007c00f0022 0x1c9441c41a98432 0x86432942778402 0x86413e8011001e)) (q (w 0x1ef2007c011001e 0x12cc2ee401184aa 0x12c42fb42ef895e 0x9e2177c2ef0baa) (w 0x9543ce43018382 0x101600a86ce87ff 0xc02223c261113d 0x95c13c430184c2)))) (q (q (q (w 0x11ee279869c889f 0x11ea245c2630f61 0x56c10b448d87ea 0x1c140f2886282b7) (w 0x85e131827c83cb 0x12660b480f90da5 0x21c2280c2610d15 0x10f43ec450387a2)) (q (w 0x68e22081a28a0f 0x6b2184c4d90611 0x12bc3ff41ad90ea 0x6ce26e81b28a13) (w 0x144639f80190fd9 0xfba293c7090bf9 0x194a1f7c6d30fd2 0x221fcc3f90436))) (q (q (w 0x1104205452d83b2 0x10fc20c45398292 0x151e13086648a83 0x18a22a7c1270b89) (w 0x180c30284790c3a 0x154610386010bfe 0x1952182c3ff060a 0x4f445343ff8aa2)) (q (w 0x14f429d84e90ae2 0x164c03a849508fa 0xde41bb84ed0aea 0x1874246865d09e6) (w 0x175c25685fd0b7a 0x195422c8219040e 0xc141ff885f0b8e 0x1c2430186050bfe))))))))) (q (q (q (q (q (q (q (q (w 0xc1618f83a8827b 0xdde12780e70465 0x16f209ec71b0279 0x85c09e41a98352) (w 0x16f40e0812c842f 0x98c10b821904fe 0x12c4300413d827a 0x98c3de42178bae)) (q (w 0xde607d876c8433 0x8fa0a9c1530d9d 0x1dd21ffc16904ba 0x8f20ecc23d03b2) (w 0x1d1446544e98a5a 0x5cc20f44ed804e 0xf0c1d5441f887e 0x14f621f85908a77))) (q (q (w 0xcb4144833710d5 0xb5416345518fe6 0x11c003856a8b1f 0x2282023c4e9047e) (w 0x24c23a44c18982 0xcfc38044e98122 0x17462cd83c88b23 0xdb2187c315061d)) (q (w 0x14288401f803e 0x7741918474862b 0x1c080856a8a23 0x15ae155829e8203) (w 0x172a222c7cb0889 0x541b642118422 0x135430645d58032 0x4ac2d844d389a6)))) (q (q (q (w 0x3cc1cc45b18262 0x178609685bc8bbb 0x17922fbc06b0b75 0x4bc2db45fb9116) (w 0x3a412788948b6f 0x183634f872e849f 0x183e14382890791 0x4ce2de81330b69)) (q (w 0x1742308c14311a1 0x17463a783db05c2 0x92c30dc0f30c19 0x194411384110762) (w 0xb6c2b746298bca 0x18a631485f08adf 0x149607985250bb9 0x1ae2319c63d0bb9))) (q (q (w 0xf3231bc2db05c2 0x15ba31dc6290a02 0x1bd22b7c2d50c32 0x1baa324c005011a) (w 0xb6c0e384570f22 0x7820e3c2e305c2 0xd0c23987290c92 0x18ec30244578672)) (q (w 0x193e12585e48c77 0x134c11384110c36 0x1772329c63b0762 0x183c1d887010616) (w 0x134c2e885a70ac2 0x196611384110c76 0xe6c12282b904dd 0x169c2b083b10c1a))))) (q (q (q (q (w 0x3cc113841109a6 0x18ec3298659099e 0x14fc14880328c1b 0x11f43a781370be6) (w 0x12ec14182f90842 0x15343be81b3097a 0x169c31885310cda 0x104412583b1099a)) (q (w 0x17e42fa84d3044e 0xa0e30685f08067 0x1b0423b864f0975 0x17442d3866d0c1e) (w 0x18ec11384110762 0x2342b442918506 0x134e10e860a88fb 0xa4426a84d70bd1))) (q (q (w 0x22b413f42918c76 0x1ac2b282450a2a 0x10fc2e385dd0a4a 0x119c20e841702ba) (w 0x149636087010616 0x1494267826104dd 0x115c14682e105aa 0xec42e883cd0c1e)) (q (w 0xa4431d82270822 0xa0e30285f10506 0x186a148c12b0b6d 0x17ea22bc64f0ca2) (w 0x16c09a4525870e 0x138c27f889b024a 0x1c641ea813f0a0a 0x177412682bd0616)))) (q (q (q (w 0x15cc30d80f30e2a 0x18c42d4856109de 0x17f430185cd0b4e 0x9a411384110be2) (w 0xe34340813d0192 0x6ec2e3405b8216 0x49402b806b00fa 0x28c31884ef025a)) (q (w 0xfe4051c0f30b9a 0x4b62de82e305b6 0x17fc09ac1c70bc1 0x10442f8812d09aa) (w 0x174402d8387044e 0xcfc1e6860f0792 0x16e31483b10506 0x18dc22b80330bc5))) (q (q (w 0xe3400785470ba2 0xf3411384110762 0xcfc02d83c90c1e 0x81410040338506) (w 0x1354051412d8436 0x4b42f885bd0bfe 0x174420b8629026a 0xb841718033070e)) (q (w 0x183c1e486170f76 0x104402d84cf06ba 0x1814141833f044e 0x19fc44685e88067) (w 0x28e14c863480b7 0x11d2096c8290bc9 0x4d61b487f1011a 0x4fe26781bf0e99)))))) (q (q (q (q (q (w 0x6fe04c80b701bd 0xf2a0e3c427109d 0x1d3c1ed82e1090e 0x1b8c1858632840b) (w 0xcc1d8874f097e 0xa1c3dc421b8966 0xa0e25985dc84d3 0x1c0431b83390795)) (q (w 0x171431e87d285c7 0x1c04185838d8966 0xcc10282690762 0x1d2c185828288af) (w 0xa3c389813489ab 0x16f41b48365017a 0x1874141812f0616 0x158c2b984d50bfe))) (q (q (w 0x86c2fe86310b52 0xec422b85e50e8a 0x17c42598033044e 0x6bc13a41358d0a) (w 0x4fe213813e88af 0xa6403781390041 0x5cc00483e30eee 0x9c38f841b07aa)) (q (w 0x11bc17382a48533 0xa6421084bf0886 0xae409f85ff0c3a 0x15cc14187150616) (w 0x9c0df857f0ac6 0x13cc31885a9001e 0x86c09785fd0b7a 0x17c430185e50966)))) (q (q (q (w 0xa3439386850762 0x4b41e383c5099e 0x1a5a09ac033026a 0x1ff436086bd086e) (w 0xce4384848304d2 0x1284384885d10b6 0x4fe01981350906 0xa661b0847d0c8d)) (q (w 0x1a5c16a86bd0545 0x8143608427106e 0x216c267848304d2 0x4d4339813f0532) (w 0xb8a09ac033044e 0x4fe213874f04d2 0x1d8c1b6801b0fed 0x6e21e83db052e))) (q (q (w 0xc2c2f886830719 0x4fc13482050e02 0xa3209fc0330762 0x109c21b87710e96) (w 0x3cc03581248533 0x12cc31884ef0547 0x171c1b480a10be2 0xf1413282990d06)) (q (w 0x4d442f813f078e 0x12cc31942a58066 0xa9418585f10d06 0xf1c1e282650532) (w 0xcc09a83b1027e 0x171409385bc827f 0xb8e3338032854b 0xb8c173c00f0549))))) (q (q (q (q (w 0x1782171c13f026a 0x70c0e344a19122 0x12fe00786ca838f 0xb8c01982650a8e) (w 0x1d1209fc13f026a 0xb8c09a8033038e 0x99439e84a0838f 0x32c24644a18066)) (q (w 0x9f427e8207024a 0x1ac10d85fd099a 0x180c2ff85bd01e6 0x1cf425984a10b8e) (w 0xcc09f82e304ca 0x17c40e38683026a 0x32c241848a8197 0x18da065c033026a))) (q (q (w 0xf2c09fc269040a 0x71e01980cb067e 0xcc0e383c70c89 0x1bbc37e41c78196) (w 0x3a4124830b0b06 0x17142ff838d0bfa 0x12cc02d86030bca 0x71c1b883b1040a)) (q (w 0x3a62f880cb0066 0x854311848d0bf9 0x17fc3a286250b7a 0x32c1b886030bca) (w 0x3a41e381c700b6 0x16e2f884b30066 0x3a632283c7027d 0x11bc2c683d508a9)))) (q (q (q (w 0x11dc19885930ae6 0xc2c2c184f30b52 0xe342fe861d0592 0x11641d882050796) (w 0x12cc19f8371096a 0x3a42ff86830c06 0x111209fc0330196 0x81c2bf84c50842)) (q (w 0x160c24684f308ee 0x1d1431185fd0c3a 0x1a0c2ff813f04ca 0x32c1b8860301d2) (w 0x17c4259803300b6 0x16c1c382a480b7 0x16c1c187450196 0x17b2019c0330196))) (q (q (w 0x16e2d2861309b6 0x1792065c48f0dd9 0x7c0a940e98522 0x18442e5401f8d9e) (w 0x173209fc06b0bce 0x127a0a9c5fd0bee 0x52c1f841c78d86 0x1b6a102c4410536)) (q (w 0x1b020e3c1db038e 0x175a10ac70108d6 0xb5433b421b8066 0x1c840f9424985c2) (w 0x17f42e684fb0e0e 0x16c2d4857309d6 0x181202dc5ff0c06 0x16e02d81f38956))))))) (q (q (q (q (q (q (w 0x16c0da82570d65 0x11cc1ea81c90a42 0xd0c2cd833f1126 0x174412483c90672) (w 0x86c1e68171087e 0x9a6107859480b7 0x22da148c3390b21 0xa441e482c985aa)) (q (w 0x174421b860f0436 0x14cc2df81f085c7 0x16e42e685a909d6 0x172c10886b48663) (w 0x16a427583310bce 0x11cc0e481f30423 0x18dc1e483390686 0x16c2e382e3001e))) (q (q (w 0xb8e2e886810c1e 0xb8c12b84bf0e35 0xb8e02d821b079a 0xcc612184131045) (w 0x8ec18584130e31 0xcc4072810d0732 0x11b440e438d8762 0x155c2fe44458e02)) (q (w 0x16a42758445041a 0x1584268838d0392 0xa4434085cd0b4e 0x5743d383e2841b) (w 0x172c09f83f50286 0x8342f485e70bd6 0x171c34085a90ae6 0xf2417082d503e6)))) (q (q (q (w 0x183c10d83cd0522 0x4fe02d82e30ba2 0x2c04282bd03ad 0x39446983990736) (w 0x11641228251047a 0x6bc2ff400b8392 0x17942dc800b04ea 0x8442b0852f0c0a)) (q (w 0x7cc34085a709e6 0xec42e3813f001e 0x16c10d83cd0066 0x54a005c2e30ba2) (w 0x1a0409fc27f034e 0x17440f985c704ae 0x16c1e6821b0016 0x104c08688768017))) (q (q (w 0x32c16a88b70662 0x183c1e682910792 0x224a02dc1db0ba2 0x22da065c3390686) (w 0xb5402d8153899e 0x86c00580cb0792 0x158433685988017 0xc2c23b86050b4e)) (q (w 0x194438086c1042a 0x181c0a185ce80b7 0xec4292805a83af 0x1c0423386c080b7) (w 0x1c6c0f9805a841b 0x183c2e8821b0016 0x4fe12b813e80b7 0x4fa108c8bb0c09))))) (q (q (q (q (w 0x1c6c2e3821103e6 0xf3402d885f0436 0x201c0bd405b8ba2 0xd141a1847303be) (w 0x5c412483c90672 0x5ee00785fa827f 0x16c2eb83cd027e 0xd0c360413f8066)) (q (w 0x7ce30783c90f1e 0x4fc0f9824902f5 0x174400580330bae 0xb240f9403380b6) (w 0x133c019821b0a02 0x174400583cd00b6 0x16e21b856e8067 0x1f0406085170839))) (q (q (w 0x1b4200fc01f041a 0x71c2098877021a 0x183c1e684d1003e 0x16c12482d505c2) (w 0x174401980cb0792 0xf2416a81530016 0x17c4019821b0196 0x6e311801a8017)) (q (w 0x1ac2aa83f504d1 0x17f42ff8143035e 0xa6442f85c70036 0xf1c3a286030b9a) (w 0x1a1410d825f078a 0x6b42f2800b025a 0x6e005812d0436 0x103444184691109)))) (q (q (q (w 0xb5440e401f8826 0x7c24383cb05c2 0x2c00d821b09a2 0x9fc0bb83ee803f) (w 0x1d1436582590146 0x6c12c801f078e 0x1aca00fc00b0436 0x9640b88033836a)) (q (w 0x964365405b899e 0x86c00d805b001e 0x4b200dc01f0016 0x2c00d84830916) (w 0xf1421787a2803f 0x86c00d801f078e 0x1e4393401b8016 0x6c366821a803f))) (q (q (w 0xa44429400b8016 0x19ba00dc00b0e02 0x93a02dc2330a46 0x50c28c40c1876e) (w 0x4fe0e184348197 0x44a00ac0150629 0x6dc43641538096 0x1ac178417b8882)) (q (w 0x71e0c48118835b 0x1b9a0abc1570325 0x61c08b41f38872 0x8562198742841b) (w 0x7ce391818303e5 0x86e002857d0fe5 0x4dc104824704e9 0x4ec0a0815f09ca)))))) (q (q (q (q (q (w 0x14c428a8197032a 0x4942778630826f 0x37c30b8080847b 0x93e16e87988493) (w 0x13cc298859d0365 0x94626b824b099a 0x14c08980d70101 0x18640bf83e68533)) (q (w 0x22fa15ec4cf085e 0x11041f842c980da 0xbc6451819c85c7 0x133c32882150989) (w 0x8562f284dd0bfe 0xa341ee817705ad 0x113410a84890906 0x1a1426784530e46))) (q (q (w 0x179426e85ff0ca2 0xc561ee86a6842b 0x1944244878d0e4d 0x13742ff82150d0a) (w 0x4d418a43318bca 0x185c26085d707a6 0x190c0bf825d116a 0x85419884c50986)) (q (w 0x133c2f284dd0bfe 0x198209ac6510d0a 0x4d432885e509ba 0x5fc0c28080826b) (w 0x17fc26e85e4830b 0x8de0e48236842b 0x85421b813509a1 0x8560e981f6826b)))) (q (q (q (w 0x179212ec853064d 0xc441a9412f825e 0x4ce09985e4862b 0xc9e20b82d30e3d) (w 0xcc621d81b90dad 0x14aa1a1c1671179 0x15641a94345899e 0x1d8c0fc84a6871b)) (q (w 0x169a1ccc4cf0802 0x59c45943b79002 0xbac1a943c5899e 0x44a175c39d024a) (w 0x95401943c78132 0x884253403382c6 0xbc617881a08793 0xf3625187cd0f49))) (q (q (w 0x12f21f3c1790699 0x5dc13f43ef8b3e 0x103614985ac8803 0xfbe12584ad07dd) (w 0x169a209c3db00bd 0x142c42f4433826a 0x177c10785d2886b 0x113638184cc888b)) (q (w 0x64a22ac1d30dfd 0x13d40924193835e 0xc5a1bbc37701ce 0xd461a88353065e) (w 0xbba235c2d30ead 0xa1c05142ef85fe 0xbfe02088688147 0x17c2243c0f50221))))) (q (q (q (q (w 0x1286300849f895e 0x1040d181830ced 0xa2415981ee8347 0x7be0ed8879080e) (w 0x6e441242b383f6 0x7f40fd81a30566 0x70414041a382de 0x2e40dcc5e10bf6)) (q (w 0xc52159c1fb0a5a 0xb4c12743158526 0xf740b4834c849f 0x19143d2434d879a) (w 0x109c3cc83dd0586 0xacc0ed81750d4e 0x7ec0ed834d03f6 0x4d4318434d8566))) (q (q (w 0xcee19d832c879b 0x171c15981fd0869 0x68c34781ee884f 0xacc0b7834d03f6) (w 0x109c11c83fe82df 0x5be2e3816f0566 0x11dc23183110be1 0x34421984a50b0a)) (q (w 0x180402381110942 0x3c07c85ef0096 0x6e40968727017a 0xc0ed81c904fa) (w 0x5bc0c681fb0566 0x464007809c808f 0x1b5419d84a48347 0xd3438481ee884f)))) (q (q (q (w 0xb0c3cc41ef83f6 0xacc1ff81ee869b 0x6e2023c0470472 0x5bc0c68047001e) (w 0xbec2ff404783f6 0x5d4351831c82df 0x187c2f04175899e 0x5c60b885408373)) (q (w 0x7be26787950015 0x9842e281270351 0x3020d4c665036a 0x106420b815d0572) (w 0x57411b40c1899e 0x8de256837683f7 0x3c0dcc1b90549 0xace25985f08473))) (q (q (w 0x13a20d4c1a90471 0x20340d2423987b6 0x6960a48441053a 0x101a14ec0e50225) (w 0x11c10142fb87d2 0xc7600b8404808f 0xdde220814b0ec5 0x4b2023c04703fd)) (q (w 0x4a42d943ff8a76 0xc12094c5b10b86 0x20fc0b8430587a2 0x16e258805a82e3) (w 0x1922148c2890521 0x136c1344095812a 0x946256825084d3 0xfba202c4d90919)))))))) (q (q (q (q (q (q (q (w 0x2fc10d43ef89ae 0x86e0d4871a817f 0x86c34181a90279 0x6a615582fa827b) (w 0x175a09ec3f90279 0x11ca10dc605095a 0x60c0cd42ab88fa 0x5240b986a50cf6)) (q (w 0xd7c10282e30012 0x133c37183db0646 0x104c447882282e7 0x14e40b381711056) (w 0x20ca171c3db1082 0x1ccc0d042fb82ea 0x5dc22943f98d4a 0x10d616b8429064e))) (q (q (w 0x1a8c171811905cd 0x1d840c482c7030e 0x11bc1a387c503de 0xa2c1e8871f0632) (w 0xac40f42e3899e 0x6840f0800f027a 0x17c00186a502ea 0xc0c0c4818302fa)) (q (w 0x133c14583d10e3e 0xa242d782e3012a 0x454074402b8fc2 0x1c7c215802a812b) (w 0xae14583d1099e 0x46a074c1550a15 0xb8e08481050072 0x1fda139c2730229)))) (q (q (q (w 0x1c64247835f02e6 0x5ce0ed802b099e 0xb9e14684cf07bd 0xdaa0b9c3bd02e5) (w 0xb9a1b5c46f0936 0xac26781730af6 0x178430f812e82e7 0x49e2de81270b8a)) (q (w 0x4be0b98205001e 0x133c351816b0825 0x4be1e8812f079e 0x156c0db8183060d) (w 0x4243fb81650072 0x17120b2c8c710ae 0xb640b381790346 0x1d841a284310182))) (q (q (w 0x5942f885d70c0a 0xff424e828d0402 0x7bc1e8857b0cf2 0xc8c1b0812f0056) (w 0x11d41af83eb08e2 0xa5426440c1899e 0x7bc0608823085e 0x5960c380948183)) (q (w 0x274351816d0cf6 0x3c0a680090056 0x78409e83f10292 0x4bc060835f0646) (w 0xb3a0b9c4cf03de 0x80a0d1c1ef085e 0xfb41f8849d06c6 0xfa42534205899e))))) (q (q (q (q (w 0xdac1f542cf86b6 0x8140fe81f9059e 0x123a0fcc46f099e 0x30401581f90346) (w 0x102a0d1c17308de 0x1d8c1468483086a 0x11bc01583d1099e 0x20ac0a741f982e6)) (q (w 0x68c3f8800503f2 0x104a0fcc12f02e6 0x53e1e8814f02ce 0x5e413d81190259) (w 0x1d8420982d902ee 0xa340a783ed093a 0x2240fc87190af6 0x1fc4002800709d2))) (q (q (w 0x3040b9846f0346 0x7bc1e884cf025e 0x1a9400f40c18056 0x5f40c4827b00be) (w 0xadc38f81870306 0x4662678407050e 0x173403584ab0c21 0x4be2f885fd0c0a)) (q (w 0x127406083d10231 0x59c1784119818a 0x5ce0bb8732829f 0x5ca0bec4cf029d) (w 0x5ce060817d099e 0x304097c15d025d 0x68e1e885c70422 0x1e3c0c3827f0791)))) (q (q (q (w 0x68c16b84190e66 0x133c08c8173001e 0x17c09785c68233 0x123c032817505f6) (w 0x30401583d10232 0x5ac02f40c18422 0x42404a411982ea 0x4f40f7817902da)) (q (w 0x144408c800f013a 0x2561e8802b0182 0x17c20c86a302c9 0x133c007809d012a) (w 0x144401581ef07a2 0x17a015c0c1027a 0x133c015816707f2 0x10d40e7402b87a2))) (q (q (w 0xae267802b07a2 0x178204ac03d0211 0x45c09640c1801e 0x4be22285c88233) (w 0x59626783d10ecd 0x59416b842d0eb9 0xae267802b03de 0x3a608188c501d1)) (q (w 0xcc081c1b70e4d 0x2082019c4cf0dae 0x11416387eb0516 0xf4426781810c32) (w 0x1ea42fd4165847e 0xcc007822502ca 0xce0f781db03be 0xa2c36083871041)))))) (q (q (q (q (q (w 0x3a402282c7050e 0xcc40c083db0c32 0x77c1e884cf0dae 0x7bc015846903b6) (w 0x1faa074c033047e 0xdfc45882d91042 0x133c11084a50f1e 0xe4434416587a2)) (q (w 0x10ac0c584530836 0xd6c010416d8386 0x1b04039802d06ba 0x1fac00482870c3e) (w 0x8fc1e88045058e 0x5940b6826f001e 0xf4426783db02a2 0xcc11f81db03be))) (q (q (w 0xac23480e9001e 0x4b2010c16b03de 0x84016c25504b6 0x5ac016823a8043) (w 0xd0424740218042 0xd541c0872c805b 0x3a61ed817c8067 0x30630f85470181)) (q (w 0x70415280e9001d 0x4f401580c1082a 0x131c0c3870e82a3 0x3c08180e882cb) (w 0x5442fd81510056 0xcc14486f481d3 0x77423984d3091e 0x17ec1ed80bd0646)))) (q (q (q (w 0xce015815101d2 0x1c9a0b6c1b70a79 0x51c0ce417382a2 0x7740b981b702da) (w 0x17ec267800f02ce 0x1c9a0a3c0e902a2 0x20c4019800902da 0x3a42fd800f028e)) (q (w 0x3540c2403382a2 0xbfc0048071012e 0x20c40bf86ad0c82 0x119c08284c90402) (w 0x1dec3a0842f08d2 0x3c05e80330dca 0x840a880e90bf6 0xac0f783d1099e))) (q (q (w 0xae31281be8043 0x452019c0b7012d 0x20441d7407185c6 0x1d743cc4097875a) (w 0x3a6160842d077e 0x1092082c2ef0849 0x1e4a074c4a101d2 0x185c3e441478712)) (q (w 0x10fc2e34151867e 0x175c1dd82b282e7 0x3c6078821682eb 0xad413181850265) (w 0x3c40ba838b055e 0xac40c281288267 0x98c133867d056e 0x3c410b81750266))))) (q (q (q (q (w 0x59410d40f18436 0x1142078c21701e2 0x2642434129886e 0x1bc01187a08267) (w 0x5d6336843282cb 0xff421c81510d7d 0x1740d8851282a3 0x5f602082e480bb)) (q (w 0x1ab20c2c4f70249 0x1adc005418b899e 0x14010882e8347 0x73e200823e8363) (w 0x1cfa055c0ab0ded 0x12820edc3d1063e 0x8d20efc3d10042 0xa320f7c6fd1156))) (q (q (w 0x37a0fcc7e30c46 0x15641a741fd866e 0x81600287828403 0x175a0fec33d03f9) (w 0x52c20542178566 0x2e605c82048443 0x1292102c02109a1 0xc6424283690556)) (q (w 0x2a4175423f8042 0xd1c0e3426f8626 0xaae12c883c8513 0x1122157c55306a1) (w 0xeda158c49504e2 0x74c2cb834b0726 0xa32159c4ad08f2 0x180211fc78f047e)))) (q (q (q (w 0x6d415542b5902a 0x2c402c81848557 0x7242e685b50e3a 0x100410380e50476) (w 0x17bc13e81cf0022 0xaac09e85c704b2 0x16d402e85fe830b 0x5bc2e385fd0b9a)) (q (w 0x4d409e85cc80bb 0x73e23a860082df 0x73a12cc2630269 0xaae18583d508ba) (w 0x4d215bc1c10269 0x802163c2110ce2 0x15d40c742018616 0xa5438d418f8a36))) (q (q (w 0x70c21583dd04f6 0xff424e828d090a 0x4d214ac1350806 0xa54167c43710fa) (w 0xb4c34b827a852b 0x70c167813f093a 0xa541458135086e 0x1804010871a827f)) (q (w 0x70c1f3827a852b 0xa4c17642d7826a 0x8fc2bb85ef0a9a 0xb5c1ea83dd07c6) (w 0x5e420d82b905a6 0x10dc3a6880504f6 0x213417a82cf07e6 0x70c42585fd0286))))))) (q (q (q (q (q (q (w 0x8fe09a816f0856 0x8428f80a50bdd 0xf741f1871b0af2 0x63c40140a587aa) (w 0x4fc09e80c50c02 0x16f405284e10bae 0xfcc2fe8143043e 0x10ac0e1884b059e)) (q (w 0x8fc103813502de 0x17bc3ad8326827f 0x87c2de80a5027e 0x17f40a1823f040e) (w 0xb3c425884d07e6 0x10dc0b781c30856 0x4fe16380a5826a 0x8420b7c00b0e1d))) (q (q (w 0x111a0c7c0a5085e 0xcec42e8147013a 0x1c022878f0796 0x12243cc858f05aa) (w 0x98c24581770992 0x1c2409f818f02de 0x2760528211026a 0x63400782b70bc1)) (q (w 0x994152413f813a 0x9fc09a80a50422 0x63404e800f027e 0xf0c2a7409d826a) (w 0x87c2de842f0992 0x29404e821104f6 0x964108413f826a 0x51c2f0416f814a)))) (q (q (q (w 0x5dc3cc83a110ba 0xeec1df82b70706 0x4fc0c784c9106e 0x2741e8870902de) (w 0x2760528211026a 0x2940c681c100b9 0x4d409e809d0bde 0x84409a826304fe)) (q (w 0xaf413f413f814a 0x4d4131813f0e12 0xa0a09fc0a50422 0xc4428485890ac6) (w 0x18041d8813f0be2 0x10bc23b84830992 0x17bc2e682630916 0x2740c285d7027a))) (q (q (w 0x27605281350422 0x4d412c81c30395 0x274052c6830d02 0x4fe09a8687013b) (w 0x22d417841478422 0x6f4052813d04fe 0x2742e3843b026a 0x9fa052c13f0422)) (q (w 0x4d40de80a502f2 0x2760a3809d0b8e 0x11ea052c1b10c01 0xfec17c844904e2) (w 0x4d604e84f30afe 0x49209fc1bb0f21 0x67402b81390452 0x51e267815d0342))))) (q (q (q (q (w 0x115a0b7c4cf0cb5 0x2742c04185813a 0x3cc1258232831f 0x3b6076826e833b) (w 0x11320d0c06d0de1 0x27422a81d30322 0x6c633d86008323 0x18020dec31f0c01)) (q (w 0x11cc30041c388de 0x8ce1ed86008423 0x180211fc6390c01 0x27413a425988da) (w 0x78e22c81e284df 0x124a13ac4590659 0x27424a427b813a 0xade18c86008507))) (q (q (w 0x1802163c4590655 0xc8c30042cf864a 0xb5e04e844285a7 0x12e216cc09d0979) (w 0x27425d42e3813a 0xbae242860085cf 0x18020eec1dd0c01 0x11641ee42ef8d6e)) (q (w 0xbfe22c866a85f7 0x14ca183c7190c01 0x27437c4313813a 0xc7e22c86ae8633) (w 0x13ca047c459011d 0x27424b4323813a 0xc9e04e84cc864b 0x18c2195c09d0b51)))) (q (q (q (w 0x2742d5432d813a 0xcde04e847e8663 0x1c3219dc4590f09 0x2742d0433f88b2) (w 0xd1604e87868683 0x1e2a1a7c4590ff5 0x314300435588b2 0xd6e22c876a818b)) (q (w 0x18021aec09d08bd 0x140c300435f9046 0xd8e43b860086c3 0x18021b5c09d0df9) (w 0x2743a3437f8c12 0xe2622c87988707 0x18021c5c6730c01 0x2742dd43938a0e))) (q (q (w 0x8d604e82348743 0x18021ddc4590f2d 0x2741a5406580ca 0x79622c81e48697) (w 0x154200ac4590029 0x116408043bd88b2 0x2e00586008203 0x18021dfc09d0c21)) (q (w 0x9a43004305860a 0xf2604e86dc84d3 0x97209bc09d026d 0x27422a425d88b2) (w 0xf6e04e840c8797 0x109a11ec09d0479 0x116412743dd88b2 0xd3622c834c849f)))))) (q (q (q (q (q (w 0xeda1efc4590da9 0xc7430043b7813a 0xf8e3e18600863b 0x3a204bc459012d) (w 0x68c30040e988b2 0xf9e3af86008347 0x412010c0210c01 0xde4300410588b2)) (q (w 0x816102860086f3 0x7ba0a8c45902a1 0x8e430041ef813a 0x7e60fc86008473) (w 0x180205cc4590171 0x27415841db83b6 0x27604e82b28563 0xace0438109022d))) (q (q (w 0xc4a083c1070249 0x19c09243e983a6 0xfb606b807a87d7 0x70a1f8c1c90421) (w 0x1a3439341c38616 0xfe40e281ca87f3 0x99c131812c8397 0x14404041cb8396)) (q (w 0x64411e43f9838a 0x4ec0d581968323 0x6ae090889b09c6 0x15c41eb888908c1) (w 0x3ac0a1814109ca 0x64418981f701de 0x161c193851f03a6 0x1182077c4b10656)))) (q (q (q (w 0x79c0f588031012 0x57c27281ab0ae2 0x29c08e834b0796 0x147c2c380ef015a) (w 0x12c4193832b0a2a 0x22c0e740a783a6 0x22e1a3872b013e 0x19d204fc47707e1)) (q (w 0x14c413740ad899e 0x11408940ef864e 0xe34196403b8076 0x64601d812c808b) (w 0x50c0fb81d30bad 0xcac27585fd0b9a 0x123c10841ab893e 0x2c038826503c2))) (q (q (w 0xb841a641e7827a 0x98403841eb8086 0x3e407d81e703d6 0x1b1c3128381070e) (w 0xd640688625009e 0x4f400180c3018e 0x79e13a800a809f 0x2c32b833b0355)) (q (w 0xa3400782c5027a 0x1cc08b804905aa 0x1340bb83010b8e 0x31c0508279036a) (w 0x1b2404d80cf009e 0x98409e80030186 0x2c24f823c8093 0x9f405080cf00e2))))) (q (q (q (q (w 0x3ec07c826101ca 0xc06380c30092 0x6d40cd404d827a 0x132027c003027a) (w 0x10c02785c700d6 0xfa201ec049007a 0xf439a4049820a 0xa2c1e081e6809b)) (q (w 0x1e2407b8114809f 0x8cc21e821280e7 0x6c40c3827e8187 0x3c0da816705e2) (w 0x2202063c13d044a 0x841e940cf84b6 0x66e12d83628043 0x137a0d5c43d0409))) (q (q (w 0x14d2031c06900c6 0xe5c1ce802f059a 0xdd41b986df0706 0x40c0a7402f8622) (w 0x4b2034c00f099e 0xf140448419038e 0x73c1bb800902ce 0xe8c1d282eb051a)) (q (w 0x31420f82c1073e 0x226267823307ce 0x3160d6854d0799 0x40e12d816b0775) (w 0xca0d6c0b70551 0x27c189403385a6 0x1c01e409f864a 0x71e21f8342807b)))) (q (q (q (w 0x53a0f3c1e70651 0x1104110414f887e 0x174c1a585ca83d7 0x84e0de83aa840b) (w 0xc8a110c02308d5 0x11dc0e14225893e 0x8c20e1c6270f02 0x13ac278887b04da)) (q (w 0x8c60e9832b064e 0x996149887f0659 0x9be2f180f30ba5 0x16c06086670d29) (w 0x180c34480f303a6 0x9fc3c885d7048a 0x3c0c685f10e6e 0x57434c880280b7))) (q (q (w 0x9b419383cb0a3e 0x3c26780f30696 0x17c4093805b0bca 0x9f61e8802103be) (w 0x96c093883d001d 0x16c096827d0bae 0x16e1e88021024e 0x5e40b782fb00bd)) (q (w 0x49c007818b00da 0x4f439383d10042 0x19a20c5c05b0b9a 0x17a0b7c16f03f6) (w 0x5bc17d853d02ce 0x49c007832709e2 0x173409e87270042 0x10c5f101e6))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(5,121510666362994),(7,14966702233),(8,12953542801),(10,8191336271652905345139),(13,69521425977625283500105928),(14,999917878962176135),(15,864787895008985224),(16,67405658016647719831429174),(18,7969898747490334834823),(21,7933018772341022417032),(22,138555110105305),(23,471006293562156441565990066588628354744326),(25,64986330538815023928729714),(29,990903528989032587),(30,106113409409163),(34,549486988798509078),(35,1121499123901980838),(36,56220843407665797922218006),(38,7932969232745121374354),(39,8154429270511741804690),(45,122609976344631),(46,8855473083362116239447),(49,213858165866511),(50,1099002566376079474),(52,1035950522728104089),(56,66498963705999737037684882),(57,8080574727574888022163),(58,1657393389933232205),(67,990895282651816076),(68,616563963258436372492788818034),(69,1103506163989913714),(71,67103426741923787801411699),(74,981886983751221391),(75,67103463626397585247453299),(78,37783396492986988374745143),(79,519971693201983486224962609174),(81,999917328266371207),(82,1035946121862733938),(83,517976083514449967),(85,11437373171306787553299),(86,1004405533053411494),(92,6863013050369298194547),(95,8486502191233452327059),(96,14966857885),(97,127007150530674),(98,864758204033712175),(99,9150657039879751802994),(101,31131869222130632009891854),(103,102816082534547),(116,112712425103475),(118,104584702257708410690265107),(119,549474892694093872),(120,16711630971),(127,71939166783244619765596315),(128,67103463626397587461988467),(129,102816552296563),(130,102265118482547),(131,2029367048981885141006),(140,990897483755503756),(147,152),(148,1085497268139327664),(150,1573020),(151,9150449853955188408377),(153,6936818031167041331340),(154,4501550551668355571777),(155,1072075721242671580855396352014),(158,1581239),(159,1121502421832638609),(163,6288255146238597554532786523955222),(167,126456052449455),(168,76171514199764863985188979),(169,8117274542246028517515),(171,11142090152090762821673),(173,3874104517194863247384),(178,6494042130202483630215),(182,11745239179),(184,15168135343),(185,1957934),(186,25570050170),(189,127005338419345),(190,71334740861516985543000203),(194,11806425149670160793647),(197,122609976451248),(199,549501283926147120),(200,990903531337842827),(201,11142342363015744405542),(204,139102919041089),(205,842273747042017394),(206,94905289075256004283162674),(207,792729753094504590),(208,61057211016662830317445259),(209,995413728706117746),(210,1040455773099319471),(212,131957033328807),(213,15503908978),(214,67103537417881881115041939),(216,129757875617906),(217,63144820480378559020930836576309092412),(220,1581208),(222,120410953375858),(223,7969961800084342595720),(225,7627032830268672713277070407041111),(227,11745239182),(229,2072817),(231,124258908258418),(235,8855473083357954695207),(236,6936818045460960985222),(237,986406525491798130),(238,100617327632498),(239,14967038075),(241,100067571810419),(242,8486340044604436758643),(243,995415378645115026),(245,9150666051479267565703),(247,36874451373277652713791514),(249,136905372786896),(252,127008157302898),(254,959382729375531144),(256,1932160244524965910),(258,58035302350015978734583834),(262,1067474068503216268),(264,134154512908402),(265,8191345281056015335538),(266,11437499272096353927190),(267,14631256187),(268,16980123793),(269,16912957563),(272,7564079385067643846791),(274,27717746803),(276,93693927983656080322551830),(280,36876480542149558088843286),(281,15504007282),(282,549472143847800858),(283,4611951758295139794958),(284,127003996086386),(286,67071954305038),(287,842271545871089778),(292,547222695745580433061920735368),(295,114912723812467),(296,37783396483980339681173563),(297,4787193425973211725245750300614796),(300,124808731189362),(302,569519521498016848592064020595),(306,549495785227108366),(308,1042382087290659613793833115686),(309,309521886523477860438751641665),(311,981890284365807643),(313,120956816408724),(314,981901281160478835),(315,828762948696744074),(317,1693419988130267224),(321,1693419988130267192),(322,216059672625224),(324,74055451198996003905839258),(328,1035949974918717653),(330,16174997618),(332,4462667441652123926058495919726737),(334,990878239617548315),(337,1288079525166833686),(338,1278104),(341,97863179329587),(343,1010262439420710375717817466898),(344,931042135182645058132087799873),(345,66498963705999737037619338),(346,1139547610090487922),(347,118211795902578),(350,139103187984561),(355,963886882650996851),(356,1071959527396614283),(358,183624683593798),(359,120410684416114),(361,118211661160562),(363,1657386792527921232),(364,14020088513050138345532),(369,14020088513050675347516),(371,14020088513050675216444),(373,136905641074802),(375,986406529451376754),(381,15436898419),(382,4132449019414960472080),(383,136355885293683),(386,990912328974811250),(387,9298276030116244635762),(388,13577348635934797389872),(391,34759827421229969580310534),(393,549469944556175382),(394,12618090917005437362198),(396,549487538889867319),(397,999917329071677587),(398,842273745229897842),(399,9335169523761758765171),(401,3383418),(402,549505682778030136),(403,3539066),(405,3440762),(406,3506298),(408,3473530),(411,931043344219167655751412547668),(413,69823657419017042332819571),(415,67103500542410331765948531),(416,517970588104065111),(418,27716902971),(421,517946946456313882),(423,569508639874179046496250413171),(424,846853145309220564801958363154),(426,6863013045421294633075),(429,6899902034917157068915),(430,549502933931933778),(431,1135043460707270770),(432,986407080079450226),(437,549472143847866394),(444,986406526431354994),(447,986406529921523826),(449,517963989893300238),(452,129755929460851),(453,1139547609419415666),(457,127007150391410),(460,616563963369134864528970277043),(464,4501469454986541129742),(475,549502933931802674),(476,3431499767861029175324),(478,569519521498012310903213572211),(479,4501469454986473979918),(482,124259780763823),(483,8117274542246364078220),(484,549489738181656602),(487,12550815898),(493,549495785294323734),(494,9187460449436949430387),(495,981904029939548275),(497,1121520566325100658),(498,31435871654537908059422734),(501,157231907782663),(502,65591900248760962237186188),(503,563009333223759931),(508,1085481869942857864),(511,9335052420824927043738),(514,4501550551669362327608),(516,9150670557826466250928),(519,562985691509047338),(520,138553096355963),(522,1278096),(527,124259512213643),(537,27918860410),(551,869297544769175709),(562,7504798599357526065962573810253864),(565,923349533773119624),(576,503638508551674704137137408434187429863463),(588,106115422724235),(591,14630740083),(623,213856219643910),(625,26038665256),(626,222652312666118),(627,224851335921670),(629,3449143),(630,9334759651111194468489),(631,3514655),(632,3547451),(636,1292558934397468686),(637,136352328237113),(638,3547423),(650,3547439),(654,3449175),(655,3547447),(659,1818726),(660,13208332681419566800943),(667,3285347),(669,9335052420824926757018),(672,129757540114602),(674,1824024375511933004),(675,12953444509),(677,3481935),(678,3514703),(684,3514711),(689,3514715),(691,1121523864993988761),(693,128108541304966),(694,126455515504777),(697,3449191),(705,4501550553319300980824),(707,3449203),(715,563016481593065532),(721,563016481593032760),(736,765696606766293043),(746,999917878961627271),(765,1573016),(778,95667176218673),(779,14832836817),(782,136354877808745),(784,12482994203),(786,119311441690777),(787,13872496542763753201752),(789,119311240405195),(790,11142297321521979711530),(791,828762948495417479),(799,999917328803635350),(805,8117553798961654112390),(806,120407060603014),(807,105561505374267),(810,1581240),(811,12953542810),(815,3481903),(817,224854087524358),(820,1040432131183337622),(822,3416445),(823,14020088512500852293692),(843,15973564605),(853,67103316034431699526033555),(856,7674552679528794251400),(861,130853293105227),(875,1071960077957988527),(876,999919527894032538),(884,27506272503542194532073478),(889,15973761226),(896,8486502191785355919560),(899,13208413754460270772294),(900,1892574),(901,74962256325246109492125894),(907,999920078253867213),(909,1974494),(911,1071986468854644940),(915,1573008),(920,8523395679382683172999),(923,12953542832),(927,999917328870269063),(930,139103053611165),(937,8191327264457341984921),(938,8191322758108935299207),(946,139104395952285),(955,118207768879242),(956,63475173277808086433841299),(959,27506272508045244403736594),(960,1540287703315832914),(964,121510733349021),(966,132505379938449),(968,136902151110809),(969,1121523865061171353),(973,129757540073547),(976,792719855811936392),(987,8191340768109532520602),(990,12953550993),(999,1612413468148555814),(1000,136355549880537),(1007,1139531114798768285),(1010,999920078253801619),(1017,8486502191235264069766),(1018,1040432681274695830),(1020,7969822188495894134931),(1025,11437499272096421175334),(1029,16175087818),(1033,126456051392551),(1035,1504258906229702670),(1037,7674768869354344947848),(1043,8191340768108727459987),(1045,16980394159),(1050,127558852591782),(1056,16175087791),(1057,999920078253432971),(1060,7969898747490334834833),(1064,1085481869942857870),(1066,1504258906229653551),(1070,8597218688323234226386),(1071,1818799),(1072,109411071762566),(1079,13872496542763753201720),(1081,8191345281055143190685),(1091,1396163716999208998),(1096,106115489980561),(1100,213858971246598),(1101,213858702778378),(1113,130857051857066),(1116,128102769434758),(1119,1071959527396614286),(1121,990895282651873425),(1123,119859250946183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x62c01086d70bad 0x133c02d85cd017a 0xf440ef8127001e 0x6dc0da87268043) (w 0x49c007802100b7 0x17e2cb86028043 0x8f2093c2270091 0x226c11e416f80d6)) (q (w 0x1c406a87a08317 0x3642ea41df84f2 0x8402880090236 0x28c3d0878903f7) (w 0x89e01080090046 0x1e2406a863f0101 0xf407d81170222 0x6e40108051044e))) (q (q (w 0x212206ac26104f2 0x264039827d870a 0x6e413080d5016e 0x24c06d836880e7) (w 0x14415981110492 0x8400380b70132 0xda419c81e681ab 0x206a124c0710042)) (q (w 0x92431280db0c2e 0x25446140db80e2 0x3641b481e703be 0x35401080db0136) (w 0xf400440db84f2 0x35402680da807b 0x98403981b904f2 0x35609e810280e7)))) (q (q (q (w 0x8c3d0800b03f5 0x126422780d50012 0x1264099822704ae 0x1cc227825700a2) (w 0xeda039c1c10372 0xb4c18340d583a6 0x841af81e10636 0x175c073834a81b7)) (q (w 0x4f42e682550b8a 0x77e3de824500e6 0x4f40dd81ab029d 0x18743e785fc83c3) (w 0xcac2b981b101b6 0x61c3c8821b03de 0x17340e0826302f2 0x175c0738245027a))) (q (q (w 0x77c0f085c70b8a 0x17fc0dc80730f7a 0xa52039c7bd04aa 0x62a039c07303be) (w 0x4ec0a084e31132 0x14540ca819702be 0x2dc01e40db864e 0xf603984150372)) (q (w 0x189406f801306d9 0x4ee01080bb00aa 0x15401588610d55 0xe409d80090126) (w 0x6e401081150236 0x10541308073082a 0x2ec012403980e6 0xab41b64025870a))))) (q (q (q (q (w 0x9401e80df00ab 0x6e40108789070a 0x9601c8073082a 0xa4010838500a9) (w 0xa601e80730372 0x9400585a30c09 0xe143a28371040e 0xe406f821f0c06)) (q (w 0xf401480dd082a 0x2a014c1b900e6 0x60408888c70206 0xe41308025027a) (w 0x9fc0148073082a 0x96039841504c2 0x22e2014c0210e35 0x84071836d0026))) (q (q (w 0xe1c10f8793009a 0x10540dc80250132 0x2ec01e401380e6 0x204c1f240398372) (w 0x8438485fd0c3a 0x151c2e3861500b2 0x17fc2da813d0026 0x1054014836d051e)) (q (w 0x9432a80d900e6 0x4e01c80210372 0x149a012c0210e11 0xa601085cd0742) (w 0xe603f82df00f1 0x189201ec0e90355 0xc142fd87270442 0x1360ed83610026)))) (q (q (q (w 0x1343c483850bf5 0x136009812d06c2 0x17ec09680a30f11 0x17f202ac0130042) (w 0xe9c17284210612 0x5c010873f106a 0x202c2ff40598032 0x5c41a805905f6)) (q (w 0xe9c191857f0032 0x4141c386030e7e 0x840d380fd009a 0x14c040805500f6) (w 0x17ec011812d0c4a 0x1f4200bc0130e4e 0xe9c17280170896 0xe1c02a80210e7e))) (q (q (w 0x1894029807b0102 0x1c9c2fd8023025a 0x5fc08b40178026 0x14c0408017009b) (w 0x8c09680550c4a 0x5e00985fb0e4e 0x1ea02ac04d0101 0x5c02880598baa)) (q (w 0x17ec09687270046 0x16200bc0130042 0x4c39380210046 0x17ea02cc0130bf6) (w 0x14439340738026 0x4c096801300b2 0x4b401183f880b3 0x15203fc0130e4e)))))) (q (q (q (q (q (w 0x14001831d0212 0x1c9c096805300f6 0x65c134850e80ab 0x15c1fa81430bca) (w 0x3760d585fc81b3 0x17fc02a85cd01b2 0x1cfc00a804f00fe 0x180c00b80050042)) (q (w 0x171c04081a7070e 0x14c011807b00de 0x4c393812d0c4a 0x5600985fb00b2) (w 0x17ea00bc0130e4d 0x5e00980170046 0xd8412c823b0565 0x74001824f083a))) (q (q (w 0x5dc16e82df08d6 0x28c146803902fe 0x2ec06f809b0baa 0x5409685fb002e) (w 0x13c00987270042 0x84051801d051a 0x2ec06f809b000a 0x4c09685fb002e)) (q (w 0x130c1d48410803b 0x17f40d383f5031e 0x6414d83570072 0x180c30b801705ea) (w 0x189416e862b070e 0x741c0878d0bfe 0x4c00a87270bf6 0x1d542fd40178042)))) (q (q (q (w 0x179200cc0210026 0x10140c7803984e2 0x6f4208404f87ea 0xdc417a804f01d2) (w 0x17fc1c386030c4a 0x17ec00e83810f1a 0x15600980150e4e 0x17f41c082750355)) (q (w 0x185c16e84c300aa 0x5c00c8005002a 0x4c2fd801d0c4a 0xf5421e870a80b3) (w 0x164182847906ba 0x181402a85fd007a 0x5c00c830b0986 0x18ac1c386030c2e))) (q (q (w 0xe043c6862505ba 0x5439385fb003a 0x99c24740178026 0xe041c3812d002e) (w 0x5e00985fb003a 0xbd402780c30bf9 0x17fc1c3860306e2 0xe0431587270f1a)) (q (w 0x5c2fd8015003a 0xf7c398403d8026 0x12ac027803d0bfa 0x21cc12f86050be2) (w 0x4b417a8005002e 0x180c30b83710176 0x1e342ff862b070e 0x1c9c2fd801d0702))))) (q (q (q (q (w 0x5e0108013002a 0xa6c1b782750185 0x17c4255804f0bfa 0x1426488730c0a) (w 0x180c1b880bb05ea 0x17fc16e862b070e 0x1c9c1c080210f1a 0x543128617002e)) (q (w 0x4c2fd801d025a 0x173406a812e807b 0x20d400c814d0616 0x9ec2fe83f30536) (w 0x164c2d18479009e 0x41426583230c0a 0xf4159830505fe 0xb7c16e85ff002e))) (q (q (w 0x1894301878d0c56 0xdc430b83870702 0x17ec0968727003a 0x4c001801505ea) (w 0x4c096864b0007 0x9c406d85c6802b 0xb9c02481a103d2 0x167408f811d02ba)) (q (w 0x74c1a2836b081e 0x175c09685e50496 0xc00480130e4e 0x5dc0c18388802f) (w 0x173405e863f0102 0x12c1d88021002e 0x1c9c2fd8789004e 0x2407d80150346)))) (q (q (q (w 0x5e009812d0006 0x2643c486251091 0xf0400b8019816e 0x1c9c09685fb002a) (w 0xffc30240158026 0x4b4010832101ee 0xf0c1d640178026 0x5c00480fb0c0a)) (q (w 0x4b40018021002a 0x12c02640158026 0x9cc1e08018803b 0xc16280090132) (w 0x4c393812d0bf6 0x4c09680150c9a 0x9b409340158006 0xf1c13a40198696))) (q (q (w 0xf614582db05be 0x1260df809309d9 0xe1c301809d0355 0x24c13a404d8bf6) (w 0x9414f403d807a 0xdba012c2a70006 0x4c02640558042 0x13c06e404d8496)) (q (w 0xe1c30183710bfe 0x15401e80130bf6 0x1c9c3c6812d05ea 0x4c2fd86250702) (w 0x3bc0d3801e807b 0x44c1078245012a 0x2dc06885cd00e2 0x5401e80d3017a))))))) (q (q (q (q (q (q (w 0xe1c3018025025a 0x17ec31282df0c2e 0xadc1b2401f8026 0x843a9403d8042) (w 0xce414e8018809f 0x841b683650142 0x1e3401ec09b007a 0x12c2fd804f0b9a)) (q (w 0x1560098727025a 0x10c0cf81b102a9 0x334181811305ba 0x1b40db8079004e) (w 0x1c9c096804b0bf6 0x16415185c680b3 0x13c2f8832d09de 0xc00480550bf6))) (q (q (w 0x23c1b680a10bae 0x4c00f836503ce 0x15600a80250042 0x152021c0430725) (w 0xc004804b007a 0x17342eb8727025a 0x17ec012801f009e 0x2dc1b6403d8026)) (q (w 0x84012801f007a 0x4c2f280130bf6 0x11e413585e4803f 0xf605f834e804b) (w 0x179410785cd017a 0x4c0018021087e 0x243bb87f880ab 0x15420b871f0586)))) (q (q (q (w 0x21bc10380250842 0xbec039800307ea 0x541128593025a 0x4c30184790bfa) (w 0x11e432782e2804b 0xa2c14f808e80ab 0x17fc21b871f050e 0xbec0018021004a)) (q (w 0x167430280550842 0x175c00a8603044a 0x71409440258026 0x9ec2c183f30bfe) (w 0x1c9c00f802506e2 0x167402a842108f2 0x8942c986050c06 0x4c2eb80150bfa))) (q (q (w 0xa7c0248366804b 0xb0c14380090eee 0xc01084170e3e 0x1260098727025a) (w 0x6bc050803d0051 0x842f2806b0546 0x542f885d70006 0x171c009832d09de)) (q (w 0xa142ae4029887e 0x1014141833506f6 0x179413882f705f2 0x124210830905ae) (w 0x3241a483f50052 0x164c2bf860305f6 0x4c01285fd044a 0xa62ff801500e6))))) (q (q (q (q (w 0x18943a2842d063d 0x72c0148381070a 0x1cc009812d004a 0xa605b80a4804b) (w 0x17fc20280390611 0xb0c17284210852 0x189430183230afe 0x1c9c02585fd06e2)) (q (w 0x25400e40398026 0xa7c156808100f6 0x8401c803d86da 0x12c00a800b003e) (w 0xc03980290012 0x4c3938025025a 0x15c1d085c68073 0x20403d81a7036e))) (q (q (w 0xb5a024c04b019a 0x10a42ff861d05d2 0xa34172823d0842 0x17c418582b7073a) (w 0xc8c2bf832d0ac6 0x164069870080b3 0x39404a807b004e 0x173402481130076)) (q (w 0x12c01c80a1017a 0x8439385fd0012 0x4c096801f0006 0x9401480150016) (w 0x49c2e6402580e6 0x129c05080bd040e 0x23c015856b077a 0x6c1488287004e)))) (q (q (q (w 0x4b400180210016 0x4c2fd83870e4e 0xf7442e85668037 0x2f42e68127040e) (w 0xc01083bd0142 0x212412e402b870e 0x2dc04c831b0fe6 0x4b400180210056)) (q (w 0x4c2fd83870e4e 0xae00a80250bae 0x54c0bf809500f9 0x173201cc04b00e2) (w 0xe401e80bd0092 0xac01480090096 0x5400180210036 0x17f42eb8727025a))) (q (q (w 0x4c00f85fb070e 0x5e41c4401b804a 0x841b480930222 0xc92012c099016e) (w 0xa63018371040e 0x1734009804d0bc9 0x56a015c6050fea 0x164c035827b01b6)) (q (w 0xc8c0d3824d0496 0x1dc03e85a30b2e 0x11e4014802b0b8e 0x941b883870c06) (w 0x14c17082d50016 0xa342eb85f10c0a 0x7c00a80030e8a 0xc6c05b80070192)))))) (q (q (q (q (q (w 0x1e1d880210036 0x1732012c06b0705 0x942e386690696 0x8e40c382e50572) (w 0x175c2f8836f051e 0x3940498091048a 0x1c02981130236 0x7c00a827d051a)) (q (w 0x8400d831b016e 0x4b400987270132 0x17c30240078026 0x129c0d48354804b) (w 0x173405e804f043a 0x175c01281510696 0xcec3a283b1000e 0x6c01080150016))) (q (q (w 0x17c40798013025a 0x1d1430285d70496 0x8400a800b0676 0x1794009812d0036) (w 0x6dc2e340258026 0x46404a80a700fa 0x7c1378205048a 0x2402580150bae)) (q (w 0x1c9c0968003000e 0xa62e68013004a 0x46c1b4809b04e9 0xd2c00c82450142) (w 0x173401480f30042 0x1c004804b0bae 0x94393812d0006 0x6600980150be2)))) (q (q (q (w 0xda413a809b0071 0x7c00a8021017a 0x1c0048727025a 0xa601280130006) (w 0x6601480190bfd 0x214420480950419 0x7c00c81f3038a 0xc00380090096)) (q (w 0x940098727025a 0x6c01080150676 0x44c0c880428033 0x1c004804b0036) (w 0x4c393812d0006 0xe4a014c019004a 0x33403d8041007e 0x24025801b003e))) (q (q (w 0x643938003000e 0x66009812d0052 0x5fc0c3817d00f9 0x641b68297051a) (w 0x12c00d8021003e 0x1c9c00180070012 0x4b4014809b004a 0x60c12940198026)) (q (w 0x1ec03e8027051a 0x26c00c8119012a 0x2402580250052 0xc009812d0e4e) (w 0x66003801f002a 0x46408d809507d9 0x165a012c727025a 0x1d14302800b0c9e))))) (q (q (q (q (w 0xe1400f80250762 0xe1c30180150bae 0xc00380090096 0x4c00c8727025a) (w 0x1d143378604804b 0xa62014c12d0762 0x10cc3368029003a 0xe4c00ec727025a)) (q (w 0x7c020803f012a 0xe1414680150036 0x241c386030702 0x4c00c8003000e) (w 0x15200ac025048a 0xa6009842102ea 0x4b4025819105c9 0x43400e402b8e4e))) (q (q (w 0x18140d580290056 0x5403d80d704ce 0x180c0258025048a 0x1c9c2eb8009051a) (w 0xe041c28387025a 0xc00980070032 0x4c2fd801b003e 0x5625885d6800f)) (q (w 0x12b400b83790011 0x5409685d7042e 0x1e0018013000e 0x9c1bf80410d61) (w 0x1b640d687890012 0x3f40de821305de 0x4b42fd80030042 0x5e00380130e4e)))) (q (q (q (w 0x3e4025800b022d 0x264019400b800e 0xc004823f01ea 0x4c09685fb000e) (w 0x5c12d800a8033 0x4c09680190e4e 0x78c120400b800e 0x2407c816903b2)) (q (w 0xc028825b0266 0x1c9c09685fb000e 0x138a001c00b0026 0x82409b800780c6) (w 0xafa005c2710416 0x55a000c0010a86 0x841e9401382b2 0x660e482aa802f))) (q (q (w 0x6e0a1852903ee 0x27a00ec3c30b89 0xa3200fc32d0402 0xf8c0e780890732) (w 0x1bcc16083a303f2 0x53a012c4cf0466 0x3041524029836a 0x4f4014402b8bf6)) (q (w 0xce31085f08053 0xe60a580cf0011 0xac007814902f5 0x7dc09c817a8077) (w 0x2c4193851f03a6 0x2b201ec0210bde 0x3f41ad8039036e 0xac007803d0bae)))))))) (q (q (q (q (q (q (q (w 0xec2e6802107a6 0x51a01cc12d0e4e 0xac007823100b6 0xc9c28f832d09de) (w 0xee01085ef0162 0x12c430287df0bad 0x4b401c849f0952 0x85201cc02b001e)) (q (w 0x1f7c096403d8162 0x12a425886050bae 0xfe015800f093e 0xe7c1e28051010d) (w 0x5c405c86f30012 0xac00784cf083e 0x1c9c096803905f6 0x1792020c02107a6))) (q (q (w 0x1042e6803f0076 0xac0b8800e8077 0xec2eb803905f6 0xee2a384148073) (w 0xe942eb85c1046d 0x1a5c30285c500ae 0x151c10c8167038e 0x6ec44880170e6e)) (q (w 0x133c2e680b10076 0x8401c813d0bde 0x38201cc02b001e 0xb400481cf011a) (w 0xe8c111882b0116 0x2104032841f03d6 0x133c11986f3034a 0xac00780390042)))) (q (q (q (w 0x3c01c8025002e 0x123a016c0170056 0x10641d2839f0512 0x69403283c51056) (w 0x133c11986f302ce 0xac00780390042 0xe4012802d002e 0x9600b802b001e)) (q (w 0x77405a80f70ef1 0x5b40b28009059e 0x3c0968727036e 0xb601c80170056) (w 0x53a01fc0b10b99 0x5c015800f057a 0x198a020c025005a 0x7d42a98235028a))) (q (q (w 0x69c1b98317028e 0x1140e884ef0a3e 0xcb419380ef003e 0x92c01f82930626) (w 0x180c2e684fb0436 0x18142f285d70bfa 0x3c01c802d0082 0x17bc00b838f0056)) (q (w 0x9da00fc0250042 0xe40b6800903ba 0x874007802b0c5e 0x7e00f87270056) (w 0x7c01280690055 0x3fc11f83ce803f 0xb2445f81b700de 0x3c01c84cf02c6))))) (q (q (q (q (w 0x7c39380170056 0x6ec0638280802f 0x3c01c84cf082a 0x5a00fc0170056) (w 0xea00fc01f0182 0xac007801f027e 0x5e42f800f802e 0x1c2200fc00f0e35)) (q (w 0x13942864021801e 0xae00b85c6804b 0x992011c02303f9 0xc2c15c80450246) (w 0x17141e1853b075a 0x3c14980e501ce 0xb2c01a8000805b 0xba01ac81705e6))) (q (q (w 0xa4c0768315015e 0x15642a684ef0682 0x54017c32d0ac6 0x17bc30180210bfa) (w 0xb6200ac5f10006 0x1ba201cc39b0d76 0x19c03083db06ea 0x17bc1ce82650242)) (q (w 0xdd43bf403b8006 0xec1c88781008a 0x156407683b50766 0xa4c196856309de) (w 0xe201fc0030bde 0x8d40ae803f086e 0x17c40e586050496 0xcb42b183230b3a)))) (q (q (q (w 0xaec2a283368073 0x164c1e4839b061a 0x15c419685630646 0x1e02020c5370b16) (w 0xb3401d85450722 0x15642a685710082 0x17bc149832d0ac6 0x151409a403b8006)) (q (w 0x92c01f80750366 0x1c1c1ec85710076 0xa4c01c85ff07ea 0x14bc2f880030bde) (w 0x15cc191859d0afe 0x9c418440398656 0xee3138405096e 0x842fe80150071))) (q (q (w 0xcc30185d7042e 0x17bc1ba8134802b 0xccc01d40398006 0xe403a82510772) (w 0xfd419185930afe 0xc01685ee8077 0xdcc16582fc805b 0xf6c40b826506ea)) (q (w 0x153400185ef0076 0x47c0168605065a 0xe3c0958131023a 0x4b2016c6030bfa) (w 0x54095801d0eca 0x116c17b82b08077 0xfac1a98061061e 0x15fc00185ef024a)))))) (q (q (q (q (q (w 0x156427783230b26 0x2201cc039065a 0xcfc3f283a90046 0x28409082650572) (w 0x4b42fd88430072 0xfd4095801d0e4e 0xa4c19585730e0e 0x3c00185ef0bfa)) (q (w 0x15142b883d88013 0xae417682f70047 0xf6c1a9830b0752 0x1c1c19685590a9a) (w 0x17bc149832b0ae6 0x70a01cc00f0006 0x48440b82f70046 0x1c1c1ea80090072))) (q (q (w 0x17bc149803b0bfe 0x15642a683230b26 0xc1958573065a 0x175c01686030bfa) (w 0x54095801d0042 0xdd418740098c0a 0xf6c1f5835300c2 0x99200ec293024a)) (q (w 0x108400e81210f36 0x11e42cb82e305a2 0x167400185ef05f6 0xcb42ac84ef0646) (w 0xaba00ec15d0bfa 0xd4c030808509ce 0x1564277812507d6 0xb2c01b80008047)))) (q (q (q (w 0x2bc054881704ca 0xa4c00e80230242 0xcb42a680030bde 0x92c11a836b0bfa) (w 0x175c301802d0012 0x60108015071e 0x154c2a4851d06a1 0x47c0758663006a)) (q (w 0xc2f78293023a 0x86c0cc812c8013 0x62f280150002 0xa3200ac00f0e2d) (w 0x8ac27c401d8542 0xf2011c107024a 0x8a41df402d8286 0x17bc058811f0286))) (q (q (w 0x5c2e3816f0006 0x842fe832b09d6 0x173400185ef0162 0x840144035827a) (w 0x5c06585c68053 0x47c116822f0bfa 0xc2f780b10042 0x5e01a813d0b9a)) (q (w 0x171c409806b0045 0x2c401a80170052 0x4f400185ef0b9a 0xeb200bc5d70042) (w 0x3c1d74023801e 0xd600788268053 0x14ea01bc00f0f6d 0x3c0804039801e))))) (q (q (q (q (w 0x3e00780968077 0x79201ec18d00ed 0x15042e3403f831a 0x10e0c6856c8083) (w 0x17ba024c18d00b9 0x5c000404b8006 0x2e055800a8003 0x92026c0b309bd)) (q (w 0xc400681610106 0x18b440181f103ea 0x1202006c1430742 0x17640e98803048e) (w 0x960d78185001a 0x32027c0170bc9 0x134271400d835e 0x175c0e980ab03ee))) (q (q (w 0xc4006820b0412 0x3c40a183a10c5a 0x1192006c1af0002 0x74c012820b0412) (w 0x3c4248800d0bb2 0x3602584b50002 0x176c0eb800b1005 0x14bc0f6804f001a)) (q (w 0xc9c28f85150646 0x3c4015832b0b0e 0x14a2005c04b0002 0x17f4025832b0ae6) (w 0x7b415a83d501e2 0x2e015800b0002 0x6241f783b10231 0x39402088b30842)))) (q (q (q (w 0x92c207834b02ba 0x74c30281730bca 0xbec00580170bae 0x17f401685d6801b) (w 0x34193851f0096 0x72006c00101e2 0x108c1d883b9002a 0x11dc17582e305ce)) (q (w 0x5140044015871e 0x8440e4836b03ee 0x114185832f002a 0x92c2ff80b10632) (w 0xc8c2ce838f0bca 0x42c30283270a3e 0x12c2fe8293025a 0x157c1fb837c8013))) (q (q (w 0xc3403084e707c2 0x11411e83eb0032 0xcc0ce80ed0632 0x17c42f285ff0162) (w 0x17ec06482930012 0x5c2fe85d70c0a 0x12c006800b0922 0x156419384f109fa)) (q (w 0xcac2b9832d0ac6 0x8400f800101e2 0xcf404c82c68013 0x2e1e18039022a) (w 0x874004803f0b99 0x242e680170bf6 0x17c2006c02b0002 0xdac07283950052))))))) (q (q (q (q (q (w 0xc2c1c586050496 0x7241ed804506e2 0x87410181ff0142 0xae402582930bf6) (w 0x6bc0358196802b 0x6409c80148033 0xac006804f10aa 0x17f4198865f0a96)) (q (w 0x173402580170bae 0x8400080f10012 0x5ac000c01f0bfe 0x3607e80008013) (w 0x200ac25f0001 0x195c00040178486 0x7601a80008033 0x2008c0110001))) (q (q (w 0x11c00040258076 0x60cd80008053 0x197c1df8013000d 0x57400b40078662) (w 0x7540e680070027 0x50c44381f70392 0x2c419584eb0bce 0x5e409802a800f)) (q (w 0x7dc0c981c90025 0x12c0588007002e 0x13ac198865f0b9a 0x642ff802b0656) (w 0x17ec00a800a800f 0x1814005c003025a 0x64003849f0952 0x6c1a94007803e)))) (q (q (q (w 0x56006812c8027 0x4420a400b8016 0x5e0108007001a 0x5c00cc49f02dd) (w 0xac02585cd0162 0x5e010800701ca 0x173405880150031 0x1c072802b0096)) (q (w 0xa2003c0170042 0x10c0714015843a 0x2841b8821d002a 0xbc18a83410c06) (w 0x4f42fe85fb0be2 0x12c24f832d0ab2 0xf4087807a802b 0xdc002801d004e))) (q (q (w 0xae4011800f004a 0x12a4062826505ea 0x4b42fd8605001a 0x1ac02582930006) (w 0x842fe802b0016 0x54003813d0e4e 0xe01580070042 0x1628e85730025)) (q (w 0x12003c01f0bfd 0xa4c0cb850f09d6 0x6bc015804b00d6 0x204c2e6804b0162) (w 0xac01085fd0bca 0x240004005800e 0x609680050006 0x12402540038022))))) (q (w 0xc000813d0042 0x1f0056 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h84 h86 h90 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1390 u95 95) u123 123),Z2681,(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z405 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2991 u50 50),(R Z405 u80 80)⟩,⟨Z664,Z2056,Z3488,Z664⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2253,Z3829,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z139,(R (R Z1441 u84 84) u90 90),Z2753,Z139⟩,⟨Z512,Z1799,(R (R Z3118 u123 123) u128 128),Z512⟩,⟨(R u16 (R u15 Z729 15) 16),Z2103,Z3582,(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1179 u95 95),Z2307,Z3875,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1498 u125 125),(R u127 Z2850 127),(R u65 Z233 65)⟩,⟨Z558,(R u117 Z1886 117),Z3223,Z558⟩,⟨Z934,(R u98 Z2157 98),Z3651,Z934⟩,⟨(R u86 Z1222 86),Z2364,Z3938,(R u86 Z1222 86)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u86 Z1540 86),(R Z2934 u59 59),(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z614 u80 80),(R u98 Z1948 98),Z3318,(R Z614 u80 80)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),Z2209,Z3735,(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2615 u55 55) u59 59),Z4064,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1395,(R (R Z2697 u84 84) u114 114),Z4156⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),Z3003,(R u65 Z440 65)⟩,⟨(R Z670 u79 79),(R (R Z2062 u103 103) u112 112),Z3495,(R Z670 u79 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2265,Z3840,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1464,(R u117 Z2782 117),(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z525 15),(R u98 Z1827 98),(R u63 Z3125 63),(R u15 Z525 15)⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z2112 u97 97),Z3596,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1187,(R Z2323 u125 125),Z3883,Z1187⟩⟩,⟨⟨Z244,Z1503,(R Z2884 u55 55),Z244⟩,⟨Z565,Z1905,(R (R Z3227 u125 125) u128 128),Z565⟩,⟨Z961,Z2170,Z3683,Z961⟩,⟨Z1235,(R Z2376 u112 112),Z4034,Z1235⟩⟩,⟨⟨(R u39 Z319 39),Z1606,Z2947,(R u39 Z319 39)⟩,⟨Z628,(R u39 Z1962 39),Z3328,Z628⟩,⟨(R u86 Z1057 86),(R Z2219 u123 123),Z3756,(R u86 Z1057 86)⟩,⟨(R u18 Z1303 18),Z2630,Z4075,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1404,(R u117 Z2732 117),Z4166⟩,⟨(R u65 Z449 65),(R u39 Z1752 39),Z3071,(R u65 Z449 65)⟩,⟨(R Z718 u80 80),Z2076,Z3540,(R Z718 u80 80)⟩,⟨Z1141,Z2281,Z3854,Z1141⟩⟩,⟨⟨(R u1 Z206 1),(R Z1469 u31 31),(R u117 (R u86 Z2789 86) 117),(R u1 Z206 1)⟩,⟨(R u15 Z531 15),(R u98 Z1837 98),(R u63 Z3137 63),(R u15 Z531 15)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u34 Z2125 34),Z3619,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1192,Z2329,Z3896,Z1192⟩⟩,⟨⟨(R u86 Z287 86),Z1513,Z2908,(R u86 Z287 86)⟩,⟨Z595,(R u34 Z1922 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z595⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z2195 u47 47) u59 59),Z3691,(R (R Z965 u81 81) u84 84)⟩,⟨Z1247,(R u127 Z2420 127),Z4048,Z1247⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u16 Z1623 16),(R (R Z2960 u123 123) u125 125),(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z633 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3339,(R u15 Z633 15)⟩,⟨(R u117 Z1064 117),Z2223,Z3773,(R u117 Z1064 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2646 u123 123),(R (R Z4124 u48 48) u112 112),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1426,(R (R u117 Z2748 117) u125 125),(R u65 Z127 65)⟩,⟨Z486,Z1781,(R Z3096 u59 59),Z486⟩,⟨Z722,Z2093,Z3575,Z722⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2299 u47 47),Z3866,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1479,(R u127 Z2837 127),(R u65 Z225 65)⟩,⟨Z546,Z1852,Z3199,Z546⟩,⟨Z917,(R u98 Z2148 98),Z3635,Z917⟩,⟨(R u86 Z1212 86),(R Z2351 u48 48),Z3923,(R u86 Z1212 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1530,Z2912,(R u15 Z308 15)⟩,⟨Z607,(R u98 Z1938 98),(R u63 Z3269 63),Z607⟩,⟨(R u18 Z981 18),Z2200,Z3722,(R u18 Z981 18)⟩,⟨Z1273,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4059,Z1273⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1653 u80 80) u95 95),Z2966,(R Z400 u80 80)⟩,⟨Z652,(R u39 Z2017 39),Z3464,Z652⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2243,Z3792,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1369,Z2656,Z4131,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),Z2690,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u1 Z420 1),(R u34 Z1719 34),Z2992,(R u1 Z420 1)⟩,⟨(R Z666 u79 79),(R (R Z2058 u103 103) u112 112),Z3489,(R Z666 u79 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2257,Z3830,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z172,(R (R Z1442 u84 84) u90 90),Z2767,Z172⟩,⟨(R u15 Z518 15),(R u34 Z1800 34),(R (R Z3119 u123 123) u128 128),(R u15 Z518 15)⟩,⟨(R u15 Z735 15),Z2106,Z3589,(R u15 Z735 15)⟩,⟨(R Z1180 u95 95),Z2313,Z3880,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),(R Z2880 u55 55),(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R u117 Z1888 117),(R (R Z3224 u125 125) u128 128),(R Z559 u79 79)⟩,⟨Z935,(R u98 Z2160 98),Z3665,Z935⟩,⟨(R u86 Z1223 86),Z2365,Z3946,(R u86 Z1223 86)⟩⟩,⟨⟨(R u39 Z316 39),(R u86 Z1541 86),(R Z2935 u59 59),(R u39 Z316 39)⟩,⟨(R Z616 u80 80),(R u98 Z1949 98),Z3321,(R Z616 u80 80)⟩,⟨(R u86 Z1051 86),Z2214,Z3739,(R u86 Z1051 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2616 u55 55) u59 59),Z4069,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z1399,(R (R Z2699 u84 84) u114 114),Z4157⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R (R Z3015 u90 90) u114 114),(R u65 Z441 65)⟩,⟨Z671,Z2064,Z3496,Z671⟩,⟨(R u86 Z1126 86),Z2269,Z3847,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1465,(R u117 (R u86 Z2783 86) 117),(R (R Z191 u66 66) u84 84)⟩,⟨Z528,(R u98 Z1828 98),(R u63 Z3127 63),Z528⟩,⟨(R u16 (R u15 Z780 15) 16),(R Z2114 u97 97),Z3602,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1189,(R Z2325 u125 125),Z3884,Z1189⟩⟩,⟨⟨Z275,Z1504,Z2898,Z275⟩,⟨(R u16 Z572 16),(R u34 Z1906 34),(R Z3228 u125 125),(R u16 Z572 16)⟩,⟨Z962,Z2179,Z3684,Z962⟩,⟨Z1236,(R Z2377 u112 112),Z4035,Z1236⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1617,Z2948,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z630 15),(R u39 Z1971 39),Z3333,(R u15 Z630 15)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2220 u123 123),Z3763,(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u18 Z1306 18),(R Z2641 u123 123),Z4077,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1412,(R u117 Z2739 117),Z4167⟩,⟨(R u65 Z450 65),(R u39 Z1763 39),(R Z3092 u59 59),(R u65 Z450 65)⟩,⟨(R Z719 u80 80),Z2077,Z3542,(R Z719 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2283,Z3858,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1470 u31 31),(R u86 Z2794 86),(R u1 Z207 1)⟩,⟨Z532,(R u98 Z1839 98),(R u63 Z3140 63),Z532⟩,⟨(R u16 Z794 16),(R u34 Z2128 34),Z3620,(R u16 Z794 16)⟩,⟨Z1200,Z2335,Z3903,Z1200⟩⟩,⟨⟨Z288,(R Z1525 u22 22),(R Z2909 u128 128),Z288⟩,⟨Z600,(R u98 Z1932 98),(R u63 Z3265 63),Z600⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2196 u47 47) u59 59),Z3706,(R (R Z966 u81 81) u84 84)⟩,⟨Z1248,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4050,Z1248⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u16 Z1625 16),(R (R Z2961 u123 123) u125 125),(R (R Z350 u79 79) u103 103)⟩,⟨(R u15 Z634 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3341,(R u15 Z634 15)⟩,⟨(R u117 Z1065 117),Z2226,Z3787,(R u117 Z1065 117)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2647,Z4127,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1427,(R (R u117 Z2750 117) u125 125),(R u65 Z128 65)⟩,⟨Z498,Z1792,Z3111,Z498⟩,⟨(R Z723 u80 80),Z2094,Z3577,(R Z723 u80 80)⟩,⟨(R Z1176 u95 95),(R Z2300 u47 47),Z3868,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),(R u127 Z2841 127),(R u65 Z227 65)⟩,⟨Z547,(R u39 Z1854 39),Z3200,Z547⟩,⟨Z922,(R u98 Z2151 98),Z3639,Z922⟩,⟨Z1216,Z2361,Z3925,Z1216⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u86 Z1534 86),Z2920,(R u39 (R u15 Z309 15) 39)⟩,⟨Z611,(R u98 Z1942 98),(R u63 Z3271 63),Z611⟩,⟨(R u18 Z985 18),Z2201,Z3724,(R u18 Z985 18)⟩,⟨Z1274,(R u117 Z2525 117),Z4061,Z1274⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1654 u95 95) u128 128),Z2977,(R Z401 u80 80)⟩,⟨Z653,(R u39 Z2021 39),Z3465,Z653⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2245 u48 48),Z3813,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1370,Z2664,Z4132,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),(R (R Z2695 u84 84) u114 114),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u1 Z426 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2994,(R u1 Z426 1)⟩,⟨(R Z667 u79 79),(R (R Z2059 u103 103) u112 112),Z3491,(R Z667 u79 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2258,Z3835,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z176,(R (R Z1444 u84 84) u90 90),(R (R (R Z2776 u22 22) u50 50) u53 53),Z176⟩,⟨Z522,(R u34 Z1810 34),(R (R Z3120 u123 123) u128 128),Z522⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2109,Z3591,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1181 u95 95),Z2317,Z3881,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R Z2881 u55 55),(R u65 Z238 65)⟩,⟨(R Z561 u79 79),(R u117 Z1898 117),(R (R Z3225 u125 125) u128 128),(R Z561 u79 79)⟩,⟨Z937,(R u98 Z2161 98),Z3668,Z937⟩,⟨(R u86 Z1224 86),Z2374,(R (R Z3952 u48 48) u112 112),(R u86 Z1224 86)⟩⟩,⟨⟨(R u15 Z317 15),Z1542,(R Z2938 u59 59),(R u15 Z317 15)⟩,⟨Z618,Z1955,Z3325,Z618⟩,⟨(R u86 Z1052 86),(R Z2217 u123 123),Z3741,(R u86 Z1052 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2619 u55 55) u59 59),(R (R Z4070 u48 48) u112 112),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1400,(R u117 Z2727 117),Z4163⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3016 u90 90) u114 114),(R u65 Z446 65)⟩,⟨Z707,Z2065,Z3524,Z707⟩,⟨Z1129,(R Z2275 u112 112),Z3848,Z1129⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1466,(R u117 Z2787 117),(R (R Z193 u66 66) u84 84)⟩,⟨(R u15 Z529 15),(R u98 Z1829 98),(R u63 Z3128 63),(R u15 Z529 15)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z2115 u97 97),Z3613,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1190,(R Z2326 u125 125),Z3885,Z1190⟩⟩,⟨⟨(R u86 Z281 86),Z1507,(R Z2906 u128 128),(R u86 Z281 86)⟩,⟨Z593,(R u34 Z1910 34),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63),Z593⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3686,Z963⟩,⟨Z1239,(R Z2378 u112 112),(R (R Z4041 u48 48) u112 112),Z1239⟩⟩,⟨⟨Z329,(R u16 Z1618 16),Z2958,Z329⟩,⟨(R u15 Z631 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3335,(R u15 Z631 15)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2221 u123 123),Z3765,(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1341,(R Z2642 u123 123),Z4078,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1413,(R u117 Z2745 117),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R Z1770 u33 33),(R Z3093 u59 59),(R u65 Z452 65)⟩,⟨(R Z720 u80 80),Z2080,Z3543,(R Z720 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2294,Z3860,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1471 u31 31),(R u86 Z2795 86),(R u1 Z212 1)⟩,⟨Z541,(R u98 Z1840 98),Z3177,Z541⟩,⟨(R (R u16 Z803 16) u48 48),(R u34 Z2131 34),Z3632,(R (R u16 Z803 16) u48 48)⟩,⟨(R u86 Z1210 86),Z2337,(R (R Z3909 u48 48) u112 112),(R u86 Z1210 86)⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1528 86),(R Z2910 u128 128),(R u86 Z293 86)⟩,⟨Z605,(R u98 Z1936 98),(R u63 Z3266 63),Z605⟩,⟨(R (R Z967 u81 81) u84 84),Z2197,Z3719,(R (R Z967 u81 81) u84 84)⟩,⟨Z1251,Z2488,Z4055,Z1251⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z1628 u31 31),(R (R Z2964 u123 123) u125 125),(R (R Z351 u79 79) u103 103)⟩,⟨Z650,Z2011,Z3462,Z650⟩,⟨(R u117 Z1069 117),Z2231,Z3789,(R u117 Z1069 117)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2652,Z4129,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1430,(R (R u117 Z2751 117) u125 125),(R u65 Z129 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1794 u97 97) u103 103),Z3112,(R (R Z509 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z725 15) 16),Z2096,Z3578,(R u16 (R u15 Z725 15) 16)⟩,⟨(R Z1177 u95 95),(R Z2302 u47 47),Z3873,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1496 u95 95) u125 125),(R u127 (R u117 Z2843 117) 127),(R u65 Z231 65)⟩,⟨Z548,(R u39 Z1867 39),Z3201,Z548⟩,⟨Z924,(R u98 Z2152 98),Z3641,Z924⟩,⟨Z1217,Z2362,(R (R Z3931 u48 48) u112 112),Z1217⟩⟩,⟨⟨(R u39 Z310 39),(R u86 Z1535 86),Z2932,(R u39 Z310 39)⟩,⟨(R Z612 u80 80),(R u98 Z1943 98),(R u63 Z3273 63),(R Z612 u80 80)⟩,⟨Z1023,Z2203,Z3726,Z1023⟩,⟨Z1277,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4062,Z1277⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2978,(R Z403 u80 80)⟩,⟨Z654,(R Z2037 u48 48),Z3467,Z654⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2249 u48 48),Z3823,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1381,Z2678,(R (R Z4135 u48 48) u112 112),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1394,(R (R Z2696 u84 84) u114 114),Z4154⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z2997,(R u65 Z437 65)⟩,⟨(R Z668 u79 79),(R (R Z2061 u103 103) u112 112),Z3493,(R Z668 u79 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2259,Z3837,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z185,Z1447,(R u117 Z2781 117),Z185⟩,⟨(R u15 Z524 15),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R u15 Z524 15)⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z2111 u97 97),Z3595,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1182,Z2320,Z3882,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1501,(R Z2883 u55 55),(R u65 Z239 65)⟩,⟨(R Z564 u79 79),(R (R Z1900 u97 97) u103 103),(R (R Z3226 u125 125) u128 128),(R Z564 u79 79)⟩,⟨Z960,(R u98 Z2163 98),Z3680,Z960⟩,⟨Z1228,Z2375,(R (R Z4025 u48 48) u112 112),Z1228⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u86 Z1546 86),Z2946,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z621 15),(R u39 Z1959 39),Z3327,(R u15 Z621 15)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2218,Z3745,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u18 Z1299 18),(R (R Z2620 u55 55) u59 59),Z4073,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1401,(R u117 Z2729 117),Z4164⟩,⟨(R u65 Z447 65),Z1746,(R (R Z3017 u90 90) u114 114),(R u65 Z447 65)⟩,⟨Z717,Z2067,Z3539,Z717⟩,⟨Z1130,Z2276,Z3849,Z1130⟩⟩,⟨⟨(R u1 Z205 1),Z1467,(R u117 (R u86 Z2788 86) 117),(R u1 Z205 1)⟩,⟨(R u15 Z530 15),(R u98 Z1836 98),(R u63 Z3136 63),(R u15 Z530 15)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u34 Z2119 34),Z3614,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1191,(R Z2328 u125 125),Z3886,Z1191⟩⟩,⟨⟨Z282,Z1510,(R Z2907 u128 128),Z282⟩,⟨Z594,(R u34 Z1916 34),(R u127 Z3260 127),Z594⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2193 u47 47) u59 59),Z3688,(R (R Z964 u81 81) u84 84)⟩,⟨Z1242,(R Z2379 u112 112),Z4046,Z1242⟩⟩,⟨⟨Z332,(R u16 Z1620 16),(R (R Z2959 u123 123) u125 125),Z332⟩,⟨(R u15 Z632 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3337,(R u15 Z632 15)⟩,⟨Z1063,(R Z2222 u123 123),Z3771,Z1063⟩,⟨Z1349,(R Z2645 u123 123),(R (R Z4115 u48 48) u112 112),Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1415,(R (R u117 Z2747 117) u125 125),(R u65 Z126 65)⟩,⟨Z455,Z1780,(R Z3094 u59 59),Z455⟩,⟨(R Z721 u80 80),(R Z2089 u33 33),Z3560,(R Z721 u80 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2297 u47 47),Z3861,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1473 u31 31),(R u127 (R u117 Z2834 117) 127),(R u1 Z213 1)⟩,⟨Z542,(R u98 Z1841 98),Z3194,Z542⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u98 Z2145 98),Z3633,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u86 Z1211 86),Z2339,Z3918,(R u86 Z1211 86)⟩⟩,⟨⟨Z300,Z1529,(R Z2911 u128 128),Z300⟩,⟨Z606,(R u98 Z1937 98),(R u63 Z3268 63),Z606⟩,⟨(R u18 Z972 18),Z2198,Z3721,(R u18 Z972 18)⟩,⟨(R Z1260 u17 17),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z4056 u48 48) u112 112),(R Z1260 u17 17)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1643,Z2965,(R (R Z352 u79 79) u103 103)⟩,⟨Z651,(R u39 Z2014 39),Z3463,Z651⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2239,Z3791,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2653,Z4130,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1439,(R (R u117 Z2752 117) u125 125),(R u65 Z130 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1795 u97 97) u103 103),Z3113,(R (R Z510 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z726 15) 16),Z2102,Z3579,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1178,Z2304,Z3874,Z1178⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1497 u95 95) u125 125),(R u127 (R u117 Z2847 117) 127),(R u65 Z232 65)⟩,⟨Z554,(R (R Z1877 u33 33) u53 53),Z3220,Z554⟩,⟨Z926,(R u98 Z2154 98),Z3649,Z926⟩,⟨Z1218,Z2363,Z3934,Z1218⟩⟩,⟨⟨(R u15 Z314 15),Z1536,(R Z2933 u59 59),(R u15 Z314 15)⟩,⟨(R Z613 u80 80),(R u98 Z1944 98),Z3317,(R Z613 u80 80)⟩,⟨Z1037,Z2207,Z3732,Z1037⟩,⟨Z1280,Z2598,Z4063,Z1280⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2990 u50 50),(R Z404 u80 80)⟩,⟨Z663,Z2053,Z3472,Z663⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2252,Z3826,(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2679,(R (R Z4137 u48 48) u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
