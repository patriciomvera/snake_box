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
private def s2570227 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723570860085) (lf 13651140117479000129586) (lf 16241680498)) (node (lf 30238650327059) (lf 15906480331) (lf 8658067553) (lf 131955757547606)) (node (lf 6509813785) (lf 53332287348761) (lf 3490135) (lf 6509813785)) (node (lf 62126769446953) (lf 1089997568963535010) (lf 102264782405656) (lf 62126769446953))) (node (node (lf 13356032135) (lf 12953551024) (lf 139104933028083) (lf 126456051843126)) (node (lf 119309428007063) (lf 62128917192777) (lf 3547567) (lf 15436914790)) (node (lf 1368227) (lf 104576584825608357357961242) (lf 3424615) (lf 1368227)) (node (lf 1089971177395601554) (lf 1071983720075411622) (lf 10469531676) (lf 1089971177395601554))) (node (node (lf 1171471) (lf 47834058006599) (lf 136905573990584) (lf 12885450816)) (node (lf 50031738707979) (lf 1089988771796639890) (lf 3522863) (lf 50031738707979)) (node (lf 1035923583015338118) (lf 68725987057741) (lf 3375481) (lf 1035923583015338118)) (node (lf 66524279136309) (lf 129757540335786) (lf 639006) (lf 66524279136309))) (node (node (lf 5570224147) (lf 15638143177) (lf 114852675792889672658288700) (lf 15435874371)) (node (lf 121506572181645) (lf 12617996333166656897046) (lf 3178821) (lf 121506572181645)) (node (lf 1433647) (lf 6510338127) (lf 9663922192) (lf 1433647)) (node (lf 67623924949035) (lf 16040911023) (lf 12886237248) (lf 67623924949035)))) (node (node (node (lf 1335435) (lf 106115557187741) (lf 134706483585203) (lf 11677581358)) (node (lf 47830836371463) (lf 44535523139655) (lf 8658034753) (lf 126458467762266)) (node (lf 6509797401) (lf 66526963769369) (lf 3490139) (lf 6509797401)) (node (lf 132504104607889) (lf 893029) (lf 117657945423896) (lf 132504104607889))) (node (node (lf 109961364447366) (lf 680003) (lf 1135041812513980628) (lf 105565599039546)) (node (lf 972861642219094152) (lf 1728595) (lf 3473695) (lf 16242221170)) (node (lf 827437) (lf 121510733439179) (lf 3309933) (lf 827437)) (node (lf 7852236853) (lf 66527500754985) (lf 10469810204) (lf 7852236853))) (node (node (lf 25840603750411) (lf 56630151012359) (lf 8389615675) (lf 12885688384)) (node (lf 120407060603019) (lf 6241820755) (lf 3473719) (lf 120407060603019)) (node (lf 7046897705) (lf 139103053766861) (lf 3375485) (lf 7046897705)) (node (lf 66524279136281) (lf 68727060930605) (lf 827422) (lf 66524279136281))) (node (node (lf 10403111059) (lf 1663051) (lf 139104664395965) (lf 14630469710)) (node (lf 990895282651873420) (lf 119311441748119) (lf 3162443) (lf 990895282651873420)) (node (lf 1360113478899417102) (lf 6376054863) (lf 9664315408) (lf 1360113478899417102)) (node (lf 11585104750433446281242) (lf 13577380161132188991536) (lf 14362632278) (lf 11585104750433446281242)))) (node (node (node (lf 1543626759) (lf 105565801365660) (lf 134156727763122) (lf 105565330604086)) (node (lf 118209782161559) (lf 12322848423588720623630) (lf 3162371) (lf 138553095848026)) (node (lf 6510092313) (lf 119311441666201) (lf 3440993) (lf 6510092313)) (node (lf 32439284441139) (lf 1941733) (lf 126454038577176) (lf 32439284441139))) (node (node (lf 5033385995) (lf 1679561) (lf 66527500640313) (lf 12483035194)) (node (lf 1269787) (lf 102158438002440724053245970) (lf 3178789) (lf 136354877866086)) (node (lf 30239724216359) (lf 120410684874907) (lf 3457393) (lf 30239724216359)) (node (lf 1396146674501730326) (lf 1117020816129425608) (lf 136349911810076) (lf 1396146674501730326))) (node (node (lf 96216999387271) (lf 126457260597382) (lf 2072701) (lf 131954281152576)) (node (lf 981870491076804746) (lf 16443416787) (lf 3391803) (lf 981870491076804746)) (node (lf 10994520700901422022666) (lf 139103053652125) (lf 3383707) (lf 10994520700901422022666)) (node (lf 106115288719513) (lf 16175177933) (lf 16643981342) (lf 106115288719513))) (node (node (lf 14161240211) (lf 14698520779) (lf 139104597278908) (lf 15435874382)) (node (lf 2080563215) (lf 999917878962176150) (lf 3440975) (lf 2080563215)) (node (lf 792729753094504590) (lf 6510321753) (lf 126453501706256) (lf 792729753094504590)) (node (lf 103916399648923) (lf 1085498367919587536) (lf 1335392) (lf 103916399648923)))) (node (node (node (lf 11208351879) (lf 106115557171377) (lf 68727597867123) (lf 119858981978166)) (node (lf 963870385950048390) (lf 62127843434573) (lf 3350935) (lf 16107044960)) (node (lf 319523) (lf 977398781112287384) (lf 3539297) (lf 319523)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 10469228572) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1876173) (lf 13872528070709319761976) (lf 131953878499386)) (node (lf 50029859659795) (lf 120410953375891) (lf 3326245) (lf 138555109113976)) (node (lf 56628540137479) (lf 1810525) (lf 3391859) (lf 56628540137479)) (node (lf 101167352135830) (lf 16040878251) (lf 12214255646) (lf 101167352135830))) (node (node (lf 936828446616682632) (lf 14564270279) (lf 68727329366109) (lf 14362001475)) (node (lf 1286173) (lf 16443482325) (lf 3350935) (lf 1286173)) (node (lf 837765199679471754) (lf 1135028616763637916) (lf 3506559) (lf 837765199679471754)) (node (lf 136351858475160) (lf 16175194343) (lf 12215148598) (lf 136351858475160))) (node (node (lf 116558434312338) (lf 5436448843) (lf 1958111) (lf 14362083414)) (node (lf 4362330141) (lf 1777753) (lf 3342675) (lf 4362330141)) (node (lf 1450033) (lf 1859683) (lf 85772107743256) (lf 1450033)) (node (lf 102816283967642) (lf 1990771) (lf 15435874339) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 68723570860077) (lf 13651140117478999998514) (lf 16644333688)) (node (lf 47830836371475) (lf 14832771277) (lf 8658067521) (lf 14630518874)) (node (lf 4362330129) (lf 66526426882121) (lf 3539287) (lf 4362330129)) (node (lf 106114751783057) (lf 1876069) (lf 105563317338136) (lf 106114751783057))) (node (node (lf 7305658333200028598407) (lf 12953518256) (lf 139104664576213) (lf 131953610063926)) (node (lf 101715094446217) (lf 132505178579089) (lf 3383707) (lf 16107044965)) (node (lf 1400995) (lf 104576584825608357357895706) (lf 3457383) (lf 1400995)) (node (lf 3825639475) (lf 1908841) (lf 10469621788) (lf 3825639475))) (node (node (lf 25840603766799) (lf 56630151028807) (lf 136904768684216) (lf 12885540928)) (node (lf 102814874558611) (lf 1089990970819895442) (lf 3162419) (lf 102814874558611)) (node (lf 3288670247) (lf 68725987057693) (lf 3424633) (lf 3288670247)) (node (lf 35737953558553) (lf 130857051963562) (lf 14362001438) (lf 35737953558553))) (node (node (lf 3422773267) (lf 14564270217) (lf 114852675792889672121417788) (lf 16107044931)) (node (lf 121508719730829) (lf 12617996333166656798742) (lf 3227973) (lf 121508719730829)) (node (lf 26941189349415) (lf 6510338079) (lf 10939924496) (lf 26941189349415)) (node (lf 67623924949019) (lf 1974385) (lf 1335363) (lf 67623924949019)))) (node (node (node (lf 1335443) (lf 139101174472891) (lf 133605898215603) (lf 117659421818926)) (node (lf 47832447049751) (lf 44535523139599) (lf 8657969249) (lf 131956025983066)) (node (lf 6509797393) (lf 136903762043093) (lf 3539291) (lf 6509797393)) (node (lf 131954281685166) (lf 958565) (lf 119856968712216) (lf 131954281685166))) (node (node (lf 1812062219) (lf 811075) (lf 1135043461982748884) (lf 12482797626)) (node (lf 972878684850667668) (lf 47834460741651) (lf 3490079) (lf 16644874360)) (node (lf 10773348927599370633250) (lf 121510733439131) (lf 3285391) (lf 10773348927599370633250)) (node (lf 31339772796967) (lf 66528037642313) (lf 15369207836) (lf 31339772796967))) (node (node (lf 25840603750407) (lf 127008023060679) (lf 8255332443) (lf 12885729344)) (node (lf 120409073885339) (lf 7852433491) (lf 3506487) (lf 120409073885339)) (node (lf 1400875) (lf 121510733389981) (lf 3391869) (lf 1400875)) (node (lf 66524816023593) (lf 13429734148748914294828) (lf 1875998) (lf 66524816023593))) (node (node (lf 12013723795) (lf 50033081294923) (lf 139104127525053) (lf 786510)) (node (lf 990895282651824268) (lf 122610110881943) (lf 3244363) (lf 990895282651824268)) (node (lf 1360113478899384334) (lf 6376054815) (lf 119856431841296) (lf 1360113478899384334)) (node (lf 11585104750433446215706) (lf 13577380161132188794928) (lf 14630469667) (lf 11585104750433446215706)))) (node (node (node (lf 9597689991) (lf 1581121) (lf 1099011914909499570) (lf 12214362166)) (node (lf 118209782145171) (lf 12322848423588720590862) (lf 3187075) (lf 827488)) (node (lf 6510092305) (lf 136903762043033) (lf 3473761) (lf 6510092305)) (node (lf 32439284424723) (lf 2007269) (lf 131951596797976) (lf 32439284424723))) (node (node (lf 5033517067) (lf 1745097) (lf 13872528070710125199448) (lf 12483076154)) (node (lf 32437673631771) (lf 102158438020455122562727954) (lf 3227941) (lf 138553901154406)) (node (lf 56628540153895) (lf 999920078253867162) (lf 3482023) (lf 56628540153895)) (node (lf 1396146124410372118) (lf 1117024664621449416) (lf 138548935098396) (lf 1396146124410372118))) (node (node (lf 95667109314694) (lf 1646665) (lf 68727732084845) (lf 136352327729216)) (node (lf 981886983818403986) (lf 14295916693) (lf 3506491) (lf 981886983818403986)) (node (lf 12550791339) (lf 1135028616763703500) (lf 3408255) (lf 12550791339)) (node (lf 136902151184567) (lf 16980484301) (lf 16912449566) (lf 136902151184567))) (node (node (lf 14161436819) (lf 14698504331) (lf 139104060407996) (lf 16107044942)) (node (lf 10551960965571011592206) (lf 972895731106496662) (lf 3457359) (lf 10551960965571011592206)) (node (lf 1071953480082866342) (lf 6510321745) (lf 131951059927056) (lf 1071953480082866342)) (node (lf 103366643826858) (lf 1085498367919587504) (lf 1876003) (lf 103366643826858)))) (node (node (node (lf 13355835527) (lf 106115490054320) (lf 68727597867093) (lf 12214599734)) (node (lf 1253401) (lf 53331750412361) (lf 3449251) (lf 16643981408)) (node (lf 352291) (lf 1117012018828214424) (lf 3162467) (lf 352291)) (node (lf 133602945163411) (lf 1612345298024710182) (lf 10940022812) (lf 133602945163411))) (node (node (lf 13624500363) (lf 1876181) (lf 136905641107641) (lf 133053390143546)) (node (lf 32437673615371) (lf 133605092909203) (lf 3326251) (lf 32437673615371)) (node (lf 127005875364007) (lf 68725987057755) (lf 3424627) (lf 127005875364007)) (node (lf 101167352037526) (lf 130857723248842) (lf 12482723870) (lf 101167352037526))) (node (node (lf 936845489248256140) (lf 15638012103) (lf 68727329366077) (lf 14630469699)) (node (lf 86322065875085) (lf 14832803989) (lf 3375425) (lf 86322065875085)) (node (lf 3288703019) (lf 1826911) (lf 3539327) (lf 3288703019)) (node (lf 1531963) (lf 16175194287) (lf 12482723875) (lf 1531963))) (node (node (lf 1237015) (lf 6241755211) (lf 1949918) (lf 14362124374)) (node (lf 6509813789) (lf 53332287348821) (lf 3359063) (lf 6509813789)) (node (lf 62125695688749) (lf 13060754226330580041762) (lf 10200793112) (lf 62125695688749)) (node (lf 1548349) (lf 64329148424243) (lf 15436374118) (lf 1548349))))) (node (node (node (node (lf 1335431) (lf 68723839311925) (lf 134706483716307) (lf 16912769148)) (node (lf 47832446984211) (lf 15906611405) (lf 8658034801) (lf 14630559834)) (node (lf 6509813777) (lf 66526963769429) (lf 3359067) (lf 6509813777)) (node (lf 132504104607919) (lf 827491) (lf 10201096216) (lf 132504104607919))) (node (node (lf 84122371432583) (lf 581699) (lf 139104933028053) (lf 136351656640566)) (node (lf 119309428007061) (lf 132505178546321) (lf 3408159) (lf 16108003440)) (node (lf 1466531) (lf 104576584825607806998102042) (lf 3506535) (lf 1466531)) (node (lf 4094107701) (lf 66528037642343) (lf 119857237147676) (lf 4094107701))) (node (node (lf 43432789811215) (lf 56630687948871) (lf 8389615731) (lf 117660629778496)) (node (lf 120407060603027) (lf 1744981) (lf 3309875) (lf 120407060603027)) (node (lf 3825541159) (lf 139103053766869) (lf 3449251) (lf 3825541159)) (node (lf 66524816023607) (lf 1941613) (lf 14630469662) (lf 66524816023607))) (node (node (lf 5570256915) (lf 15638012041) (lf 139104664527069) (lf 16643981379)) (node (lf 846763051944411276) (lf 12617996332616565440534) (lf 3293509) (lf 846763051944411276)) (node (lf 25841409253391) (lf 6376087631) (lf 102264245534736) (lf 25841409253391)) (node (lf 67623924883483) (lf 62129722695729) (lf 639011) (lf 67623924883483)))) (node (node (node (lf 89070240874630) (lf 139100906021021) (lf 134156727894226) (lf 15369355310)) (node (lf 118207768879251) (lf 43435743043599) (lf 8657969217) (lf 133055537627226)) (node (lf 6510092317) (lf 119311441764505) (lf 3318163) (lf 6510092317)) (node (lf 131953275027600) (lf 1876195) (lf 10201333784) (lf 131953275027600))) (node (node (lf 5033287691) (lf 696397) (lf 2039929) (lf 12482887738)) (node (lf 972878684850667656) (lf 63228026216531) (lf 3522847) (lf 16913309820)) (node (lf 1867938) (lf 122610245066955) (lf 3375473) (lf 1867938)) (node (lf 1396146674501828646) (lf 66528037642281) (lf 126454307012636) (lf 1396146674501828646))) (node (node (lf 43433863667727) (lf 118210990497927) (lf 8255332411) (lf 15369502784)) (node (lf 120409073868947) (lf 14564368595) (lf 3522871) (lf 120409073868947)) (node (lf 32438747504683) (lf 139103053766813) (lf 3416479) (lf 32438747504683)) (node (lf 66524816023577) (lf 13429788191944442740780) (lf 15435874334) (lf 66524816023577))) (node (node (lf 14161207443) (lf 50033081278475) (lf 139104597410012) (lf 827470)) (node (lf 2080595991) (lf 122609976631447) (lf 3342667) (lf 2080595991)) (node (lf 1360112928808026126) (lf 6375989279) (lf 9664462864) (lf 1360112928808026126)) (node (lf 11585104749883086422042) (lf 13577380161131920359472) (lf 14631067738) (lf 11585104749883086422042)))) (node (node (node (lf 11208302727) (lf 4362543153) (lf 133605831098546) (lf 12214452278)) (node (lf 118209782145159) (lf 12322848423038629232654) (lf 3293443) (lf 1876064)) (node (lf 10625756967207180632080) (lf 136903762026649) (lf 3490145) (lf 10625756967207180632080)) (node (lf 63225878470707) (lf 1612345848116297798) (lf 136349643374616) (lf 63225878470707))) (node (node (lf 10403029131) (lf 1876169) (lf 13872528070710125199416) (lf 15369453626)) (node (lf 50031738724379) (lf 133605092925651) (lf 3260709) (lf 136355548954736)) (node (lf 30239724199943) (lf 999920078253801626) (lf 3506545) (lf 30239724199943)) (node (lf 101717107957911) (lf 16040960203) (lf 286750) (lf 101717107957911))) (node (node (lf 79724190736521) (lf 7047159881) (lf 68727732084829) (lf 138551351017536)) (node (lf 981886983818403978) (lf 14832836821) (lf 3522875) (lf 981886983818403978)) (node (lf 11745452171) (lf 995415378645057692) (lf 3441023) (lf 11745452171)) (node (lf 136901614297241) (lf 1135039063399366860) (lf 11678277678) (lf 136901614297241))) (node (node (lf 86321931657363) (lf 119860459298954) (lf 1007711) (lf 16643981390)) (node (lf 2080612377) (lf 999917878962077846) (lf 3490127) (lf 2080612377)) (node (lf 1071953480082866318) (lf 6510288977) (lf 136349106503696) (lf 1071953480082866318)) (node (lf 103366643826842) (lf 1085498367919390896) (lf 1335397) (lf 103366643826842)))) (node (node (node (lf 11208417415) (lf 106115490054320) (lf 68727597867061) (lf 12214640694)) (node (lf 5972893719) (lf 62128917192783) (lf 3482023) (lf 16912449632)) (node (lf 417827) (lf 1794139) (lf 3309923) (lf 417827)) (node (lf 133603213598867) (lf 1071984270166999238) (lf 102265050841116) (lf 133603213598867))) (node (node (lf 86321394720907) (lf 125358554317000) (lf 136905574121688) (lf 136351925076026)) (node (lf 50031738740763) (lf 133605361344659) (lf 3440943) (lf 50031738740763)) (node (lf 819750800901554310) (lf 53332555816989) (lf 3309941) (lf 819750800901554310)) (node (lf 100617260679318) (lf 130857723248810) (lf 12885426206) (lf 100617260679318))) (node (node (lf 936845489248256136) (lf 14564335817) (lf 114852675792889672658419804) (lf 786499)) (node (lf 121506572230797) (lf 1761367) (lf 3522881) (lf 121506572230797)) (node (lf 4094042157) (lf 6510338139) (lf 83572547584016) (lf 4094042157)) (node (lf 33539064422427) (lf 1958119) (lf 12483584058) (lf 33539064422427))) (node (node (lf 30238650343447) (lf 6241787981) (lf 8658067577) (lf 15369683030)) (node (lf 2080579601) (lf 66526426882133) (lf 3424599) (lf 2080579601)) (node (lf 62125695688745) (lf 13060808269526108487714) (lf 10939990040) (lf 62125695688745)) (node (lf 35738222026781) (lf 67627683307571) (lf 16107044899) (lf 35738222026781))))) (node (node (node (node (lf 1204363) (lf 95509714830349899516968988) (lf 134706483716275) (lf 11677491246)) (node (lf 30238650327047) (lf 14832738445) (lf 8658034785) (lf 15369715802)) (node (lf 6510092319) (lf 66526963769417) (lf 3391835) (lf 6510092319)) (node (lf 132503030849681) (lf 860261) (lf 10201186328) (lf 132503030849681))) (node (node (lf 110511187435657) (lf 614467) (lf 1117027414004498644) (lf 138550679928886)) (node (lf 119309428007049) (lf 114912656949392) (lf 3440927) (lf 16241279077)) (node (lf 1859747) (lf 122610379350227) (lf 3244397) (lf 1859747)) (node (lf 7852204085) (lf 66527500755017) (lf 10469769244) (lf 7852204085))) (node (node (lf 43433863553039) (lf 47834057990151) (lf 8389615707) (lf 119859653066816)) (node (lf 102814874558603) (lf 5973385299) (lf 3424567) (lf 102814874558603)) (node (lf 3825606697) (lf 121510733455517) (lf 3187075) (lf 3825606697)) (node (lf 66524279136297) (lf 68727060930637) (lf 786462) (lf 66524279136297))) (node (node (lf 5570453523) (lf 8560262142083443769480) (lf 139104664527037) (lf 14362001486)) (node (lf 990895282651873428) (lf 122610110882003) (lf 3342661) (lf 990895282651873428)) (node (lf 1360113478899417126) (lf 6376087583) (lf 105562780467216) (lf 1360113478899417126)) (node (lf 11585104750433446281258) (lf 13577380161132188991568) (lf 1335374) (lf 11585104750433446281258)))) (node (node (node (lf 1105927) (lf 139101174472861) (lf 134156727894194) (lf 102266795671606)) (node (lf 118207768879239) (lf 12322848423588720623686) (lf 8657838145) (lf 136354072559706)) (node (lf 6509764625) (lf 136903762043081) (lf 3375457) (lf 6509764625)) (node (lf 1466419) (lf 1908965) (lf 15369175064) (lf 1466419))) (node (node (lf 2885902347) (lf 11953940565911115726914) (lf 66528306077753) (lf 119859250413626)) (node (lf 972878684850651272) (lf 50033618214931) (lf 3277089) (lf 131956831289446)) (node (lf 1368103) (lf 122610245001371) (lf 3441009) (lf 1368103)) (node (lf 1396146674501828630) (lf 1080992019110461640) (lf 131951865233436) (lf 1396146674501828630))) (node (node (lf 96216999387275) (lf 117661167575174) (lf 8255135803) (lf 126456722931776)) (node (lf 120409073868939) (lf 14832804051) (lf 3309881) (lf 120409073868939)) (node (lf 32438747488267) (lf 139103053717661) (lf 3359103) (lf 32438747488267)) (node (lf 94300641436780481642561560) (lf 16980517101) (lf 16107044894) (lf 94300641436780481642561560))) (node (node (lf 12013756563) (lf 12175256454401242972170) (lf 139104597409980) (lf 1876046)) (node (lf 2080595983) (lf 999917878962176198) (lf 3359055) (lf 2080595983)) (node (lf 97318524510375) (lf 14967070935) (lf 15369109520) (lf 97318524510375)) (node (lf 103916399648939) (lf 132507057856689) (lf 786467) (lf 103916399648939)))) (node (node (node (lf 10134610055) (lf 11806492703664571351088) (lf 2007157) (lf 117659958689846)) (node (lf 963870386017198226) (lf 1712209) (lf 3326211) (lf 15435874400)) (node (lf 1335331) (lf 136903761928345) (lf 3514795) (lf 1335331)) (node (lf 92487031319405306755432466) (lf 1612345848116297766) (lf 138548666662936) (lf 92487031319405306755432466))) (node (node (lf 10403045515) (lf 1745101) (lf 13872528070710125068344) (lf 126456320278586)) (node (lf 32437673615379) (lf 133605361377491) (lf 3309861) (lf 138554572243056)) (node (lf 56628540203047) (lf 999919527894007962) (lf 3539313) (lf 56628540203047)) (node (lf 101167352135846) (lf 16040960171) (lf 1335326) (lf 101167352135846))) (node (node (lf 792713258540826760) (lf 14027399367) (lf 68727732019293) (lf 639043)) (node (lf 981886983751221386) (lf 16443449557) (lf 3309885) (lf 981886983751221386)) (node (lf 12550758539) (lf 1135028616763703452) (lf 3473791) (lf 12550758539)) (node (lf 136902151184537) (lf 1974511) (lf 12214255651) (lf 136902151184537))) (node (node (lf 117108525703317) (lf 1679437) (lf 210015311839326) (lf 16912449614)) (node (lf 2080612369) (lf 999917328870719638) (lf 3162451) (lf 2080612369)) (node (lf 1071952929991475342) (lf 106390194929471084095537232) (lf 138548129792016) (lf 1071952929991475342)) (node (lf 103366643761306) (lf 1085497268139327664) (lf 1876131) (lf 103366643761306)))) (node (node (node (lf 13355901063) (lf 12953551032) (lf 112434676543674628493180980) (lf 15369420854)) (node (lf 101715094462613) (lf 62128917192781) (lf 3514795) (lf 15435874405)) (node (lf 811043) (lf 104576584825608357357961290) (lf 3342691) (lf 811043)) (node (lf 837769598262853778) (lf 1071984270166999206) (lf 105563585773596) (lf 837769598262853778))) (node (node (lf 112710479126669) (lf 1630279) (lf 136905574121656) (lf 138550948364346)) (node (lf 50031738707987) (lf 981902380739747986) (lf 3457327) (lf 50031738707987)) (node (lf 1035927981531652258) (lf 68725987057749) (lf 3252619) (lf 1035927981531652258)) (node (lf 1515577) (lf 130857723052202) (lf 548894) (lf 1515577))) (node (node (lf 936845489248239752) (lf 15638077641) (lf 114852675792889672658419772) (lf 1876035)) (node (lf 121508719730843) (lf 12617996333166656897094) (lf 3547567) (lf 121508719730843)) (node (lf 7315267629) (lf 6510338135) (lf 85771570872336) (lf 7315267629)) (node (lf 32439015923739) (lf 1958063) (lf 12885426211) (lf 32439015923739))) (node (node (lf 47832447000599) (lf 14832738507) (lf 8658067569) (lf 126458199326806)) (node (lf 4362330137) (lf 66526963769431) (lf 3473751) (lf 4362330137)) (node (lf 62126769446959) (lf 16309346531) (lf 100065759117336) (lf 62126769446959)) (node (lf 68723839311931) (lf 13651140117479000129618) (lf 16107462768) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aee14e8361051d 0x1af6112822b0729 0x1afe08c811f072d 0x12f2360c25d0479) (w 0xe9434d46c38a8a 0x128426e46c58d2e 0x1b1e05881f489bb 0x18c22a1c5450a85)) (q (w 0xdfc1ce46c9817a 0x1b36188823c8d97 0x18da367c3a50865 0x11da368c689017a) (w 0x153a251c4a30a9e 0x11dc287854f8aa2 0x153e2a785408da7 0x128425646d588ee))) (q (q (w 0x149e29f8526895b 0x138a259c3cd0966 0xf3611783cd0a4e 0x11da0bbc15302ed) (w 0x14cc25445278ab2 0x23c17a44a9897e 0x41c081856c8daf 0x4940ce800c8207)) (q (w 0x130e2a384c28db3 0x85a36dc1c50359 0x97417a46dd83fe 0x7ec36346df84ae) (w 0x1b861e783f08d8f 0x1452371c13b073d 0x14cc27946e58a2e 0x77e0ef81b289e7)))) (q (q (q (w 0x131a27ac51709e9 0x154428246e78936 0x18bc223863e8a0b 0x134e24f84d28dd3) (w 0x1422268c54d09a1 0x120c34e44d389a6 0x17b62f6800c8dd7 0x32376c6050019)) (q (w 0x17c400645e18bc2 0x17762ee800c8ddf 0x12e4117849909cd 0x15562aa84768de3) (w 0x12fa186c30d0d99 0x84423746cd893a 0x34a379c3910726 0x32069c0d5000e))) (q (q (w 0x7a206ac23d0bee 0x127c26545f7831e 0xe441c9846c8deb 0x13f62a284fc8def) (w 0x154427d46f9894e 0x129a37dc54109f7 0x128429b44a78dce 0x1bd40d946fd87da)) (q (w 0x12f40b546ff8956 0x17662ec800c897b 0x11dc25f85330aad 0x1302380c16b097f) (w 0xd2411e47038942 0x1c1627d850e8693 0x12aa383c54d0a95 0xc4c220449f893e))))) (q (q (q (q (w 0x19240e2869a8957 0x181409647098c36 0x1c2e10586058d5a 0x4b2386c44508c1) (w 0x8ba2f4c67d0bd2 0x4940f9467d89c2 0xe4c237470f8246 0x1c3c09687118722)) (q (w 0x12e2389c6050e1f 0x103a24cc12b0932 0x7ca25cc38d0726 0xefa38ac1f50072) (w 0x12cc095471782a6 0x1c66210840e8967 0x141a277c55109dd 0x14841cc45078a9a))) (q (q (w 0x121424686528aa3 0x126e24d85508e37 0x1546240847d0d35 0x1c762e384870ba1) (w 0x1c7e242848b0d35 0x1c8632484870ca5 0x1c8424784890d35 0x17c434a812c8e43)) (q (w 0x131e36184c68be3 0xe62361c54509e1 0x179c0064723874a 0xe341c9840c8bcf) (w 0x50609081408e4b 0x18dc2e680b30b59 0x156628b85588e4f 0x1c7c34c84870d69)))) (q (q (q (w 0xe3c1c9843e8e3f 0x1cae24e85308e53 0x1a2229dc5450a75 0x10e230cc619026e) (w 0x131c0b6472d8a82 0x1cbe2a38490898f 0x1cc609580010962 0x229cc54d0a71)) (q (w 0x1652248c4930922 0x4fa249c1c3038a 0x128426a413f8242 0xd8c1b085c08943) (w 0x135609b839a86c7 0xe06093838d0701 0x117a24ec49d0991 0xdb43354733878a))) (q (q (w 0xef21b1c3630b8e 0xd141a4436d879e 0xd2616b8426868b 0x7da133c3a304cd) (w 0x334199432b8656 0x127624e85228747 0x11ba291c19503d1 0x11ca39ac3c5082e)) (q (w 0x4dc0d64473878a 0x13842a384f68e6f 0x13a62a384e889ef 0x14820e4c1c90ca5) (w 0xb5411e45458a8a 0xec61d883f08e73 0x8f2198c33105e1 0x12740d8473b859e)))))) (q (q (q (q (q (w 0xebc21e449d8732 0x130637e84c08e7b 0x13822bec57d0019 0x138611780010e5e) (w 0x1bf60c881930e61 0x87a397c4690855 0xde420741d983b2 0x1d060cc81bc8e7f)) (q (w 0x4aa3a1c19903f1 0xb5c23646f18de2 0x120424786548e8b 0xd5c11b83588e8f) (w 0xd5e28b8534846f 0x10321acc30d0dad 0x9fc19946d785b2 0x66420a4749866e))) (q (q (w 0x11dc2a784368e97 0x154a2a7c419086f 0x11dc18f874d8a0e 0x1d3e1ae84810676) (w 0x1d46135826d09c1 0xa23a9c37f0819 0x4e02f805b0026 0xa6223833b0645)) (q (w 0x103a1abc3570a29 0x175409645158332 0x63c20845d58c1a 0x1bd637a85008eab) (w 0x105c3aa4757835e 0x1d6614e83e68eab 0x11da3adc20f043d 0x152c2a685538aa6)))) (q (q (q (w 0x11dc2ac85008a97 0xbca2acc2e30a9b 0x82410f475d84a2 0x11762a5845c8ebf) (w 0x1402273c4e7045d 0x22c2ac45018a2e 0x1d86250855a8ab3 0xbba0f6c47703da)) (q (w 0x137c266425184a2 0x11dc0d7855b099b 0xbbc00f82f089bf 0xf9c1ab8376803f) (w 0x1d8e26681b286af 0x11da00fc01f04a1 0x14c429982518aae 0x14ce36a86ce8a63))) (q (q (w 0x6dc0dc801d0281 0x1b56223874e8aaf 0x8ba3a7c3a50729 0xf7423d44e389c6) (w 0xa7436983768ecb 0xe7c010824e8da7 0x1084236424f873a 0x10ee21d81b88ecf)) (q (w 0xc8a3b4c3790729 0x1c141bb476b817a 0x1394117470585c6 0x1db6215840c89cb) (w 0xfd23b7c15f0799 0xf5c23d47718546 0x8be27b822e8ee7 0xcda27bc5170a11))))) (q (q (q (q (w 0x1d8423b4509819e 0xec61eb83b08a2f 0xef41dd803b04e9 0x145e28b81e88ec3) (w 0xc82290c6c30a41 0x1aea361c4770e9a 0x1bec16f474d848a 0x6e400e81b68df7)) (q (w 0x1dde0e984408eeb 0x109a09ec1210279 0xe4c21444278726 0x68609281a08853) (w 0x67a0acc12302b1 0xe4c215419f824a 0x1de61c783ae8857 0xf521d9c38f0765))) (q (q (w 0xe4c1a443d58722 0x1cbe16c872e8693 0x107a367c4850d9d 0x89c137441f8716) (w 0x54608d815084df 0xf2a0cbc11d032d 0x8a415943cb8712 0xac611482b08567)) (q (w 0xdf21bdc11f06f5 0xd74014437d823e 0x1c2e38587128053 0x1c12389c2270ea1) (w 0x122c1ab435f86be 0x16002812c86af 0x224ac4950001 0x12c40954001892e)))) (q (q (q (w 0x12c625a812a892f 0x11da095c4b70255 0x151c28d44778ab6 0x12de29f84e2896b) (w 0x1252258c52b0961 0x143427244958a1a 0x12ee26c84ba89c7 0x32000c4d90001)) (q (w 0x49c00641218242 0x45e08b800c824f 0x32091c1230019 0x178c0064125824a) (w 0x13962fa800c89b3 0x32286c5b70019 0x1804006451b8bf6 0x14fe2ff800c8a57))) (q (q (w 0x322a3c59b0019 0x158c006455b8c06 0x26004812c801b 0xdea005c00b0259) (w 0x8ac1be412d8456 0x4b61c2812c86f7 0x1cba1bdc38506f5 0x120c36e437d8726)) (q (w 0x166e105870e8ac7 0x1b3a2acc36b0ab1 0x540a045b78df6 0x2400281248bc7) (w 0x17ee14283f48beb 0xe9e1d383a90de1 0x17fe23086c70641 0x1b5a262c4950989))))))) (q (q (q (q (q (q (w 0xb4420a4601859e 0x141c2a94603881e 0x1b5e03682be8d8f 0x104236ec073057d) (w 0xaa420846fb8856 0x1c3e0c7873e8e0b 0x87a397c54908c1 0xfec230473f837e)) (q (w 0x1d4603f82e087f7 0xf2e1e584e30a51 0x14a61e483c70de1 0x10bc111817907d9) (w 0x63411146f1837e 0x15043788438831b 0x1bc62a084330a5a 0x87a3bdc2a905e1))) (q (q (w 0x5e4110477d83a2 0x8be11782b08eff 0xac61a783510479 0x12ca3c0c44b0a4d) (w 0xfb40af81a7028e 0x1b3c1d283570872 0x1d1616a87448967 0xeb41f681470869)) (q (w 0x1e0e0c48220828f 0x1e1612d825707e1 0xfd61fa825f07e5 0xeea365c3dd0d95) (w 0x1e261ee878786fe 0x107e21c81a7083d 0x10e621182b50819 0xa3a20fc41f0865)))) (q (q (q (w 0x213ec27d04f6 0xa4c147802d0022 0xb8c03082b309f2 0x57422f406185be) (w 0x62411142b387d6 0xa3c016826e88bf 0xf5c370428f8526 0xe8412d839e89f3)) (q (w 0x1e1c13f876084b7 0x1e1417746e186fe 0x97413084f88f0b 0xf5c1e7878509f3) (w 0x1e1e202846e8f0b 0x1e2e0ab80c703ed 0x158a3c3c7870ec1 0xb7a0c0c1810396))) (q (q (w 0xf541dd41cb848a 0x1e3e1e383e68f1b 0x1ec3bd42998532 0x1e4622684a28ef7) (w 0x8f23c9c14b03cd 0xf521a3c34b068e 0x19f21a5c3bb050a 0x4f2147c28f09d2)) (q (w 0xe761cf839d0042 0xc2e187830b0479 0xbee19f82fb06ed 0xc5618b83150479) (w 0x1b023cac1d70445 0x87a360c2d50506 0x75c221479783ae 0x1e6e06283328f33))))) (q (q (q (q (w 0x6823cec36f08f5 0x7de0f981f700de 0x72a3cfc00109d9 0x72e225854d055a) (w 0x7d221dc43b081d 0x1e7c137454d8332 0xb4008822d0556 0x1aec149806105be)) (q (w 0xd7c28784ef09f6 0xd52008c29d06ee 0x10843b3846f041a 0x103436e840e805b) (w 0x8b61bc83c080c3 0xaae11984250e79 0xcd2180c3010ea1 0x1064386435f868e))) (q (q (w 0x1b761198354884b 0x4ce1d48133072d 0xbc21d4c27f0e71 0x8f2386c2bb0126) (w 0x13e61e784f90e8a 0x14f239dc27f0e75 0xaf43cd453d89c6 0x134e26981ea8e8b)) (q (w 0x8720f5c4a103d5 0x106c294475182f2 0x2d41904767883a 0x1e7e08385b88f37) (w 0x14a2312c1cd0c49 0x5d23d0c3ab075a 0x20bac04f02aa 0x1daa3d1c0b70176)))) (q (q (q (w 0x242ec476b889e 0x1e96002861f0016 0x1e9e16b82cd0819 0x9d2166c2cd0dad) (w 0x1b5e1e183bd0502 0x1e9220fc53d083d 0x6740fa453d8c3e 0x17c13280128f4b)) (q (w 0x114c2a186ce8027 0x122c1bb83570a22 0x1632132c3a508ea 0x70e0e187090626) (w 0x5aa229c10b0b31 0x67c20a44758982 0x1c2615b84148983 0xe823d4c2b70981))) (q (q (w 0x4442c543a1827a 0x70e0e1861a8f57 0xd523d6c1590785 0x1ebe238846f050a) (w 0x100a3d8c7290d55 0x1c0c0b344038a72 0x1ece0ca81ac8a73 0x1eb23dac1370259)) (q (w 0xb3c19a47ad87ae 0xb02284c5090582 0x4dc34b47b7859e 0xf040f7819e8f73) (w 0xf4c236846f04fe 0xca40f783c08f77 0xcaa194c46d08de 0x11e419a432b88d6)))))) (q (q (q (q (q (w 0xcb423d446b8786 0x7c423543b5876a 0x11c20f8c32b08e2 0xedc0f7847b064e) (w 0x67c19483b503e2 0x1cc3dd830b00c2 0x1e9c210840f081a 0x67c194802c83e3)) (q (w 0x1eec3d381f10722 0x1084207840d00e6 0x10f41c785f4805b 0x1034039802d03e3) (w 0xf0a016c421081e 0x1582140c3bd0502 0x15a2023c047009a 0x10e02385c10086))) (q (q (w 0x19ac2e081070c85 0xca61228292808f 0x186a195c2610ef1 0x22c17043b58f72) (w 0xede01f805e85c3 0x19242de81050acd 0x11b611c85f488d7 0x159e32681070b95)) (q (w 0x8f40eb87b98d2a 0x1eee039846d0632 0xa5402080970045 0x91416f84ff09e6) (w 0x1342e1409785f2 0x6b426484f30522 0x1a0433c8137053a 0x6fc04b86170c16)))) (q (q (q (w 0x1fc3ab8300812f 0x1a5c310859100ff 0x1bd418044c98cfe 0x199c2c38137035a) (w 0x25c33586090c2a 0x4941ef813f0992 0x9a4196827308f6 0x1cc0df82a9031e)) (q (w 0x19ac03f8586812f 0x175203fc6150cce 0xd04147413f8e6e 0x122c14e801105f6) (w 0x1874311861b0c4e 0x143c09f85d70c26 0x13fc27d84cd09e6 0xbe412282df0a06))) (q (q (w 0x19e408085c28023 0x132403f80110b12 0x98c04b878d07be 0x1eec1298259062e) (w 0xfe418e82b708da 0x1e9c154818f005a 0xcac21f8363037e 0x46207840d00e6)) (q (w 0x1fe2c581010b89 0x25e2cb81010ba5 0xa741bb807f0676 0x111c2aa42638916) (w 0x1adc3458481051f 0x11fc147426384c6 0xa3e34c869d0d06 0x19dc223848b0aa9))))) (q (q (q (q (w 0xa3c13186690ce6 0x4fc26586e70dca 0x187c2fa426385f2 0x98c35085f4851f) (w 0xb9c23d83df051e 0xd8c00880610626 0xb4195843f037e 0x103c2068073031e)) (q (w 0xe442fa40118f4e 0x184196878904c7 0x1034039876505ce 0x4600887a7081e) (w 0x18419682630775 0x443b983d705ce 0x103c20680730f4e 0x103c206807303e2))) (q (q (w 0x7c614e82908023 0xef2131c48b0eb1 0x13c2140c28107aa 0x9143a6828f8936) (w 0x190c02685bc85bf 0x24002852a8603 0x142ee43178d52 0x5ca195c6350012)) (q (w 0x2400281230242 0xf562e58008865b 0x1432236c5cb0009 0xcaa1eac46d07aa) (w 0x2c196432b8016 0x172c00583d4865b 0x2400585e087ab 0x10aa236c64d000a)))) (q (q (q (w 0x5ca24dc40f0c06 0x1cc19b44c987b6 0x193c12286448997 0xafe16782be89f7) (w 0x5da281c3cf07e5 0x105c382417787be 0x44e08985c68b13 0x10fc2208261075d)) (q (w 0x9cc0648334875f 0x10fe1d283e884e7 0x2a21c0c4070701 0x113c3cd4407804e) (w 0x170e088857a8b2f 0x1582152c2a50479 0x96436541138226 0x170c2de426184c2))) (q (q (w 0x130e26184968baf 0x180e2dd84490ba5 0x154434e84870d71 0x1d1c37586488aa3) (w 0x182e29683e68c13 0x10f230bc3df08f5 0xe4c11d838f0632 0x115c1f54319846a)) (q (w 0x143c296825106ee 0x13be24584ef09e6 0x9bc366803302d1 0xcec22b84e904a2) (w 0x89c17d83770cfa 0x54425d84ec88af 0x111c224803304de 0x143c38184a302d2)))))))) (q (q (q (q (q (q (q (w 0xf1c1e484570a32 0x122c1f683eb070e 0x12ec094815088af 0x9bc27584ed096e) (w 0xbec1bb80330682 0x1b940b484470892 0x14b429a87030946 0x89c12084570a6e)) (q (w 0xd8427782910526 0x1d7a019c29d0916 0x40c089412983ae 0xce423983ea8207) (w 0xa7425186d30a5a 0x54617482cc8227 0x11aa137c3df0e2d 0xd9c3b541038206))) (q (q (w 0xb3600585f48523 0xb82174c47d0849 0xf5c28142e186d6 0x70e10981c285f7) (w 0x8ba1b3c7250ed9 0x8ec155422f8452 0x72e1b281ca8557 0x14ca1b5c729075d)) (q (w 0x11f42a743af890a 0x115e24586d2884b 0x14a20a3c485028d 0xe1c3d0446b8712) (w 0x12de1c4876688e7 0x1bc21d3c387074d 0xd8408944bb890a 0xa6623f82988227)))) (q (q (q (w 0x10920f8c36103e1 0xd8422b4425888a 0x13a61ee86e088af 0x16ca089c48b0225) (w 0xcaa275c69d01f6 0xe443b0432b8c6a 0xe34277c23909db 0xe3c1c883f28a07)) (q (w 0x1466290829287e7 0xece1cf825b0765 0xef41dd803b02b1 0x148610c846e8077) (w 0x14004800b0ab5 0xb4417845298d56 0x14d604881b88a67 0x1ab21ffc2ad07fd))) (q (q (w 0x14de35586a90832 0x156c3768419062d 0x14dc00280090016 0x2400581268a9f) (w 0x4822d9c38d000a 0xb44214461d8016 0x10a61d2843485a3 0x33606684cb03e9)) (q (w 0x7ca265c2b70819 0xb340dc46218332 0x199e01b850c8c8b 0xbc417b82590e71) (w 0x97c12e844284b3 0x97e00b866684bb 0xba217bc0930371 0xba623e84450a96))))) (q (q (q (q (w 0x110e190858908c1 0x149c25184f70a92 0xd8c174454b888e 0x16262a4873285d3) (w 0x199e22384a30e5d 0xa520d7c195035d 0x15f233cc78109ea 0x142c780090016)) (q (w 0x14091457d8b1e 0x126a365c00b0cff 0x179a366c1d30b66 0x19bc0058009000a) (w 0x19c409b86148da7 0xdb61eb836c8dc3 0x14375c5b30246 0x10b43d8800b0012))) (q (q (w 0xfc40c482a68ddb 0x8e41c7839107e6 0xf641ce42a7846a 0x76c0ac836c87b3) (w 0x11ba0acc1610b66 0x56431a836d8416 0xf3c37580050726 0xe3c29082fa82b3)) (q (w 0xf3c0ac80090726 0x86417d41598dda 0x1bb40ac800b071e 0x564005839308de) (w 0xfcc1964159879e 0xfc60c282fb87b6 0x5660ac85218baa 0x3224ec1370939)))) (q (q (q (w 0x2c00285470216 0x1f42c8410b8012 0x4042b646eb826e 0x2400640fd81fa) (w 0x2c002851a8ddb 0xc5a378c6a10012 0x14e423b43178016 0xcca37ac1370a73)) (q (w 0xdbc15b874904b2 0x3e607c85c684b3 0x1b6c1cb84170e1d 0x150c3738545086a) (w 0x1c1607f85c68db7 0x19aa07cc0f90b4d 0xefa387c5c7009a 0x64c0d9427184e2))) (q (q (w 0x5140d3812a8e2f 0x74c0db41a78716 0x23404781228e5f 0x1c16382858c8e67) (w 0x10f61c9838f0879 0x122624684890d69 0x882246c18b00b5 0x66420847398306)) (q (w 0x1d261b184a28e8f 0x139a14fc29f0f1d 0x12621a0c341067e 0xe8a24cc1c70382) (w 0x126427343a3857a 0x7ae0f584768e9b 0x110a138c3d104e1 0x11ea221c7070a0e)))))) (q (q (q (q (q (w 0x21c24843db87b6 0xc561e983148923 0x148a19ec33d0b2d 0x121421443d3889a) (w 0x21c0e387308853 0x20424845238102 0x4d409886fc8923 0xdda398c14d029e)) (q (w 0x5e40b44757860e 0x1d9e0be84b68eb3 0x1dae02580490929 0x110a039c073033d) (w 0x17dc224833b017a 0xa922fbc449017a 0x90c1ca42a38546 0xa96222868c8487))) (q (q (w 0x6f2262c4c5032d 0x2c00280090242 0x55c09141bd859a 0x12a6254816c8edb) (w 0xb92221c4470885 0x11823c0c2250452 0xa923c4c33b088e 0x102c00842a5888e)) (q (w 0x11fc34c40118812 0x199e19d86668f1b 0x189624986250afd 0x72624981c90b05) (w 0x1c62249c0090d95 0x2406846cb8b66 0x14c41f640d18016 0x1c0609b87008a63)))) (q (q (q (w 0xc5a38cc7250d51 0x124c1de43178d52 0x6da354c4790b66 0x1e3e00280090242) (w 0x8e411d83550ded 0x124c06881f88f37 0x1e860c7851681a3 0x10ca348c4490d21)) (q (w 0x1b2a1c3c38b070e 0x7740b446cb859a 0x34616680d08f4f 0x1bb6002800b0dd9) (w 0xc5623383150881 0x1e3a3ddc2d906a5 0x113c348478f859a 0x12fe25f816c8d23))) (q (q (w 0x5b608d811902d9 0x7cc38a87750245 0x131e26381b28e2b 0x1d3a3bac1070be1) (w 0x65428b47bd86f2 0x1f0622385d28f7f 0xb236bc4790dad 0x52c37a402d8b66)) (q (w 0xa6e14d87568deb 0x1dc23abc77507a9 0x1a2a1e8c47907a2 0x19d23b8c6b7088e) (w 0x151a3bac615038a 0x151e00480050016 0x24002800b0a7d 0x1f1608685a28f87))))) (q (q (q (q (w 0xc521b5c38106d5 0x11e401d43158e52 0x1034039840e8703 0x1e4e0fd87928f8f) (w 0x167a3abc75708d9 0x124c0fc459f81f6 0x171407d85a48f93 0xecc002813c8f97)) (q (w 0x4142af413d88f2 0xe4c166455f81f6 0x1f362d9849b0f8e 0x1f3e24584810d6d) (w 0x1f46068836f0bd1 0x15823c7c00b0f1d 0x16ea229c55f08a6 0xe022afc62d009a))) (q (q (w 0x146a3e9c3cf0b66 0x14005800907b2 0xf661c883ef0e02 0x18141c084810892) (w 0x175429e832b0b66 0x117c021822302f2 0x17c43ab87d30baa 0x117e22687be87df)) (q (w 0x1c7c3e380b30a56 0x142a3800b0012 0xe041c8831508ce 0x14f42d9832b07aa) (w 0x1d5c10f875b03f6 0x1a4437440b387de 0xa041c88492862b 0x119e23c85b30702)))) (q (q (q (w 0x119a295c0fb0b75 0x1712059c0b307de 0x16221f7c5bb089e 0x1814354854f0946) (w 0x8840fd81d70f9a 0x62423c83f308cf 0xcac22486048b13 0x119a2c4c5890d23)) (q (w 0xfcc0eb85510d22 0x1d5c05987d308f2 0x1a441ec803a88cf 0x119c0bc853d0b66) (w 0x175423c85890086 0x2cc0eb87d30aa2 0x3dc2b640438eae 0x3de22985c70b4e))) (q (q (w 0xe941b782df0bd1 0x14fc36b8269026e 0x2409e83c30a36 0xe4424980050016) (w 0x16cc29485f10076 0xee23c853d0da6 0xea09ec1050ad5 0x175405981d70086)) (q (w 0xcbc3e4403b8eae 0x124c16680d10786 0x8841f985b30412 0x882021c4790312) (w 0x42c2f840b38412 0x10c23c83f30166 0x1d7c02180f68167 0x11e427780d081ef))))))) (q (q (q (q (q (q (w 0x3dc01d410b8b66 0x13bc24940f78eae 0xb7e2d984790dae 0x7d416681050add) (w 0x114c3c582df0196 0x3dc10c85f107aa 0xec3ab80430166 0x124c07d85aa8087)) (q (w 0xf542d985f10502 0x87c059c4790416 0x10c01d87570ebe 0x2ce10480b281ef) (w 0x17a435282ff0065 0xa04026836f0926 0x16cc2f883d505be 0x166c38585290da6))) (q (q (w 0x1a22019c1d708f2 0x1dfc019432f888e 0x166c2d9828102ae 0x175407b80b308f2) (w 0xce021803b0eae 0x16cc1c083910f1d 0xee3ab803303a2 0x93c1de81ef0aad)) (q (w 0x8d41c783910f3a 0x11e43c785b30216 0x74401d875f043e 0x1942019c7570066) (w 0x18ea01dc5930222 0x160a021c44b089e 0x1a32059c1070202 0x10e021862f089a)))) (q (q (q (w 0x17b207bc1070b85 0x42e0058009000a 0x15e20abc1010af9 0x16620f7c10101f6) (w 0x4260f7857b0212 0x42a0f7c6a50f85 0x2cc2de410b8d0e 0xe062b786ec849f)) (q (w 0xf521e1c18903dd 0x58401983d982ae 0x414087857a88a7 0x1584080855c821f) (w 0xb6c03c410f821e 0xb3203cc0e501d2 0x114c3b242db8f62 0x13be229877288cf))) (q (q (w 0x24e0498095024d 0x157600480050c39 0x19a22b0c4a30e59 0x15822b6c62d089e) (w 0x14cc2134579874a 0x1c4424943498692 0x182a213c20b0c42 0xebc22b84a308b2)) (q (w 0xf52299c29d074a 0x484397457b8202 0x2416680050016 0x160e08283808243) (w 0x632090c7290241 0x14c20c6c4ef02c2 0xa7435084ef874a 0x155c3698529059a))))) (q (q (q (q (w 0x88c0bc83c30d22 0x634090846702c2 0x6340e8857c831b 0x1df42be418d8af6) (w 0x6360c6857b041e 0x3ec233c5ab0a8d 0x6361ea818d0a63 0xc5c2a3c4450c09)) (q (w 0x3ec3af84668aaf 0xf540c683d903a2 0x156c2bc853e831b 0xd6c019451b8a36) (w 0x69e08c81a68067 0xca21adc3e10dc5 0xd7419e432986d2 0xa7e23f829e867b))) (q (q (w 0xa6a1b4c485087d 0xe241e5429b890e 0x10fe08e87308797 0x199a2adc11d0df9) (w 0xd9433c45898902 0xe1e1c3841e86cb 0x97a20fc35d0bed 0xd8414d406980d2)) (q (w 0xa6e240878884bf 0x107a1aec35d0b11 0x6342f843618902 0x4860e98120883f) (w 0xeca2c4c7810cb1 0x4ee09d83b387c2 0xf8620f86170ba9 0x169a1dec3df0779)))) (q (q (q (w 0x3d62c683d501ea 0x10d41f6876707cd 0x107e1d286bd0d7e 0xe442e1c2cd081d) (w 0x17c22fbc46f0b66 0x182e2f4852905fe 0x1876195844d062d 0x1ad434082ff0d31)) (q (w 0x6dc0b781f28c5f 0x66e0cd82f682df 0x175a17bc29d0651 0x5043a040b38166) (w 0x13ee27d86428283 0xda41f682a1096d 0xe9435e86bf075e 0x15542a284a30a5a))) (q (q (w 0x177422785ec86d3 0x167e2cf85bc8baf 0x104231dc04d0ce5 0x113c32342b5856a) (w 0x41c2cc46678c52 0x14322ccc59f021a 0xd34199459f820e 0x193c08385cc8cf3)) (q (w 0x167e2cf85e08d03 0x1742333c1070ccd 0x1af6329868d820e 0x1be03780710829) (w 0x157c02684490ced 0xb5400f40718c06 0xfbe33383ee8c07 0xe9a333c60106a5)))))) (q (q (q (q (q (w 0x106c1bb802904f2 0x15842878507083a 0xcec2518553086e 0x13440ff83608053) (w 0x8601082f484f3 0x142215ac4230569 0xfa2003c007019e 0x1cec1a540cf8ea2)) (q (w 0x184220ec60106ce 0x5c17a41c98392 0x11fc35a40178036 0x2f4190401b88fa) (w 0x3f42e3442386c6 0x17c2087c10f0b1a 0x13438045098b06 0x171408386468d7f))) (q (q (w 0x1b8e3d586468daf 0x152e1b187a10a95 0xd4a276c38d09d9 0x12fa119c2310466) (w 0x1a0a25fc363026e 0xa1433346e98dae 0x1042333c4e906fe 0xd4c16782d9059a)) (q (w 0xf460c383db07a2 0x11ea376c0bd0a95 0x172c1e846fd8066 0xf5c2e380b30dfa) (w 0xce40ff86ed0206 0x1bf630481db062a 0xaa400f83d10065 0xce42a985070846)))) (q (q (q (w 0x199c11981db062a 0x16f408180b306c6 0x182437e864d0c92 0x17ee14185fa87a3) (w 0x108a1e8c3d10dd1 0x158a269c0bd09a6 0x9240af8395085e 0x118c12f87130796)) (q (w 0x1b942a280bf0836 0xd7436a84dd0e0e 0x154c29385550a96 0x17042e885cd08ee) (w 0x171c2e485bf0b6a 0xf2e1b181ff09a6 0x1482217c6c70845 0xa141d84563831a))) (q (q (w 0x1ec07946fd8506 0xe5411f828d05e6 0xde4148826b074e 0x141c2a282010406) (w 0xb141678601095a 0x11dc2a985550a96 0x1a6c34b86fd06a6 0x1a5432e85ef0cd6)) (q (w 0x8cc0ed83150672 0x158a162c363017a 0x1e0c2c142f386c6 0xce4162854b03f6) (w 0x199c1e881db062a 0x43a162c3d5017a 0x7ec3c1821f03ae 0x76c18a83390a96))))) (q (q (q (q (w 0xb141ea80bd07a2 0xb1424085f0858b 0xc035875c858b 0xfdc3ca8012872b) (w 0xa1c14282830312 0xe561ca819e8027 0xb3c16c83a78822 0xfde17986fd06a6)) (q (w 0x120433386870466 0x76c1e882c50d06 0x4c3dd84408ac7 0x4142c5856b03ae) (w 0x1a0c2e285630202 0x1952162c3d1058a 0xf462e9869d020e 0x199c1fb4441858a))) (q (q (w 0x1ab434e82330aa2 0xfde0ed8441058a 0xb6420887770729 0x4142bb4563859e) (w 0x199c2b183530026 0x1a742e9844107ee 0xb160ed8233058a 0x1c8a1fbc25f096d)) (q (w 0x16d41fb41398272 0x2f42e085c70b7e 0xfdc0c085bc87ef 0x118c23080bd0b9e) (w 0x1c1c23b84dd0a96 0xd8c29386e50aa6 0x11ac22d81468303 0x115c12f8263060a)))) (q (q (q (w 0x193c32483a5053a 0x177c32186410ca2 0x15040c081ff0402 0x149c25186e50a5a) (w 0x6c0ed831506c6 0xfde35e869a8303 0xb1419c86670302 0x110615d819e8303)) (q (w 0xc1438982490271 0x16d42dc853304be 0x173c2e485cd0b82 0xc8418f80bf0b8e) (w 0xf8400f82a90846 0x141c11981810672 0x151429386e50aa6 0xb1400d86670aaa))) (q (q (w 0x4e61b181db062a 0x116e11081830065 0x4040fd85730b26 0x1a642e78361020a) (w 0xd8c23b84a10aa6 0x9a42d9834a89bb 0x154c28383390646 0xd8c0ed83150036)) (q (w 0x1d3c12480008697 0xc1414f837909ce 0x14cc12f83a5083a 0x17042df85b50b96) (w 0x2fc2e385c90b9a 0x1b9419c80c1017a 0x1514251852d0a4e 0x3061b1801b0aaa))))))))) (q (q (q (q (q (q (q (q (w 0x15ae2e081010b0d 0x3041a545738cd6 0x60409c847909ba 0xb1400d86670466) (w 0x1c4a060c1db062a 0x108c2e841398492 0x1652124c01f0552 0x4040fd857508b6)) (q (w 0x9242e88361020a 0x128428380c10d36 0xc5419c84770aa6 0x8cc0c0801b03b6) (w 0x3061b182c50cce 0x11ac23081a50869 0xdec1cb8143096e 0xfb4182867d096a))) (q (q (w 0xa74299826304be 0x15042a282990d06 0x155438386e50a5a 0xce42a985270946) (w 0x196c0ed831507f2 0xe9433485eb0d0a 0x1a2c00d86670d12 0xd8c060868f058a)) (q (w 0x17040ff86ec8037 0x95412140c18c86 0xd7420b873c8287 0x16f42e385cb03fe) (w 0xc5419c82a90846 0x8ba0c0c23303b6 0x7b416380670286 0x52c05e842308ae)))) (q (q (q (w 0x16f4327864906f2 0x9fc1dd83bf0ca2 0xf141c481ff04ee 0xb6422e846106a6) (w 0x7c23c873d082e 0x8cc06081810e4a 0x155428387070a8a 0xce416e86670aa6)) (q (w 0xb140ed831507f2 0x1cf2060c3630036 0x120c3284143887a 0x30616280c108fe) (w 0x1ddc2068441081d 0xd8c21785c08303 0xe641f281668493 0x12fc3818545051a))) (q (q (w 0x155422e86d5026e 0x171c0c685b908ee 0x59e1b185cd0b9e 0x7ec38187590441) (w 0x108c269804d0a16 0xf7c2ea824902ce 0x10141e083bb0296 0x50c20b801f0552)) (q (w 0x8f4142827f0d52 0xce433382330ac6 0x10f416281db062a 0x1e32060c01b0182) (w 0x30616280c10902 0x4042c541678dd2 0x199c2e287790f32 0x3040b382330d06))))) (q (q (q (q (w 0x6e30282c50036 0x171a060c68d0d35 0x8bc1e541678dda 0xe2c20d825f0b7a) (w 0xd7437280bd017e 0xfe40b385270a96 0xe6a117c3630c12 0x14d414486110356)) (q (w 0x15140c7829106ee 0x7b40df85070dca 0xa42a985270aaa 0x19242de864f017a) (w 0x7fc10185df0c82 0xd8c30482dd045e 0xeec1df83790296 0x6ae1fb83e307ae))) (q (q (w 0x7fe32481ff02cd 0x154c32882790b9d 0x6ac0ff86810a66 0x11c1b1860907ee) (w 0xa1413b82f90672 0x1ba416a831b04fe 0xd4c11981db062a 0x6ae333801b05aa)) (q (w 0xc4c0ffc7050c91 0x6c0d583130166 0x3cc02281148357 0x12c424b84af0922) (w 0xaa41b383790266 0x108c100820304da 0x171c0b380bd0522 0x1554283849f0a8a)))) (q (q (q (w 0x1a6c30d85530a4e 0x19742f7866b0d2e 0x76c18a86830d26 0x15441f0809b0426) (w 0xda4339404586c6 0x71c10d81790312 0x80c2b48029037e 0x195c2a5810503f6)) (q (w 0x18541b180bd0bca 0x26e33a85c10ce2 0xa2c014852301e5 0xa44100820304da) (w 0x1abc31180bd06c2 0x1ad435185fd0cc6 0x134404d84570b9e 0xddc24f85530a0e))) (q (q (w 0xa61b185270dca 0xa433484570d15 0x15441f080450762 0xbe40ed83150636) (w 0x1752014c36301b2 0x104026805b0306 0x149c24f80fd01e6 0xd8c05e861b00fa)) (q (w 0x4e009810e808b 0x115c2c981010b9d 0x15ac03ec01300b7 0xc5419c82f90626) (w 0xa1433380290be2 0x8cc1a982390506 0xce400d82d5046e 0xd9a014c1db0356)))))) (q (q (q (q (q (w 0xb5401482e70b66 0x16c0ff409b8036 0x74c1b581b881fb 0x1a6423f8044822b) (w 0x1a0c335858d0b8e 0x4ce02d856a808b 0x6ac0098115008a 0x26c18986670776)) (q (w 0x1b041d48285050e 0xbac392823306a6 0xce4014847905ce 0xb5417c81db062a) (w 0xa61e880138036 0x199c22b83b10d6d 0xbe40ed83150672 0x8cc35686c10cee))) (q (q (w 0xd4c14280130d3a 0x1f2022c01b05aa 0x19dc34e82f90672 0xd4c01480450626) (w 0xc5400d82d50026 0x1224328401383b6 0x9341ac401b8e36 0x11608885868053)) (q (w 0x19ac334833d0b45 0x166407c864880fb 0x130403584148137 0x16cc09d40f985e2) (w 0x61c1fa41678066 0x234054418788f2 0x10e41aa41ab80ea 0x6e6274837f050a)))) (q (q (q (w 0x11943a982a9085d 0x113c009833909d2 0x8c436e422f86c6 0x170414e85ce8463) (w 0x9e6227842284ab 0x7c37e82cf06a9 0x169c36385968517 0xaa414cc363089e)) (q (w 0x6e41188339003e 0x8bc2e342c58026 0xaa413c85c6858f 0x1da407c42e78f0a) (w 0xbc41778091047e 0x9e407f82a90b1a 0xb9c34c86c50b8e 0x149c2aa84f70a8a))) (q (q (w 0x192415882c70d2e 0x76c19c82c50d2a 0x1a0c1b1844f0026 0x1dbc1f642c58e42) (w 0x115c1d2830504c6 0x16bc2d6825f053a 0x1f42d885a90b42 0x143c29684f70b2e)) (q (w 0xd8c22784a30a4e 0xb1e08685a480fb 0x1d82173c5990589 0xf3c1eb82eb8b66) (w 0x159c158431b86a2 0xdfc23285c2867b 0x167a1a5c23509d2 0x38c02b8017009e))))) (q (q (q (q (w 0x10d42ea841708de 0xf140bc821502fe 0x14b42a0826307da 0x173c12a84a3074a) (w 0x40c02381070ba2 0xd8c05981ab0d02 0x57c13583cc809f 0xc1413183ed0522)) (q (w 0x115c1d2852d09ee 0x19442518527053a 0x192c32085bd0ca6 0x13c0afc363089e) (w 0x40c0598681004e 0x114419c844f008e 0xcf41a582530e42 0x4c16282e70636))) (q (q (w 0x61a027c2c50dae 0x4bc0114187879e 0xe5c399824d00a2 0xefc1bc81550246) (w 0x1ef2011c0270ec2 0x11941f3840d0512 0x1a643628023078a 0xa441548269030e)) (q (w 0x14b427b854504f2 0x155401980270356 0x1a5c2c684a30a4e 0x171c227822f01fe) (w 0xce4341869b0c92 0x8f408180470e42 0xd441a7847909da 0xd8c009804f0136)))) (q (q (q (w 0x3fe23287c680a3 0x59e274837f02ce 0x5e4011817504e9 0x151413183ed078a) (w 0x128c2aa83a50a5a 0x41c2e885cf04aa 0x61c0b3868102be 0xfbc01980270356)) (q (w 0x94c02886d70166 0xd441a784ed047a 0x1c8402381030136 0x76c19c804f08f2) (w 0x8e1b1801308a2 0x4c011843d0d95 0x17c424385288047 0x8c4281828a809f))) (q (q (w 0x1461e783d709d2 0x96c17a801d0741 0x761ee837f0496 0x1f638f807d0531) (w 0x1f40afc7cb0d05 0xaa4167835504ee 0x14411881b9003e 0x14600984510672)) (q (w 0x13b43c387850479 0x17da03ec3cf07ae 0x1d3c2e641678726 0x19c20bac5d10b9e) (w 0x13433a86730e9e 0x15140ba80bd01e6 0x113c2938555093e 0x14643a7417586c6))))))) (q (q (q (q (q (q (w 0x1714344804d053a 0x19a434786830d16 0x1ec11f837902ea 0x175417882ef01f2) (w 0x7403e871f03b6 0xd3c1078167047a 0x8c30b805106a2 0xe620bac3630026)) (q (w 0xe9409b83050272 0x16e42e380bf08ae 0x17242da85cf0b9a 0x108c18f83210ba2) (w 0x149c2aa84f70a8a 0xd8c38f844f0492 0x740ba82a90216 0x1f40b3823d04a6))) (q (q (w 0x1441a8834f041e 0x8c30b85d50672 0x1dcc38f40518026 0xd8c011805107c2) (w 0xb3c1ca82b480a3 0x76c0dc86fd06aa 0x2fe11880130f36 0xcb207ac10901e9)) (q (w 0x9541d283ed02f2 0x17442e785cd0b8e 0x128c296879b08f2 0x4c0dc871f089e) (w 0x14c42f8410986c6 0x1a0a084c15f0212 0xcc07a407f80fe 0x2fe02880bf0212)))) (q (q (q (w 0xbaa084c739021d 0x3fc3b0410f879e 0x11e41a881db0b66 0xcc0ec40ff8026) (w 0x14407f80be8273 0x2440e88644817f 0x2fc3cd80f50123 0x43a07fc0130046)) (q (w 0x14423c801306a2 0x1df4084410f81fe 0x15e20afc013041e 0x12b40df80f3013a) (w 0x8bc3788477043e 0x171c2c680bd009a 0x114c34d866b0d32 0x1df4227815f0baa))) (q (q (w 0x4c05f80ff041e 0x144087871f0046 0x83c3be807f06c6 0x4c01180bf01fe) (w 0x10842d9818080a3 0x4c0ed802300a2 0x1463e286428047 0x1fe11881b90df9)) (q (w 0xb540ed86f306aa 0x190a04ec0130046 0x13b427c4045808a 0x2741a880bf87ae) (w 0x16ba04ec0230026 0x14422b8651021a 0xebc3aa851680a3 0x1a5c05a81fd0552))))) (q (q (q (q (w 0x19242d386990532 0xd8c227801b0d36 0xce422781b900a2 0x8c009809d05f2) (w 0x191c163868280a3 0x15e434b405180a2 0xc342c681cd04c2 0x1a6c32486990562)) (q (w 0x6c01182f90d2a 0x4c0288351013a 0x11200dc363089e 0xee17c803b08ae) (w 0xc3433784570d49 0x113c00d82f90076 0xd4404e80230672 0x1b8a00dc01300a2))) (q (q (w 0x6c3438683061a 0x8c009805106a2 0x13e41a8807e8037 0xe1c1bc82428077) (w 0xb2c2a08545081a 0xebc2518555082e 0x1a5c36282770552 0xce40dc83550532)) (q (w 0xb5417c845107f2 0x1c7c32e869b089e 0x19ac34a803b0d32 0x1461b180130046) (w 0x14b423783c5019d 0x15e42518417037e 0x98434b86c5075e 0x1a64028820f0562)))) (q (q (q (w 0x1a5434d803b0e3e 0x4c00d802305f2 0x16ba028c363089e 0x95407d85a308ae) (w 0x1c7c29386e506ee 0xd5411c807f06c6 0xb5417c80130672 0x1fe028844f0046)) (q (w 0x2fc0b3830d0265 0x14403f8351041e 0xbe40098339089e 0x12ca028c01b0046) (w 0x6e41aa868904ee 0x1cac2f5868508a2 0xddc28885430a26 0x121c19c8669053a))) (q (q (w 0xd5a03fc3630d06 0x1a241d286cf0e6a 0x1fc10782b104c2 0xa741bb85110a86) (w 0x1a0c243803b0d16 0x14434386690d1e 0xbe400983390036 0x6e1b1802305aa)) (q (w 0x8c00d831301e9 0x83c088864c8077 0xac434a858f0e22 0x6c189830f0076) (w 0x1452009c0130046 0x840a0401b8856 0x12fc30840218e82 0x19aa011c3010c9e)))))) (q (q (q (q (q (w 0x30c091403b808a 0xe6310854d0072 0x18a431881070b75 0x186c35f85c6808b) (w 0x10ea028c3630d2e 0x48c0f9407f82a2 0x27606386d90186 0x1fe0cc807f0e95)) (q (w 0x2d600f84090285 0xe9a022c0130089 0xb3c16c82d505e6 0xd4c11986670c62) (w 0x11f402281850bf6 0xf7c009863f0c7a 0x8cc2d9841c817f 0x4c31a83df017e))) (q (q (w 0x30e0808580817f 0x7c2dd80c78066 0x33e31882cf05aa 0x107c182817b0e99) (w 0x18e414e845709de 0x9dc14182850762 0x151412f80cf06a6 0x1554372852d0a82)) (q (w 0x63430785270946 0x8cc33386310c6e 0x11f405f85d5008a 0x18ac31f83150c7a) (w 0x18d42ed862d0c66 0x2fe1b180130672 0x33e142827f04dd 0x17d207ac44707a1)))) (q (q (q (w 0xb3c16c8411033a 0xf7c067835309da 0x71436d40ff817e 0x43e1678602821b) (w 0xeea091c79f0c35 0xa1413f81338b66 0x8cc087835302a3 0x17320afc66707ae)) (q (w 0x137c0d681370dd6 0x59e1b185550dce 0x59c30d81110afd 0x72439b41118c4a) (w 0x1b9c088864f0c22 0x1a72088c3630aaa 0x444223865501ee 0xb3c16c8411031e))) (q (q (w 0x57c01986fd06a6 0x154411980ff0baa 0x4e43b9415f8cce 0x2fc11b815f0412) (w 0xee424d413981fe 0xee41b3415f83f2 0x37c19081f30552 0xd8c19c815f0162)) (q (w 0x102c24983c082bf 0x1a0434b4167803e 0x1ad209fc13f02eb 0x70c3ba81c508ae) (w 0x1b9c0b382f9027e 0xd8c19c818f0aaa 0x154c283847b02be 0xd8c08785510246))))) (q (q (q (q (w 0x52c1168396827f 0x184401183a5026e 0x4fc328864f0ca6 0x17542a885550a8a) (w 0xa1413f80f506c6 0x2fc11b810f06a6 0x3fc09c86670466 0x19c13684c48047)) (q (w 0xc84191800f0452 0x8140fa80b1013a 0x63c08e83f903f6 0x2cc34c400f86c6) (w 0x1894007821702fe 0x3c1278648801f 0x44428384db07a2 0x15442a984a30076))) (q (q (w 0x25c34e400f86c6 0xcc0078067888e 0x4c19c85d50046 0x199c07f80bf046e) (w 0xaa437d400f8272 0xce40fa80b10642 0x8e1b1810f0412 0x141c01180050db1)) (q (w 0x8243c585510aa6 0x111c385402386c6 0x3c33382330046 0x762011c237017e) (w 0x3c01180330412 0x3e07f80bf046e 0x8e11c823b06a5 0x8cc08785b30035)))) (q (q (q (w 0xb643a3401b8cce 0x12340814097859e 0xbb40a087410032 0x8c119801b0dfa) (w 0x1d1c1a982870506 0x6e33380970856 0x6c10486cd0e29 0x25c21587470576)) (q (w 0x3fc011800f0332 0x17fa007c237017e 0x154c1b185070e0e 0x2d4154841707a2) (w 0xd8c304801f0286 0xc4c07e803a8037 0x6e19c801b05f2 0xee00f84050285))) (q (q (w 0x3c3b980f50035 0x6e1198667008a 0xefc2ea81790de9 0xa141eb83db0bf6) (w 0x1e204ec36304fe 0x2c40fd821f03ae 0xaec20b832108c2 0x1c1c00f81430552)) (q (w 0x115c2a982f90a0e 0x18c4240809d0c72 0x18fc18a86370c1e 0x8dc00983390c5a) (w 0x199c0878353050e 0xd8c00d800f0466 0xaec33f81f280f3 0x1e2c3b9801f016a)))))))) (q (q (q (q (q (q (q (w 0x1dfc028401f8412 0x146104857300b6 0x16e3e7878d0d39 0xbe402d806700a1) (w 0x4a43b985d5003e 0xce400d861700f2 0x199c119800f046e 0x16cc300401b8046)) (q (w 0xb640a1401f86a6 0x8c11983530616 0x11e40a8801e8047 0xf5c099401b8036) (w 0xf0200fc27f050a 0xec38680950eda 0x37c3a140218042 0x8403f83b90c42))) (q (q (w 0xa14119823708f6 0xd4c00f80cf04fe 0x3c333801b012e 0x7c23c8132803f) (w 0x25c1a9828504fe 0x24a00fc01b008a 0xeec1df811502aa 0xbcc011828504fe)) (q (w 0x12040c685d507be 0x861b1863f0c62 0x840cc82090e29 0x6c00f81d30336) (w 0x8dc009800f0cce 0x434297400f8216 0x6e1d2817f07da 0x4c2ce852b0c61)))) (q (q (q (w 0x76130801c803f 0x1b7c01b809f01c9 0x5e410d805f00ae 0x6ac2ee803d08ea) (w 0xa40828565004e 0x157c08085810622 0x18dc09b83a50b76 0x175431c829d003a)) (q (w 0x183c316861700fa 0xd44318863d090e 0x4c31a82b1069e 0x3c022801f041e) (w 0x159439c80c68043 0x83c01085bb020a 0x18c40078045003e 0x7e007802d0026))) (q (q (w 0x13425e83a50219 0x1a642e3813702fe 0x4dc00d40218d2e 0x41c34082550b9e) (w 0x185c2ea801d0042 0x11c060812300fa 0xd3c1a887110562 0x26c390801f041a)) (q (w 0x1e2c2f0401b801e 0xc4401480270356 0x192415881030166 0x8341a8801b0c9a) (w 0x6e007809b003e 0x7ca00ec0f70e09 0x834010c153059a 0x8c019801c8047))))) (q (q (q (q (w 0x7c106801b0e22 0x2ca00ec00f0136 0x7432480210066 0x26c106801b0e22) (w 0x1b0a00dc00f003e 0x166c00f401d86c6 0x3c016800f0036 0x6402b81028037)) (q (w 0x2543a0818b002a 0x185c2a6803901ba 0x1143b9809b041a 0x1f4200ac00f0036) (w 0x6600782dd0f36 0x13b401c80950379 0x11e400c8351041a 0x6c0078045002a))) (q (q (w 0x18d404880c2802b 0x6c00a86310b76 0x3c00a84270026 0xd8c079400f8036) (w 0x561b1831e8027 0xb8a00cc36306ed 0xd8c172401b86c6 0x861b18324803f)) (q (w 0xa52011c3630525 0xd8c212402986c6 0xee1b184de8073 0x10da022c3630b6d) (w 0xd8c23b405186c6 0x19e1b1855480b7 0x149a03cc3630aa5 0xd8c128407d86c6)))) (q (q (q (w 0x2461b181ec80ff 0x1e42049c36304f9 0xd8c22e409586c6 0x2761b18516812f) (w 0x14e205ac3630885 0xd8c38040bf86c6 0x30e1b181ea8183 0x632063c36308bd)) (q (w 0xd8c2bc40cf86c6 0x37e1b1853281bb 0x1582072c3630a35 0xd8c2c440f386c6) (w 0x3de1b183e081eb 0x6a07ec36309dd 0x4dc263401b8a02 0x43637c801e81ff))) (q (q (w 0x1382087c04d0045 0x62032c2c900ca 0x121c17f807d0dca 0x4c24f807c8033) (w 0x45605880128223 0x17c2086c10d0025 0x6ba091c46d091e 0x6540d94133894e)) (q (w 0x4fe156801e8273 0x1e20a0c32f0d65 0x13400941438806 0x4c146801e8297) (w 0x82439c401f8042 0xae415b81a082a3 0x91400d807c82ab 0x111420c80968037)))))) (q (q (q (q (q (w 0x57e3b1805a812f 0xcb2048c1950121 0xa94385416788f2 0x13401440438086) (w 0x112c02186e882ff 0x1ca41664043862e 0x4042c84181836a 0x7fa0c3c5cd0d2e)) (q (w 0x91409f40b38166 0x62e091807c827f 0x63639481d50631 0x63e10587110599) (w 0x17540a9c1530779 0x16cc2f88391019e 0x63e0c78551059a 0x63c21681d305b5))) (q (q (w 0x66624380ce831f 0x66e2d580fb0b95 0x5bc10e41a18412 0x121c067860d0342) (w 0x63c3c786ab0d2a 0x6141f9416f8242 0x374352418588f2 0x17541ad86a1030a)) (q (w 0x121c06783090aae 0x1a542c7851506da 0xe4c1c783910d56 0x7440df8121071a) (w 0x8640f940dd82de 0x17520b3c1670926 0x59c2f885290332 0x4840b7818f01ba)))) (q (q (q (w 0x1e3c0e8810881bb 0xc9c03041098e22 0x11a42d98601081a 0xcb410c878e80c3) (w 0x187422b416788f2 0xce40c286a500c2 0xdbc30581670dee 0x83c0b3879b0cde)) (q (w 0x59a030c0dd0212 0x15ec2be877d0a06 0x4262ea831d08f2 0x59e0e9818d0f1d) (w 0x181437880df0da5 0x14a409d860b0d22 0x3742d9816700c2 0x58429081ef0916))) (q (q (w 0x42408540618be2 0x17c40b0806106de 0x171c38e80ce80c3 0xcc080859481bb) (w 0x17c4067848701ba 0x18609080610baa 0x33e0db81810375 0x9c206ec4210819)) (q (w 0x121407e40df87ae 0x196114806481fb 0x25a084c47d083d 0x1843b9409788fa) (w 0x1c7c03080f68277 0x140c00440618276 0x18207bc47905be 0xa3c19440618242))))) (q (q (q (q (w 0xdbc07b4121848a 0x4ee223862681ef 0x35c069803501d5 0xde01b80d6806b) (w 0x173a069c2d70855 0x111c34e40d78c76 0x4ec30c41678d06 0x171209dc141026e)) (q (w 0xd4073416f8f82 0xcd43db8336806b 0xd141c684ca8303 0x1ec40eb8210830b) (w 0xd140c283190e22 0x616210842d069a 0x636343844f0c69 0x84430e80610059))) (q (q (w 0x18740c2818d0562 0xb3c3a982aa805b 0xac401687af05aa 0x10843b98185031a) (w 0x16cc06e402d8c3a 0x8d4365861c81bb 0x1b2a016c691005a 0x61630e86910c6a)) (q (w 0x6160c2844f0215 0xb40c2832701b9 0x1b2a016c6910c3a 0x187401686910dee) (w 0x914045849c805b 0x216042871681bb 0x5160a48145072d 0x30a0a4c4f50051)))) (q (q (q (w 0x19ea061c09d087e 0xe1434286a707fe 0x115a0c2c0430716 0x1420c6c33f060a) (w 0x63e1e484b70932 0xd0423982b30931 0x70414e8457031a 0x10cc1d585490a5a)) (q (w 0x1cfa0ccc7490a82 0x30c01d81a183f6 0x1c0c0b4816b087e 0x30c0d841ab80b6) (w 0x88411181fb037e 0x16c26681ab02f2 0xabc041801e8187 0x20e3848316803f))) (q (q (w 0x6ae2f884810c09 0x17c20d6c415062d 0x6aa0d7c1ef0916 0x13c0d7812302b2) (w 0x742a483fa809f 0x13c2248749013a 0x48e0c18794813b 0x46c08e8119098d)) (q (w 0x7e05c801e8237 0x2440ca816502bd 0x111c33b40b9809e 0x56615b8316823b) (w 0xc5a0afc40f062d 0x104c18b41658822 0x6be1fc82c28357 0xb020dac04f0865))))))) (q (q (q (q (q (q (w 0xaf418b41b787f2 0x6ee02783ea8373 0x118a0dec04f07cd 0x13c1f441c3809e) (w 0x6760ce8316838b 0xea0e4c04f07d9 0x13c2ac403b809e 0x7460278748839b)) (q (w 0x16a028c04f00a1 0x13c033405b809e 0x1e6027807880cf 0x1fa03ec04f00f9) (w 0x13c0e5407f809e 0x25602780948397 0xc5a0e9c745062d 0x1e9418b41d98f52))) (q (q (w 0x7b624d831683d7 0x14da0fac4cb062d 0xfe42a741fd87f2 0x816260831683ff) (w 0xd92105c259062d 0x2d418b4211809e 0xe8c18b40b5809e 0x2fe02780be842b)) (q (w 0x7da060c04f0181 0x13c06341f787f2 0x85e1fc8348818f 0x3ca072c04f01c9) (w 0xfe430e40f3809e 0x1e1fc80068433 0xc5a037c06f062d 0x13c25f400f801e)))) (q (q (q (w 0x3e607c8316843b 0xc5a00ec04f0039 0xfe416840118022 0x2460278090843f) (w 0x44200dc04f0035 0xfe40214111809e 0x50e02781428087 0x602111c4b9062d)) (q (w 0xfe40c2418187f2 0x63e027818e830b 0x30a0ccc04f0331 0x1bfc009404f809e) (w 0x8a60ca803a8187 0x31a116c0f70ec9 0x66c34a422f8162 0x1bbc082800c8337))) (q (q (w 0x83c388400d800a 0x2e408842318336 0x4c40be816a8173 0x3c60788491092e) (w 0x694103815d02d1 0x69c200413183ba 0x79c0a6812d825a 0x125428e84d70262)) (q (w 0x3bc05b8137026a 0x2e401d81b30176 0x12842668703032a 0x1134033853b00b6) (w 0x1ecc3da84008177 0x3c428e81a50352 0x2440a6814f092a 0x21c04080ed018e))))) (q (q (q (q (w 0x1c0c266853b0176 0x654226805b00ce 0x1bc035820a8103 0x7da035c1d90106) (w 0x4142e5406f80c2 0xf741cf40878ade 0xf741ce40bb825e 0x16a076c38f071a)) (q (w 0x1cc38c4131899a 0x8c43dc40738446 0x3f43b286a082d3 0x19ba07ec6ab06ea) (w 0x5e407e816b88ae 0x163c11080330252 0x66c080820902a2 0x181419d87b907aa))) (q (q (w 0x422043c08702d2 0x175437884e70932 0x185c3b283c70792 0xc1c0fa836f012e) (w 0xe341ba860b060a 0x197c2f983830726 0x18143dc80610c3e 0x14b40b586ab02d2)) (q (w 0x19c2a281d10a82 0x172a043c0870d0e 0x1ca204bc58f0202 0x6ea07ec7b903ae) (w 0x8841a08179031e 0x12ec10483ad0756 0xd0c1b883730b56 0x25c07e86ab010e)))) (q (q (q (w 0x187c32f85f30706 0x1ee40b4860500c2 0x992043c1d10a5a 0x91414e804508aa) (w 0x182c076866f0de2 0x5540a986ab0bd2 0x1c6434382a90022 0xe342a384470446)) (q (w 0x18143dc80610722 0x46352808702d2 0xe2022c0fd012d 0x197c2f983830332) (w 0x1aac34886050c3e 0x1cc0b4804503fa 0x19bc3dc80610022 0x11ac13140878d4a))) (q (q (w 0x197c2f981c10862 0x1814348818d0c3e 0x2542968541028e 0x1cc0b481fd0c6a) (w 0xa743dc80610022 0x21c18386a50cde 0x1a82043c0450d56 0x21c21487b30176)) (q (w 0x25402d8541099a 0x1cc02286ab03fa 0x1a9400886350d22 0x18430f838f071a) (w 0xa9c008c1690f72 0x1a5400883d70f72 0x1ec08a80688023 0x4400440458082)))))) (q (q (q (q (q (w 0x3e0d7800e8013 0x17b2034c2190451 0x13c03480bd0106 0x83c0cf85dd0d22) (w 0x175402682210412 0x13642868127037e 0x1842ec85e709ca 0xbec004807b011e)) (q (w 0x13c0028098809f 0xf52027c01100c2 0x240278189001a 0x4411e400d8022) (w 0x1a6008830c809f 0x12005c0110015 0x4436040058022 0x20e008834680e7))) (q (q (w 0xcb2043c0110599 0x4424940958022 0x2ee008835e812f 0x342076c0110545) (w 0x442ae40d18022 0x46008806a81fb 0x1ae32c808b01e9 0x190207ac37d02c9)) (q (w 0x39a084c10707e2 0x1972041c083018a 0x4042c241098212 0x1dcc32e81090066) (w 0x5fc2df41098b7e 0x135208ac52509ea 0x195c08a822b044a 0x89c11283dd0cc2)))) (q (q (q (w 0x1614080865c822b 0x11ea0a3c0330b7e 0x4563038147022a 0x19720a3c06b0b7d) (w 0x54e27981518d76 0x195c113822500fe 0x54203fc1090cc6 0x1d3c292815189ea)) (q (w 0x89403f802d0cca 0x198c330822b044e 0x452016c6570212 0x54203fc0f70c2e) (w 0x4243318227044a 0x13f40a341518cae 0x5dc020802909e2 0xb432b8115044e))) (q (q (w 0x14941cd812f00fe 0x1984112822b02a2 0x1ac0a984fe8053 0x198c11382250b7e) (w 0x195c014822d0212 0x197408385be8053 0xa430980610c82 0xb602685e68053)) (q (w 0x1382035c41702bd 0x54010802b0126 0xc0c17e87130422 0x62a00ac029055a) (w 0x79a010c10f09ea 0x1e4c10d402b83f6 0x35c088407f82e6 0xa424a40938b9e))))) (q (q (w 0x6014800081af 0x12da084c02909c5 0xa43d1410f8052 0x51e014876a822b) (w 0x3c20a8c0290ab5 0xa404040f18052 0x3e00782be8053 0xcca040c0f701f1)) (q (w 0xbc0f440f982b2 0x52403e402f83ce 0x68401d4149848a 0x3c20a9c195018e) (w 0x2443818201029e 0xa405c805b018e 0x246030853d0426 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1841990940500246534),(2,135),(3,67103463626397587461988467),(4,139),(5,147),(6,72844901908246112658186386),(7,995415378645115026),(8,8338914727845095194738),(9,1288046537603203086),(10,258938448263633569249675328956752809397218535773716486),(11,999917878961627271),(12,4501550542872531099728),(13,4501469473131100495894),(14,549489738181656602),(15,7018560560293046684669151216394259),(16,58032940707387591113433119),(17,1504246261309030414),(20,168799163937384778608992708832252615974940),(21,11585406525693340565546),(22,5387070839942199631887),(23,11585104750433446281227),(25,14966702233),(26,66498963705999737037684882),(27,981886983751221391),(28,563016481593032760),(29,549469944556175382),(33,14630740083),(34,157240565883023),(35,1572942),(39,14228750536),(40,549505682778030136),(45,3539066),(48,1581239),(50,2028471242300489109506482273075206),(51,3440762),(52,119311441690777),(53,124256760275058),(55,869298094726266995),(56,1135009368933523471),(57,14832836817),(60,3407994),(62,3506298),(63,52177026525944089354936520763112906802),(64,68312278770055771986509938),(65,8080574727574888022163),(66,11437373171306787553299),(67,179),(72,2152187988563207150427586498976616885371764762),(73,8854986656110929461270),(74,15973351599),(75,171),(77,1573020),(78,37783175028475312430604314),(89,1573016),(90,1032495794575179479632694444058),(92,302092128379910232181995421718),(93,8191340768109532520602),(95,549465545972727846),(96,4501469454986541129742),(97,16624574865262352122691598),(99,517946946456313882),(102,8191340768108727459987),(103,136901547188390),(104,14631264412),(105,138555110105305),(106,7822338331537795268742),(107,1823976541990764550),(110,257522661221303457866307723295),(111,132505849667754),(114,5030631862443092946351994677428280),(118,132505379938449),(121,549505681972723768),(122,9150580471538992431218),(123,1827031),(124,8191345281056015335538),(126,167),(127,31131869222130632009891854),(129,1573008),(132,1824012830304206920),(133,1785946),(134,26297162157915291007500302),(135,309521584144435491191459741730),(136,549456198714441742),(137,626454483893438820745411682352),(138,15089702383366206349318),(139,80273610948643),(141,247723820377620494),(142,138546720235598),(144,31435871731116696058249230),(145,1121502421832638609),(146,98416089710726),(147,124804368777350),(148,1121502422637977753),(149,14905419600110310195234),(150,67133519155190026994457133300167573543),(152,2547834),(153,10588949044705781800982),(156,11437499272096353927190),(157,76170813119880326979903527),(158,981863890114265119),(159,103367400792108542871592982),(160,1135033564565299302),(161,549502933931802674),(162,1612345298024603689),(163,14942074387581001416719),(164,4501469472580807770126),(165,10551893420373029634070),(168,247605841542286926641138581510),(169,58335172319906239241994262),(171,10201341983),(179,138553095839840),(182,166029410197518),(183,138553095839774),(186,15436611686),(192,67103463626397585247453299),(194,1666451723256750181),(195,15436284006),(203,11289920815357093109778),(206,102816350888050),(207,102266796662930),(213,1099002567986659442),(214,124258908258418),(215,981901281160478835),(218,1693419988130267224),(219,963886882650996851),(220,120410684416114),(222,1657386792527921232),(225,14020088513050138345532),(226,1657386792527921200),(228,1657386792259289136),(229,4243215057748501389391),(230,4501401918585793077279),(232,3383418),(233,8191345281052122964082),(239,93693927983656080322551830),(245,846779544618819698),(246,1135043460707270770),(247,1966192),(248,12322934001327489499150),(255,138555109056627),(258,8338874179505261527154),(266,8191345281054136230002),(267,9150688564528863690867),(268,12483256435),(270,4501469454986473979918),(271,138554908500083),(279,698121168188039223),(302,136903225057464),(307,7969930299079226622057),(313,999920078253432971),(316,12765561280206010277919),(320,1135039063466459306),(333,14020088509750865256508),(335,13577366650333038387277),(368,12617969311018801094687),(372,563016481593065532),(379,100949475365906288218857486),(384,105557411618831),(405,1523770),(408,67103463635411934616182934),(445,23757471843),(448,1179664),(473,9150666051479267565734),(474,1035927976296177703),(475,7674768869354344947848),(481,106114751537264),(488,16913006716),(489,11585073225236054728730),(490,30),(492,1245281),(507,16644571256),(515,7969898747490334834833),(555,4501514514075512143951),(563,1277980),(591,3514655),(592,3547451),(596,1292558934397468686),(597,1121530462063755417),(609,11326751249810657181730),(612,1085464278964977830),(626,80273610948709),(629,138548935098399),(634,3514703),(635,3514715),(637,1035945574924869696),(640,3514711),(642,3383643),(644,1179679),(646,80273610948638),(660,2031736),(669,3449203),(670,1490998),(671,1080944184179867760),(674,3449191),(694,119859250683982),(717,16980123835),(729,227),(746,1425454),(747,8043618165941666365563),(750,837749804301860922),(753,126455515504777),(755,80273610948686),(756,1753174),(758,981864992377716826),(760,96),(770,2064508),(779,1818799),(791,1117024663345430617),(828,9335052420824926757018),(840,16912957563),(866,1117019159009239136),(868,837722313356206107),(872,8486484160886587252763),(873,78),(879,999917328803635350),(880,1035927975088218151),(883,3449143),(884,14631305306),(888,1884262),(897,3547439),(899,3416445),(903,6442835983),(915,1035930179346415643),(924,106115489980561),(939,192),(945,1950088878576943126),(946,1892574),(952,1135039062123438192),(953,1974494),(957,999917878961135639),(970,136902151110809),(971,136902151209113),(979,91276150149420264703877134),(982,8892348568106947690634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xa40488203018d 0x246030853d0426 0x442078c2a90039 0xf642f8414f8e1e) (w 0xed43b1805a82ab 0xfc36f80d482b3 0x15c02e8009000a 0xd403b80a3013e)) (q (w 0x14a02bc21b01ee 0x5c01b80e9007a 0x2c01a8057014a 0x3dc10787390436) (w 0xde0aa8605002f 0xdc085833b0be1 0xecc02940378672 0x28c02f80ed01ca))) (q (q (w 0x15e0df80eb00ee 0x2a403d81330089 0xfc02a80db00d2 0x3f4008821900ae) (w 0x1842d980050656 0x31410d81d7037e 0x1a419840458192 0x14fc00680df0f5a)) (q (w 0x5c410c85d50122 0x3f400884e5022e 0x16cc002832b012e 0x36403080f707aa) (w 0x32406280b102aa 0x14f42f88371008a 0x86c01b833900c2 0x1324072404582aa)))) (q (q (q (w 0x95c125805d00a6 0x17c402782f506e2 0x27c002809701fa 0x1dc05280a300ea) (w 0x39c10c803f007a 0x75c02280f901d2 0x55407b821b037e 0x14a201ec0370672)) (q (w 0xe60df81d70072 0x12ac0ca81ff0285 0xcca01fc2a9043e 0xdc401c803f045e) (w 0x16cc19585f10022 0x7ec10786050d22 0x3dc19c8037007a 0xde0aa80610a7a))) (q (q (w 0x443ca82e90a51 0x7ec10786050b66 0xe601b806102aa 0xec0a182f90ef5) (w 0x65407b841900a2 0x3410b403d8656 0xa41a6853f08e2 0x1ce42ea803d0c0a)) (q (w 0x4427281170432 0x16cc19580050a52 0x84c07b83d50012 0x6fc06c80610a7a) (w 0x55401c821b03ae 0x20c1888406807b 0xe401e808d00ea 0xb3c007403982aa))))) (q (q (q (q (w 0xf601a80f705e2 0x1a40538073076d 0x7b201ac035007a 0x6bc00780170b66) (w 0xd403b80a505e2 0x2c0cf81d701ee 0x202007c0610436 0x2f42ea809101e2)) (q (w 0x139408b81ef0e72 0x17742eb850d024e 0x2400680a10bda 0x86c005800f011e) (w 0xdc030815501b2 0x2f404e400d8072 0x17540168012801f 0x7b405a8123094a))) (q (q (w 0x142d9807b001e 0xa6a007c32b017a 0x12842a483d300d6 0x16cc13c850b0a0a) (w 0x6aa00bc32b017a 0xc4c069852905d2 0x3c00b82a905e2 0x67c30285b30be2)) (q (w 0xf54004800b0216 0xe400681fb041e 0x18429e80f7006e 0x1bc0f6400d82aa) (w 0x8242d98097010e 0x55400681290b36 0x25c04381f2801b 0x3041ee86f0801f)))) (q (q (q (w 0x24422880ef0502 0x84c00882190052 0x5e406c80610a7a 0x13942d980970656) (w 0x140058009022e 0x16cc3cb81ec8023 0x44c3694029810e 0x814154801d06e2)) (q (w 0x175c05e80910052 0x139408b80110216 0x24002800b0be2 0xcac1e183d50b66) (w 0x1840aa80d9001e 0x60c2ea818902f2 0xaa40d6400f801a 0x2f419d8091002e))) (q (q (w 0x4427281170216 0xf0c2d980050be2 0x67c30286910656 0x83c1ea80090016) (w 0x175400781fb0412 0x14f400681890306 0x17c2005c0d900c2 0x3623383d501f6)) (q (w 0x14241ea400b8016 0x7b2005c00b001f 0x99a008c127024a 0x5e401181c9047e) (w 0x5e02c805f0082 0x70a005c00b0ead 0x714095837302ba 0xa7c0878109037a)))))) (q (q (q (q (q (w 0x11640de401d8836 0x6d400e82a10032 0x14b42a081c70382 0x1e40e880f30e0e) (w 0x1b24341401985fe 0x8e0458138803b 0x3c014c1830129 0xcc3ab8479005b)) (q (w 0xe9400c403382aa 0xdec000851e8033 0xd608e86688003 0x26201bc0330c2d) (w 0x2bc055802500da 0xe60198772804b 0x175201ec0330ec9 0x22400a403f806e))) (q (q (w 0x72c122801f027e 0x13dc28084f5093e 0x60c007401580fa 0x58c015821a801f) (w 0x9ec032401f82f2 0x115c120824705c2 0xc403e8501039a 0x35c28f812c8057)) (q (w 0x79c05b8115029a 0x14ec0ca80c7005e 0x113402d84a100ce 0x1e9a017c1350232) (w 0x7c01780b901de 0x6fc02d84a10e06 0x8c0ca808b0076 0x17a422680670dce)))) (q (q (q (w 0x7e030853d0016 0xbe05e813d0039 0x30c00981e10951 0x6fc097807e8027) (w 0x19c373803b0366 0x8a018c05b0942 0x17a429e801f026e 0x54200fc0610016)) (q (w 0x54a011c17d02f6 0x47c000403b8116 0x14f400780308003 0x17a404583df00c2) (w 0x18429e81950016 0x1754098801e801f 0xac0f8400f801e 0x1abc358867105fe))) (q (q (w 0x5a020c69f0bf2 0x94013825d01c2 0xcdc19a80bb05f2 0xa740f882690056) (w 0x1c9c338857103ae 0x17a434f86af030e 0x74429681050a7a 0x184005807d09ea)) (q (w 0xcc07780b1007a 0x4dc0ef821c802f 0x17a400b8040804b 0x2c03e84f50a7a) (w 0x94077803d00c2 0x17a404580ef0236 0x19c37385d50a7a 0x5e030800b006e))))) (q (q (q (q (w 0xe5c0a283a5039d 0x6440a38001099e 0x1b840d981b1010a 0x84c04986710bca) (w 0x19c2a286e700c2 0x12c03e849f0296 0xae04581110092 0x3c01b85d5002e)) (q (w 0x2c2f4803d0202 0x92007c0610a7a 0x2c2f4808b01de 0x1b9c01b85d5029e) (w 0xf4007869700ce 0x14f400585e90116 0x60c017400f80c2 0x17541ef803b0062))) (q (q (w 0x17a40458195003e 0x19c373800f0a7a 0xb200bc0610016 0x942ea801f87be) (w 0x17a404580ef0da2 0x19c373800f0a7a 0x9601e80610016 0x6600580190bd1)) (q (w 0x9401b802b0ba9 0x2c2f4803d002e 0x9608080610a7a 0x40a6814502a1) (w 0x8c0c981b1017e 0x5641da804b0092 0x1b9c2a280370baa 0x7403380170222)))) (q (q (q (w 0x9434986970d32 0x17a4045803d001e 0x6030853d0016 0x4141ef80290701) (w 0x175407f86f0801f 0x17a4045803d001e 0x3bc030853d0016 0x3e00081e503c6)) (q (w 0x1a5c01b80ff0ba9 0x3bc0f181e5001e 0x2c2f4808b007a 0x3e00080610a7a) (w 0x179a00bc03d0de1 0xd340e98273000a 0xcc038856d0b46 0x5c09b8013009a))) (q (q (w 0x2c2f4808b01f6 0x175400780610a7a 0x5e000844d003e 0x5c1da870f0025) (w 0x4007801f0baa 0x2c2f4853d0116 0xcc3b9803d00c2 0x56c0be84c28003)) (q (w 0x18c10e80c1032e 0x4195400f81de 0xcc19a400187aa 0x5e01980cc8027) (w 0x2ea00ec0330429 0xcc33c401f8066 0x1e01980068047 0x14a012c0330301))))))) (q (q (q (q (q (w 0x5842f1402982c2 0xb600585e88057 0x19d42f280190ced 0xbe335866d0ce6) (w 0x6da000c0010ead 0x8c07382d300ea 0x76c0004023869a 0xce06580008063)) (q (w 0x201bc20d0001 0x674000403b83f2 0x1160f580008083 0x2024c1290001) (w 0x740004017802e 0x1e0038000803b 0x2025c0d10001 0xc400740018b36))) (q (q (w 0x1a3c22386b8801f 0xee043803a8063 0x760dc80f50039 0x8a01dc0970075) (w 0x2c04d80b3006e 0xde1fe80c28047 0x8c027c0330135 0x1240ab85f08047)) (q (w 0xdc0864051801a 0x193c27d8111026e 0x1b4a01bc08b0602 0x1114029c111009a) (w 0x4016808b09d6 0x2c401f853d0066 0x10c02940558076 0xb429e808b00aa)))) (q (q (q (w 0x14e01d80b1007e 0x41c0278043029d 0x14f4045800b006e 0xec058803f005a) (w 0x33a01bc053007a 0xac056403b83aa 0x1ec17c81d50076 0x5409f81cb07ee)) (q (w 0x5d402380b30dd2 0x61403e850100c2 0xb402180670a76 0x38c02c40158016) (w 0xc00b80270052 0x4c0128007003e 0x840a4829704d2 0x2cc1e88033088a))) (q (q (w 0xb4122800b0136 0x5d401f8023009a 0x1840238103007a 0x5b400a4003806e) (w 0xc021805b0e06 0x18401e8047009a 0xe1ea803f006e 0x1d5a003c05107a9)) (q (w 0x2400840018002 0x1c3ab40098006 0x10400e8044800f 0x1600280090006) (w 0x400280330019 0x1240254005800e 0x482003c1550eae 0x50409d8031074a))))) (q (q (q (w 0x263ab8061007e 0x1f427a82f70de1 0xba004c29d0012 0x6a006c671006a) (w 0x46357862f0ee2 0x44406e81a3001d 0x1a5c0b386c502b2 0x46c00880090d26)) (q (w 0xc01f808b009a 0x14f4016800b0002 0x62001c75700c2 0x17442e985cf02de) (w 0x16d42e485c70b9a 0x429e800d0006 0x18401e8005000e 0x390eae))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h55 h59 h79 h84 h86 h90 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1507,(R Z2934 u59 59),Z4012⟩,⟨Z524,(R u98 Z1937 98),(R u63 Z3267 63),Z4120⟩,⟨(R u16 Z784 16),Z2230,Z3722,(R u16 Z784 16)⟩,⟨Z1200,(R Z2538 u97 97),Z3924,Z1200⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2992,Z4044⟩,⟨Z601,Z2028,Z3339,Z4142⟩,⟨(R u82 (R u65 Z859 65) 82),Z2299,Z3787,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1285 u90 90),(R Z2646 u123 123),Z3947,(R Z1285 u90 90)⟩⟩,⟨⟨Z300,Z1751,(R (R Z3120 u123 123) u128 128),Z4065⟩,⟨Z638,(R Z2114 u97 97),Z3543,Z638⟩,⟨(R Z966 u84 84),Z2343,Z3858,(R Z966 u84 84)⟩,⟨Z1398,(R (R u117 Z2751 117) u125 125),(R (R Z3969 u79 79) u103 103),Z1398⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1839 98),Z3200,Z4091⟩,⟨Z715,(R Z2193 u59 59),Z3632,Z715⟩,⟨Z1129,(R u63 Z2390 63),(R Z3897 u79 79),Z1129⟩,⟨Z1465,(R u127 Z2850 127),Z3988,Z1465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1529,Z2948,(R Z4022 u103 103)⟩,⟨Z530,Z1959,(R u63 Z3271 63),Z4127⟩,⟨(R u16 Z790 16),Z2242,Z3739,(R u16 Z790 16)⟩,⟨Z1228,(R u34 (R u18 Z2560 18) 34),Z3929,Z1228⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u34 (R u1 Z1668 1) 34),(R Z3016 u90 90),Z4050⟩,⟨(R Z613 u80 80),Z2064,Z3464,Z4148⟩,⟨(R u18 Z896 18),Z2307,Z3816,(R u18 Z896 18)⟩,⟨(R u18 Z1306 18),Z2656,Z3953,(R u18 Z1306 18)⟩⟩,⟨⟨Z314,Z1765,(R u63 Z3128 63),(R Z4070 u112 112)⟩,⟨Z653,(R u34 Z2122 34),Z3577,Z653⟩,⟨(R u18 Z985 18),Z2363,Z3873,(R u18 Z985 18)⟩,⟨Z1404,Z2768,(R Z3973 u79 79),Z1404⟩⟩,⟨⟨(R u65 Z443 65),Z1852,Z3222,(R Z4104 u103 103)⟩,⟨(R Z721 u80 80),Z2200,Z3661,(R Z721 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2399 63),(R Z3906 u103 103),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1470 u31 31),(R Z2881 u55 55),Z3996,(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1547 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨Z548,(R Z1982 u55 55),Z3317,Z4132⟩,⟨(R u16 Z796 16),Z2258,Z3760,(R u16 Z796 16)⟩,⟨Z1236,(R u98 (R u82 Z2586 82) 98),Z3934,Z1236⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),Z3091,(R Z4056 u112 112)⟩,⟨Z618,Z2088,Z3488,Z4156⟩,⟨Z922,Z2320,Z3829,Z922⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2697 u84 84),Z3959,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R (R Z1795 u97 97) u103 103),Z3177,Z4075⟩,⟨(R Z666 u79 79),(R u98 Z2151 98),Z3591,(R Z666 u79 79)⟩,⟨(R Z1048 u53 53),Z2375,Z3881,(R Z1048 u53 53)⟩,⟨Z1426,(R u117 Z2782 117),(R Z3979 u79 79),Z1426⟩⟩,⟨⟨(R u65 Z450 65),(R u117 Z1886 117),(R (R Z3226 u125 125) u128 128),(R Z4108 u103 103)⟩,⟨(R u16 Z729 16),(R Z2219 u123 123),Z3683,(R u16 Z729 16)⟩,⟨(R Z1176 u95 95),(R u16 Z2448 16),Z3912,(R Z1176 u95 95)⟩,⟨Z1479,(R Z2906 u128 128),(R Z4000 u112 112),Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1643,Z2966,Z4040⟩,⟨(R Z564 u79 79),Z2014,Z3328,(R Z4137 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2271 u112 112),Z3764,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),(R Z3940 u79 79),Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1740 98),(R Z3096 u59 59),Z4061⟩,⟨Z631,Z2103,Z3496,Z4167⟩,⟨Z937,Z2329,Z3835,Z937⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2739 117),(R Z3964 u79 79),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1827 98),Z3194,Z4081⟩,⟨Z671,(R u98 Z2160 98),Z3613,Z671⟩,⟨(R Z1070 u86 86),(R Z2379 u112 112),Z3885,(R Z1070 u86 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u127 Z2837 127),Z3984,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u34 Z1906 34),(R u127 Z3260 127),(R Z4115 u112 112)⟩,⟨(R u16 Z780 16),Z2223,Z3706,(R u16 Z780 16)⟩,⟨Z1182,Z2488,Z3918,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z2912,Z4005,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1509,(R Z2935 u59 59),Z4014⟩,⟨Z525,(R u98 Z1942 98),(R u63 Z3268 63),(R Z4124 u112 112)⟩,⟨(R u16 Z785 16),Z2231,Z3724,(R u16 Z785 16)⟩,⟨Z1216,Z2541,Z3925,Z1216⟩⟩,⟨⟨Z139,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2997,Z4046⟩,⟨Z605,Z2053,Z3341,Z4145⟩,⟨(R u82 (R u65 Z862 65) 82),Z2300,Z3789,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1290 18),Z2647,(R Z3949 u103 103),(R u18 Z1290 18)⟩⟩,⟨⟨Z308,Z1752,(R (R Z3122 u123 123) u128 128),(R Z4067 u103 103)⟩,⟨Z650,(R Z2115 u97 97),Z3553,Z650⟩,⟨(R u18 Z971 18),Z2345,Z3860,(R u18 Z971 18)⟩,⟨Z1400,(R (R u117 Z2752 117) u125 125),(R Z3970 u79 79),Z1400⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1840 98),Z3201,Z4095⟩,⟨Z717,(R Z2195 u59 59),Z3635,Z717⟩,⟨Z1130,(R u63 Z2392 63),Z3899,Z1130⟩,⟨Z1466,Z2859,Z3991,Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1530,Z2958,Z4023⟩,⟨Z531,Z1962,(R u63 Z3272 63),Z4129⟩,⟨(R u16 Z792 16),Z2252,Z3741,(R u16 Z792 16)⟩,⟨(R (R Z1230 u84 84) u86 86),(R u34 (R u18 Z2561 18) 34),Z3930,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1669 1) 34),(R Z3017 u90 90),Z4051⟩,⟨(R Z614 u80 80),Z2068,Z3465,Z4150⟩,⟨(R u18 (R Z900 u2 2) 18),Z2309,Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1343,Z2664,Z3954,Z1343⟩⟩,⟨⟨Z317,Z1780,(R u63 Z3136 63),Z4071⟩,⟨Z654,(R u34 Z2125 34),Z3578,Z654⟩,⟨Z1023,Z2364,Z3874,Z1023⟩,⟨Z1412,(R Z2776 u53 53),(R Z3974 u79 79),Z1412⟩⟩,⟨⟨(R u65 Z446 65),Z1854,Z3223,(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z723 u80 80),Z2203,Z3665,(R Z723 u80 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2401 63),Z3908,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1471 u31 31),(R Z2883 u55 55),Z3997,(R Z1471 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1606,(R Z2963 u125 125),Z4036⟩,⟨Z554,(R Z1983 u55 55),Z3318,(R Z4133 u112 112)⟩,⟨(R u16 Z797 16),Z2259,Z3761,(R u16 Z797 16)⟩,⟨Z1247,(R u98 (R u82 Z2587 82) 98),Z3936,Z1247⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1736 98),(R Z3092 u59 59),Z4057⟩,⟨Z621,Z2089,Z3491,Z4157⟩,⟨Z926,(R Z2325 u125 125),Z3830,Z926⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2699 u84 84),Z3960,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1799,Z3182,Z4077⟩,⟨(R Z667 u79 79),(R u98 Z2152 98),Z3595,(R Z667 u79 79)⟩,⟨(R u117 Z1064 117),(R Z2376 u112 112),Z3882,(R u117 Z1064 117)⟩,⟨Z1427,(R u117 Z2787 117),(R Z3980 u79 79),Z1427⟩⟩,⟨⟨(R u65 Z452 65),(R u117 Z1898 117),(R (R Z3227 u125 125) u128 128),(R Z4110 u103 103)⟩,⟨(R Z750 u31 31),(R Z2220 u123 123),Z3684,(R Z750 u31 31)⟩,⟨(R Z1177 u95 95),(R u16 Z2450 16),Z3914,(R Z1177 u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2907 u128 128),Z4002,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1653 u80 80) u95 95),Z2977,(R Z4041 u112 112)⟩,⟨Z565,Z2016,Z3333,(R Z4139 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2275 u112 112),Z3765,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1277,(R (R Z2620 u55 55) u59 59),Z3942,Z1277⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1742 98),Z3113,Z4062⟩,⟨Z632,Z2106,Z3525,Z632⟩,⟨Z961,Z2332,Z3837,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R u117 Z2747 117) u125 125),(R Z3965 u79 79),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1828 98),Z3195,Z4083⟩,⟨Z702,(R u98 Z2161 98),Z3614,Z702⟩,⟨(R u18 Z1077 18),Z2382,Z3886,(R u18 Z1077 18)⟩,⟨Z1447,(R u127 Z2841 127),Z3985,Z1447⟩⟩,⟨⟨Z512,(R u34 Z1910 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4116⟩,⟨(R u16 Z781 16),Z2224,Z3716,(R u16 Z781 16)⟩,⟨Z1186,(R Z2511 u53 53),(R Z3919 u79 79),Z1186⟩,⟨Z1500,Z2922,Z4006,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1513,Z2946,Z4016⟩,⟨Z528,(R u98 Z1948 98),(R u63 Z3269 63),Z4125⟩,⟨(R u16 Z786 16),Z2235,Z3733,(R u16 Z786 16)⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3926,Z1217⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1663 1) 34),Z3003,Z4048⟩,⟨Z607,Z2056,Z3462,Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),Z2302,Z3791,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1299 18),Z2652,Z3951,(R u18 Z1299 18)⟩⟩,⟨⟨Z309,Z1763,(R u63 Z3125 63),Z4068⟩,⟨Z651,Z2117,Z3560,Z651⟩,⟨(R u18 Z972 18),Z2361,Z3861,(R u18 Z972 18)⟩,⟨Z1401,Z2753,(R Z3971 u79 79),Z1401⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1841 98),Z3220,Z4099⟩,⟨(R Z718 u80 80),(R Z2196 u59 59),Z3639,(R Z718 u80 80)⟩,⟨Z1141,(R u63 Z2396 63),Z3902,Z1141⟩,⟨Z1467,Z2872,(R Z3993 u103 103),Z1467⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1536,(R (R Z2959 u123 123) u125 125),Z4027⟩,⟨Z542,Z1971,(R u63 Z3273 63),Z4130⟩,⟨(R u16 Z793 16),Z2253,Z3756,(R u16 Z793 16)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1723 34),Z3071,(R Z4053 u103 103)⟩,⟨(R Z616 u80 80),Z2076,Z3467,Z4152⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2313,Z3826,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2665,Z3955,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z320,Z1781,(R u63 Z3137 63),Z4072⟩,⟨Z663,(R u98 Z2145 98),Z3579,Z663⟩,⟨Z1025,Z2365,Z3875,Z1025⟩,⟨Z1413,(R Z2778 u53 53),(R Z3975 u79 79),Z1413⟩⟩,⟨⟨(R u65 Z447 65),Z1867,(R (R Z3224 u125 125) u128 128),(R Z4106 u103 103)⟩,⟨(R u16 Z725 16),Z2209,Z3670,(R u16 Z725 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2402 63),(R Z3909 u112 112),(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1473 u31 31),(R Z2884 u55 55),Z3998,(R Z1473 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u16 Z1623 16),(R (R Z2964 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨Z558,(R Z1984 u55 55),Z3325,(R Z4134 u112 112)⟩,⟨(R u16 Z803 16),Z2265,Z3762,(R u16 Z803 16)⟩,⟨Z1248,(R (R Z2615 u55 55) u59 59),Z3938,Z1248⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1737 98),(R Z3093 u59 59),Z4058⟩,⟨Z628,Z2093,Z3493,Z4163⟩,⟨Z934,(R Z2326 u125 125),Z3831,Z934⟩,⟨Z1370,(R u117 Z2729 117),(R Z3961 u79 79),Z1370⟩⟩,⟨⟨Z380,(R u34 Z1813 34),Z3183,Z4078⟩,⟨(R Z668 u79 79),(R u98 Z2154 98),Z3596,(R Z668 u79 79)⟩,⟨(R u117 Z1065 117),(R Z2377 u112 112),Z3883,(R u117 Z1065 117)⟩,⟨Z1430,(R Z2805 u86 86),Z3982,Z1430⟩⟩,⟨⟨Z486,(R (R Z1900 u97 97) u103 103),(R u63 Z3239 63),(R Z4112 u103 103)⟩,⟨(R u16 Z778 16),(R Z2221 u123 123),Z3686,(R u16 Z778 16)⟩,⟨(R Z1179 u95 95),(R u16 Z2453 16),Z3916,(R Z1179 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2909 u128 128),Z4003,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1654 u95 95) u128 128),Z2978,Z4042⟩,⟨(R u16 Z572 16),Z2019,Z3335,(R Z4140 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2276,Z3773,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1280,(R Z2641 u123 123),Z3945,Z1280⟩⟩,⟨⟨Z275,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3118 u123 123) u128 128),Z4063⟩,⟨Z634,Z2109,Z3539,Z634⟩,⟨(R Z964 u84 84),Z2333,Z3848,(R Z964 u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R u117 Z2748 117) u125 125),(R Z3966 u79 79),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1836 98),Z3198,(R Z4085 u112 112)⟩,⟨Z706,Z2170,Z3619,Z706⟩,⟨(R u18 Z1087 18),(R u63 Z2385 63),Z3895,(R u18 Z1087 18)⟩,⟨Z1455,(R u127 (R u117 Z2843 117) 127),Z3986,Z1455⟩⟩,⟨⟨Z518,(R u34 Z1916 34),(R u63 Z3265 63),Z4117⟩,⟨(R u16 Z782 16),Z2226,Z3719,(R u16 Z782 16)⟩,⟨Z1189,(R Z2513 u53 53),Z3921,Z1189⟩,⟨Z1503,Z2931,Z4009,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1526,Z2947,Z4020⟩,⟨Z529,(R u98 Z1949 98),(R u63 Z3270 63),Z4126⟩,⟨(R u16 Z787 16),Z2240,Z3735,(R u16 Z787 16)⟩,⟨Z1218,(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103),Z1218⟩⟩,⟨⟨Z185,(R u34 (R u1 Z1666 1) 34),(R Z3015 u90 90),Z4049⟩,⟨Z611,(R (R Z2059 u103 103) u112 112),Z3463,Z4147⟩,⟨(R u82 (R u65 Z866 65) 82),Z2303,Z3813,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1303 18),Z2655,(R Z3952 u112 112),(R u18 Z1303 18)⟩⟩,⟨⟨Z310,Z1764,(R u63 Z3127 63),Z4069⟩,⟨Z652,(R u34 Z2119 34),Z3575,Z652⟩,⟨(R u18 Z981 18),Z2362,Z3866,(R u18 Z981 18)⟩,⟨Z1403,Z2767,(R (R Z3972 u79 79) u112 112),Z1403⟩⟩,⟨⟨(R u1 Z426 1),Z1850,Z3221,(R Z4103 u103 103)⟩,⟨(R Z720 u80 80),Z2197,Z3641,(R Z720 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2398 63),Z3903,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1469 u31 31),(R Z2880 u55 55),(R Z3994 u103 103),(R Z1469 u31 31)⟩⟩⟩,⟨⟨⟨Z88,Z1542,(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z547,(R Z1979 u55 55),(R u63 Z3274 63),Z4131⟩,⟨(R u16 Z795 16),Z2257,Z3758,(R u16 Z795 16)⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3933,Z1235⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R Z1729 u2 2) 34),Z3086,Z4055⟩,⟨(R Z617 u80 80),Z2077,Z3472,Z4154⟩,⟨Z917,Z2317,Z3828,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2696 u84 84),Z3957,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z329,(R (R Z1794 u97 97) u103 103),(R u63 Z3140 63),Z4073⟩,⟨Z664,(R u98 Z2148 98),Z3586,Z664⟩,⟨Z1037,Z2374,Z3880,Z1037⟩,⟨Z1420,(R u117 Z2781 117),(R Z3977 u79 79),Z1420⟩⟩,⟨⟨(R u65 Z449 65),(R Z1877 u53 53),(R (R Z3225 u125 125) u128 128),(R Z4107 u103 103)⟩,⟨(R u16 Z726 16),(R Z2217 u123 123),Z3680,(R u16 Z726 16)⟩,⟨Z1156,(R u127 Z2420 127),Z3911,Z1156⟩,⟨Z1478,Z2898,(R Z3999 u112 112),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1628 u31 31),Z2965,Z4039⟩,⟨(R Z561 u79 79),Z2011,Z3327,(R Z4135 u112 112)⟩,⟨Z830,Z2269,Z3763,Z830⟩,⟨Z1260,(R (R Z2616 u55 55) u59 59),Z3939,Z1260⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),(R Z3094 u59 59),Z4059⟩,⟨Z630,Z2102,Z3495,Z4164⟩,⟨Z935,(R Z2328 u125 125),Z3832,Z935⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2730 117),(R Z3962 u79 79),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1826 98),Z3185,(R Z4079 u103 103)⟩,⟨(R Z670 u79 79),(R u98 Z2157 98),Z3603,(R Z670 u79 79)⟩,⟨(R u117 Z1069 117),(R Z2378 u112 112),Z3884,(R u117 Z1069 117)⟩,⟨Z1439,(R u127 (R u117 Z2834 117) 127),Z3983,Z1439⟩⟩,⟨⟨Z498,Z1905,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),(R Z4113 u103 103)⟩,⟨(R u16 Z779 16),(R Z2222 u123 123),Z3697,(R u16 Z779 16)⟩,⟨(R Z1181 u95 95),Z2456,Z3917,(R Z1181 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2911 u128 128),Z4004,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2990,Z4043⟩,⟨Z594,Z2025,Z3337,Z4141⟩,⟨(R u18 (R u1 Z840 1) 18),Z2297,Z3774,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1282 u90 90),(R Z2642 u123 123),Z3946,(R Z1282 u90 90)⟩⟩,⟨⟨Z288,Z1746,(R (R Z3119 u123 123) u128 128),Z4064⟩,⟨Z637,(R Z2112 u97 97),Z3540,Z637⟩,⟨(R Z965 u84 84),Z2341,Z3854,(R Z965 u84 84)⟩,⟨Z1394,(R (R u117 Z2750 117) u125 125),(R Z3967 u79 79),Z1394⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1837 98),Z3199,Z4088⟩,⟨Z707,(R Z2191 u59 59),Z3620,Z707⟩,⟨(R u18 Z1089 18),(R u63 Z2388 63),Z3896,(R u18 Z1089 18)⟩,⟨Z1464,(R u127 (R u117 Z2847 117) 127),Z3987,Z1464⟩⟩,⟨⟨Z522,(R u98 Z1936 98),(R u63 Z3266 63),Z4118⟩,⟨(R u16 Z783 16),Z2229,Z3721,(R u16 Z783 16)⟩,⟨Z1191,(R u117 Z2525 117),Z3923,Z1191⟩,⟨Z1504,(R Z2933 u59 59),Z4010,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
