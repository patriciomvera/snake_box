import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2567511 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131953878499386) (lf 155659) (lf 155659)) (lf 90673421238059478307651596) (lf 63227757748243) (lf 2039929)) (node (lf 116560313385109) (lf 7852236853) (lf 123709622509781) (lf 3522847)) (node (lf 1286173) (lf 103366643826858) (lf 6510338079) (lf 3408215)) (node (lf 1008894837687255184) (lf 1663051) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 11142112670088899641358) (lf 6241853525) (lf 68727329366109)) (node (lf 12282175639) (lf 11437260579666835947558) (lf 51133398278171) (lf 3162411)) (node (lf 121506572181645) (lf 139100906021021) (lf 1859683) (lf 3490145)) (node (lf 12282306727) (lf 128657491869899) (lf 139104127639725) (lf 86871619387416))) (node (node (node (lf 25840603750411) (lf 133055537627226) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 1761367) (lf 2040049)) (node (lf 119307817394313) (lf 66524279136309) (lf 53332555817045) (lf 3522871)) (node (lf 86441664369572614550798350) (lf 1630279) (lf 127558852821190) (lf 3359083)) (node (lf 15637749927) (lf 5302214727) (lf 64329148424243) (lf 123155772080156))) (node (node (node (lf 96767761850508) (lf 138554572243056) (lf 96767761850508) (lf 96767761850508)) (lf 11289668611578937106450) (lf 53332287348821) (lf 3547567)) (node (lf 50031738724379) (lf 1116994424628740248) (lf 123709890977949) (lf 3293509)) (node (lf 53328528777233) (lf 15503909063) (lf 132506789404841) (lf 3309941)) (node (lf 10994520702001000833034) (lf 7584096335) (lf 68727597867123) (lf 1490998)))) (node (node (node (node (lf 1630345) (lf 1753174) (lf 1630345) (lf 1630345)) (lf 12685025453) (lf 12470512453668838203410) (lf 1693419988130267224)) (node (lf 47830433718291) (lf 12685090997) (lf 136904298930391) (lf 3277089)) (node (lf 51131384602653) (lf 102816283967642) (lf 6376054863) (lf 3539287)) (node (lf 1482925) (lf 50033081278475) (lf 68727060930667) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 7852433429) (lf 1711436585663037500)) (node (lf 14429708439) (lf 101717107957927) (lf 12765570287955625000986) (lf 3440943)) (node (lf 8117414157133615939724) (lf 4228341791) (lf 194621209395299) (lf 3228003)) (node (lf 127005875364007) (lf 7315497035) (lf 1080994218401956012) (lf 117657945423896))) (node (node (node (lf 9961593097067841052682) (lf 128657893703776) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3162371)) (node (lf 7969714099905612644488) (lf 66524279119897) (lf 68725718605909) (lf 3391803)) (node (lf 87971601793174) (lf 1468220762757857351) (lf 1908841) (lf 3309933)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 1294366))) (node (node (lf 3422724115) (lf 133602945179827) (lf 66526963769431) (lf 3178773)) (node (lf 50029859659787) (lf 33539064487979) (lf 121510733389981) (lf 3342663)) (node (lf 88521357631641) (lf 7047028807) (lf 1117020816129196200) (lf 3408249)) (node (lf 129205167038635) (lf 6510190609) (lf 68727597867093) (lf 123157516910646)))) (node (node (node (node (lf 108862792450184) (lf 1917034) (lf 108862792450184) (lf 108862792450184)) (lf 15906218125) (lf 133605361377491) (lf 16712114361)) (node (lf 30238650327059) (lf 16443220149) (lf 136903762043033) (lf 3227941)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 53332555800609) (lf 3473755)) (node (lf 56628003282983) (lf 12175328519691929477130) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 14295916693) (lf 16980549853)) (node (lf 48929945346069) (lf 828762948696850582) (lf 121510733373595) (lf 3162419)) (node (lf 18144022454287) (lf 11732412989545260630046) (lf 16242262243) (lf 3359079)) (node (lf 3288670247) (lf 7315628109) (lf 62129722695729) (lf 128653061865496))) (node (node (node (lf 26940249612303) (lf 138553498501216) (lf 26940249612303) (lf 26940249612303)) (lf 1466419) (lf 119311441748119) (lf 3260675)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 68725987057749) (lf 3178813)) (node (lf 1318945) (lf 127007486189767) (lf 66527500755017) (lf 3457393)) (node (lf 1400875) (lf 1695942) (lf 134706483585203) (lf 123155906297886))) (node (node (lf 3422773267) (lf 133053122248883) (lf 66526426882073) (lf 3375389)) (node (lf 85232590957988797898440714) (lf 11584834534455804051498) (lf 139103322218653) (lf 3408207)) (node (lf 123705863954585) (lf 7047159881) (lf 1630362445917470794) (lf 3187075)) (node (lf 128655344107691) (lf 7584096273) (lf 13724936103172250435636) (lf 136351656640566)))) (node (node (node (node (lf 13490069641) (lf 2064508) (lf 13490069641) (lf 13490069641)) (lf 26941189316623) (lf 1744981) (lf 16711884985)) (node (lf 10256777044238889312274) (lf 31339772796951) (lf 9150593986187843240136) (lf 3162407)) (node (lf 121506572230805) (lf 103916399665309) (lf 15101305049) (lf 3318163)) (node (lf 1324114369164148775) (lf 129207314800843) (lf 13429734148749316948012) (lf 128652524994576))) (node (node (node (lf 17043571204107) (lf 123159932829786) (lf 17043571204107) (lf 17043571204107)) (lf 62125695688745) (lf 16443482325) (lf 25636356158)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 120960977617050) (lf 3359031)) (node (lf 34636696870927) (lf 1679561) (lf 1612345848116297798) (lf 3539303)) (node (lf 7046832169) (lf 15906611405) (lf 16175145137) (lf 100066027552796))) (node (node (node (lf 97317584773257) (lf 131957099724906) (lf 97317584773257) (lf 97317584773257)) (lf 32439284424723) (lf 118761685926038) (lf 3350935)) (node (lf 32437673631771) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 18144022437905) (lf 15503794375) (lf 13282160193960348811304) (lf 3424627)) (node (lf 32438747488267) (lf 5302231057) (lf 134156727763122) (lf 136350046027806))) (node (node (lf 10182981059645284720658) (lf 4094074931) (lf 66526963769417) (lf 3408159)) (node (lf 120409073901723) (lf 103916399648939) (lf 9298154428528259072156) (lf 3162451)) (node (lf 123705863938193) (lf 15638143177) (lf 1630361895557480490) (lf 3416479)) (node (lf 3020251149) (lf 63227757764691) (lf 139104664576181) (lf 117660227125306))))) (node (node (node (node (node (lf 17314234378) (lf 136351925076026) (lf 17314234378) (lf 17314234378)) (lf 11879686315) (lf 63228026183699) (lf 66528306077785)) (node (lf 116560313417877) (lf 12416622771) (lf 136903762043093) (lf 3178785)) (node (lf 33537319477275) (lf 103366643826842) (lf 6376087639) (lf 3424599)) (node (lf 160532187676712) (lf 50033081294923) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 900812294652559497) (lf 128656685744206) (lf 900812294652559497) (lf 900812294652559497)) (lf 11142112669538808283150) (lf 7852466261) (lf 68727329366077)) (node (lf 14429659287) (lf 11437260579666835947542) (lf 51133398212635) (lf 3244331)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 63229100089443) (lf 3514795)) (node (lf 127005875314855) (lf 1679437) (lf 130307900154029) (lf 100065759117336))) (node (node (node (lf 43432789794827) (lf 136354072559706) (lf 43432789794827) (lf 43432789794827)) (lf 97318524493969) (lf 48934106587207) (lf 2040033)) (node (lf 119309428072601) (lf 31339772715033) (lf 53332555817037) (lf 3211577)) (node (lf 86441664369572614550765582) (lf 47834058006599) (lf 127558852821158) (lf 3391851)) (node (lf 12416589993) (lf 5302214671) (lf 63228563054643) (lf 136349911810076))) (node (node (node (lf 96767761850504) (lf 138554706460786) (lf 96767761850504) (lf 96767761850504)) (lf 11289920813158069854226) (lf 66526426882133) (lf 3383707)) (node (lf 32437673615379) (lf 1116994424628641944) (lf 139103053766869) (lf 3342661)) (node (lf 53328528744465) (lf 1646665) (lf 136904835915977) (lf 3342709)) (node (lf 10994736881380184383498) (lf 6510206993) (lf 66528306159701) (lf 113261912113206)))) (node (node (node (node (lf 1368215) (lf 1785946) (lf 1368215) (lf 1368215)) (lf 11879686285) (lf 120410953392339) (lf 1693419988130267192)) (node (lf 30238650343447) (lf 12416622741) (lf 123709622509721) (lf 3293473)) (node (lf 85835946946058649289785356) (lf 1548349) (lf 6376054815) (lf 3359067)) (node (lf 12081004712) (lf 58829174300683) (lf 62129722712141) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 11812593834) (lf 14564368595) (lf 1711436585662906428)) (node (lf 118209782210711) (lf 101717107957911) (lf 12765570287955624935450) (lf 3457327)) (node (lf 8117414157133615890572) (lf 4228309039) (lf 133606435250403) (lf 3260771)) (node (lf 15503581351) (lf 761933) (lf 1135039063399170220) (lf 119856968712216))) (node (node (node (lf 9961593105863934074890) (lf 131956428636256) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3187075)) (node (lf 7969822190145161576596) (lf 66524279021593) (lf 51133398294557) (lf 3440955)) (node (lf 10738720922) (lf 1468229558850879559) (lf 66528037642343) (lf 3285391)) (node (lf 15637881001) (lf 13893189830) (lf 1666395090623021106) (lf 113260301500446))) (node (node (lf 1812127763) (lf 133603213615283) (lf 53332287348761) (lf 3326231)) (node (lf 50031738740763) (lf 33539064487963) (lf 139103053766813) (lf 3162443)) (node (lf 88521357631633) (lf 729161) (lf 1117024664621220008) (lf 3424633)) (node (lf 129205167055019) (lf 7583932433) (lf 68727597867061) (lf 126456051843126)))) (node (node (node (node (lf 40133852274697) (lf 1966192) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 119861130461395) (lf 136905641107641)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 123709622493337) (lf 3260709)) (node (lf 103914654638235) (lf 68723570810909) (lf 6510321697) (lf 3490139)) (node (lf 56628540153895) (lf 120410416455883) (lf 68727060930637) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365777) (lf 14832836821) (lf 16980484285)) (node (lf 48932092846103) (lf 101167352135846) (lf 120410684874907) (lf 3277107)) (node (lf 18144022421519) (lf 630857) (lf 1892455) (lf 3424615)) (node (lf 3825541159) (lf 14832738507) (lf 7584161841) (lf 131951596797976))) (node (node (node (lf 2214731791) (lf 131956831289446) (lf 2214731791) (lf 2214731791)) (lf 32439284441139) (lf 118211661586583) (lf 3285391)) (node (lf 1269787) (lf 136901614297269) (lf 53332555767837) (lf 3162431)) (node (lf 18144022470681) (lf 13893181639) (lf 66527500754985) (lf 3482023)) (node (lf 32438747504683) (lf 13893189830) (lf 133605898215603) (lf 126454441230366))) (node (node (lf 5570256915) (lf 133053390684339) (lf 66526963769429) (lf 3490077)) (node (lf 102815008792731) (lf 11584834534455804051482) (lf 9298167940976811344076) (lf 3457359)) (node (lf 123705863954577) (lf 14564270279) (lf 1630362445917470762) (lf 3219847)) (node (lf 1417261) (lf 12396716473472877428808) (lf 136905641320661) (lf 138550679928886)))) (node (node (node (node (lf 11342651529) (lf 117661569302606) (lf 11342651529) (lf 11342651529)) (lf 25841409253391) (lf 5973385299) (lf 136904835801273)) (node (lf 10671562903) (lf 31339772698647) (lf 9150593986187708924056) (lf 3211559)) (node (lf 103914386186381) (lf 139100906021045) (lf 15101304993) (lf 3375457)) (node (lf 100617059377319) (lf 119860593524939) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 25840603766799) (lf 126458467762266) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 14832803989) (lf 2072825)) (node (lf 119307280507029) (lf 100617260679318) (lf 120960977551514) (lf 3424567)) (node (lf 34636696838159) (lf 1745097) (lf 1612345848116297766) (lf 3178857)) (node (lf 7046897705) (lf 14832738445) (lf 132506990739632) (lf 1277980))) (node (node (node (lf 792721505079361672) (lf 136355146301546) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 118761685827734) (lf 3449251)) (node (lf 50029859676187) (lf 136901614280857) (lf 123709890978005) (lf 3195205)) (node (lf 53328528793625) (lf 127008023109831) (lf 13282196226605859799080) (lf 3506547)) (node (lf 58827831894059) (lf 6510207049) (lf 1099011914909499570) (lf 138549069316126))) (node (node (lf 99516339658901) (lf 7852171315) (lf 53332287234073) (lf 3440927)) (node (lf 119857371906203) (lf 103916399648923) (lf 6510338139) (lf 3277139)) (node (lf 123705863905425) (lf 14564270217) (lf 130307900137643) (lf 3359103)) (node (lf 7315234859) (lf 63228026200147) (lf 134706483601589) (lf 123157785346106))))) (node (node (node (node (node (lf 1237129) (lf 138550948364346) (lf 1237129) (lf 1237129)) (lf 12684992683) (lf 12470404365078758055954) (lf 66528305946681)) (node (lf 1237015) (lf 12685058227) (lf 119311441764505) (lf 3211553)) (node (lf 51129505521691) (lf 103366643761306) (lf 6376087631) (lf 3473751)) (node (lf 1417385) (lf 58829979623499) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 1006739467) (lf 131955220676686) (lf 1006739467) (lf 1006739467)) (lf 97318524510375) (lf 7852499029) (lf 68727329235005)) (node (lf 118209782161559) (lf 11437260579666835849238) (lf 50033349713947) (lf 3309867)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 194620672491619) (lf 3539297)) (node (lf 15503532199) (lf 630859) (lf 132507057627309) (lf 1245208))) (node (node (node (lf 43433863536651) (lf 138553095848026) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 48934106587159) (lf 1974497)) (node (lf 119309428007049) (lf 66524279136297) (lf 68725987057755) (lf 3277113)) (node (lf 86441664369572064459407374) (lf 56630687899719) (lf 127558852591782) (lf 3457387)) (node (lf 11879653513) (lf 5302181903) (lf 1666395641519816786) (lf 138548935098396))) (node (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 11289920815357093109778) (lf 48934106603545) (lf 3211535)) (node (lf 50029859659795) (lf 1116994424494424216) (lf 121510733455517) (lf 3162439)) (node (lf 10625473221738958618640) (lf 598087) (lf 136904835915945) (lf 3252619)) (node (lf 102816082665643) (lf 7583948817) (lf 68727329415253) (lf 117659958689846)))) (node (node (node (node (lf 1630359) (lf 1835104) (lf 1630359) (lf 1630359)) (lf 15906250925) (lf 133605092925651) (lf 1693419988130136120)) (node (lf 47830836387863) (lf 16443187381) (lf 136903762043081) (lf 3178789)) (node (lf 85837127537679366701088780) (lf 68723570860085) (lf 6375989279) (lf 3391835)) (node (lf 1368103) (lf 58829979607051) (lf 62129722712109) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 11812593830) (lf 14832804051) (lf 1711436585126035516)) (node (lf 14429905047) (lf 101717107859607) (lf 12765570287405265141786) (lf 3522863)) (node (lf 1302559) (lf 4228309023) (lf 15705358563) (lf 3309923)) (node (lf 15503646887) (lf 893005) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 1080961229026328744) (lf 12617996333166656798742) (lf 3195139)) (node (lf 7969822186296669536392) (lf 11511025036863824265240) (lf 68725718605901) (lf 3506491)) (node (lf 10738720918) (lf 1468229559387750471) (lf 62129454243913) (lf 3375473)) (node (lf 15637749897) (lf 13893189830) (lf 134706483716307) (lf 117658348077086))) (node (node (lf 3422740499) (lf 133603213631667) (lf 66526426882121) (lf 3522841)) (node (lf 50031738707987) (lf 33539064422427) (lf 123709890928797) (lf 3244363)) (node (lf 123705863954589) (lf 860233) (lf 1925227) (lf 3449251)) (node (lf 102266259734699) (lf 7584096329) (lf 13724918087124272185396) (lf 128655075131446)))) (node (node (node (node (lf 10268844169) (lf 1982578) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 133055269994707) (lf 16712016089)) (node (lf 47832446984211) (lf 1499191) (lf 136903762026649) (lf 3309861)) (node (lf 121506840682651) (lf 68723570745373) (lf 6510288929) (lf 3539291)) (node (lf 56628540203047) (lf 129206509478091) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 16443449557) (lf 1139544861982818492)) (node (lf 48932092911641) (lf 101167352135830) (lf 120960977617098) (lf 3309875)) (node (lf 17044242358287) (lf 696397) (lf 57731273482279) (lf 3457383)) (node (lf 7046766631) (lf 15906480331) (lf 1657386792527921200) (lf 136349643374616))) (node (node (node (lf 3288473615) (lf 136354877866086) (lf 3288473615) (lf 3288473615)) (lf 63225610018867) (lf 118761685926086) (lf 3293443)) (node (lf 17044376608787) (lf 101717107875993) (lf 68725987057741) (lf 3350935)) (node (lf 18144022470673) (lf 127008023060679) (lf 66528037642313) (lf 3359091)) (node (lf 58827026571307) (lf 6510207053) (lf 134156727894226) (lf 128653464518686))) (node (node (lf 5570453523) (lf 1482805) (lf 53332287332377) (lf 3522845)) (node (lf 120407194837147) (lf 11584834534455803985946) (lf 9298167940976811344028) (lf 3490127)) (node (lf 88521223381137) (lf 15638012103) (lf 1630362445917274154) (lf 3375485)) (node (lf 3288703019) (lf 1728595) (lf 136905641320629) (lf 1523770)))) (node (node (node (node (lf 13490135177) (lf 119860592590926) (lf 13490135177) (lf 13490135177)) (lf 11142112670088899674150) (lf 6241820755) (lf 1121530463204868280)) (node (lf 100615985504407) (lf 30239992635415) (lf 1794139) (lf 3309863)) (node (lf 121508719730843) (lf 103916399599773) (lf 15101272225) (lf 3408225)) (node (lf 11745435815) (lf 128656686547147) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 43432789811215) (lf 128657491050586) (lf 43432789811215) (lf 43432789811215)) (lf 11216124826914660876304) (lf 16443416725) (lf 2072817)) (node (lf 119307280490633) (lf 1515577) (lf 120410617757850) (lf 3473719)) (node (lf 86441664234464075638292494) (lf 1745101) (lf 1612345848116068390) (lf 3309929)) (node (lf 11879653543) (lf 1062970472097464460) (lf 1990771) (lf 113260167282716))) (node (node (node (lf 87970662154376) (lf 138554169589866) (lf 87970662154376) (lf 87970662154376)) (lf 63225610002451) (lf 118211594469526) (lf 3482023)) (node (lf 50029725442067) (lf 136901614182553) (lf 123709890977997) (lf 3227973)) (node (lf 53328528793617) (lf 14430101703) (lf 136905372803303) (lf 3178869)) (node (lf 58827026554891) (lf 7583948873) (lf 133605831098546) (lf 100067235512366))) (node (node (lf 117108525703317) (lf 4094107701) (lf 66526963769369) (lf 3473695)) (node (lf 119859250954395) (lf 103916399583387) (lf 6510338135) (lf 3342675)) (node (lf 1008894837821505688) (lf 15638012041) (lf 129207851638955) (lf 3383707)) (node (lf 4094042157) (lf 63228026216531) (lf 1117027414004367540) (lf 126456320278586))))) (node (node (node (node (node (lf 1368201) (lf 1687630) (lf 1368201) (lf 1368201)) (lf 15906218155) (lf 12470512451469814947858) (lf 66527500640313)) (node (lf 17044108140563) (lf 16443154611) (lf 123709622509769) (lf 3244321)) (node (lf 51131384569883) (lf 846779546229620890) (lf 6376087583) (lf 3490135)) (node (lf 1482921) (lf 58829979639883) (lf 1941613) (lf 3539327))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 6241820693) (lf 1711436585663037532)) (node (lf 12282224791) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3457325)) (node (lf 8117414157133615939732) (lf 4228341807) (lf 194621209362531) (lf 3162467)) (node (lf 12282355879) (lf 6241755211) (lf 1135039063399415980) (lf 113259898847256))) (node (node (node (lf 43433863667727) (lf 126458870415456) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849681) (lf 47834326425623) (lf 138555110064352)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 53332555816989) (lf 3359035)) (node (lf 88521357615255) (lf 56630687948871) (lf 127008761233574) (lf 3244397)) (node (lf 15637815465) (lf 43435743043599) (lf 1666395641519816754) (lf 100066161770526))) (node (node (lf 1812111379) (lf 102816619602099) (lf 53332287348809) (lf 3244303)) (node (lf 32437673615371) (lf 1531963) (lf 139103053766861) (lf 3211591)) (node (lf 10625756950164750401552) (lf 5973286983) (lf 136904835670185) (lf 3375481)) (node (lf 129204361732267) (lf 7584096333) (lf 68727329415221) (lf 119858981978166)))) (node (node (node (node (lf 1630375) (lf 1884262) (lf 1630375) (lf 1630375)) (lf 15906349229) (lf 133605361361107) (lf 1693419987324829752)) (node (lf 47832447000599) (lf 12685058197) (lf 119311441666201) (lf 3195173)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 1843297) (lf 3440987)) (node (lf 30239724216359) (lf 12175328513094859710474) (lf 68726792478797) (lf 1179664))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 11745444006) (lf 16443416787) (lf 16980549869)) (node (lf 1253401) (lf 100617327796375) (lf 121510733439179) (lf 3244337)) (node (lf 18144022454295) (lf 4228243487) (lf 16242229475) (lf 3342691)) (node (lf 1384489) (lf 630797) (lf 7584194665) (lf 126454038577176))) (node (node (node (lf 1140973581) (lf 136354475212896) (lf 1140973581) (lf 1140973581)) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 3227907)) (node (lf 7969822190145161576584) (lf 11511308765289616048152) (lf 68725718605853) (lf 3522875)) (node (lf 10671571094) (lf 118211393167559) (lf 62129454243881) (lf 3441009)) (node (lf 8560118009301034123400) (lf 1695946) (lf 134706483716275) (lf 119857371365406))) (node (node (lf 5570224147) (lf 102266796671155) (lf 48934106505241) (lf 3244315)) (node (lf 50031738707979) (lf 32439015923739) (lf 123709890863261) (lf 3342667)) (node (lf 88521357598865) (lf 598025) (lf 59930564976683) (lf 3539321)) (node (lf 128654538801323) (lf 7583899665) (lf 13724936101522781667380) (lf 131953610063926)))) (node (node (node (node (lf 11342585993) (lf 2031736) (lf 11342585993) (lf 11342585993)) (lf 26941189349391) (lf 133055538430163) (lf 16712016057)) (node (lf 47832447049751) (lf 31339772796967) (lf 123709622395033) (lf 3326245)) (node (lf 103914386186389) (lf 11658900734476825231388) (lf 12986944728738600517664) (lf 3244381)) (node (lf 1324114368627277863) (lf 129207314784459) (lf 68726792233005) (lf 126453501706256))) (node (node (node (lf 112161730035853) (lf 138552827412566) (lf 112161730035853) (lf 112161730035853)) (lf 26941189333009) (lf 14564368533) (lf 778303)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 990912328639266970) (lf 3326259)) (node (lf 34636696870935) (lf 178126521466952) (lf 56631493189671) (lf 3506535)) (node (lf 3825606697) (lf 13758980237) (lf 16175177905) (lf 138548666662936))) (node (node (node (lf 3288604689) (lf 138553901154406) (lf 3288604689) (lf 3288604689)) (lf 63225878454323) (lf 972895731106496662) (lf 3326211)) (node (lf 17044376608779) (lf 136901614297257) (lf 68725987057693) (lf 3547567)) (node (lf 53328528793629) (lf 14430052551) (lf 66528037642281) (lf 3391859)) (node (lf 58827831877675) (lf 7583948877) (lf 134156727894194) (lf 131951999451166))) (node (node (lf 15944596496403) (lf 3825639475) (lf 66526426865689) (lf 3359007)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 9298167940976811278492) (lf 3211601)) (node (lf 123705863938201) (lf 13490512009) (lf 13355929156955920744490) (lf 3391869)) (node (lf 4094009387) (lf 50033618231379) (lf 139104664576213) (lf 113262180548666)))) (node (node (node (node (lf 92919001391241) (lf 123159127523406) (lf 92919001391241) (lf 92919001391241)) (lf 11142112670088899674126) (lf 7852433491) (lf 2072701)) (node (lf 118208171548823) (lf 34638307581975) (lf 51133398278219) (lf 3326247)) (node (lf 121508719763613) (lf 139100906021037) (lf 123709823844512) (lf 3440993)) (node (lf 127005338443943) (lf 128657491853515) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 43433863553039) (lf 131956025983066) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 9003002018649834406036) (lf 2072801)) (node (lf 101715631349897) (lf 31339772813337) (lf 1810525) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 14228750536) (lf 1612345298024710182) (lf 3342697)) (node (lf 12416524455) (lf 1695823) (lf 64329148555315) (lf 119857237147676))) (node (node (node (lf 96766755176584) (lf 136355548954736) (lf 96766755176584) (lf 96766755176584)) (lf 63225878437907) (lf 1777753) (lf 3514795)) (node (lf 32437539397643) (lf 1116994424628740264) (lf 139103322218715) (lf 3260741)) (node (lf 53328528777241) (lf 15503843527) (lf 132506789404873) (lf 3277173)) (node (lf 58827831861259) (lf 5302198289) (lf 2007157) (lf 1425454))) (node (node (lf 117110136316053) (lf 7852204085) (lf 66526426767385) (lf 3490079)) (node (lf 119859250970779) (lf 102816351084699) (lf 6510338127) (lf 3359063)) (node (lf 1008894837821472912) (lf 1044953874296258696) (lf 129758144512202) (lf 3408255)) (node (lf 7315365933) (lf 50033618214931) (lf 1135043461982617780) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a433c41108a9 0x21ae3c788698476 0x116a436c3e11051 0xcfc1a7886f8146) (w 0xd0422a4871872a 0x15fc29085cd0a72 0x20443d2880910e2 0x87a438c5f70c5e)) (q (w 0x1df439848738076 0x19de3be86768e63 0x21d6399876d0cf5 0x1d3a43bc76d0ed5) (w 0x1fea3a7c76b0eda 0x14ac2a0476b81d6 0x21ee247833e90f3 0x182243ec76d0e3d))) (q (q (w 0x19dc38d487f8a96 0x220e3c286389103 0x221e33f88858cbe 0x1dec31c48898286) (w 0x222e3b386638cc6 0x1dea446c77d0ecd 0x1dee31c871b0efa 0x21fc29c87310ecd)) (q (w 0x1df436347318a96 0x1b8438c86948d8f 0x1832447c3370306 0x197439a48919116) (w 0x21fa44ac53f1127 0x223435c488b9116 0x22361cc84b48d73 0xf2a44bc3410795)))) (q (q (q (w 0x7042b5489986b6 0x227620884b49137 0x1a0244fc395079d 0x7ac11746818cc2) (w 0x228e0ca821c9143 0xe6425a85cd0afd 0xc02452c6310c5e 0x1d4c33e48a784da)) (q (w 0xd041e848a98d56 0x22b61f8878e9157 0xcfc457c35307a1 0x2044317857f072a) (w 0xc9c3ef45f78bee 0x177c45587308c5f 0xcb431c47318a42 0x196c3f087c90f02))) (q (q (w 0x116439980a5013e 0x11f440488710f4a 0x152c398845f08d2 0x17dc29585cd101e) (w 0x205c452880b09f6 0x18ec40688111026 0x1f222fbc63f0c7a 0x21c63f08731865a)) (q (w 0xaca452c0eb0281 0x22c60d185450396 0x1512459c1db043d 0x5cc0a648b58356) (w 0x1ac63b886b0916f 0x17fa45cc0ab029d 0xc3431448bb851a 0x155c2da48bd8bd6))))) (q (q (q (q (w 0x1d3c2da48bf8472 0x16242a5874f8c1e 0x230e45481409183 0xcb40ad808b0285) (w 0x231e0bb880c918b 0x202c40684df1031 0x232e0d485429193 0x23363bb87790e39)) (q (w 0x1c82467c2d5018d 0x1d4c37947218e46 0x1bd639186f48de7 0x1c2a32dc65b0d75) (w 0x1c2e38d86bb8efa 0x18e2468c7790d91 0xe4c25d47818f02 0x121443d48d389ce))) (q (q (w 0x235632e86aa90f7 0x235e40684fd1011 0x23663e4850b1011 0x1afa46dc25105e5) (w 0x1afe33f82a50cbe 0x19ec46ec76d0e05 0x1bfa470c44d11bf 0x238e3b386ff8efa)) (q (w 0x1e0a472c3290f91 0x1aae31c86ab0ea6 0x198435648e78442 0x23a60d482ba8d5b) (w 0x1fc2273c4e7067d 0x23ae3f487e508d2 0x19fa476c7790eed 0x1dcc347465f8cbe)))) (q (q (q (w 0x4f233fc1830d86 0x194c35948ef91c2 0xcda329c69304ca 0x196434b48f18db2) (w 0x3e40a746598306 0x23ce19587de8d2f 0x160247ac1eb0b05 0x1de438648f78a56)) (q (w 0x12a447dc70111f3 0x23fe1ad83d091fb 0x1512480c8930e09 0x6a411749038352) (w 0x205c2a58812920b 0x2052483c6430c8a 0x1f7a484c80b07fa 0x14f2485c7c9065e))) (q (q (w 0x148c3ea490d8a96 0x24462918848921f 0xcbc11088a90285 0x16962d285ba9227) (w 0x1d423c2c7230f09 0x133c41c47518cba 0xdfa48ac7c110a2 0x83c2c149178abe)) (q (w 0x1df43a04919840a 0x246e1af83d08e83 0x247618881db05e9 0xb86171818705c1) (w 0x1b2c171c76d0eb1 0x1d563be87548d97 0xb7a3acc35d07a1 0x423bec1850312)))))) (q (q (q (q (q (w 0xfc43c9491f86ba 0x248e3a087749243 0x183a492c1cb06fd 0x341e849278ece) (w 0xa0c14483029253 0x1da647687689257 0x1a34496c7710c91 0x774497c1830006)) (q (w 0x178c306493183aa 0x24d623e860c9267 0x88a3abc7790ead 0x45c063493783b6) (w 0x192c3248002822f 0x192e00783d08c93 0x53a49cc5e10b91 0x1ae4307493b9252))) (q (q (w 0x80c0f8493d854a 0x24fe07c84b883e3 0x1b3a22bc34108ad 0xb1c49a46618cc2) (w 0x24d60ca853e8d9f 0x1af24a0c6c70ee9 0xe641e7465d8cba 0x250e1f888248d7b)) (q (w 0x8aa4a2c54b0c1d 0x71448f494783d6 0xfc43eb4949837a 0x12d427184e69297) (w 0x139e3a9874489c7 0x8144a6c2090455 0x25460de822a929f 0x1d0a32ec65d0e69)))) (q (q (q (w 0x198417847358ef2 0x1be63b886f88e87 0x1dc437549538db2 0x25562c4862c8dd7) (w 0x14244abc3cb100d 0xf3c40349599012 0x2576325880692b7 0x205a4afc8090a12)) (q (w 0xf444034961858e 0xd3c240833e92c7 0x116a4b2c45d08b2 0x12cc0a74967869e) (w 0x143428287c91016 0x2c007845d12ba 0x257600783cd12be 0x5324b4c3e51025))) (q (q (w 0x13fc3e4880d0a3a 0x116c4ae88070a1a 0x25764af800b001e 0x1cca4afc4110979) (w 0x137425d47338eda 0x25ae26e833e8edb 0x1eea26ec4dd0969 0x3c22e496d8622)) (q (w 0xcfa4b8c00b12df 0x148c29f49738866 0x25de007845a92eb 0x20624bcc51b0295) (w 0x25f62f0897b8c7e 0x1e3a4bfc9651019 0x260e409898187ca 0xcfa4b1c50d12c5))))) (q (q (q (q (w 0x1f824c2c481090e 0x261e15e82c70572 0x23644c4c35d08b9 0x20224c5c4b301f2) (w 0x202c281898d8eb2 0x5b407e498b9316 0x141c40687c9029a 0x21a24c7c80b09f6)) (q (w 0x203c4608231045a 0x1e941af8471130e 0x204c40c878f07a2 0x18fc45b8171102e) (w 0x202446b86430c8a 0x21a64ae814d1312 0x1f2446c850112fd 0xe641c9881110d2))) (q (q (w 0x21a64c5898f0966 0x53428e84b308b1 0x1f24406880b1012 0x143427f85050a12) (w 0x203a434c869100e 0x53c3e4497f8a8e 0x262e434850d130f 0xcfc22d837b123d)) (q (w 0x263e1c9840b06ba 0x25944068501130d 0xe4c434895d131e 0x23624aec98b100e) (w 0x2366434895d029e 0x23644058507130d 0x614172486990d2 0x14340a687c891b3)))) (q (q (q (w 0x116c28e83cb100e 0x2566434895910d2 0x256440684ff12ad 0x10b419f495790d2) (w 0x21a643483ce92b3 0x1f2432288b71305 0x21a643488070a1a 0x205a4aec4db12d5)) (q (w 0x261e2f089658c86 0x201a4c5c4710c19 0x255c40684ff06ba 0x1f2227fc86911ae) (w 0x203428088698152 0x148c40848d789fe 0xe4c1e64957901e 0x201c0068455130a))) (q (q (w 0x13fc05487c90a1a 0x258c3e448d791ae 0x13fc46b84530152 0x202c283886891af) (w 0x15d2434c4ff11ae 0x24a427f48d789ce 0x21a44048509100e 0xc49686d889ff)) (q (w 0x96449746d9866e 0xa442ff486984a6 0x258e13682ba925b 0x13da4c7c26d0611) (w 0x116227ac4f5067a 0x21ec43744f78822 0x10e621c85d490df 0x12e24c8c40f0972))))))) (q (q (q (q (q (q (w 0x194c0c1499389c2 0x220644085168ca7 0x265625e83b30971 0x265e285808d027d) (w 0x19e24ccc26d0bb9 0x1784448499b8ef2 0x1dee3bd8516933b 0x129c4cfc8f90efd)) (q (w 0x13ec26289a18c72 0xe0c1c486d89347 0xa1c2e885fc934b 0x269e07c83028bfb) (w 0x26a62bc82ef0b95 0x4fa4d5c5890ae1 0x1c324d6c0eb0652 0x12ac4d6870d9336))) (q (q (w 0xfdc36c499b81d6 0x124c19f49af87fe 0x36c2554493892e 0x1d4c38849b1870e) (w 0xe1c2bc84a70e8a 0x214431d884e8e8b 0xcfc205839a9367 0x26de1ad845c936b)) (q (w 0x8ba4dcc4c50955 0x1c2c28b495192a2 0x1b5437749bb8952 0x1bbe001838f0cae) (w 0xe542cfc59f0afd 0x26fe0b7814c937b 0x52a4e0c26d0bad 0x21f428b49c381ea)))) (q (q (q (w 0x237c0a147038e06 0x238409f487d8896 0x150a470c32d012e 0x145a4e2c1a30ac2) (w 0x1e1438349c788fa 0x272622687858c72 0x18e24e5c8871359 0x135c3bd49cd8efe)) (q (w 0x68416a82b8939f 0x274e262877a93a3 0x18e43bb87790efd 0xcda3bfc6270eef) (w 0x1dd431446e38dc6 0x275e290858493ab 0x18e2442c8850e25 0x1c8c38347838f06))) (q (q (w 0x25c19689c88e0f 0xbdc33087869393 0x1dd431349d98c72 0x1b0636b86c093b7) (w 0x277631c82a30f0e 0x11624efc08f058e 0x147a4f0c455001a 0xc4417949e382f6)) (q (w 0xacc00582b493cb 0x27a607589d893cf 0x4fa4f5c27f0bdd 0x152c29c49ed812e) (w 0x27c60e182b893df 0x27ce38f88dd0895 0x15944fac1a30a85 0x1b7636e833693ef))))) (q (q (q (q (w 0x1d2c36f83e7066d 0x150a4fcc5ed0ebe 0x27f62a089fb801e 0x151a4ffc35f0a8d) (w 0x273244dc5411136 0xbd4364c6c90ef2 0x280614883028ef3 0xbda309c6130569)) (q (w 0xb6415c4a0381d6 0x13761cb84dc940b 0x12aa503c5210a71 0x1b8419b4a0981d6) (w 0x282e29085d48dc3 0x17542ee82870bfd 0x254e4a98336941b 0xa8a389c7230e25))) (q (q (w 0x1f421f4a0f812e 0x284624089e0887f 0xbca509c39b0afd 0x34c25446c98d92) (w 0x18e44cf84a8942b 0x285e4718448933f 0x231250cc03d0281 0x141c4d648c58a02)) (q (w 0x274605089d0935b 0x27b24dcc4fb1371 0x13ec4e949ed865a 0x26ee27d89ba93a7) (w 0xa32ac6550005 0x193400146578cae 0x193e32780028c9b 0x60a001c6510005)))) (q (q (q (w 0x1a3c0c146518d1a 0x1a3e34881828d1b 0x60a348c6930305 0x1a9c10041838d2a) (w 0xcc636983308403 0xcda349c6db066d 0x1e1c31c43378dbe 0x8063a982008c73)) (q (w 0x19b2339c7230ce5 0x1b5c33a466d8dae 0x1a563b887268ceb 0x1a62353c7710dc9) (w 0x1dc435046998ee2 0xcc63b883308d43 0x1a32326c7730c99 0x1dcc349468d8ee6))) (q (q (w 0x1b4e3b287288d27 0x1a3a327c7650c9d 0x1d9436e468f8eca 0x1b6e3a5872a8daf) (w 0x1a42001c74b0005 0x1d2c19b46918e96 0x1a2e38c868a866f 0x1b8232ac7190ca9)) (q (w 0x1b5433546dd8e32 0x1a7e36a869e8cd7 0x195a35bc6d50d6d 0x10bc2fe46578daa) (w 0x1b5628589ec8bfb 0x266a36fc3271239 0x142c4e446e18a0e 0x11b423186dc8dcb)))))) (q (q (q (q (q (w 0x113c09a83c88e33 0x23e446e86f3095a 0x1c8e4e687810f06 0x1bc2393ca1710fd) (w 0x3844f246f191f2 0x1cae1b5888e8e53 0x1d2e2a88553111d 0xc24181820503dd)) (q (w 0x1d9632a86b48ea7 0x176a3b8c393079d 0x36c36a45db87ea 0x10e621684388ee7) (w 0x10be2eb842f0bb9 0x1e1e0a180930cad 0x1b6248ec381079d 0xfd4505499b8686))) (q (q (w 0x279632b872e9393 0x17624f6c6570df9 0xfd425c4a0b87ea 0xd8422e4a1781a6) (w 0x220c32f813e9437 0x100e20189a4943b 0x112a50fc6f1094d 0x12a2510c4a911f6)) (q (w 0xf22511c75b0e26 0x17042544a258de6 0x16aa513c62b0e52 0x28ae2c28a29840e) (w 0x23c2254a2d8afe 0x28c61a189a4945f 0x21f2519c6dd0e79 0x21f6238808d02b2)))) (q (q (q (w 0x7fc2cc86dd0e91 0x28d64f285248e93 0x23be1a3803d11dd 0x265a51bc4b3079d) (w 0x29c0a64a3982b2 0x16542c9888e9477 0x195c374834a947b 0x29061cc8a2c947f)) (q (w 0x289a521c3f508b1 0x12a2513c4cf01c2 0x4aa522c0db099e 0x254c203412b8102) (w 0x26861c389a0948f 0x1162524c1bb0ab1 0xfd42534a4b813e 0x293e2c48626949b))) (q (q (w 0x171a528c41708a9 0x27c22d4a538a42 0x295e16882b494ab 0x29661b081ad0a8d) (w 0x15fa52dc52b1419 0x27ac3074a5d8a56 0x29422d49eb8c12 0x29862fc85d694bf)) (q (w 0x1124226806f0811 0x1824524860c94c7 0x299614c82609493 0x1362529c25114a5) (w 0x15fa26cc6d70e2e 0x17236bc59b072e 0x2b450d4717876e 0x29a61aa845494cf))))) (q (q (q (q (w 0x73a535c5e1149d 0xdd42a14a6d803e 0x27cc28b4a6f8a8e 0x29c645d89e693e7) (w 0x284a539c0f70605 0x29d62958a5d0766 0x9c253bc36108b5 0x29e61848305050a)) (q (w 0x29ee19e841509b9 0x12e42ec80d311b5 0x29361c08a4c94fb 0x294253fc3470891) (w 0x290a528c33b06aa 0xe0425d4a43810a 0x2a0e1ce84ba9503 0x62a542c26d0565))) (q (q (w 0x139419f4a87863e 0xee45144a8989d2 0x29da514c57f0b0a 0x2a422d4a8b8152) (w 0x116a547c357151b 0xa0c1394a9186ae 0x6b4549c2bb0572 0x24c2274a95814e)) (q (w 0x166c2bf4a978802 0x1234241833e9533 0x12362b185408907 0x12d22b1c0ad14ed) (w 0xe5c2cf4a9b882a 0x17e01b805e8b3f 0x782138c2710601 0x1712350c6510d42)))) (q (q (q (w 0x33a54ec78105c6 0xfec2014a9f803e 0x145c38584aa8807 0x29fe1fe8a7e9543) (w 0x29fa551c0d30291 0x132c36c47858f0a 0x184e30985d68997 0x2a9613681e90601)) (q (w 0x12d2553c08b027d 0xc0a554c3b9076a 0x9ac2ec4aab84da 0xcc02d4aad8bea) (w 0x2ac620985d4955f 0x225a4f3c26d13cd 0xc445134ab38702 0x2ad60b5814a944f))) (q (q (w 0x2a6a55bc3810795 0x29065208a29067a 0x7b255cc35b0a81 0x1bac1c74abb840e) (w 0x11ac517438f91e2 0x28be1cc8a408dd7 0x1122520ca890975 0xd441e54abd8696)) (q (w 0x2b061cc8898957f 0x12ea54cc3951531 0x28de1cc888d146e 0x18aa466c8cd0c55) (w 0x1b9c1a44ac38bc2 0x64c29d4ac58d26 0x25c0a141938aa6 0x16bc1a08538958f)))))))) (q (q (q (q (q (q (q (w 0x1b743b085ec9593 0x2b362a485449597 0x2b3e14084231595 0x2b46316862707ce) (w 0x17cc2ea4ad387da 0x18b4567862695ab 0xce419e8498959f 0x2b6604b89ac95af)) (q (w 0x256224cc3790931 0x1acc13049598766 0x1d8636e87608d67 0xf4a56dc4bf146d) (w 0x77c2bc4add86be 0x2b860d689fe95bf 0x226a571c42b082d 0x1d6a572c54106f2))) (q (q (w 0xd44246475b8e0e 0x2b9e1fe844a891b 0x112252ac87b14a9 0x23ec2274ae987fa) (w 0x1adc3714aeb894e 0x17ac2f48a3c8d6f 0x2bbe07084a895db 0x14b2578c52b1135)) (q (w 0x2bce0f5822d0356 0x116a57ac0a9029d 0xf843f14af786ba 0x16242c187ec95f3) (w 0x122c22d4afb8b0e 0x1f8c1f2878c95fb 0x1fbc1f087e895ff 0x2c0e0f587ec9603)))) (q (q (q (w 0x18b2582c1eb0611 0x2be43f74b078622 0x16245818afa95f3 0x155c51e47dd8fba) (w 0x25143f545558aaa 0x251618c818a8aaf 0x39c32b4afb863a 0x9fc3154b0381c6)) (q (w 0x39407486549613 0x13bc276833e9617 0xc141428308961b 0x2c462f085c4961f) (w 0x26ea589c0f70609 0x10ac2ea4b15898e 0x7ac1824435886a 0x2c662958434962f))) (q (q (w 0x23f258dc42b0825 0x1bba47ecae907fa 0x3c1174b1d8056 0x25ae219896a963f) (w 0x7c611681f1045d 0x150a466c5e11199 0x5b40a54b21833e 0x1bfc4934b2381e6)) (q (w 0x145c38584a6964b 0x12b447d8448964f 0x16041da839a91f7 0x1d844f54b298b0a) (w 0x29742958a2a8ec3 0x27f41bc833e9457 0x175a58cc52b1632 0x26aa2fac26b0bea))))) (q (q (q (q (w 0x67c11449c99392 0x2cb607086de9657 0x8a597c351067d 0xf32062c0c50392) (w 0x10cc25c43cd86ba 0x1ccc29d4b31867e 0x1e2c4a587d09667 0x18762ef861c9297)) (q (w 0x87a59ac00b08b5 0x2b8c22d4b378d5a 0x1754143826e9673 0xb440664b3b8bba) (w 0x1644314407f80fe 0x1e561f28794819b 0x177259ec4110bb9 0xa1e20885d5050e))) (q (q (w 0x177259fc1f7125d 0x9be208828704de 0x11644ca83731661 0x2654598428788ba) (w 0x2d060d482b89663 0x116a5a1c0a90299 0x2d161ae89890856 0x2aee2c28abb0afd)) (q (w 0xcfa5a3c35b0a8d 0x6444974b4986aa 0x1b2e36585c89697 0x160a5a6c25b0b91) (w 0x17225a7c3810b0e 0x1ab410e4b518eae 0x2d5612d82a096a7 0x16aa5abca290975)))) (q (q (q (w 0xd545984b59841e 0xae2598c45d08b2 0x1da43144b5b814e 0x2d7621684148ed3) (w 0xbc22aec55d0a85 0x2d7e1928253061a 0xfce34986f707e5 0x19340ccc69b0331)) (q (w 0x8bc17f82ba8d27 0x2d8629185c68def 0xed62c083b50b09 0x20345b1c3e1100d) (w 0xfc023878a96cb 0x1f2c01d879096cf 0xf844064b6796ce 0x23ce47987e096d3))) (q (q (w 0x204a5b5c0471111 0x25c2254b6d87c2 0x2dc65b2881296df 0x20343e4815d0f1d) (w 0x2dd61f087d096e7 0xe5c3b64b778f96 0x2de607981488edb 0x145a580cb010fc5)) (q (w 0x16742c04b7b89ae 0x2dde5bb87d696fb 0x1f5c5bfc3e10f95 0x16045ac83049703) (w 0x1d0c31c4b59876a 0x201c02387c88e87 0x2e1632a86a49707 0x26c0a641e183c2)))))) (q (q (q (q (q (w 0x2e2623489ba970f 0x105a5bacb750fad 0x1a542944b8b885a 0x1da63b4860a971b) (w 0x20325c7c1e50315 0xaa41174b9187e2 0x23943fa8b8f0602 0x21c416882d51216)) (q (w 0x16242a587689727 0x175c21788ba8ed3 0x62c4a68b929177 0xb4416a87f5171e) (w 0x2536472890b10e2 0x20325c9c2290fbd 0x2e3c1174b9587c6 0x1f8419287f511e6))) (q (q (w 0x70c11688f2972f 0x5422f80c89733 0x204c12788c102de 0x25325cdc09b0462) (w 0x176c40a4b9d970e 0x202423488fd1376 0xd041f18807123e 0x5c405f880d0022)) (q (w 0x1eec2678b9d02a2 0x34c07c80f31016 0xa342b6852d0c6e 0x2e6c123878f0136) (w 0x203c0c4828b102e 0xa0c16d822d057a 0x1fd44a68b99172e 0x53c47987e1064a)))) (q (q (q (w 0x203205fc94d0136 0x2e5e23485db8c8a 0x8b25ccc09d0575 0xf8c4034b9b8482) (w 0x1e3c5cfc80d173b 0x2e8e04e814e9743 0x1eec2e484cf1445 0x3e407988151016)) (q (w 0x288e069863712c6 0x204c35d858913b5 0x202c5cd84c50952 0x2a4c19384110fbe) (w 0x292c1fa8a230fea 0x18dc22f84691012 0x25b24edc0d3013a 0x204c0a6876902d2))) (q (q (w 0x1da619387df1736 0x1fd44b18b611029 0x18343b387550ed2 0x1da65d1809d13b6) (w 0x204c0a6816f1159 0xc9c3ef8b9b13b7 0x178440a89630fea 0x5323b4c09d0ed2)) (q (w 0x2024061ca4b0186 0x205440583f507fa 0x2744b180f91446 0x5c44064a23929a) (w 0x2e641288769029a 0xb5404e818b102e 0xaf405f82d105b2 0x2e7205fc80f129a))))) (q (q (q (q (w 0x5c43c7880d07a2 0x1da60078b8702de 0x1f7a05fc0bf129a 0xf8c3c74b61834e) (w 0xa0c15482de9733 0x6ac4794b9b837e 0x18bc3fa4b9d835a 0xf8c48d88069747)) (q (w 0x5bc0b8878f101a 0x25345c380bf129a 0xaec1288a22817f 0x258c40a85e1029e) (w 0x205c3ef83270fea 0x288e4a688f305b2 0x17ac2f483ad0e95 0x1dd429d862b0c5a))) (q (q (w 0x12ac38886bb1126 0x24642c083810a42 0xc2c0f988170c6e 0x1e3a48cc80f041e) (w 0x133c48c4ba59722 0x3e4079880b0f76 0xc2418080d3173a 0x2534511818d0552)) (q (w 0xb440c581e905b2 0x1f7c19387f505aa 0xc9e05f881111e6 0x151a48cc1711729) (w 0xd1c4044a238a56 0x14ac2a14ba7901e 0x2eae5cc88069753 0x62c19282d10fc1)))) (q (q (q (w 0x79c0e18bad8fea 0x2ebe117822d03d6 0x1fd25d8c1a7064d 0xb7c19282890602) (w 0xc9c1128bb10fc2 0x2eb25cdcb9b037e 0x2e425d6c1eb03ce 0x204c3c78b8702e2)) (q (w 0xb6c0c58241047e 0x2eb4115894d1736 0x2fc4088baf037e 0xfc440940bf864e) (w 0x253404d80be864f 0x2e461448300817f 0x8a25cdc63d1025 0x20325d6c1c3037e))) (q (q (w 0x27431f863d13b6 0x276e05f8819129a 0x2e225d7c3410a8d 0x70c5c74b8987fa) (w 0xb7a5d8c22f045a 0xb7e5d881bf0c76 0x8b44df863d049d 0x61c0c4809b0ed2)) (q (w 0x1fd4479894d05be 0x20644ed87e1064a 0x7406440bf817e 0x8bc0f381f0803b) (w 0xb7e2d0858083cf 0x1da60f2894f0609 0x250a4a6c2831721 0x131c3e2494387c6))))))) (q (q (q (q (q (q (w 0x69c11749db898a 0x2ece0b8814c9723 0x25ea061c09d0185 0xf8441f4bb5899e) (w 0xa0c15d4bb7903a 0x2fc5d182e5034e 0x6fc1168ba29773 0x2ac5dc8bbb8386)) (q (w 0x69c0f3818a977b 0x2eec5de82d31746 0xc9619287e09777 0x1cbc2934bbd8fea) (w 0x2eec5de4bbf8cb2 0x25c40078b389777 0x2ef65b188129673 0x190c5e0c64116e1))) (q (q (w 0xb8605f82e10eb2 0x1bda5e1c3e10f35 0x2a40a782e1034e 0x26541ce42e19776) (w 0x2894388439d897a 0x28962538341132b 0x3125e2c1a70575 0x31622d801106f6)) (q (w 0x202c4068b150f75 0x54422f848906f7 0x3c0a683f508b6 0x34c07c80f312e2) (w 0xaa44a6830905ca 0x2ac05f8bbb037e 0x62a244c2e111e6 0x19144b44bc785ae)))) (q (q (q (w 0x2f263c7880712d3 0x5340b980c506ba 0x122417088f30156 0x12ac2a88402818b) (w 0x205c35d88770c1e 0x145c30c871b0e3e 0x205440784c7162a 0x202c40687bb100e)) (q (w 0x1164533898908be 0x100e47982bd0c6e 0x172c29185851021 0x131c254870f05c6) (w 0x20343dd8815101e 0x158c29786371016 0xcf42158b45136a 0x100c1fa84170676))) (q (q (w 0x54406980f901e6 0x2eec4b1814d1172 0x2ac24482bb04a2 0x31606282e111e6) (w 0x22e417f89710575 0x22e447944038156 0x14741bd448985c2 0x116c0a6815108be)) (q (w 0x3cc17f82bb001e 0xfd424480d301f2 0x23cc05580c50806 0xf22062c2e11776) (w 0x1e62170c637143e 0xf8c3c9437b87c6 0x135c4224403903a 0x2882244c9db0f7e))))) (q (q (q (q (w 0xd1c3f146198c6e 0x1c0e3818ae68f27 0x12aa3dfc5230fd5 0x1e924cac637132a) (w 0xe0c4d74a1f970e 0x287c4384a218712 0x2f2e193878e9777 0x2ca25e6c0f30295)) (q (w 0x11c44b24b2983d6 0x20525e8cbbb179f 0x2b9c1fa8bd38bba 0x20325eac6370c32) (w 0x14845ea846b17a2 0x1c3c27388dd0af2 0x2eec31b84ab0e22 0x8bc17f81d101a6))) (q (q (w 0x20325e8c38711e6 0x2f5e40c8bd58c7e 0x201c5e884cf098e 0x534006800b07a2) (w 0x3e44058bbb011e 0x2eee3f08b431012 0x22845e8c00b0299 0x23cc3dd8bbb1022)) (q (w 0x282a5ddc14b179a 0x1e544254a0b8bbe 0x2f0c3c84795903e 0x1e563ca87919286) (w 0x20325e1c6451025 0x24525ecc3e312d2 0x16243ea44898912 0x2eee5dd8870922b)))) (q (q (q (w 0x8b25edc1ab0459 0x7940c58bdd833a 0x6741134bdf8456 0x2c11642278486) (w 0x914120818a97c3 0x9f41d5872a97c7 0x18a431381fd036e 0x152c2da472b8b6a)) (q (w 0x924125818a97cb 0x2c4e1908b1297cf 0x299613b806d14c9 0x1f3a3c5c3e30f15) (w 0xe1c2554be9870e 0x2fb607b84b897d7 0x72c5f7c3790ad5 0x76c2b9461b8c36))) (q (q (w 0x2fce26287ce97e3 0x2fd61bc837310f1 0xae25fbc5650a85 0x264419f4bf98396) (w 0x2fe65fc854297f7 0x1e0a358c6b10ca1 0x2baa44ac523112a 0x11c43d14bfd87fa)) (q (w 0x11c43d64bff8fe2 0x11ac4274c0188d2 0x1ea2601cc010f6a 0x532417c82f08fa) (w 0x20bc41a4c058156 0x11ac40d482f9806 0x9cc15948358f4e 0x301e0d382b89807)))))) (q (q (q (q (q (w 0x1f32193c641064d 0x1d6c2e54c0988d2 0x8b2605c3fd15ce 0xf3a606c1c70382) (w 0x2a9a607c339073e 0x1ec0684aa782a6 0x121e243896a9823 0x2822228c4511635)) (q (w 0x142c5b7496b8a0e 0x2b9e2818ae69413 0x2f1258dc09b137d 0x14144d84b6f815a) (w 0x29162838a449363 0x229250cc50d1431 0x141453f48a58a0e 0x2a5e2858a9694ff))) (q (q (w 0x1e12563c50b158d 0x14143a247858a0a 0x21f6285887c8e8b 0x2baa47dc50311f5) (w 0x142c3c34aeb8a06 0x23be28488ee8f0f 0x1baa391c50d0e45 0xca445246eb89fa)) (q (w 0x22962818ae88653 0x2682563c32d158d 0x140c47e49a18a0a 0x2ba62818bfc91fb) (w 0x12a2d4c2070b51 0xe7a5fec64f0cce 0x17fc2eb44b18962 0x69c5494c13885e)))) (q (q (q (w 0x305e1fe8b14982b 0x27ea60cc4bf0971 0x14ea4fdc8790a56 0xf8c3cf4c1b8a46) (w 0xf8c3de4c1d9056 0xd1c29e47898f12 0x307e0d3822c8f7b 0x308619282e71746)) (q (w 0x215a611c72f0a51 0x22b2612c82b068e 0x30a63dd8c2782d6 0x30ae40c85890ae5) (w 0x15aa616c15f0f75 0x240a617c54314de 0x20a2618c5490682 0x2c942264c3387c6))) (q (q (w 0x2c9631b83470a96 0xb3634686c30599 0x1b0e42b854b10c9 0x26ba61ac1ed0b01) (w 0x69c5ad4c37868a 0x2a862638aa09873 0x18bc4728c390649 0xb9c0538bb89877)) (q (w 0x2ee616988e5064a 0x90c11f818b1876 0x18bc61083250f1e 0xe640f84c3b87e2) (w 0xb9261ec0fd034e 0x5b461e4c3f8c86 0xf3c053814d029e 0x1e3c1f28807101a))))) (q (q (q (q (w 0x30ec317832505ce 0x31060b98a3a987b 0x30ec1928c3d101a 0xc445614c3b91ca) (w 0x16041da85aa987b 0x3116321880c9887 0x2d6a623c3870959 0x9040c583251772)) (q (w 0x18bc61d8813048a 0xe1c2bc4bb99842 0x2a8631b8aa09843 0x206261dc0c50569) (w 0x131440c4c498c7a 0xc940d38bb89897 0x223a192c8e50c5e 0x29415a462f8596))) (q (q (w 0x22ee13688ba911f 0x62a472c4ef1309 0x17843f84bb984ce 0x2ffe5ff87e4989b) (w 0x1752627c54b0c15 0x10444f04c518822 0x315607b84ba98a7 0x2ee262bc2470455)) (q (w 0x31661848305063a 0xae25bfc3d116fd 0x2ee415a4c5b801a 0x271a62ec00b0342) (w 0xdcc4b946378c6e 0x1b8a1b9c45908ba 0x11c4573497387ae 0x31861b0854498bf)))) (q (q (q (w 0x1d6c2e44c638a5a 0x2a1e18d8a868eb7 0x3196621820d0b01 0xaca633c3810979) (w 0xfd460c4c698352 0xae40d18bb89833 0x1ddc5614c6b856a 0x12a4505862a98db)) (q (w 0x198c38987751417 0x233428b4c6f9106 0x31c61a387ca919b 0xb1c238808f1279) (w 0x31ce12d82a2927b 0x2eb64a68bad0315 0xc0a5e3c2d3178d 0x28044e04c758636))) (q (q (w 0x220c37a83c89403 0xfd436582f698ef 0xc9425d84b501a6 0x207c1c388388d97) (w 0x25c04587a898f3 0x31ee04284588f53 0x1f925aac32516a9 0x1ea63d487a3011a)) (q (w 0x244a3f2c8f91361 0x2d4c31c4913832a 0xa1e20882869363 0x219a5a9c3ab0db1) (w 0x1e0a1bac37506f2 0x11c1e44867864a 0x25c1524c7d868e 0x8740148b3e98ff))))))))) (q (q (q (q (q (q (q (q (w 0x3645534b3f8442 0x1b2619286c89903 0xb7a530c26b14c1 0x18444e042df83d2) (w 0x197429d46119176 0x275e1c089d68cbb 0x320e20889711141 0x3192642c3970b05)) (q (w 0xae2643c5810b6e 0x9641534c5d98ba 0x6cc13f81829913 0x48c01a84f284ff) (w 0xff45a64c8b824e 0x323619787c8969b 0x2fc2435c86b1025 0x7141264c8f8b12))) (q (q (w 0x1762648c06100ba 0x62446c4c9384da 0x844106806091b3 0x3ac01d81408423) (w 0x325e26886dc992b 0x310a2cbc5970c59 0x134437141f383e6 0x22ec4f34c9989aa)) (q (w 0x325e26a8c969937 0x27fa64ec72d0a4d 0xdb430449ff8356 0x32862b08b20993f) (w 0x150c651cc0d185d 0xb141608658994b 0x232c0d48ca2994f 0x32a604282ba9947)))) (q (q (q (w 0x1922655c4e70ae5 0x67c5fb4cad81ce 0x1624655886697ef 0x166c1ca8582995f) (w 0x32162cd8c849963 0x17762ee842f0825 0x15be316856f0955 0x282e47688f91415)) (q (w 0x10a4032836b0db1 0x145c31583af004a 0x4440878141027e 0x19cc32f87210eea) (w 0x135c17986cd0d8e 0x1404192831101b2 0x1962638aee804b 0x1e2087c41f0be1))) (q (q (w 0x221c50c4079884e 0x14fc1b4855a875f 0x63c15044298a76 0x4d41534501858a) (w 0x38c656455b8446 0x63c339c6510be3 0xbc45af855b061e 0x198436086ad13b2)) (q (w 0x1922363c3250c72 0x14a429d46cd8122 0xc940ed8742910f 0x194434a85248e87) (w 0x171c08785ca995b 0x32ce3b18525021f 0x32ca65ac0410ca9 0x1ea43e64cb38e5e))))) (q (q (q (q (w 0x13140758a0a996f 0x236e19280eb11b6 0x32e6101820d0b05 0x8b265dc1db05e1) (w 0x148c2e54cbd8352 0x27d60e589f4997f 0x148c4e687350af1 0x10a639f84289983)) (q (w 0x198a661c0470651 0x24742ba4cc5864a 0x30461688c10998f 0xc9426288811929) (w 0x20644e9880a9103 0x30ce2348c32992b 0x210a3b2c76504c9 0x145a664c865098a))) (q (q (w 0x19bc0784c339866 0x22a411140f18c9e 0xfd4504466f8286 0x332e11687de9153) (w 0x866118818d0432 0x18e23b2c0710ec9 0x117c4dd4b37966e 0x333e262862a999b)) (q (w 0x21622d1c5a30b05 0xd1c49a4cd187c2 0x33560c688a099a7 0x204a2d1c1e90b45) (w 0x2e0c4444cd798ae 0x1e7266cc7c90fbe 0x1e76619851708d2 0x1e743c484d71839)))) (q (q (q (w 0x1e7601e88888f13 0x8aa619c46b0f49 0x20aa66dc1e5047e 0x337e4308cdd87c2) (w 0x1e824b0c9610f49 0x338622087a9011e 0x8b2671c0470285 0x12a2672c2430336)) (q (w 0x239a673c713088a 0x69453748e7832a 0x33ae1a088a499d3 0x1dec4418ce71439) (w 0x1c1c250844a99cf 0x33b6441877b143a 0x33be403803f0f1d 0x339a5f9cbf30fb5))) (q (q (w 0x9443644ce781d6 0x300e0d18c0299e3 0x1f9a679c78b0fa1 0x1b6267ac82d012e) (w 0xeb43a44cf781ca 0x12aa313c6270c56 0x130c4e688f9074a 0x33e64e987f28e93)) (q (w 0x31a092c0350249 0x1a54443407b80f6 0x221e18f8aa4818f 0x223a54fc2d5153d) (w 0x326267dc2d104d2 0x16741094cfd87b6 0x1b22109c03303d2 0x6543de4cff84b6)))))) (q (q (q (q (q (w 0x208c2c488248f7b 0x340e03e80ca9a03 0x341612d83fd0b95 0x1b6233fc67f059d) (w 0x76c4f44d0787f2 0x27a6128826d0fea 0x30de2258c370899 0x280a684c1570f75)) (q (w 0x131c3dd4a0383b6 0x34365b488129a17 0x343e074838d0959 0x62a688c377019d) (w 0x65460d4d138406 0xdee1bd88229a2b 0x345e40283290fb5 0x220268cc71312d5))) (q (q (w 0x56c3d2415d82ba 0x11ac0468cec9103 0x346e1a3885299db 0x20de3db846b106d) (w 0x20aa68ec46b0f5d 0x34043164d1f9a02 0x10ec0404d219056 0x2aea040c1230252)) (q (w 0x10943b041238732 0x25be4b782b88877 0x2112691c4351419 0x3ac4224d179a2e) (w 0x2b9422d4d25900a 0x34a619e849a9a4f 0x30ba693c35b1a4d 0x21b442f4d2b8016)))) (q (q (q (w 0x300e0c38c0290db 0x152c493c663124d 0x34be11a81829a5b 0x1d9c1f383ed0875) (w 0x152c331877b1116 0x34c61f8879e8877 0x208a699c58917c9 0x16243bf4d3587c2)) (q (w 0x34e620080f09a6f 0x34ee0d181c70a85 0x20ca461c8c3043d 0x1e42419c7b308d6) (w 0x6b45ad479187a2 0x84610885a69a7b 0x30ea258c3b30961 0x85443545a78156))) (q (q (w 0x30ee14a8ce090d7 0xbd2179c32505e5 0xc9417b42f5864a 0xbc619282f085ef) (w 0x1ca2198c3250661 0xc944594729864a 0x19627d80649167 0x2a9a670c5071a1d)) (q (w 0x142463e4aa7865a 0x28061338a008a13 0x84a63ec32d1901 0x13ec0ae42138492) (w 0x142e28588e082bb 0x2762470c32b11cd 0x55c01248e7864a 0x55e2868b6a804b))))) (q (q (q (q (w 0x1c0a3bcc3250ef1 0xc94513470389f6 0x289e2828c7693b3 0x1e221d7c50d075d) (w 0xc9453e44fd89fa 0x156e197855a8a1b 0x236a3c4c503186d 0x14ac2ea44fb89f6)) (q (w 0x29f61968c7e91b7 0x14025b5c32518e5 0xcb450745018656 0x84e18e8212941f) (w 0x32ea282c50517d5 0xc945014beb864a 0x140e2818c0a9407 0x27a20abc32f02ad))) (q (q (w 0xcf454145078a0e 0x27a61ce8415085a 0x2a0e05580f91671 0x7ba103c2070315) (w 0x16244244b398406 0x30de63887d29817 0x2efa638c0e10f89 0x162464788bf117a)) (q (w 0x83e1078c42917f 0x1fea5dfc1a9185d 0x1aca3fcc7f908d2 0x148c42e46b38006) (w 0x13744c289e09887 0x7046954c738822 0x2ae655c8b471a4e 0xcfa1d7c0eb075d)))) (q (q (q (w 0x133c61e4a6994d2 0x6663468198968f 0x88c0fe82790362 0x76c4598a0305ea) (w 0x19f446888d51407 0x200a33cc0eb0cf2 0x19e4661467d8ff2 0x1f2233cc047064a)) (q (w 0x58c3c747f99102 0x30f65c1822282c7 0x1c0a63bc1510295 0xf844ad4703898e) (w 0xfd425f89f292b7 0x1e924f9c4bd0976 0x1164404416382c6 0x320622f846918ff))) (q (q (w 0x202a65dcd090f91 0x13ac25c4d099a16 0x202c62388069a17 0xac1c74c479022) (w 0x343e0378a46871f 0x31ea370c91d0dc1 0x22e43e44c7b88be 0x32fe1fe8cbe9173)) (q (w 0x203c40a88951021 0x34ae23e87a49a4f 0x34fe122819b0451 0x24ac05f81bf05c9) (w 0x350e5d388069a83 0x351640c84d70f75 0x13ca6a3c5231841 0x15a42dd4d498872))))))) (q (q (q (q (q (q (w 0x1eec0b0878e9a97 0x26e41d2874a82c3 0x249c47c85eb0bd2 0x341a6a6c9cd1122) (w 0x69c0f84d078802 0xadc63582729a9f 0x15ac30d8187030a 0x2d1420b8988856f)) (q (w 0x2d1611787de8c37 0x300a635c4310191 0xfd449c49f593ea 0x30ee61d8cb69807) (w 0x28a265bcb050fbd 0x354621c8a0d12b2 0x2a3257fcaff0fdd 0x26c5d94a8d86ba))) (q (q (w 0x33c14580829aa7 0x25843f040838192 0x20ac282884492c3 0x31c44224d5590ba) (w 0x203c48987e098e3 0x244e27f87c91706 0x355e27f80eb0951 0x21823cfc03d0f3d)) (q (w 0x54c3e44d5987c2 0x25520a9c7bb0f4a 0x1dd42ba850505da 0x220c33184e70e26) (w 0x13fc2c4832510ce 0x1fee1f087fa9ab7 0x13fc1928cf118dd 0xee421c84f898df)))) (q (q (q (w 0x13ca678ca750a56 0x27826aec3390676 0x2ad43c74d5f87ea 0x12a40698d6187c6) (w 0x27841fa89cd11f2 0x12fc4058807101a 0x13fc32284f5064a 0x1c3638685049ac7)) (q (w 0x13fc0ca86ab0445 0x14ac1dc8d488d57 0x22146ab4d4994ea 0x12fc4f083f50f92) (w 0x202c27f8d63064a 0x35964428d549ac7 0x273447c85051021 0x356a6b3c4ff064a))) (q (q (w 0x201c4098811070e 0x201a6adc4bf1ac6 0x356c4054d679ace 0xc440708c6e9ab7) (w 0x35ae66888489ad3 0x204a6b6c3e11071 0x35a43dd4d6f9ac6 0x2e340c94d71897e)) (q (w 0xd8c57688f11ae7 0x29d43f0880f161a 0x18ac2c385930bd2 0x15b42de84bf0c5a) (w 0x1e0439989cd11da 0x28aa53ac4ff064a 0x293627f8a5b149a 0x258404f8d1114a9))))) (q (q (q (q (w 0x35cc32c4a55857a 0x182c21186e311e2 0x152c1eb8a551a5a 0x2c341b18a4d101e) (w 0x29d4186830f0fc2 0x201c2b685bd097e 0x1d9c4e688f91ab6 0x358c3c087330cc6)) (q (w 0x13bc2768d6f064a 0x301427f8d7102da 0x1f2252acd7102da 0x2bb66378a7581d6) (w 0x31be1a0852113dd 0x203c1fa8455141a 0x29543e48a4d1aae 0x35bc6b884ed09de))) (q (q (w 0x273447c8d5b097e 0xc946b187810e66 0x358c5b8881709fe 0x2e944094a559016) (w 0x34c0a5816b174b 0x23e44f083f50952 0x12fc27f8325139a 0x358c52a864309ea)) (q (w 0xfd46ab8b749a23 0x344440389e1097e 0xc944e688f90c86 0x2dd627f8a551ac6) (w 0x13ea52ac64314a9 0x24543eb44fb91a2 0x207452a8d6c922b 0x29566b18b75107e)))) (q (q (q (w 0x35925bac3e11039 0xc9425f8cf118e2 0x2172638c4ff14aa 0x27344d088f9149a) (w 0x29a41fa864309fe 0x12fc63884ed09de 0x2954422882b064a 0xf844284a4d9ac6)) (q (w 0x21844158a4d18e3 0x2bba526cd6314aa 0x27841fa8885910a 0x211419284bf0f8a) (w 0x11523e2c4ff14aa 0xfd41c08a2918de 0x3ac6ab896b1aaa 0x23e43998a8f0fb6))) (q (q (w 0x12fc43289cd0f02 0x215c4308845064a 0x1f14586864309fe 0x31c452a8a4d1ac6) (w 0x358c52a88611056 0x359a526c5190f8b 0x5a404f814901a6 0x2a3e53a8d6694ab)) (q (w 0x352427a84bf14aa 0x29346ae84330936 0x212a52ac80b0f8a 0x2f0452a4aef9816) (w 0x5a45514a55949a 0x11444058a8f1ace 0x2a3e24d852d141a 0x126c04f81690299)))))) (q (q (q (q (q (w 0xa5c29f4c0b8866 0x25ac44783c10fc2 0xaf447c873304a2 0x35344e6878111ce) (w 0x20343e4880f01d6 0x13fc1928aed061e 0x15fc2c1852103a2 0x12fc4038c0b102e)) (q (w 0x126c1d983b908be 0x12fc547880b0866 0x10cc2798d5d09ea 0x2f0452a8a4d0f8a) (w 0x56c3eb4297949a 0x13fc3bd83e10f66 0x223e1c389aa8f8b 0x21ba14bc2971031))) (q (q (w 0x27743f04a4d86ae 0x1ec252ac4ff12c2 0x1c84424885b138e 0x1ec627f88831342) (w 0xa5a4e3c9a11021 0x32ec4064a8f8c7a 0x302e123822c95db 0x32ee27f86bf027d)) (q (w 0x20e2678c4f11019 0xf845cd4d118c7e 0x2a426aac8071a9b 0x22143e04a91815a) (w 0xfd431f84ff064a 0x33c414b84bf13c2 0x355414b8d11052e 0x58c4064297852e)))) (q (q (q (w 0x1f0659a8a6e82c7 0x33c6295888586aa 0xa5c28c8a8f16e1 0x2a3e5d189a0852f) (w 0x29c64e0826d14e1 0x1eec3e487e51399 0x2eec27f88071022 0x2a2c2b187e5897e)) (q (w 0x146428d82970fea 0x34c0a54ba389ea 0x2eec4e688f90952 0x1f92688cc0509fe) (w 0x27841fa8d111936 0xa5c3fa8ba30a5a 0x13d428c851b097e 0x2e8e28d84f48fcb))) (q (q (w 0x1dde27f87771a41 0x268439a85df1391 0x27261c389cd1a6e 0x2842688c2970fe9) (w 0x25dc4b14a11885a 0x2d9c4358b3692ef 0x160c2d181d11922 0x2e8c3ef83bb0c8a)) (q (w 0xecc68888f51216 0x13d450884f90772 0x2e8c5a184ff0fca 0x13fc4e444f99016) (w 0xe1c01f83c88fcb 0x13fc40388110f1e 0x203c35587e0807f 0x13e24e4cc8d1706))))) (q (q (q (q (w 0x126a27ac4f50c86 0x13e66ae84330c82 0x13d432281691516 0x2cde1358b8e9423) (w 0x5fe0bf80a314ed 0x5fc1238be114ed 0x5fa5c7ca110c8a 0x1ec20bfca110c8a)) (q (w 0x5d44f0880707ea 0x19040a884bf02fe 0x284448584f50c8a 0x2e820bfc80b171e) (w 0x19140bf84f902ea 0x22c0ab417f89ea 0xc1459b830289f3 0x28463228ba08f63))) (q (q (w 0x2f6a59bc26d16dd 0x1e62508ca11048e 0x13fc1f181410e1a 0x115e1fa84568e1b) (w 0x7ba5c7c473148d 0xfd45124ba38066 0x117c27f845908b6 0x33641c3877b010a)) (q (w 0x203440388111706 0x242c3ef8645097e 0x13d40bf8d11179a 0x258a512c4ff1422) (w 0x202a5edc1ad015a 0x5fc5e64a25944a 0xc2c6454d5789ea 0x10642f480bb199e)))) (q (q (q (w 0xd04523845508ba 0xf24069807307aa 0x1bcc1fa850507b6 0x1e0c4d088f911da) (w 0x20445c18387139a 0x2dcc3fc8819102e 0x23cc3ef85db1aae 0x201c2de84bf0882)) (q (w 0x289414b86450fea 0x13fc27a817f1422 0x202c14b87f517b6 0x9145ee40bb8c82) (w 0x3cc5e6811f0f62 0x201c43889c682ff 0x12fc3fa817f1936 0x28341fa84f5052e))) (q (q (w 0x5fe05d852d0872 0x28463fb8a8f0ffd 0x29c447989c7100d 0x28341fa817f1422) (w 0x14b421c8297097e 0x268442440bb8176 0x1146228861282ff 0x2ee40586410175)) (q (w 0x13b427788e514d1 0xc0c47c8a148c27 0x13fc3bb830b139a 0xfd425f85d3138e) (w 0x14644428b0c8eef 0x2eec5348777110b 0x13b459b851b0a32 0x23cc3bb451989de)))))))) (q (q (q (q (q (q (q (w 0x221428c861317b6 0x146e3f288128a33 0x191a309c8191022 0x13d405d87f50a32) (w 0x1fec4004519852e 0x248c4aa47778fee 0x2144424884b111e 0x1594149818a8fcb)) (q (w 0x22d408c81e50c2e 0x174c181830106c2 0x159463141198b9a 0xc6418e818b0356) (w 0x190c3bb89e10232 0xa4e1b088b48233 0x15ca08cc1190c2a 0x159641588231a02))) (q (q (w 0x1e2a2e6c7451ad5 0x6ac2a346178e1a 0xa5c08c870d86c2 0x46627a85190176) (w 0x2dcc5b386171019 0x12fc069811500ba 0x1f5444787d68c2f 0x1a043a08ce30fb6)) (q (w 0x203428b87250e36 0x201c30b808102a2 0x21405480050fbe 0xd845ed845d11e6) (w 0x117c24884830776 0x14843bb8aad13c2 0x13d428c86430232 0x13fc25f82970176)))) (q (q (q (w 0x1a040a08cf28907 0x17438a8b7316ce 0x12fc06981150952 0x14403830309fe) (w 0x23cc3ef8a8b14ee 0x1d0657788508c2f 0x15c43a087f90a2d 0x139c38d8811070e)) (q (w 0x3cc25487110d76 0x17323a2c4ff01a6 0x201c3a2830703a2 0x2f6c30b845f0922) (w 0x10b42e984f30776 0x14843bb848307ea 0x13d428c86430232 0x120e25f82970176))) (q (q (w 0x1f922e6c50519a1 0x12fc403852116da 0x2f1c0d182b28c2f 0xc2c30b474584da) (w 0x146405d86430906 0xd8459a85468907 0x1ecc0458ce28c2f 0x1e2e27f87ef0fae)) (q (w 0x145c392868107c2 0x1c2c2e647b3901a 0x3cc40687f90a2e 0x13fc22f880701a6) (w 0x54457a87b28b9b 0x1f7c40385cd0102 0x190c25f8bdb11e6 0x124422f85f50776))))) (q (q (q (q (w 0x2554408408189fe 0x1a0447688190f16 0x1fe428b87250e3a 0x23cc3ef814b101a) (w 0x13fc403849108be 0x9b422889988777 0x47408f83bb08a3 0x1ddc30b80810616)) (q (w 0x464241843909e6 0xa5c25f85190c86 0x20640580bb09ea 0x201c59188710c25) (w 0x14b43fa84bf1936 0xa5c27a80bb0102 0x47e0798af48233 0x202c08c80bb0c8d))) (q (q (w 0xeee32187768233 0x146a21cc6430231 0x1f14424448390e2 0x120c63888608a33) (w 0x21c422f84910a32 0x334443889a08907 0x120c4f083f502fe 0x10e4403811f10e2)) (q (w 0x2ec08c82970776 0x25da0bfc4bf09ea 0xeec0bf8451015a 0x14b414b80bb0232) (w 0x10e46b640818102 0x20405d883f103a 0x10b421989e08103 0x27842e98b288177)))) (q (q (q (w 0x278208cc1eb0602 0x4745ac83090ba6 0x13bc32289850232 0x46604081eb09ea) (w 0x4761dc83b311e9 0x46408e80bb09e5 0x33c208ccd110102 0x4762958d5111ca)) (q (w 0x14ec290839b1451 0x203c3f08907032a 0x47427787810e66 0x1f7c27a80810c8a) (w 0x47627f811911e6 0x4744728a911619 0x47c4e4411d89ea 0xee41d9858303a2))) (q (q (w 0x344427a80bb09e6 0x4746a481190fbe 0x33ec0c541198102 0x25dc4b1849b0342) (w 0x13cc1d985a3015a 0x4640408d5d0176 0x190c040cd11023a 0x2ec5e080808177)) (q (w 0x1b6205dc63f0103 0x1afc6714119870a 0x18f4040411d89fe 0x5fe52587a48103) (w 0x20604080bb16e1 0x26fa05dcd551019 0x1b4c3a34297813e 0xeee27f899e8773)))))) (q (q (q (q (q (w 0x1ca2219cbe90fa9 0x4fa21ccb471282 0x13fc0a1413f89fe 0x112627f84488287) (w 0x502228c4ff0a2d 0x13fc09e414189fe 0x51627f8144827b 0x12a2241c4ff0955)) (q (w 0x13fc253449b89fe 0x113627f844c894f 0x112a227c4ff089d 0x13fc256444b89fe) (w 0xf2627f83c88953 0x1dea255c4ff1111 0x13fc4ce44ad89fe 0x13d627f89dc89e7))) (q (q (w 0x198a28bc4ff13bd 0x13fc393451989fe 0x168e27f88908a37 0x1e022e6c4ff0c71) (w 0x13fc4e6461389fe 0x18e627f88828c2f 0x239a331c4ff0f05 0x13fc53146bf89fe)) (q (w 0x1c2e27f8a1c8da7 0x3312393c4ff13b1 0x13fc55e474789fe 0x1e0627f88948ef7) (w 0x222a3c1c4ff1539 0x13fc553478b89fe 0x1dfe27f877e8f67 0x1b223e2c4ff18d9)))) (q (q (q (w 0x13fc63e46c989fe 0x1fde27f88668fcb 0x15ba3fdc4ff195d 0x13fc3a1456f89fe) (w 0x214627f8a0a8e87 0x3302363c4ff0d8d 0x13fc4d8486789fe 0x221627f8ce69107)) (q (w 0x3362444c4ff11c1 0x13fc3a4488b89fe 0x1de627f87788e93 0x33b23cec4ff0f39) (w 0x13fc67f489189fe 0x10ee27f843a912b 0x34b2461c4ff1185 0x13fc69b48e189fe))) (q (q (w 0x19be27f866e91cf 0x249a491c4ff16f5 0x13fc4e7492789fe 0x233627f88cc9283) (w 0x311a4bbc4ff1a4d 0x13fc4e5499989fe 0x267e27f8ce2933b 0x2c9a4d8c4ff13e5)) (q (w 0x1c4c31c44ff89fe 0x272e383844c938f 0x1ea63d48c3b0f8d 0x316a4e6c16d0f75) (w 0xc445f549cf801e 0x206440887bb0fea 0x27761a3844e93b3 0x11d623a847b0dc5))))) (q (q (q (q (w 0x255223dc0ad15ed 0x3640a049df897e 0x282e07b8c5893e7 0x284620e80730db1) (w 0x109e21380670db1 0x68c2b082d514d9 0x3cc0b58148942b 0x2dc033813e8293)) (q (w 0x197c31c4067810e 0x1132512c145143b 0x23b430b4a4b8682 0x29a60ed86be94c7) (w 0x2242536c4af1451 0x8ec4394a71991a 0x322439c12d191a 0xc9c3c74a8f82ea))) (q (q (w 0x27604e814d02de 0xc9e3dd84c71019 0x4ec4cc86f10791 0x266209bc3bf026e) (w 0x1bcc47c83c90272 0x4dc22787050e02 0x5ac1934137877e 0x4dc3e4814b02e6)) (q (w 0x2664069838715d6 0xd1c227870111f2 0x4e62b683bf093a 0x2c8c3dd80dd0995) (w 0x1e3c1f183df101a 0xeac4cc80270272 0x1c0437988f90792 0x1fd42278aeb0e0a)))) (q (q (q (w 0x4dc3e483bf064a 0xd1c24e856d070e 0x1bcc01f83308273 0x23c237871111e2) (w 0x34c3d2899911f6 0x21424e814f1766 0x5b45bc403f8f92 0xc943fa8bb50f76)) (q (w 0x21424e81370f92 0xd1c2b68387172a 0x22dc406413b8272 0x1e3c0a487bb098e) (w 0x1f2419287f50276 0x12742b68387026e 0x4ee09c8085068e 0x5cc0b78c331019))) (q (q (w 0x15b409b87c9029a 0x112409c8085093a 0x4ec253870f11ba 0x1e92193c347070e) (w 0x20345d9803f08ca 0xc9c3c783d907c6 0x129c38788dd0892 0x1f2409c80850276)) (q (w 0xefc2b68387026e 0xb8201fc49d068e 0x2c44d2810d009e 0x19d446e844f0112) (w 0x119424d87150e1e 0x288406e808988de 0x2c62378465134a 0x11c42358c45102d))))))) (q (q (q (q (q (q (w 0x4de6498814821b 0xa344dd8c1707ea 0x1e940c5846b02be 0xad415d80bf037e) (w 0x7a417f85a71012 0x1eec26380d3014e 0x4e607c880b01e6 0x206440a88510e39)) (q (w 0x11ac18f8c1708a2 0x25340df87a50316 0xad415d830b017e 0x1e9209dc4c70602) (w 0x2e242358817013a 0x4ec1368815182e 0x1eec26380d3014e 0x4e407c880b01e6))) (q (q (w 0x4ee0a88a3a8273 0x3145ad89e71505 0x4e609d81391012 0x1c3c46e808914fd) (w 0x28820afc3fd0936 0x1cdc383844907be 0x9b42ee85210a7e 0x57c4ca88150162)) (q (w 0x203c40588091a86 0x350c0af40b1900e 0x57e4048807101e 0x2261fe808911f9) (w 0xaec0e48267187d 0x186404787e11a7a 0x2241a08011179e 0x2bc0c0815f173a)))) (q (q (q (w 0xc943fa880702a2 0x40407d814701a6 0x202c404881507fa 0x24643d24089809a) (w 0x40407d88070112 0x1e942358c168113 0x1e3c0b9816f101a 0x34c0a888150112)) (q (w 0x40407d880b1012 0x57e1ed8a208113 0x203423589bb1542 0x54407c81731016) (w 0xb8606983250fea 0xc7e649828d1761 0x162429083c30aed 0x74440988190c22))) (q (q (w 0x4f411786450c7e 0x1c24382868109ce 0x1fd418f83f50896 0x22844088bcf064a) (w 0x5f404681a713ce 0xb843e4890b10e2 0xc943fa8151015e 0x21c20bec10101a6)) (q (w 0x1e9405f816f13ce 0x5f619287f502fa 0xf4c2c384b10c69 0x152c40388190e9e) (w 0xb864088b251182 0x1d9c1fa86ff0895 0x1524298860f1926 0xb8440789030a8e))))) (q (q (q (q (w 0x11c404682bb001a 0x204c5b788171012 0xb4c146892b0512 0x2ec411882471772) (w 0x1f2466d822d19ca 0xaf448588a110e2 0xc943fa80bf0f4a 0xc7e573880a85c3)) (q (w 0x8b4170c2e1049d 0x1a408c43279216 0x15e467089330026 0x23e43b380b9016e) (w 0x1c0437f866d09ce 0x2b9c28187090e0a 0x1a60ac808d07fa 0x4c03b83a90db1))) (q (q (w 0x15e42b989330072 0x1d9c09e80b9016e 0x1bfc340866d09ce 0x4e0ac87090e0a) (w 0x201c00988ab0899 0x34c07b88ef0f76 0x564034880b1256 0x8b40e882470f1e)) (q (w 0x20542918327045e 0xb4c14688171382 0x204443881870312 0x2284296880f057a) (w 0x23419287f51216 0x2ec43e480bf0f4a 0x4e48583250fea 0x11c440b82d31761)))) (q (q (q (w 0x242c19287f50026 0x4e05f87a510e2 0xe643881a71215 0x1eea034c1590f49) (w 0xbfc4f4407781b6 0x4f654383008233 0xfa193c641102d 0x2044298897f07fa)) (q (w 0xc943fa800d1142 0x2b440488151216 0xc943fa89e70072 0xe415c433190e2) (w 0xcc643883310073 0x2e4201cc03910e1 0xefc0d388a10232 0xc943fa890b10e2))) (q (q (w 0x279c05681a70566 0x1fd4198880b0072 0xe6438890b064a 0xe601c8929100d) (w 0x301a198c30b13bd 0xe6438890b0072 0xea64388bc51215 0x205a1ecc8e31315)) (q (w 0x2ec448543df8c76 0x21c41d482a904ce 0xaa601c83250fea 0xff401f8b291021) (w 0x201c19287f5093a 0xea66248812807f 0x242a232c5e11031 0x21c415482ad045e)))))) (q (q (q (q (q (w 0x17841ec446f8072 0x16e417043d998be 0x4c0e1800d0a8a 0x7945b78809045a) (w 0x242c19287f508de 0x21c415482ab055a 0x133c4e640138072 0x343201cc4c5101a)) (q (w 0xaa6403863f0c7a 0x204a155c7690315 0xf8c1f0878f048e 0x1e3a156c8f317c2) (w 0x2034170c17312d2 0x2eec4948807055a 0x29c00983250fea 0xb5c15a42ad8026))) (q (q (w 0x1fd434b880a88df 0x12c61568013064a 0x178c35a8a650b91 0xc944d286551266) (w 0x28ec00944cb8712 0x15de0d485468a07 0x21dc45283430995 0x1c6c38f86ff0eaa)) (q (w 0x131c06e84ff08a2 0x30043dd8703182e 0x5cc0b7816b101a 0x12c41fe801302a2) (w 0x3742818bba81bb 0xfa06ec3250fea 0x16f4258880f0a5e 0x2f643c7403f877e)))) (q (q (q (w 0x11a458a40dd81ba 0x203c1a0851a82df 0x1e9448d83d108e2 0x4c40382ad1766) (w 0x20642f086451026 0x37425883fd0c7e 0x3cc0b787ba81bb 0x5340a7815101a6)) (q (w 0x12c415683250fea 0xff406e880d0026 0x53c00940dd8962 0x274619416f855a) (w 0x3cc3dd813b182e 0x1fd4479816f01a6 0x20342588013064a 0x6ac37b8bba8277))) (q (q (w 0x11041df803f0112 0x16f4258849d055a 0xc943fa80f30f76 0x25d4408403f8026) (w 0x1f8457488a1053e 0x2741a0800f0702 0x11ac3d283d1079e 0x246c0a8880f182e)) (q (w 0x224c01f8807029a 0x1eec263849b0e22 0xc943fa80d301e6 0x12c41fe82ad0026) (w 0x4c0a7813b101a 0xfe06e8817055a 0xfa044c0391031 0xfe06e88170c86))))) (q (q (q (q (w 0x14b405888870111 0x5cc2ee878f19de 0x34c5ce87bb02a2 0x11040a78b23029a) (w 0x258c0c684b1093a 0x9b415a80bf0f4a 0x4c15683250fea 0x4e429685dc8113)) (q (w 0x224406814f173a 0xad423782d30316 0x1f7c479826d12c6 0x127415684410026) (w 0x22619287f50962 0x2e6204ec1a712c5 0x3cc3dd84c702fa 0x12c400983250fea))) (q (q (w 0xab404e8bbb029e 0xc943fa809d8026 0xefc04e80888163 0xc943fa803f102a) (w 0x4a044c643101a 0x69c0f7409d85c2 0x23640df82e5129a 0x1fd41368963056a)) (q (w 0x53400940dd864a 0x23ca09dc2ad013a 0x4e46a040b18162 0x4c1368963056a) (w 0xab405883250fea 0x1eea058c13b101a 0x1fd406980f31542 0x37209cc013064a)))) (q (q (q (w 0x1fd413682b5017e 0x54409c40bf864a 0xe1c05f8bbb02de 0x203423480b11022) (w 0x1fd404488170276 0x205425882ad064a 0xbfc2ee4089807e 0xf44296800f045e)) (q (w 0x246c01f88150882 0x1274044880711e6 0x2c619287f50962 0x23cc058864b1141) (w 0xc943fa8089100e 0x2c432589628163 0x22440383250fea 0x53c156803f102a))) (q (q (w 0x62a01fc2ad0026 0x8141448089837e 0x258c4c78aab056a 0x1d6440340b184da) (w 0x37601f8809017f 0x30145dd409d813a 0xfc404809d0273 0x27619287f50026)) (q (w 0x25c422d83f51999 0x2a0c45c413b801e 0x31413682ad0572 0xfc40483250fea) (w 0x335a062c013025a 0x20341f1878f07c2 0xbfc06288f3013a 0x2fc19287f502de)))))))))) (q (q (q (q (q (w 0xc9a05fc03f1012 0x1c6c3d288130c6e 0x1e3c35d829707c2 0x3740a883e30a0a) (w 0xfc404813901a6 0x202c07987bb098e 0x1fd4009816f01f2 0x31604e880d064a)) (q (w 0x314408813b1141 0x51c3dd880b098e 0x5bc06980f301f2 0x203405f85a711e6) (w 0x202409c8151013a 0xc943fa8013007e 0xfe1fe83ba8027 0x216a04ec3fd0951))) (q (q (w 0xecc1cd40bf8a46 0xb7416d818a818b 0x4e646f844a81bb 0x4ee3d2808f0fc1) (w 0x51e0ff81fb05e9 0x126a0b7c03b0281 0xff4227417d87fa 0x8161718612837f)) (q (w 0x23422542898b8e 0x133c6b4429788e2 0xab6383844e853f 0x1bd40a284470791) (w 0xb765a8861685b7 0x338467b42e187fa 0x23e426684c90952 0x1c8c30b89a10686)))) (q (q (q (w 0x5121a1c3fd070e 0xf1c227439b808e 0x18a237c4a9028a 0x235c33144b1802a) (w 0x49627781248997 0x6e00d80a1119d 0x932277c4c508a1 0x198a281c1870312)) (q (w 0x14644ea451b89ce 0xe4c59745a78b12 0x120a2e4c3cf07a2 0x170c2544619898e) (w 0x18de0d5822e8b87 0x2662265c3870995 0xe1c25446759212 0x1f8c3f683fd0de3))) (q (q (w 0x18145a647018fce 0x1b0404b8a0916d6 0x1c3c17188dd0e2a 0x1af4405470387fa) (w 0x1c4605389628e1f 0xe041cc84831015 0x1c764f7880e8e2b 0x1c4238fc0a7029d)) (q (w 0xf3c1cc80fd0c96 0x1c541e747118e3e 0x11ac228871b0d76 0x5a401c880d0f4a) (w 0x534404815102da 0x3d440580a70eb2 0x2064388871f01a6 0x118423386e28073))))) (q (q (q (q (w 0x155e2ab87f08e23 0x186238ac3dd12e5 0x272c31c461981c2 0x1dfa3a7c3470e6f) (w 0x148c3c147558bc2 0x22e6009861690e3 0x18e2460c00900b9 0x146c2bc48cf8e0e)) (q (w 0x15e6249851e8a37 0x22942268cf50f9d 0x237e00a805c91af 0x124c1db88c107a1) (w 0x82c5868036876f 0x541e8805d06a6 0xf3c1db851f0766 0xece440880c806f))) (q (q (w 0x10221dbc25b0d7d 0x2206226844f0836 0x22823c8c3530f21 0x23060f5822b037a) (w 0xad2471c0470791 0x184a477c2d104ce 0x148c14448f39666 0x1d6e3ad844a8513)) (q (w 0x208c4108cbf1035 0x1f42413c81d104e 0x211a47dc7f90766 0x34e422549099222) (w 0x12ac38588dd0082 0x20e423589410c26 0x32343d587cf105a 0x1f440ab881e905b)))) (q (q (q (w 0x24465bf87d69217 0x23742568c190895 0xf4441a49198c26 0x1c2c0ab80d31232) (w 0x190440487f91222 0x3405680a1010a 0x242a499c0a7191a 0xecc006808507a2)) (q (w 0x24cc05080a70fa2 0x2e4449481189217 0x9b448587df1142 0x26ca08cc0ad055e) (w 0x213441c88490686 0xb8c41383e10fa2 0x204c29885470c26 0x202400988a107a2))) (q (q (w 0x13bc32b8710909b 0x20b4420490b81ca 0x20cc1f3890a905b 0x1c84385882d09de) (w 0x1fe425580410c72 0x20dc573482d8026 0x23744168863108a 0x203448880130c26)) (q (w 0x18ec404884d0fbe 0xb9c12886010c82 0x2b405082af010a 0x29c1368119001a) (w 0xabe1f387888233 0x1f5c3ed89150b69 0x6fe1a381be905b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910801930),(9,63),(13,824251651280019604),(14,7969898751338826875028),(18,4612122900030191558685),(27,8301967175609681649809),(28,9298253517065574342815),(31,4243165518152533000218),(47,7527064310176384426120),(50,12765583798204147130397),(51,5801462419665033234209012604674067),(52,83565098557457),(59,85768014127131),(60,10183021592041931055122),(61,55617266144289887205113992),(63,65289853396423623583121544),(64,1094496220117393614),(65,65289816399338940839149704),(68,101716906573991),(78,12765664862997775466522),(88,1094477526070411414),(93,16980377806),(95,9150638968851158327395),(97,7933045809333962793113),(98,121510666289355),(99,117581244339748101895807014),(102,14020088509751536091181),(110,136901614207129),(120,3320675157441081655306),(134,5973401625),(135,921139219441970303187357696050),(139,467996951341241270804879163528),(140,9187487457840507281559),(142,1602463880180344178788912194641942),(143,118210050646173),(145,8670987648569691291822),(146,68009641239055374371422353),(149,544757697290793403921059741836),(155,1098993770350174322),(156,1292581477406097430),(157,100065759387671),(158,1139513522008703144),(159,10551816850933027127318),(160,10551816850933027127310),(161,10551816850933027094542),(162,10551816850382935736334),(163,1414190210337841178),(164,842260552030011537),(169,86871888822305),(171,355810211233259542),(174,309514329630174494103362068497),(175,3579078225700070219851),(176,85771571437601),(177,123155504037921),(183,86440483710397902728937489),(190,12765664863547799822362),(191,972895731106177048),(193,222104838832168),(201,13208413748962376736809),(204,3763379014006881976359),(223,103367400792108542871592982),(240,2140029502325308669962),(243,102266326851750),(248,128655344132262),(249,9298240006267967193133),(256,128452353101016640017219596),(258,3039294),(259,130304208887976),(263,76171182140359338062487722),(264,9298240007368015610001),(265,8892389092256384262289),(268,3288653839),(275,96218677321873),(311,8966135553749580988598),(312,8929070911221921120426),(319,1819518574713471015),(323,1094495120403939478),(324,4280162597888548388914),(329,127558852731055),(331,12618117929806504124441),(335,1094443435035156509),(340,2072782),(341,842272098110210202),(342,1932092074401251350),(343,6936863890031168714235038484578314),(347,41210976806738123073608851340905463958),(358,2103172047373022330904),(365,71285652258539413023539938014699667470),(366,522480784197009458),(367,1139539913509134509),(368,4280162589091381624882),(369,3449203),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,1414162721943142426),(399,12618554794363924963350),(402,516155),(403,1974392),(404,10551947470165694996494),(408,14020520895449146466411),(411,220457719136328),(417,309519770386672096487546535967),(441,995413729243398294),(442,1094502817254269129),(445,1053955572166901857),(455,32039633624114613744893967),(461,86441110967258649601458198),(462,1053962723422486682),(468,1015920),(471,27505977261052074471448593),(473,123155503128607),(474,129207784546474),(475,517946396431958042),(476,2990435),(477,414381199000584218),(484,1504245711217672206),(486,14430101706),(492,309521584070549423609117614102),(495,2072696),(505,4132503064259890610248),(513,981897978128900186),(531,3431436710865887469578),(532,1010267275345448851108805279782),(535,133605831123122),(537,8634058098081557733406),(538,133605831155925),(540,37783396492986988307562525),(541,2515318406800869481697668424515616),(543,73752592536779443454320793),(548,1540279456911474758),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(552,1585320401323098144),(555,972895727079022663),(562,138546586230899),(567,471007626116393116615566973361070117437462),(570,1837521980254421017),(573,118761685901495),(577,1558296054712582170),(579,1013431426891849943),(580,1135030266030686301),(582,1121523315976560841),(585,123709622419609),(588,9150634522432981614804),(589,1558296054712647706),(595,1558296054712647754),(596,1558295504352788506),(597,279240771163570190),(598,436899747295903776),(600,96767761916049),(613,3984978655114472964138),(620,37480131907821365445066780),(622,1058469622188753101),(625,1139531116342493384),(627,3481963),(631,12987070831177367224352),(633,4612231017210124419128),(634,279253966913945622),(635,1094495120471548054),(636,2914833287466285522969),(637,1032515439619671655611281924127),(638,7140032177226189398194071995605024),(639,29319845736440270149992480),(640,11437526291494759424041),(641,131953543487662),(642,12765628834750780792858),(643,601694174053358496465805500447),(644,100949106358957323512569887),(645,26599578080272879938953242),(646,777500098112323837167787278395),(651,4464503913093844582425),(652,3383358),(653,481939041164967978),(682,37783396483989687744757812),(683,931005871429744064899861381174),(685,6288294709540321106910483858055195),(686,1121528813870399654),(689,127008090284215),(690,896344759624742151614636867626),(695,7708172341677700124820318760296474),(699,1040455772025577647),(700,1013430876128936089),(715,14020088496555383291949),(719,1139539913509396685),(721,544999332492329016),(722,1085495067303870637),(723,4612208498113751007292),(724,1080994218401956011),(737,104576326593708772664172570),(740,127008291586255),(742,3539006),(749,1974368),(750,1094498968896454834),(760,213858971279387),(762,1121529913046163637),(763,1139545412208287850),(766,136355885244595),(776,9298253512116429856951),(777,3440702),(779,3407934),(780,12765583798203610259485),(781,1089990971021189270),(782,1121523865061097589),(787,940872213068901052624216424520),(791,299606879753503323454850826265),(795,15503581354),(796,3506238),(804,26105495562),(805,1695911),(806,26373931018),(807,26642366474),(808,213308745809960),(809,34456525915544702910005266),(810,27179237386),(811,27447672842),(812,224853617901608),(813,3449143),(814,1400676665629884454),(815,3514655),(816,3547451),(817,3473470),(821,3350807),(822,3547417),(823,153518771299465282552003215374),(825,2176950012070290776091),(826,104581012674759272432328730),(827,3383583),(828,2170470394864720200476963125854239),(830,9150593984536695742522),(831,4427475311459307946008),(832,3547423),(837,3318049),(838,216057524879400),(839,218256548134952),(840,220455571390504),(841,3763379007409476485130),(842,3187043),(843,120409073901718),(844,3186983),(847,3350823),(848,17531343052985563827470346),(851,3187015),(853,3800308532600788828174),(854,3547439),(856,168778524885032),(857,2140065535520911015946),(859,168780672630856),(860,3088695),(861,3383643),(862,15772377295),(863,32438948806682),(864,3547447),(865,9298276032309361516649),(867,37781108826483329887191071),(868,32989308665882),(869,544759813427198308464242081834),(870,1751930493697449994),(871,13872496542762679066649),(873,846853145309220565352855535686),(874,10551929453568162258970),(875,1085496717980950733),(876,378344154972962826),(877,3285347),(878,222656742391880),(879,94905289007684416478355482),(880,62565305775826626180014102),(881,224306009833544),(882,396364600662482975),(885,12618009843415447429145),(887,3911061066183835009034),(888,12765628834200420999194),(889,3481935),(890,3514703),(891,6899906538517589876886),(892,3187027),(895,3383639),(896,7018293144695921571928420030791706),(897,859166961513258265664530341919),(899,3514711),(901,279240771163602966),(902,127008761372847),(903,15772278874),(904,1837521980254511180),(905,3514715),(906,224307956056143),(907,923349534779777160),(908,1824024375511933004),(910,13208904651218371756102),(911,12282224794),(912,3514721),(913,225331384312137681361747558431),(915,940939013525403965817992208413),(916,11585118278274758623261),(917,63145794036037720617211347521329856569),(920,10603716663),(921,3449191),(922,3416427),(923,396364600662540310),(928,9298240005718076661856),(929,481918149437308975),(930,75264598429064819509657769),(931,3383355),(932,436899196801892378),(933,36573880323514957748928556),(935,3800425643785434152982),(936,3481969),(937,1053945129088696474),(938,4612231017211466842174),(939,3416435),(940,1761487),(941,35063091916325800731099158),(944,7626493056676983223126425174900808),(946,4206118886174890352650),(948,102816082665626),(949,8264979067335235330075),(950,1058469622188712090),(952,14698537165),(953,86441553801710807428620317),(955,1080987069697179706),(956,32989308600346),(957,846849518089030855946956030024),(958,136351858475181),(959,563013732344234046),(960,4243233078742872473638),(961,522480785270915134),(962,34760417753075723381891134),(963,1012721393541556220450100592650),(964,846782120068758970748452913162),(965,4464634545523806371902),(968,1080977723512455265),(969,7600878270131204579382),(970,131956429406352),(974,2914864804417272725521),(975,9297807599670978142223),(980,963870386419859479),(984,8965964399368870363290),(985,10551785325185745502233),(990,108202698242195238399959087),(991,8486321992267675230262),(992,8523413694331284431046),(994,4612231017210392854588),(1006,500184299868538469886584078382),(1010,10551803352778528759833),(1019,3473467),(1020,86871619936289),(1021,4612194984015730008106),(1043,7505090787060779112545627602010162),(1046,911200040096166688525549699102),(1047,1117015867252736089),(1049,8855401009271242760281),(1050,7896134288640320413774),(1064,1032515441575152628765896966170),(1075,4243233078743140909098),(1076,2176963526717732093962),(1077,131951059410991),(1078,1117024662808625249),(1079,118211191816345),(1080,4280162597888548552766),(1081,11142342353119804121105),(1082,2941215),(1083,3449209),(1084,1094503917638443206),(1085,119311441690777),(1086,299607786669183913019509448718),(1087,13872496542763753201752),(1088,846853145309220564801958363154),(1089,279249568330498086),(1090,240188176272914178472988114975),(1091,9335147005211651268781),(1092,463901001410535438),(1093,7600842271569077338134),(1094,1058466873409683663),(1095,109412398870107956041179215),(1096,29319808824923427214450713),(1097,3481959),(1098,517946946456313882),(1099,13893189703),(1100,127008023109834),(1101,9150666051479267770566),(1102,1094495670428688586),(1103,15772278989),(1104,129205167055014),(1105,91277699689437103546294314),(1106,12618090910408166268998),(1107,1094478076094898346),(1108,12618523254323059023903),(1109,1695815),(1110,9664602209),(1111,1695945),(1112,1040440377856114857),(1113,11142315338119512449038),(1114,127558852591791),(1115,123705729663121),(1116,416),(1117,76171477315281164759933111),(1118,14020088512500382261301),(1119,4237642543515028428393852329292736487647207468),(1120,129205167055017),(1121,153519073715405641344901922830),(1122,10551974489564368805902),(1123,88521223381088),(1124,121504357154906),(1125,1044962122311065775),(1126,309521584070576447957808676896),(1127,2809918),(1128,3416379),(1129,1139531116141191322),(1130,3481903),(1131,6937123890990246386647276030976070),(1132,136351858401432),(1133,1099011915513651410),(1134,3449175),(1135,87971199066252),(1136,4464621029226359275576),(1137,12322780866295170981919),(1138,1013431426757615773),(1139,4612208498113751253054),(1140,1040432131183337622),(1141,9150593984536427307062),(1142,3416445),(1143,842273747780182166),(1144,213310893555784),(1145,468430992672538662),(1146,1062978718233223343),(1147,1094504467595583658),(1148,3416411),(1149,123155906756641),(1150,34760011924706101771681818),(1151,15503909071),(1152,2941271),(1153,1044962120432017583),(1154,127005875364010),(1155,15100354663),(1156,8634112177563386011744),(1158,13208413754460270542886),(1159,8633787858466026315806),(1161,569514684466311517818929283094),(1162,8855491084563197567006),(1163,8892371093802672767112),(1164,542264284430116438528821035030),(1165,1892559),(1166,1695819),(1167,968387730479431816),(1168,981863891188064346),(1169,12987070831177165439005),(1170,7969898772231695442056),(1171,544992735422562360),(1172,1695895),(1173,102816753819802),(1174,1135043461982617789),(1175,234211372563578890),(1176,3947837444795876573202),(1178,13208332681418425950255),(1179,91277847263391892178780174),(1180,13651153631026661179442),(1181,13892837530),(1182,36573843357957120254591001),(1183,990912328639144095),(1184,4612122915973915475997),(1185,131955220553745),(1186,851283145454321821),(1187,129205167063215),(1188,968387731217784982),(1189,1080987066475610142),(1190,102816753819818),(1191,12685009069),(1192,11745444009),(1193,186372858675272),(1194,14020088508102268911676),(1195,128658296430691),(1196,121510196502728),(1197,13556916321),(1198,123709890977992),(1199,1094495120404332698),(1200,136351656902713),(1201,1094477526070509718),(1202,1843320),(1203,972895730905194646),(1205,12765561280205473407007),(1206,85770296074299),(1207,968389380955103382),(1208,14430126247),(1211,8929278100436763000870),(1212,123709890486426),(1213,1843324),(1214,123703179255923),(1216,9664602191),(1217,16107307087),(1218,123709622509772),(1219,123703447691379),(1220,118211594543254),(1222,1695830),(1223,1094477526070542490),(1224,1094498968963555482),(1225,1013430326775750810),(1227,86441406115155582617075737),(1228,12766200861180406939674),(1229,26297235985448724523532298),(1230,3357586677029776121878),(1231,86441110967258649668608022),(1232,3948017612972844769342),(1233,4612122917624525439038),(1234,3357685767219580567570),(1235,986391685037965471),(1236,7505387856700126030729720984199195),(1237,13356005721448725102666),(1238,10551947470165694996502),(1239,3357699280217553043466),(1240,542278793642921171429886263318),(1242,7933050324479871901896),(1243,1040449725517127830),(1244,12765709902292852490266),(1246,1139539913509298381),(1247,87421443293329),(1248,1099011914909311159),(1249,120407261962397),(1250,1085494518957400233),(1251,2842686),(1252,8486430115495793778730),(1253,1932092624492609558),(1255,13356171447),(1256,12282306713),(1257,4612122917624927993888),(1259,129204025581643),(1260,94909975052706117683920943),(1261,1134992874514653275),(1262,12618036865013211848726),(1264,14497276114),(1265,1013430876934185105),(1266,23823794186),(1267,133603213639863),(1268,8929278094399113904282),(1269,931043344219167655751412547668),(1270,22750052362),(1271,13208413754460270772294),(1272,824256049930616982),(1273,86440483764441098257408014),(1274,8929264587446643253417),(1275,1121523315976364201),(1276,297140974715081602774772285492),(1277,133606435258599),(1278,15571149026),(1279,127008761307311),(1280,8966135536155247419546),(1281,3501628075049041801611621472905490085376638990),(1282,1121496923670519958),(1283,1612413468148555846),(1284,12617969311018801094687),(1285,8080516178031825715357),(1286,9298276039463033012434),(1287,11437373169657520209951),(1288,3431468238265322266634),(1289,8707921672962785788108),(1290,72846303851798961763590289),(1291,120960976576539),(1292,86441110967250403264249873),(1293,127008023134358),(1294,2351166),(1295,10738720792),(1296,3357699280217754394696),(1297,1094503917571063974),(1298,279240221072211982),(1299,3357663246472329019406),(1300,9298240006267967611082),(1301,76171292834334579537576138),(1302,9298240006267967471818),(1303,623994928667413969166757707983),(1304,27506272508047443628711954),(1305,198467486580808),(1306,477437642238214154),(1307,129207382008015),(1308,86441406115155032525709329),(1309,12282232991),(1310,37783101318056363772248104),(1311,3763487111394866905098),(1312,986399382491603098),(1313,118761684885527),(1314,12765709898993713274909),(1315,34457559077345613054541842),(1316,931039717331005828323848421448),(1317,1540340479873966102),(1318,118211191840921),(1319,14020088509751939129436),(1320,8929264583050610270409),(1321,1666456668710273139),(1322,9150404799259163901974),(1323,824258249557745814),(1324,127008761372855),(1325,76171477315286115515269330),(1326,1094504467595583690),(1327,972895730301067417),(1328,1139544311555645621),(1329,3121214),(1331,127008023134391),(1332,481917599077490714),(1333,114852565094406983399596124),(1334,76171182131347190670123219),(1335,127008761258150),(1336,391218372223005082049000497177),(1337,986391685037965469),(1338,86867525984283),(1339,127008090284182),(1340,1089973926376063130),(1341,8929282601297611768013),(1342,11437373169657520111647),(1344,120960977158219),(1346,1094477526137757862),(1347,139100906021032),(1348,121510733349021),(1349,127008090284191),(1350,118761685901471),(1351,65287787225962336526409864),(1353,1089973376687325334),(1354,1089998115900416159),(1355,12618090908207934595091),(1356,1085496717980852429),(1357,8929215044004330766538),(1359,65288746528717261354746001),(1361,87971601760283),(1362,8966176069101918019757),(1364,130306826453197),(1367,6494033124652764766344),(1368,9003105606939157643476),(1369,13892149319),(1370,87421711761553),(1371,13893156939),(1372,9150666051479267893455),(1373,1058470170803519662),(1375,127007486197961),(1376,1058472920723677391),(1377,14020088512500852293692),(1378,3173218325932796346439),(1379,10551929453568162258958),(1380,13208765035231608365154),(1381,36272091640008665385730100),(1382,127006881923177),(1383,7707625170669437038695704552898632),(1384,63140865398124028405534714427599429704),(1385,7707625170669437061222499319775321),(1386,1121529913046376658),(1387,1117015867454570701),(1388,86441553801713007995387935),(1389,129207314800733),(1390,15503843530),(1391,13355924648406880313355),(1392,127008761307319),(1393,133055538471123),(1394,9150666051479267909830),(1395,12618090910408166268950),(1398,123155906789409),(1400,74962367014719950362837190),(1401,1022419931562893483),(1402,14429708442),(1404,1080977172481187894),(1405,103916399558813),(1406,1013428126947156118),(1407,1080977172481572918),(1408,1080987069697146934),(1409,224854087557147),(1410,1058448728716075162),(1411,14020088505352482938909),(1412,14020088496554242416693),(1413,222657211785243),(1414,123709890822301),(1415,102816485294234),(1416,13651153631026661310546),(1417,1139531114798727325),(1419,1058449279075868826),(1420,1094503917571219660),(1421,10671562897),(1422,3911061066183835009039),(1423,13356097706),(1424,1044962122311000233),(1425,123707608785053),(1428,8670987648019868377263),(1429,1040428282691272873),(1430,94905289007702009469853725),(1432,8523382168583801094294),(1434,118761685827751),(1436,128654740144299),(1437,1094498968359354550),(1438,1094498968963571890),(1439,6125441223305713281891541409120274),(1440,1040432681274695830),(1441,14429716639),(1442,11409866798),(1444,1040449725651321031),(1445,31131758528153741401669642),(1446,111829918476942290041921591),(1447,129204025663563),(1449,418880949665808394),(1450,11437499272096421175334),(1451,76171182131347190535766170),(1452,76171182131347188388020378),(1453,101167352037535),(1454,133055739773139),(1455,11585118260682304167978),(1456,12282290222),(1457,13825351777),(1458,15034073201),(1459,927828394320977935),(1460,15033311311),(1461,11437499272096421175318),(1462,16106922063),(1463,118209782366383),(1464,16107962574),(1465,123155906691105),(1466,981897976048525402),(1467,1080987069696950302),(1470,1085496717980573866),(1472,1080977170870575134),(1473,113260301246479),(1474,20065697802),(1475,10738720921),(1477,133055739805907),(1478,213862662881379),(1479,2454453841690544221455374980022290),(1480,12282355882),(1481,96768433111086),(1483,132499272048727),(1484,9664471119),(1485,2072688),(1487,15034073105),(1488,15034073232),(1489,8633859946850014077069),(1490,16107962512),(1491,126458199138375),(1492,1094503917638443174),(1493,13825605729),(1494,842274846889312426),(1495,127008760971335),(1496,842274847224881318),(1497,123705729687702),(1499,1080983771161567322),(1500,842273747646120104),(1502,16107815009),(1503,74962256293718160435437736),(1504,16711942350),(1505,1843312),(1507,136901614297260),(1508,15101182096),(1509,16107307105),(1510,102815075917981),(1512,11208491167),(1513,124258908258418),(1514,2072672),(1515,1015904),(1518,11812593833),(1519,102816418234543),(1520,11812593815),(1521,132503232192687),(1522,13577348635934797389872),(1523,132503232192657),(1526,990912328639144093),(1527,1117024664621359272),(1528,13355929156955920621615),(1529,9298140884736309698590),(1530,1094503917571219657),(1531,1121523315976298665),(1532,8523413676186255278230),(1533,8966135553748842905754),(1534,2877899250978227609610),(1535,9150548930945954291766),(1537,13651540942794041221170),(1539,101167352111254),(1540,7895918098815776399390),(1541,132502896558225),(1542,15637799081),(1543,128657491878089),(1544,65288746582760457151651976),(1545,9298276039463032750258),(1546,1089973376687399062),(1549,13208386729564038815782),(1550,1135020365459718241),(1551,12282364079),(1552,13355924648408021327914),(1553,224308023345251),(1554,9298194954321929101383),(1555,725166961718075489),(1556,725166958765154332),(1557,13356577678601401155626),(1558,85768416796697),(1559,9150666051479267508390),(1560,1040432130981437511),(1562,8707921672960638042284),(1563,8486430102296889712670),(1564,101167352111263),(1566,91281500151065700165042214),(1568,123707340349585),(1569,9298212923639857995875),(1570,2039904),(1572,1974396),(1573,138544975421531),(1574,9150404784419448447030),(1575,13872496542763753201720),(1576,1099011914909573335),(1577,133605361385687),(1578,990912328102273181),(1579,132502896590993),(1582,842274297670369430),(1583,103367622207080622914215958),(1584,127558852731046),(1586,9298240006267967250602),(1587,120410617364555),(1588,1040432681274720431),(1589,65289853522512868277403784),(1591,13208891183300980121703),(1593,1094503917168582871),(1594,1139513522210095258),(1595,10671570977),(1596,8265123242997524987979),(1597,118211593576471),(1599,118761349890134),(1600,945838393240854617),(1601,8966176086146227331247),(1602,1085496717511073962),(1603,1135036313881682090),(1604,93694038682141518159069203),(1607,109412398870107956040917039),(1608,8855220876284485836940),(1609,1099011913835569335),(1610,9298140851200600817696),(1611,1824026575072108616),(1612,1837537373954220104),(1613,9298276039463032807607),(1614,222109000056931),(1615,1693419988130136137),(1616,1085494518957334697),(1617,9150666051479267631279),(1618,9150666051479267565734),(1619,1842038771873669164),(1620,100617260679191),(1621,1914089222441812010),(1622,3911169165217732329512),(1624,1085496716705767594),(1625,8276139231400080858977336694308914),(1626,1823983689688825871),(1627,1058448728715903022),(1628,129206173704365),(1629,153521491862174761384094679062),(1630,127005875372207),(1631,111829881547431942942285874),(1633,86441553765684210439553055),(1635,1630416871810228266),(1636,9298276025712023183453),(1637,11812519982),(1641,108202661326189092844003375),(1642,129205167054887),(1645,102816082665617),(1646,1135020364117450849),(1647,1135039061318140001),(1648,12765628834200420605963),(1652,127008761258153),(1653,12618469225971206258775),(1658,8043744286519219970071),(1660,623976789503702350425024282656),(1662,1837537373954220111),(1665,65289853400915678606860438),(1666,111829881506892948957519927),(1667,4243142995755611521034),(1668,119857237205085),(1669,1139531116342124698),(1670,16107962447),(1671,34457559077345613054541847),(1673,98967926169768),(1674,108203104088588605979025455),(1675,708177872841491411418101317646),(1676,15827720796441258975263),(1677,8855473044873370263623),(1678,8486186877131357364311),(1679,9298240005716868702286),(1680,940910601039015841510602686524),(1681,9298276039463033053394),(1682,9298140900131283918875),(1684,9150593986187239162008),(1685,83571004678233),(1687,14905478146905801613352),(1688,1134986279256989793),(1689,111225787635561995961163824),(1690,1053955570086527073),(1693,1040455771018895529),(1695,1085468127255675049),(1697,126458200178759),(1698,138548934877277),(1699,109412029908202684592807978),(1701,74962293209726506155507880),(1702,16979337295),(1703,128655344197807),(1705,15100797081),(1706,16980230241),(1708,1135039055814991951),(1711,14497275987),(1712,716158662750249039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567511,get4 s2567511 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567511 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46218fc31f1011 0x4c31c41198c86 0x20ce419884a906f 0x1f42420c9cb106d) (w 0x55c403484b97e6 0x298c4aa484d8f92 0x242e1ad880890c7 0x20d2488c1eb0b01)) (q (w 0xca2419c83307c2 0x13144424329943a 0x25a61c089aa9267 0x1cc609687311449) (w 0x11ac4b9c08f0899 0x70c141818a92eb 0x25fe11681e70576 0x112208cc1190571))) (q (q (w 0x11a440b498b87ea 0x54451d8b72932b 0x3c00689629367 0x272e40389bb87a2) (w 0x202a4e6c471124d 0x203c4048815197e 0xa2440a49d59022 0x8aa144c811101e)) (q (w 0x11a443f49df85fa 0x298e0d58a6e943b 0xaca532c46908a1 0xd1c4c541198232) (w 0x262e07c871e8567 0x2840d082d50561 0x68416b811894ff 0x2a466858aec9507)))) (q (q (q (w 0x1e3a539c32114e5 0x5563dd87c902aa 0x2df21d9c0af0765 0xcbc4cf4a9d83d2) (w 0x28561258a14933f 0x492451c32b1145 0xc944f9412582f2 0x293619c8a4c93e7)) (q (w 0x230a01bc17b006d 0xcbc33748c3865e 0x19be0098976865f 0x32ea4bbc3251339) (w 0xc94442499d865a 0x22460ad8890910b 0x472550c0131879 0x4b4538411d865a))) (q (q (w 0x235e22088d6865b 0x222a144c0130511 0x4c283488b8026 0xc961928a028a0f) (w 0xcb2195c32b0d55 0x4c52a415b82b6 0xade1bc82b6865b 0x12a192c0eb0649)) (q (w 0x113a025c3e107e2 0x53a355c3d10682 0x25c4ee4a038136 0x286e2088a1a93bb) (w 0x8f2066c30f0199 0x1f6a11ec68f0d5e 0x22c3f346af8f3e 0xb1c2d1479f8f56))))) (q (q (q (q (w 0x2c840e38b2a94ab 0x1bc607586f094e3 0x132a4f8c1bd13e1 0x20e440f88490e82) (w 0x1d9613b8764954f 0x2aae0a8812915d9 0x1fd2556c7210c71 0x202c403878f075e)) (q (w 0x20aa1d7c0130f92 0x3fc0934abd898a 0x2af655e881c95d3 0x28ea575c3470891) (w 0x2d7425e4aef82d6 0x231c3dd4af78976 0x203425f84cf0a3e 0x117c23887a5162b))) (q (q (w 0x15fc10385849643 0x11fc164862e840f 0x28c1b942c988ee 0x129c1fa83fd1012) (w 0xb241c083950f4a 0x161c2c985950afe 0x1d543c58c4f1022 0x12fc40b85e114d6)) (q (w 0x18fc28f86431032 0x1d9c40585330a5e 0x185c47c85190eea 0x1f221b9c0130b7a) (w 0x5dc58a848300ee 0x15fc3d2838102e2 0x164c2ca88110592 0x1de28785870b12)))) (q (q (q (w 0x1dc3aa84c90e55 0x14bc2f0878b189e 0x1d9c3a6880b0a66 0x185c47c85190eea) (w 0x152c1b980130b7a 0x7c203bc97b102e 0x1af449d80f90c96 0x11de494814c86e7)) (q (w 0x209223fc00f1141 0x25c3e945859a36 0x23c3d7462f8fd6 0x1ebe575844b0fd6) (w 0x17520b0c1611019 0x1e4c317492994da 0x30dc22584491412 0x5a44e147938892))) (q (q (w 0x29b667e845092f7 0x62a0f7c1ef114d 0x2aba58ac23f0486 0x96c21c4b25802a) (w 0x155e5ff85568873 0xf22593c9c70a09 0x322595c6630de6 0x19d2145c0cf0516)) (q (w 0x197c16d4675938e 0x271e0ed877885b7 0x203a597c3ab094d 0x350a599c81311c2) (w 0x1fc259bc34115e2 0x11c43d04b47812e 0x2b1429c47a18fb2 0x764022832a96a3)))))) (q (q (q (q (q (w 0x2d7604a8c88808b 0x2de61d283ad0ae1 0x2dee0dd81b30a75 0x30ba5bec64516e5) (w 0x121422c4b7f97f2 0x2fd43e04485881a 0x1ff23e0c52b06aa 0x1fb25c4c7ff0a46)) (q (w 0x192c11747bf8f7e 0x2e760ed88a2972b 0xa945daccd50fe9 0x4c34086c1135a) (w 0xecc4b080130b9a 0x1e943f0808b0a1e 0x2dac01380f09777 0x1b04462813f00ce))) (q (q (w 0x18343b786810cda 0x18f440c85e11246 0x143c1d9847d0026 0x2dac5da40678116) (w 0x22c00986c1054a 0x2ed635e8bbc81e3 0x202c078872500ce 0x25843f088171776)) (q (w 0x4c2e640678f4a 0x1041b7842681e3 0x231409f80b9016e 0xeac07886810cda) (w 0xecc23e801308a2 0x1f7c556808b0a1e 0x205c3d2801300ce 0xf22033c9610fc2)))) (q (q (q (w 0x16f453c40b78dea 0xdbe6a688188173 0x109e0098ba71655 0x20da336c6a503c5) (w 0x2ab60a08a798cbe 0x27ce2e6868113e5 0x62a595c013119d 0x4c4f94bbb85a2)) (q (w 0x2f162a58d1493e7 0xf94403835107a1 0x6545a243518f1e 0x14842be853b031a) (w 0xe0425383f5141a 0x18e438986631126 0xf2c6378a28979f 0x205c2a584bf179e))) (q (q (w 0x239a514c6631126 0x20441a78ab10bbe 0x201c51483d10a5a 0xf944078819097e) (w 0x4c3c78b0d06a2 0x13c432288130fc2 0x2dcc270880b09da 0x125c28f435182aa)) (q (w 0x150430a8ae489e3 0xa3e14781288a83 0x117c046807f0f49 0x18e43838449089e) (w 0x1af419f880b07fa 0x1fe40a8013113e 0x6443838a971261 0x204433788670c72))))) (q (q (q (q (w 0x2024009827500fe 0x16ea03fc80f102a 0x15c42a4858717ce 0x198c44984e70a72) (w 0x1f454741918a46 0x23406d87a50f76 0x229422784a908be 0xff431c87070e26)) (q (w 0x1af419f8a299016 0x1fc0c88811113e 0xf3c1c08c0b0fbe 0x4c40788151012) (w 0x1af41c08a2880ff 0x64640a8013079e 0x28162348a05102d 0x202444f8191067d))) (q (q (w 0xd041a98009001a 0x234086844c8323 0x205c15c82d90f4a 0x198c383889313de) (w 0x64440885230c72 0x34407807f1026 0xd7c1a9800f0012 0x202400983d10682)) (q (w 0xe04433407f902a 0x48c40881db079e 0xdcc07c87df0fea 0x23f2091c8150026) (w 0x14bc091880b1a12 0x20541a0835f101e 0x2c6c3d2846b01a6 0x5cc40683d11012)))) (q (q (q (w 0x29c51d8aef029e 0x2fea03fc07f0f92 0x1f24283880b0ee2 0x1f7c53480d3029e) (w 0x1fd42b681f10a5a 0xaec12883bf1396 0x18e45908d188247 0x206440b89270f92)) (q (w 0x190c48388b71016 0x48c40883990c7e 0xd4c00682b9057a 0x4c1e783d10702) (w 0x203c1df89cb0fea 0x192c404880d1236 0x34c1288a688247 0x646053814f0576))) (q (q (w 0x23f63e48aef0f75 0x3f41cc840f09c5 0x29c5778039029e 0x2cca271c3bf1396) (w 0xb644dc88171892 0x18e43d28713140a 0x202c3e480eb1122 0x272c3fa86bd09c6)) (q (w 0x246c1a983cf0702 0xae415e83bf0026 0x48c1e8800d001e 0x29a2271c07f1012) (w 0x7c44c887df01a6 0x138c408852d073e 0xefc4e587f5067a 0xaec12883cf1236))))))) (q (q (q (q (q (q (w 0x1fc1e8800d001e 0x141c30c88fc89c7 0x202c31c87df0e26 0xe541c9881103e2) (w 0x3415d84e3067e 0xf441c08353001e 0x272c3fa8123079e 0x1fe1df801300fe)) (q (w 0x48e1fe80eb0951 0x1f221a9cd4f0fbd 0x198c46a88730322 0x138e40881db0026) (w 0x21405080690955 0x29a4186867280d3 0x18f412888190e86 0x8dc03482330576))) (q (q (w 0x6443e4803b1166 0x198c46a84e31026 0x192c40880130fea 0x1f220c8c3530f1e) (w 0x8ce06980eb0e3e 0x206440a85f70c69 0x8de25489b907fa 0x1c6c27783f10751)) (q (w 0x203423582370d76 0x44c0b681150f4a 0x53c0a880fd02d2 0x15b43c780a71476) (w 0x69c117857b0702 0x1fd41cc880b0466 0xac41688d12822b 0x1e9412880a114fe)))) (q (q (q (w 0x1a043308a3905ee 0x4543e485cd03a2 0x4c1cc880b0466 0x8bc11687f50f1e) (w 0x4561e78191034e 0x16d459086210f15 0x241c24188171032 0x20341c086430c7e)) (q (w 0x4c40783f1079e 0x1fd440582330f1e 0x288a11bc81310d6 0x8de11b81ad06be) (w 0xff417bc91d0951 0x1c4c11b881506a7 0x4c28c86390e9a 0x8de3fa880b0466))) (q (q (w 0x4c31c871305ed 0x20541fe87f50466 0x1f24234815c8467 0x191401c8817101a) (w 0x8cc31e86411892 0x1f7c3fa878f046e 0x64408a86bd1016 0x1dc22f88a48073)) (q (w 0xf4440683410c86 0x203c3c7880b07e2 0x204c00986390e0e 0xefc4e588151012) (w 0x13341b583f280ef 0x206425388a51346 0xf4431e83810682 0x1c4c38383fd079e))))) (q (q (q (q (w 0x16b41df80130c72 0x22bc54c833f0832 0x205448d852f00ee 0x1fc01c83bf1396) (w 0x1de35e880b1012 0x3e40aa816f0f91 0x4563c780d301ee 0x11445a585e71191)) (q (w 0x12ac22384450f02 0x12fc20085190e36 0x26cc270815482bb 0x127400987c902ba) (w 0x12e438f87c90076 0x219c1fa81d503ba 0x9441c085cb0512 0x1e3c08a875315ee))) (q (q (w 0x185c3ab88370cbe 0x14c4570880f0a46 0x4c3ef89cb102a 0xefc404807f0072) (w 0x2f5a08ac0771022 0xfc3dd8d09099e 0x1f2438f80d301e6 0x202440580130076)) (q (w 0x5761df89cb102a 0xff438f80d305ed 0xefc4e588151016 0x1c4049814482df) (w 0x5bc3e48ce10d66 0xff43c1827b02ba 0x148c08a89d51016 0x1c4c3ab8ae1101e)))) (q (q (q (w 0x14c441b86170cbe 0x4c3ef89cb102a 0xb9c3c78295077e 0x2044404807f0072) (w 0x225c227411580ee 0xe3438386b300da 0x203c43386390702 0x4c40a853115c2)) (q (w 0x20441738809052a 0xefc4e5827b1016 0x5760d3822f03a2 0x14c4570820513a9) (w 0x576009815d1376 0x14c45708871101d 0x5744088013102a 0x202c4dd881507fa))) (q (q (w 0xb445d8415d9012 0x3451c82b10f4a 0x2bdc1e980d305fe 0x219c31c83810cbe) (w 0x20542988ae1101e 0x5741b989cb0f92 0x4540d3822f03a2 0x1e3c01c80771022)) (q (w 0xefc009880900fe 0x4562c488568073 0x2ee20aec42b0191 0x5be15c82bb0396) (w 0x112a0c8c03700c5 0x1d6401c42058e0e 0x1ee168807a8467 0x26220aec43102b9)))))) (q (q (q (q (q (w 0x9b42ee4237815a 0xe3620e840685ef 0x69c0f282410451 0x25745c584588453) (w 0x54c245851f014a 0x2021d4caed02a2 0x25744ac83a9079e 0x122c05284590a3e)) (q (w 0xea6576815102a6 0x10b41d483770105 0x2bf4245851f08b2 0x54c5768151014a) (w 0x64600a8190814b 0xdde052807f02a9 0x150a1d4c9e11011 0xfce0d5822d0b72))) (q (q (w 0x3292216cd2313c1 0x6b45bf44478356 0x141e009866289c7 0x7361be81cd0ad5) (w 0xdf622f84690751 0xea60d386f7029d 0xf422a1c0a11829 0x83c2c045f79216)) (q (w 0x228c65a8c9c841f 0x149a30cc1db1166 0x60c34a8cb50656 0x186411a82390ca2) (w 0x26b230cc1db191e 0x8441de46218116 0x179429287828423 0xe1c32a89a50e5a)))) (q (q (q (w 0x347442343bd8712 0x341d48a948ce7 0xa0c68943a98aee 0x89461c82bb13e2) (w 0x2124593881e8def 0x224619088a690e3 0x23f60f58c65128d 0x248a485c0a70575)) (q (w 0x139c663492388d2 0x22c4cf49598cc6 0x26ce5258544935b 0x394385806f0951) (w 0x11324ddc6390e26 0x22824f7c34708d2 0xb1c1524a058016 0x25ce23889729453))) (q (q (w 0x11ba51cc2d90569 0x23a2237c3ff0126 0x192c1164a4b8506 0x71c0de85448c97) (w 0x29fe0d588a0837b 0x205a547c1a91141 0x20242a48bc7139a 0x2dbc0f385450f4a)) (q (w 0x31a415e800d0142 0x2a3c0d4801311d2 0x2736009892683cf 0x91c3c7803d00d1) (w 0x7fc32840698026 0x19842f885b505e2 0x1d1c2e686bf0e9a 0x273416580691026))))) (q (q (q (q (w 0x8c42a281d10a92 0x2f840068b91100e 0x9cc549807704ea 0x9443fa81a90026) (w 0x1f22034ca8f03ce 0x1a65478069152a 0x16d417886230b8d 0x1d3433087571966)) (q (w 0x1d1c2e686171606 0x7442a485210d7e 0x2e443e485450a8e 0x204c1188c39001a) (w 0x9d41698641197a 0x1a440b82731526 0x15b40d485330026 0x20540f382510fea))) (q (q (w 0x1a6404810d151e 0x2a3c03485430f49 0x83447b40698fbe 0x32f40e38d130316) (w 0x79c0d48ba904d2 0x6a40568a9280ef 0x1dc0348077151e 0x6a40f840698fbe)) (q (w 0x2f8203bc7df00d2 0x7945dc816f1a76 0x14c446581a900ee 0x23a203bc7df00d2) (w 0x14c42bb8077001a 0x1f7c48287df00d2 0x5be618844c80ef 0x31a465e826917c5)))) (q (q (q (w 0x70c4e7890283cf 0x2414101824f038e 0x7fe3ef81a9045a 0x1f2440483f510f9) (w 0x7c40538b6f1926 0xb4447488170f4a 0x62c1348641051a 0x80c0ff81e7048a)) (q (w 0x6a40098905045a 0x1e3c03b80690fbe 0xf601e880683cf 0x258c05387c90072) (w 0x70c5dd41ff83e2 0x1dc03481fe84e7 0x1f7c0d481e70f1e 0x1f241ad803c80d3))) (q (q (w 0x27c40e380ab1206 0x2dba01ec1a9045a 0xf40c581c784d2 0x2414116820300d2) (w 0x1f7c0d4878f03ce 0x71c03b403d80ee 0x1f7c11f82430316 0x1c1c0b74069807a)) (q (w 0x20242388639124e 0xb4c3d2881700d2 0x31a404282bd04e6 0x90c0c5826911d2) (w 0x1dc3ef8013047e 0x1f7c0d4822d007a 0x20dc38389b2807b 0x2b4404406988e2)))))))) (q (q (q (q (q (q (q (w 0x2140e5806902df 0x1a640b81a30f4a 0x4c40580eb1449 0x138450b41c78fea) (w 0xecc0a981450896 0x20dc255865f0e0e 0x4c0b78471038e 0x2a1440b87a5010a)) (q (w 0x5be3e481a300d2 0xec3c780ad00fd 0xf43e4816f1706 0x29a4081874280ff) (w 0x1a45ad807e82df 0x1fec40940698346 0x18ec40c85210c82 0x27dc295881103b6))) (q (q (w 0x61403487450fea 0x11c44204069807a 0x71e07087ba80ff 0xc120f3c3811351) (w 0xe040e884bb0662 0x7fe2c489ab0ae6 0x80e08281031585 0x143211fc0130f15)) (q (w 0x1f12139c8150822 0x17842d342cb8622 0xece20b89e08663 0x1b22286c523111d) (w 0x1b5c58c45438622 0x128416e45778a56 0x178412d87c5112a 0x1d1651188148943)))) (q (q (q (w 0x21f626084c311e1 0x1862363c1db0d8d 0x139c12d825304b2 0x173433186c70d5a) (w 0x173659e881484a7 0x96c1db8a1705b9 0x232e58c8c528c33 0x210a27dc4fb1029)) (q (w 0x113c1fe87ab08e2 0x23743c448e9889a 0x22c3d247898d52 0x241626f84b89207) (w 0x2572493c86905e1 0x8121bac08106ea 0x25c411749a987ea 0x273e1b286dc9367))) (q (q (w 0x7ac58788c10555 0x204419888128557 0x28c27b49f79032 0x122c14f880b1447) (w 0x2bb40a9863f1032 0x12bc2ec4a258f76 0x161c2ef88110b06 0x12fc583862b12aa)) (q (w 0x169c40844af8622 0x13762ec84dd0bbe 0x2cdc01e89c71021 0x28243f083771a86) (w 0x124c26e83f50892 0x2894404845f092e 0x944009861311ba 0xc443e480d90d92))))) (q (q (q (q (w 0x1eec0a9863f1032 0x147a1bbcaed1026 0x1dd40a88377095e 0x1b2412880130a32) (w 0x2064188877903a2 0x1eec3e480d90c7e 0x2bb43218aed1026 0xddc14f880a86ef)) (q (w 0x1eec576863f1032 0x2bb21bbcaed0c8a 0x12fc2bc44978c8a 0x205c4fb8ac314f6) (w 0x1c9c052880b0c86 0x1dd446888f90fc2 0x125c28c8617112a 0x3640a88013102a))) (q (q (w 0x18fc40c83110f92 0xddc3dd8aed02a6 0xdde3218aec814b 0x34224bc3c30905) (w 0x3460e6856b0396 0x1cc41b2802b135d 0x324c3f080970dca 0x18220e5c3f50bbe)) (q (w 0xfdc0e5877f0aaa 0x23e4241861310ee 0x28c22c41cb8c2e 0x72c404848b095f) (w 0xc4c05287f502a6 0x23e452283f50206 0x20643dd80130c2e 0x120c1d28aed0c7e)))) (q (q (q (w 0x40c009861711f2 0x64440341cb8f76 0x258a26ec15107ae 0x282404287e1035a) (w 0xf0c403456b8896 0x25c0c889ab028a 0x236c3f085211022 0x5442ef8c930baa)) (q (w 0x296a512c3f50206 0x182440885550832 0xfd451288e70efe 0x237443b88170ad6) (w 0x197c33184e70c26 0x15ae40c83130c72 0xb340c189cf0dc9 0x17a43118be5036e))) (q (q (w 0x203a311c78b11c2 0x205c05786230ad6 0xc5418985190e9a 0x122c51143159032) (w 0x202c26e83151012 0x54c0aa80130396 0x2bb431f8377102e 0x1eec40980a50fea)) (q (w 0x94450787e08397 0x181429085d71382 0x162447385730bbe 0x198c27386130cb6) (w 0x25c4b187e0862b 0x2a840a2818d010a 0x7ac3ef86bd1706 0x23540e883151022)))))) (q (q (q (q (q (w 0x4c31c865f0cc6 0x1cac1628a3c89bb 0x1f8450786070c0a 0x15ae18088a704a2) (w 0x2024236846309ba 0x18fc40c81531446 0x196c05287f515da 0x14643ba874d0c26)) (q (w 0x15aa26ec45f0026 0xf3c5c1456b88da 0xc5440881eb0fbe 0x11140a2856b03a2) (w 0x1dd43a686130cb6 0x4c31c865f0a32 0x12bc40443158836 0x120c1fa8381062a))) (q (q (w 0x117c26e880b148a 0xc2c18981030396 0x20641bb881702a6 0x2943fa8aed0c7e) (w 0x1eec409861711f2 0x357c52241038026 0x54c2458a231016 0x4c3dd861711f2)) (q (w 0x72e576863f1032 0x7443ef81911391 0x9b446d858311ea 0x120c42883f50702) (w 0xc5647c80db148a 0x17544078d43140d 0x214041444591b6 0x2bac227801508be)))) (q (q (q (w 0x20240a8880f1a86 0xe5c2bc44af900e 0x12bc2958a5d1252 0x1af422283f5081e) (w 0x15540e583151016 0x17a42f588110b0e 0x18ac4aa862d0bbe 0x54c0aa81510206)) (q (w 0x18fc40c8377102e 0x185c05287f515da 0x1dd4309873311ba 0x4c3dd88130a32) (w 0x258c0d68ba68207 0x112c3f080851396 0x147c22f8a090892 0x5441fa84111012))) (q (q (w 0x147c38b84928397 0x202c0e584b5002a 0x237408184bf099e 0x5540a880130c26) (w 0x2bb431f881902a6 0x1f243dd80a50fea 0x2ab2081caed0c8a 0x2943fa41cb808e)) (q (w 0x82c104812a814b 0xff42f087828417 0x13342c9877e862b 0x3a41c484a886ef) (w 0x1126072846e888b 0x236a237c71d1025 0x125a257ca5b0bf6 0x23dc40a44dd8e26))))) (q (q (q (q (w 0x104620888148aab 0x2052134c2691029 0x17e440a426b84d6 0x175e2eb88148ad7) (w 0x20522eac5d51029 0x14ac40a45d98bb2 0x14c62de85308a57 0x20522e7c5cf1029)) (q (w 0x16f420b45d38ba6 0x10362068814882f 0x1052207c40f1029 0x174440a44158b7a) (w 0x9b613688148ba3 0x20522f9c5f31029 0x16f429745f992be 0x17ee4c888148a5f))) (q (q (w 0x2052302ca0d1029 0x296c40a460792c6 0x188e43c88148c2f 0x2052217c42f1029) (w 0x16f4528462b94ba 0x1cae2de8a9a8e3b 0x29ea3c5c9e71029 0x2bc440a48518b7a)) (q (w 0x10d621a881490f3 0x205247ac5bd145d 0x16f4549426f84de 0x24a6515881491ef) (w 0x20522fac5f51029 0x304c40a48bb9176 0x257e4fd881492ab 0x20524b1cc531029)))) (q (q (q (w 0x229c40a499198a2 0x270659d8814914f 0x20524e7cc831029 0x2a9440a49e79402) (w 0x13de27b881493f7 0x2052143c2871029 0x184440a4a0194c2 0x17762ee88148c23)) (q (w 0x205246dc8db1029 0x16f43374a0798e6 0x186e2de861a8cdf 0x205215bc5bd056d) (w 0x16f44fa4a0d9936 0x206040881493eb 0x205244ec89d1029 0x221c40a47b18f62))) (q (q (w 0xa7e14f8814910f 0x27a24c7c98f1029 0x16f413849e98b7a 0x288e5d4881484e3) (w 0x27524e5c9cb1029 0x16f441349d58b7a 0xa262de8288904f 0x2b8a058c0b11029)) (q (w 0x286c40a4a258b7a 0x28ae56a88149437 0x19d2517c5bd15ed 0x7bc40a46758b7a) (w 0x28f659b881483df 0x2052448c8911029 0x2c6440a47c18f82 0x29462de8c14948b))))))) (q (q (q (q (q (q (w 0x20521d4c5bd0751 0x10b440a4485890a 0xd461a88814885b 0x1da17bc2f71029) (w 0x1a440a40778b7a 0xece2de83b280d3 0x20522bbc5771029 0xdd440a45bd9196)) (q (w 0x40e081881486eb 0xeea257c4af1029 0x117c5db845907ea 0x247c40acaa7095a) (w 0x4c0a8824f00b2 0x252440a48cb83a2 0x22840e881e51196 0x544069822f045a))) (q (q (w 0x122432080a9029a 0x18ec0098643023e 0x20e240acaf501f2 0x544465c4ad0776) (w 0x25c422f83f50026 0x122440a800f166a 0x34c08f863b0c86 0x2a40a68af501f2)) (q (w 0x794500818a902b 0x247e4a3822b0a5a 0x34c1fa80131195 0x53428e845f02a2) (w 0x2bd407c89710152 0x18d2465c00f166a 0x9ac2fe818b041a 0x247c112813d05f6)))) (q (q (q (w 0x289446584bf0912 0x67459a89710a3a 0x3e408f81ab001e 0x2054054814d15ea) (w 0x836684880c827b 0x12b41dd83f506f9 0x834406880b102e 0x2662106c01301a6)) (q (w 0x83428e845907ea 0x22843ac86390e26 0x47c40a8013027a 0x54457a80f901a6) (w 0x201a08fc0a9029a 0x4f6407880b1a8e 0x2c9a106cd090a09 0xe72112c013099e))) (q (q (w 0x15bc17a42fb8822 0xbd607084cf0622 0x6f406080590045 0x8b4008854506f2) (w 0x6ac1b08a8b029a 0x148c65540118152 0x208441180238cc6 0x11a442140598026)) (q (w 0x132c3f140c19072 0x152c60d43798fda 0x1f8412d828886fb 0x204468a87e08a3b) (w 0x96c534456f901e 0x386070803e8bfb 0xb2a331c3391a51 0x10ac395481589ae))))) (q (q (q (q (w 0x5c44b0442b896a 0x233e4678ae69197 0x8458680bd0a3d 0x2c3401a8578817b) (w 0x9442ec491f8042 0x25261fa85d4928f 0x24a252dc4e11501 0xe5c62a4a5d8702)) (q (w 0x29ee29588fc94c3 0x8aa540c03b1111 0x71c4054a8583ca 0x2a2e0cb82a0838f) (w 0x22ca124c249155d 0x30b44064a8f80a6 0x2a5631f8a938f4a 0x50a482c9051521))) (q (q (w 0x4c09f41398272 0x251e2ef8946827f 0x14e2548c73d1491 0x1dea1a2c36d068a) (w 0x3134548436d87fa 0xdb254dc7f1192e 0x21f21b6c87d0d4e 0x3bc1db4aa18c92)) (q (w 0x2ab641984ac954b 0x211442182c709e5 0xb72558c08f119e 0x233c2f084f30532) (w 0x1eac3db87b507fa 0x228429847a38f46 0x12245568aa68f57 0xff4375880c954f)))) (q (q (q (w 0xff43754aad9016 0x2b8e664884e95ab 0x18f453f8531088d 0x18e2573c7df0c76) (w 0x14c44ff42ad855a 0x2c144f44af194fe 0x1f14267880b01f2 0x2bde40c88170f76)) (q (w 0x2bda17ec2fd0c6d 0x4c1858319050a 0x32845d2428595e2 0x5ac0c588c10a62) (w 0x52c14283231646 0x27dc40b428585fa 0x27de64f8a4885fb 0xee629283b90b31))) (q (q (w 0x23a22cccbaf0e6d 0x13d412889a7175e 0x23744b0859917fe 0x4c04d88090c26) (w 0x19d22ccca7f0a62 0x19d60a780d301f2 0x202433a80850b31 0xa140d58a7f0026)) (q (w 0x2a9a142cae715e2 0x22dc0a78a9301f2 0x93c00689bf0292 0x8b42ae854703a2) (w 0x2fdc0098af1045e 0xa1453f81ab0a62 0x1eac1d4414995ce 0x5263ef81490352)))))) (q (q (q (q (q (w 0x5f21d4c96d1031 0x189416e455d899e 0x96c1fe8895007e 0x18962c480228b33) (w 0x147a33ac4e117d9 0x2b4528473789c2 0x8ee11d8a808f57 0x1aae30988dd0d55)) (q (w 0xfd44b6c0130559 0xd040428809134f 0x1fd2229c3d108a6 0x1fc40b43a98752) (w 0x4c355407f8f4a 0x294622984548d57 0x4c3d18ab10fc1 0xcf41cb872a8f47))) (q (q (w 0x28a60478a2894ff 0x175a540c00b029d 0x1022553c5730a42 0xab420d807313da) (w 0x1c2c01383470e9e 0x288424144098956 0x1c4c28983db0776 0x1b5c2de45138c72)) (q (w 0x6943a245bd8a56 0xb7c538818a834b 0x14ac53d81eb1402 0x29ee122822c94e3) (w 0x2902573c52b1945 0x2a0c0c54af1957e 0x2bde20986169507 0x150443c8b350676)))) (q (q (q (w 0x1d1429586450c86 0x3c6174b058c7e 0x16ae29585ab030a 0x2c141da85550c8a) (w 0xed631f86430a56 0x190c30b83610825 0x284a2aac63f160a 0x14ac2aa833d06be)) (q (w 0x19144944a13960a 0x284c2bd863f067a 0x5021dac555076a 0x29ea2aac04301d2) (w 0x25143d8419f833e 0x24a64dc85da8af7 0x15b400989570a35 0x284e31d8818928b))) (q (q (w 0x93253dc63f16e1 0x3242582c0610412 0xd410a8b05030a 0x182582c64502f2) (w 0x1914582812b0a06 0xd419e821502f2 0x1f2c3d0874e8257 0x2d9c32f81451012)) (q (w 0x2b440780390c72 0x14ac303805b010a 0xb540e181c90fbe 0x62c5d688bb0342) (w 0x16e009878b1506 0xb5429680690c0d 0x62c02d88bb0342 0xc6418e878b1506))))) (q (q (q (q (w 0x229c44881130236 0x172a02dc0f301a6 0x1512034c53908ae 0x29dc00589b50abe) (w 0xcfa089c9e106c2 0xe642fc411b949a 0xcf6508844a8393 0xa9c53e80270ec9)) (q (w 0x1a0436086d5158e 0x1e3c0ac87c888af 0xf1422641598f4a 0x17e667c87e88a07) (w 0xd041ad86e51011 0x1e8607a899286b7 0x20344058c4b09fd 0x1c5c0a68b7289ff))) (q (q (w 0x18ac1c084ff02a2 0x18f41da88790b36 0xfd4208861510f2 0x188c3a2845d000e) (w 0xd843e0845f148a 0x174c22e44ff94ee 0x150653b83610a82 0x119c01380e5147d)) (q (w 0x233c255870b055a 0xd9c30442ad87fa 0x236a29cc5510a72 0x13f2257c4af0ad6) (w 0x177c2eb455182d2 0x9c5a9456b84a2 0x269451384a70952 0x4c1fe846d08c6)))) (q (q (q (w 0x185633988308b37 0x2332315c01311e5 0x21f2339c4d70622 0xf6c2aa87c18d9a) (w 0x4c31c84ad0cbe 0x20c60bb851e8c73 0x21e636a80d30555 0x13fc00583610e89)) (q (w 0x229e00989a29123 0x283c153865504fd 0x113a45dc013012e 0x113e0098781053a) (w 0x1462466c52310b1 0x4c25645198026 0xfe009803e895b 0x23ce00981951451))) (q (q (w 0xdc031891f00c1 0x18e00985a2806f 0x87a110c0130441 0x4c10e421f8026) (w 0x88e0098222843b 0x5020a1c0130285 0x4c0a241418026 0xa8e00982a2828b)) (q (w 0xa82152c0130549 0x4c15342a18026 0x12ae00984aa854f 0x13ca2d1c013132d) (w 0x4c4e944f38026 0x13d600984f4923f 0x1c8a28bc0130a2d 0x4c30947238026))))))))) (q (q (q (q (q (q (q (q (w 0x264e00989a08c27 0x1c2a3c3c0130f0d 0x4c50c470b8026 0x1e160098784932f) (w 0x1e0a3c0c0130f01 0x4c49e47838026 0x1dfe009877e927b 0x1f124d0c013167d)) (q (w 0x4c43347c58026 0x220e009888290cf 0x1e723a4c0130e91 0x4c21d479d8026) (w 0x238600988e08877 0x2502473c01311cd 0x4c64a49418026 0xeee00983ba9347))) (q (q (w 0x1d3a3aac0130ea9 0x4c1a1474f8026 0x169e00985a68687 0x132a28dc0130a35) (w 0x4c48c44cb8026 0x24ce00989329233 0x295216ec01305b9 0x4c5ae49b58026)) (q (w 0xca6009832893a7 0x21c216dc01305b5 0x4c1de48718026 0x25660098958877b) (w 0x94a4ddc0131375 0x4c25042538026 0xdde00983768943 0x18620e5c0130395)))) (q (q (q (w 0x4c18a46198026 0x11260098448862b 0x2052198c0130661 0x4c31248158026) (w 0xb2e00982ca8c4b 0xe6a467c013119d 0x4c070439b8026 0x218e009886281c3)) (q (w 0x24da011c0130045 0x4c1bc49378026 0xbf600982fc86f3 0x2ac250cc0131515) (w 0x4c2cc4a278026 0x4e600981388b33 0x1022514c0131451 0x4c28944098026))) (q (q (w 0x155600985548a27 0x17e222bc01308ad 0x4c17045f98026 0x4e00982ac85c3) (w 0x50202dc05b131d 0x251c27a42ad8786 0x624105494780c6 0x295658a8bde8417)) (q (w 0xa121a8c12d06a1 0x27cc3dd4285823e 0x15a42d249f38fea 0x1fd444a87e08b4b) (w 0x2a0e12e82a694ef 0x12e2545c0430cad 0x5438b4ab18822 0x15c40fd81e08e2f))))) (q (q (q (q (w 0x1f7a582c3871842 0x32e42d24b1983e2 0x22640f68641030a 0x7b61ca83391962) (w 0x13d441b85c10409 0x816163808f136a 0x220c3a685350b69 0x11c447043398a32)) (q (w 0x17061cd87de8b4b 0x228415c81a712fd 0x4343a74899834e 0x201c01e880f0f4a) (w 0x21410a88090072 0x226644c80ad0142 0x117c4bfcb2b0895 0x2bac2ef89489643))) (q (q (w 0xe2c56f494990fe 0xc3c0a3862c8717 0x2c8e29589c095bf 0x2dcc3fc81510961) (w 0x1b0407844b18a1e 0x2c9e39084fc8ff3 0xa9a599c4bf007d 0x16242654b37810a)) (q (w 0x2cf606981409677 0x2de1a380b7106d 0x2d0229ac5350b8d 0xf6c3e04a4b9496) (w 0x1b623e0c65f0aaa 0xe9401583fb08f2 0x5044b5806508a2 0x131c32f87130e42)))) (q (q (q (w 0x2d2e1f6887c967f 0x19525a9c0e50cad 0x3ac3fa4087810e 0x13143aa4b5b9016) (w 0x18e423988f096bb 0x20dc32f85550d9a 0x28c00a828a96cf 0x2e2e03e833e96ff)) (q (w 0x26d2258c2470961 0xa0c2ec49b58bc2 0x26d44024283851a 0x764434428d9006) (w 0x1984179877903a6 0x10e43dd486981e2 0x1b9e32686e68873 0x20e0418c6b08b1))) (q (q (w 0x26d62798c7b16d5 0x2e4612887f90541 0x171a5d2c0850549 0x725d3c501195a) (w 0x13da00ec48f0146 0x2aa443d4ba990f6 0x532554c4f70822 0x2c625d6c0a902a2)) (q (w 0x261450381590256 0x2fb44b889630916 0x4ae2088bad0206 0x23ec5b9871710f5) (w 0x2eb40a8889d0256 0x123c47d412b92c6 0x258c09588e51512 0x2a22095cbad0206)))))) (q (q (q (q (q (w 0x2eb447d8aed149a 0xd5c0518afc8e2f 0x1c5c270895d02a6 0xd402e4717975a) (w 0x2f1e0ac89851763 0x1c5c28f848b02a6 0x4925e7cbad02a2 0xa32092c035051e)) (q (w 0x1447b87e1076e 0x74409280d301ee 0x82c126818b045e 0x2f3c00b800700c2) (w 0x26140a98159006a 0x117c24587a50902 0x18fc32286430a3e 0x1c5c0958bad02a2))) (q (q (w 0x5445d8887a800b 0x4ae5b9801515da 0xa365d6800511f6 0xcfc0c583571249) (w 0x174019c0350066 0x2dfc06480cf00fa 0x2dcc0518015051a 0x54400288fb15da)) (q (w 0x54446f4005975a 0x147c5268b0c851b 0x2eb40a8828d16e6 0x2c3400c805c851b) (w 0xa3447d81590a3e 0xdd202ecbad02a2 0x641bf87590766 0x147c2768b0d06ae)))) (q (q (q (w 0x2eb40a888fb02b2 0x48400e4019800a 0xca00ec51f161a 0x2dfc06780c900fa) (w 0x28c00e8b73002a 0x2eb40a8805d0032 0x28c00a80828033 0x54400c815302aa)) (q (w 0x122c0954019975a 0x6200ecbad0032 0x54c0a888fb178e 0x842019cbad003a) (w 0x49407f88a10742 0x184105824d0316 0x1d640198017000e 0x261447280350c8a))) (q (q (w 0x54c0ac863f0902 0x1400c801d11f6 0x344a002cbad02a2 0x5e116822f0386) (w 0x225200cc9051031 0xb2c40c401d8752 0xce3fa87bb102e 0x25aa02ecc570fbd)) (q (w 0x2d7440640c9923a 0x4862f0860881ff 0x1f7a092c6411779 0x91c3ef412b962a) (w 0x82e25f87c48387 0x104a108c16b1685 0x8b6002815102ba 0xeea117c4530299))))) (q (q (q (q (w 0xe42123c70b1486 0x2d9a126c64f0dda 0xcda146c97707aa 0x19fc362830f0b2e) (w 0x9f4584428f859e 0x11843ad428f851e 0xd2a167c3f90bca 0x246219bc8f10d4e)) (q (w 0x944153434b81a6 0xdd6208842c86af 0x146a1bfc0e50e15 0xa9a1c8c02d005e) (w 0x6cc10e43b384b6 0x9043ef4413836e 0x7960f287de8903 0x1852114c2290fbd))) (q (q (w 0x1da43ef44ed868e 0x185646087de8b2f 0x1f22362c03f1015 0x1f7a033c80d00ce) (w 0x21e43ef4447888e 0x20dc4d489468ddb 0x12ac38385028e2f 0xaac3ef4503906e)) (q (w 0x15ec18e87b08557 0x195c61183448af7 0x29c43ef43459442 0x9c1d5833c8eb7) (w 0x12ac256870706ca 0xcf641b88410e16 0x28aa3b4c8cf1072 0xd941b64841881e)))) (q (q (q (w 0x20dc2568707114a 0x1f2c3c287ce86db 0x1b4a3e6c7cd0fa6 0xeac26883db12a6) (w 0x1b4e30984ad11ba 0x1a72460c91f0f6d 0x20e234ec1970caa 0x39c398476b8ed6)) (q (w 0x65c34d864d0086 0x96c5b582a7058a 0xc7a34dc0f10d82 0x27d45df48df91ba) (w 0xece04b83b291cb 0x2ff247bc469123d 0x904542490587e2 0x20ec31780128483))) (q (q (w 0x1b7413f462f8fa6 0x1b761f38d0684ff 0x21143f98ad91009 0x147a43cc7f310f2) (w 0x25b422f812f1666 0x20dc3838151114a 0x1b54380492587fa 0x254e00b8b408e03)) (q (w 0x1fc24b5c4690875 0x1f824c2c7eb0876 0x299441449a9812e 0x27942944a2187c2) (w 0x8ae11587de93cb 0x254a515c0e9135d 0x1c2c04281a91496 0x254e10a80768353))))))) (q (q (q (q (q (q (w 0x1fca521c3db16cd 0x1c2c24b84c50f82 0x203441b865f0282 0x23e431e8b5b092f) (w 0x1f0640589531172 0x3fc18a81470771 0x12a41c1863d1032 0x205c1fe80eb0de2)) (q (w 0x14404880b0fea 0x23442d685330f82 0x72a07fc8b911f2 0x3fe07f87df16b6) (w 0x1cbc29283151891 0x112437884450cae 0x20243fa881707fa 0x23e429980ff000a))) (q (q (w 0x20dc383865f1172 0x14ac1f940ff9016 0x2e3c4c9414781fe 0x200c3ff8a6507b6) (w 0x34941ea84c509de 0xee63b580eb01ca 0x51c1dc81a9092d 0x1c8445c88f901fe)) (q (w 0x19f20a3c63d106e 0xee4042891f09fe 0x55c6618d170ed6 0x51c3ef80470396) (w 0x18f441b865f0e42 0x1de207fc0ff025a 0x57c1dd414783a2 0x22e447c84c51372)))) (q (q (q (w 0x206440680051012 0x3fc3fa80eb0c7a 0x202207fc6451016 0x57e042809709fe) (w 0x23fc1dcc3531011 0x1fd407588b911f2 0x125e67583ca81d7 0x98e1318cb50d69)) (q (w 0x1c4c1e783811251 0x2d6c31e8819106e 0x3fe07f88071016 0x11a427fc35b07a1) (w 0x72c0d487de8cfb 0x1ad636686508353 0xa3614684790c71 0x116420b843115d1))) (q (q (w 0x11a42fb463982ea 0xd9c23183368de3 0x1a041cd896d119e 0x1c4c25483a701e2) (w 0xcde01f83fd106e 0x1c741d48b0d0c71 0x2024406863f0916 0x25c146830b0f4a)) (q (w 0x2143f08a770c42 0x25dc0d483af0d02 0x202c096880701e2 0x17da146c7f516b6) (w 0x1f844bb83af812e 0x202c075828c8c43 0x1a241f2816681d7 0xf841fe84450006))))) (q (q (q (q (w 0x1c4c07886810892 0x20dc38380051012 0x201c41b8707052e 0x202c002880907fa) (w 0x4b407580a50202 0x20342348496851b 0xf960028809102e 0x63410389371021)) (q (w 0xad415d89f505a2 0x24e418a82510a42 0xe041f2863f1032 0x1ab43ab809d0f4a) (w 0x1c4c0428133011a 0xcdc07888b90e0e 0x2d6c2998077106e 0x1440483fd0fea))) (q (q (w 0x204c146880b01d6 0xd4a103c81701fe 0xa3410387e10e06 0x204c07580051012) (w 0x202c5ad87f5102e 0xed45b440eb81fe 0xa5401e86791022 0x81e3fa880b0a66)) (q (w 0x266428286fd0719 0x24404b88110cae 0x25dc389804302be 0x81c3f088370652) (w 0x2d6c40580eb100e 0x81e07f88130fea 0xa364068b4b1109 0x18fc4088c8f1031)))) (q (q (q (w 0x1cb4293828d076a 0x1040498cb50c92 0x22e419489770e6a 0x14cc01e88ff1012) (w 0x204c3fa880b01d6 0x81c310820701fe 0x342103c80b0fea 0x14ac5118a6f1716)) (q (w 0x149c44740d1948a 0x195c31f872f1032 0x26641c382db0086 0xf8440683b51022) (w 0x1c1c38987350892 0x3c441b88b90d02 0x202c0758533100e 0x202407f881316b6))) (q (q (w 0x1f8207fc207000a 0x11a4119828d89fe 0x205c07583b5101a 0x3fc10380051012) (w 0x112c1ff8262866f 0x29a44e3813304f2 0x14cc14a803d064a 0x198435680051012)) (q (w 0x98e41b870701e2 0x202c4068469051a 0xa3600288091022 0x11c43c780370f49) (w 0xf413183250076 0x40c0a88533052a 0x4b407886610d5a 0x1e3a131c0051012)))))) (q (q (q (q (q (w 0x25cc3d2432580a6 0xc941e880370682 0x98c3f080970e62 0x204441b8707051a) (w 0x1fd440b80ff066e 0x2024081880b16b6 0x3ac1038151000a 0x11d453640eb825a)) (q (w 0x81e64b8a9081ff 0x206423985e10c4d 0xf6c25f84eb095a 0x1d1c06987750976) (w 0x4b45c181cb13e6 0x201c40b87f50ada 0x11541fa82dc84c7 0x1eec544848f06aa))) (q (q (w 0x18f440c85e1004a 0x963fa87e104b6 0x1b2c0e88c850235 0x102c31e88190bc2) (w 0x205c0758025096a 0x963fa87e104b6 0x202423480970679 0x1f8403380250237)) (q (w 0x3ac096826300ee 0x962d6880d102e 0xd342f183f90f05 0x1cbc37486e30a4a) (w 0x1bd41ed88e31606 0x201c0e583d5106e 0x46c43d811284c7 0x98c03b87e100ce)))) (q (q (q (w 0x4b40128381072e 0x1fd42b680eb0a66 0x266a012c80d102e 0x1b4c07380e309a2) (w 0x201c0e583d5095a 0xf44d4850280cf 0x2064404846900ce 0x1274012863d0b7a)) (q (w 0x203440b87f501d6 0x964068bbd100e 0x3ac0128ac10071 0x34c44b850a8227) (w 0x202423480971362 0x205c08987e11582 0x3ac0128399101a 0x30d2089c645004b))) (q (q (w 0x1d1461785ab030a 0x14ac55d8397035a 0x61631f811b95ce 0x44e07580250226) (w 0x2572131c40f1645 0xa361cc8a37157e 0x1cbc292897d0f05 0x138425c83f51606)) (q (w 0x2e0c0e589f301a6 0x3ac2b68533025a 0x201c40b87f5004a 0x23241d48ac2864b) (w 0x127425f84e109be 0x148438643378a1e 0x18fc40c85e10b8e 0x205c012861305c6))))) (q (q (q (q (w 0xcf63fa87e104b6 0x25c38580e30d35 0x1dc3f0833d1012 0x1fd429983250fbe) (w 0x44c192c807102e 0x222c5318a3c8227 0x18fc30b83f512da 0x98c322815f1012)) (q (w 0x14ac08987e104de 0x4b40758025064a 0x960758025051a 0x25b422584631335) (w 0x39c07184b907ea 0x1c1c32f839b01a6 0x57e1eb8113906e 0x576229801502b9))) (q (q (w 0x2afc544888d0e56 0xd6448b43258732 0x167c068433d867e 0x46e295811b035a) (w 0x112a1a6c4e10af1 0x1c1c313808507f2 0x1d1c41b807b0eea 0x11a41f08a150316)) (q (w 0x1dd431343538bc2 0xb3c1aac5e10e8e 0xd4c3f0809704b6 0x8440c88130492) (w 0x2a2427583e106c6 0x2dcc47d8151097e 0x14404880d025a 0x13541aa4353900e)))) (q (q (q (w 0xb6a199c333066a 0x32c3c1842b0702 0xcfc4fe807d0a42 0x9240c54335906e) (w 0xcd4010807b06ab 0xccc0898085025e 0x13cc30482bd0a92 0x1d1c40c87670bc2)) (q (w 0x1dc50a8b830c7a 0x11a45b988fb02a2 0x29fc4038809101a 0x205c09680a506a6) (w 0x14075856d0fea 0x1a6a19ac5ad004a 0xb7419984010226 0x20642f0825b012e))) (q (q (w 0x16b419a87e10c7a 0x203400288090a66 0x4b40528353100e 0x15b401287f5102e) (w 0xc944068bbd01d6 0x294002815101d6 0x4b40128b7311f6 0x285460883548227)) (q (w 0x1f844548b22864b 0x15dc41b8707064a 0x14404846902a2 0x2944068015102e) (w 0x23ec5b980eb0226 0x2822192c12d004a 0x1f8459183f51656 0x54407583250236)))))))) (q (q (q (q (q (q (q (w 0x11a409688fb014a 0x940028809101a 0x1e92089c113102e 0x1dc0af808d0af2) (w 0x201c42887f502a2 0x29427086451026 0x205c09680eb0226 0x46e01280051012)) (q (w 0x25c12d85790659 0x1fd40a8811b0fc2 0x4b405284e11012 0x3ac012800510a2) (w 0x3ac089828d0226 0xd04572851e8237 0x26a459183f512da 0x144048151030a))) (q (q (w 0x138408d852b0c8a 0x4b401280a50226 0x288442f402581d6 0x6c4349411394ca) (w 0x38c45989370237 0x1dc0d48b8301ce 0x201c299812d052a 0x29b20c2c0f10d5a)) (q (w 0xf541ed86e308e6 0x2d540da8a18851b 0xa3434f8ca70c16 0x96c2f080cd0d8e) (w 0x196c0c287e11892 0x1c6c3b387750c26 0x205c40888070a32 0x2ef429980250fea)))) (q (q (q (w 0x1ec0c54185901a 0x151c0508009155e 0x22cc49b8231031a 0x14c403b89c51706) (w 0x3c435688110fea 0x1b1c069801880ef 0xfd4200869b0bfa 0x4b412d80971412)) (q (w 0x1440488370e0e 0x1f8403b8bbc8033 0x2bb45b984690032 0x544002880911f6) (w 0x20444068807030a 0x14cc09687f5102e 0x2a6a00cc02501d6 0x106426c4077993e))) (q (q (w 0x14c457041858b92 0xc9633e8808836b 0x203440b801911fe 0x9400c81b50fc2) (w 0x104405689b68033 0xf6c26986d8836b 0x12b41ea80d501ae 0x104453340d58352)) (q (w 0xcce143880881af 0x3342c885df154d 0xd2c385433583ae 0x25c1a9c4690697) (w 0x3ac00c80d686ab 0x1cec2128a4881af 0x12b43b385f109b2 0xf540e583db00ce))))) (q (q (q (q (w 0x202423480d50a32 0x127429985ad01ae 0x205c3fa801901d6 0x2ef401e8807101a) (w 0x38c3494067901a 0x66206ac39b01ce 0x271c53481fd04f2 0x88c0d880d5025e)) (q (w 0x3c432f86ad043e 0x201c5c18067106e 0x76c14a8533025a 0x9440887f5007a) (w 0x19c0da803880cf 0x1c2a033c0eb0032 0x24432b40d59606 0xa341b740d781aa))) (q (q (w 0x9bc290838b01ae 0x1cd43f088110fea 0x146438d88071172 0x11a404b85028333) (w 0x201c3f081991012 0x6c617782a68333 0x148416d851b031a 0x18141e083c50a8a)) (q (w 0x196c54484e50abe 0x28241fa80970c26 0x1b941a088370e0e 0x12c406985c0836b) (w 0x1fd431e81b50972 0x2bb432f88071022 0x28241fa809716e6 0x11a441b87070fc2)))) (q (q (q (w 0x19c0cc80051012 0x3ac0128019025a 0x201c5b68817101a 0xd544044019901a) (w 0x666406881711fe 0x3ac00c80670fc2 0x20340028324836b 0x640da87e1102e)) (q (w 0x19e322801980ce 0x38c49b811b043d 0x3c40d486ad01ce 0xf440381db1706) (w 0x14cc09687f51022 0x30ba08dc295004a 0x204449b818d13ea 0x1f7c3568b830fea))) (q (q (w 0x14c432288e501e2 0x6d600c8025025a 0x1dd43bc830f117d 0x1464097875109ce) (w 0x20640ed815f0fee 0x204401e88071026 0x191431f87f5102e 0x20240da810309c2)) (q (w 0x14cc096811b000a 0x46e00c802501d6 0x46e08d88ff0071 0xcb20afc48b09ed) (w 0x5ec3c741b59206 0x3643f289970f4a 0x6d60da87e083fb 0x7f60fe81770f75)))))) (q (q (q (q (q (w 0x31fa10fcca70e29 0x13cc507808508be 0x10741fa821f16d6 0xbf45358939061e) (w 0x6412d863f1032 0x201c40888170fea 0x196c28c87750fc2 0x46c012861305c6)) (q (w 0x202210fc0671026 0x1b5425f85df04e6 0xea406c8b070b4e 0x20642c487f50f76) (w 0x1cbc29387fa84e7 0x6d438580d505de 0x25a20dac7e11206 0x34c39784bb0a4e))) (q (q (w 0x202206ac70b01aa 0x354042809702be 0x206413984e1036a 0x19c409821f0c7e) (w 0x1dd432f86610e6a 0x146441b80f11172 0x14cc3fa88110fc2 0x46c00c802501d6)) (q (w 0x26ac29089fe80cf 0x1f7c27383cf0702 0x191440982530fee 0x20443f0863f1032) (w 0x6401280670fea 0x117c4f140678236 0x194434c819681ab 0x13d432d82c50766)))) (q (q (q (w 0x94c186830f0c26 0x206440982fd04b6 0x19143fa88171022 0x6401285330c7e) (w 0x1f840028809012e 0x25a20afc11b00ce 0xfd457284b50a42 0x117c3728a090682)) (q (w 0x20dc27387070a3e 0x204440c88130fee 0x1384322863f0fea 0x20243f0815f0206) (w 0x46c0338151000a 0x4b407580250032 0x19e43888388033 0x2c72075c3f503cd))) (q (q (w 0xfc0918093074e 0x11cc23c86268237 0x14643ba84c5123e 0x75c2c885728247) (w 0x1c2c35a82cc82bf 0x8c01882ed03ee 0x184c3998b7b0ae2 0x12ec5ad419784fa)) (q (w 0x21c0c141b581a6 0xc417681f70e16 0x2dec2b88023032e 0xc613e86130e66) (w 0x1ccc40b88ab08dd 0x2d6a043c8070c26 0x170c35f41978d7a 0xe640e8880b16b6))))) (q (q (q (q (w 0x1fd42bf85810702 0x5020f3c8370e26 0xd040cb890d0432 0x79c2c38be507a2) (w 0x20341f08807010e 0x203c40b88130a5e 0x20dc32f85190e9a 0x6462486130e66)) (q (w 0x6d210cc8190c7e 0x1eec2758d0b01d6 0x1fd40698b5b01b2 0x22e439a861305c6) (w 0x6d655b894481d7 0x2d8c0da81db1631 0x63423783410fea 0x203c409854b0a76))) (q (q (w 0x255c40886130e66 0x2064624821917aa 0x12e20dac019102e 0x171c1fa82eb0416) (w 0x184c17185e10f06 0x300c25c420b81a6 0x1d5431484bf05d6 0xa3210cc0d30bc2)) (q (w 0x79c403821f8cae 0x38c10582190b0e 0x205c3fa852f01ce 0x14643ba871b036a) (w 0x82e00c861305c6 0x32044038a8b14d9 0x1e0c1fa806f0d7a 0x21428c871b0bc2)))) (q (q (q (w 0x14f41a08a5e84e7 0x60c65381b30fc2 0x202464b8c990f4a 0x117c234847908fa) (w 0xc3c3a5860b0c12 0x18a445e84d509a2 0x1d9c2f087f50eaa 0x184c39985190eea)) (q (w 0x10c12f865684fb 0x74440386bf051a 0x9f42c3858103ce 0x82c385814104e6) (w 0x1fd429781231016 0x205c0da85e1101e 0x20dc32f85190e36 0x176c2d6856d0032))) (q (q (w 0x17c40e5880683cf 0x1f843d5847b0fbe 0x165447886e3194e 0xf9c23984791012) (w 0x313c3fa8a1d04fa 0x8fc22f85190ece 0x178400c880f1026 0x147a105c817036a)) (q (w 0x165416487a5118e 0xcdc3dd82190b26 0x1dd43fa8b5b01b2 0x117c30982e30a32) (w 0x46c63f4219901a 0x2f420b878f132e 0x231c06580cf00fa 0x1fd440587270f76))))))) (q (q (w 0x198438985190eea 0x197c0a0880d01e2 0x1f63858085106e 0x201c4cb89e30f1d) (w 0x1e9403e83370d7a 0x203410c870b0166 0x313c22f82bd0416 0x15b40f38813047e)) (w 0x205c0da85e1101e 0x197c28c87750ece 0x3ec019106e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,26910801930),(2,1761313),(8,127008022847647),(9,2332729673507765141262236626706454),(11,101716906598566),(12,136354945515551),(13,824251651280019604),(14,76169189527141825707958298),(17,517973337956999210),(18,1117021915707818015),(24,492747977144723490756882592619988460503071),(25,9298276008122253205596),(27,8301967166263631487121),(28,14362992823),(30,15503646766),(31,517964540790104090),(34,3800385095994014294027),(37,9961750759890451816458),(44,70730646877534465519370282),(45,842273747042017394),(46,132502560841774),(47,7527064310176384426120),(49,66528238829624),(50,12765583798204147130397),(51,70730425570698803507068954),(52,61484056442545548688442607980019204146),(59,34348054017427171135392283601465469089373557030966),(60,10183021592041931055122),(61,55315034689386229911437448),(62,9150643508734668832799),(63,1116976276310638614),(64,995415378846400626),(65,65289927079803383096459400),(67,1117024664419057742),(68,101716906573991),(78,12765664862997775466522),(82,102265185861665),(88,842273745968218226),(91,463918595677175822),(92,842273197286178931),(93,16980377806),(95,9150638968851158327395),(96,9150593986729276547159),(97,7933045809333962793113),(98,121510666289355),(99,117581244339748101895807014),(100,12766079194713517678623),(102,14020088509751536082989),(104,41210936229538909918150507829535121522),(106,1013430872706261081),(107,15089702394911145582602),(110,136901614207129),(112,4243165518152532975645),(117,76471420797393502849982491),(120,432),(127,1010265462141119302712112185369),(129,86871888511009),(134,5973401625),(135,921139219441970303187357696050),(137,871584749913088770774127009824),(138,9298194903193631940710),(139,467996951341241270804879163528),(140,1121499123901980838),(142,195611453197918226425913270294),(143,118210050777247),(144,13872514559911175979096),(145,309521584107537497796823965728),(146,16711794785),(149,98967925956654),(155,1098993770350174322),(156,26599578134303431016497166),(157,100065759387671),(158,109416273159295822887477290),(159,1288047087694594070),(160,1288047087694594062),(161,1288047087694561294),(162,1288046537603203086),(163,94012271190042),(164,69823362131476081516896302),(169,86871888822305),(170,86871888756769),(171,355810211233259542),(172,86871620321313),(173,3579078225697653907481),(174,7859263348731836309649),(175,13356005718149585920045),(176,123155772473377),(177,123155504037921),(183,3947868971642803986461),(190,12765664863547799822362),(191,972895731106177048),(193,222104838832168),(194,4685778898747229240963809092894748),(200,1013423726350508177),(201,13208413748962376736809),(203,1058459724368044059),(204,614088083216759108328222883871),(207,132506654728361),(210,1058472919314014322),(212,8523219964218478682138),(216,93693927983656080322551830),(218,9150422798268067217439),(222,127006882013353),(223,103367400792108542871592982),(225,132503030603822),(227,119857236893723),(228,8670956121173276180594),(229,355810211233259546),(230,136355549880457),(240,2140029502325308669962),(242,102815948431406),(246,72846451569883784362279086),(247,70729097265501268822294642),(248,128655344132262),(249,9298240006267967193133),(254,5801326268326965461364807724957727),(255,7708211984171665776226566818062434),(256,128452353101016640017219596),(257,114852565094406978030247963),(258,4464630028179209642009),(259,62476251402708054973642869016728633416),(262,856720399398518237010145697818),(263,9298240006267967348906),(264,118208171581585),(265,8892389092256384262289),(270,1360113478899417126),(271,871547571053319629125116379146),(272,1360113478899384334),(273,1360112928808026126),(274,4612167953620597448730),(275,96218677321873),(276,1085470326815825966),(277,11812552750),(278,8043730759781446647841),(279,116012369576095),(281,1695927),(283,118211594543287),(285,4169428061659701960721),(286,4132304886632550826000),(288,132503701938349),(291,65289926773522866186215450),(292,8892109854235006476424),(294,3911115109379363454986),(297,37783101309035419481268255),(305,71032915284526946693070962),(308,100617462112370),(309,102816485367922),(310,102816619585650),(311,8338914727845095194738),(312,6936818044912748806259),(318,56219662843097468090769505),(319,35364179619045444489150503),(321,115461137539186),(322,5030609566527761580877169369702446),(323,986406526230118514),(324,1053968764427460658),(325,7969808679346279465096),(326,123323420671536547729367072),(327,63140865398117378243453527212329074712),(329,127558852731055),(331,12618117929806504124441),(335,563012631691485213),(336,1396146674501828646),(337,1396146674501828630),(338,1396146674501730326),(339,1396146124410372118),(340,2072782),(341,129205166882862),(342,10551893435766259572762),(343,6936863890031168714235038484578314),(345,12618523262569463603279),(347,5030631863352923613366808732680307),(357,4612231017210392829981),(359,37783175050991113221849110),(366,63779392602162),(367,1139539913509134509),(368,522480784801194034),(369,3449203),(376,1414163272303001642),(377,1414163272303001626),(378,940939013525403961419945697309),(379,8338910223695779127410),(381,8634062633025789968498),(382,9298276037814301646908),(394,4612231017210795745367),(399,12618554848791562485782),(403,1974392),(404,409860003831472142),(405,463901001343385614),(406,1116992773346967574),(407,14206428078128464511811598),(408,4612231017211802509372),(409,986372990856740950),(410,940943844211168035737010921517),(411,114856254893638867550675059),(412,34156139364758386114945066),(414,8892371093803411013768),(417,37783175096029308653264927),(418,487303293079914275872183673911782930530314),(421,66192267688615845080326166),(422,8302021233648617103513),(424,74961555096721893122908191),(425,66193153172863779785138198),(427,1396214294466838550),(429,8523328116583991533599),(438,284757040223115862520848039968),(441,120410416210079),(442,9298276030116714438770),(443,563013732679770189),(444,70729761325728686972256298),(445,1053955572166901857),(446,108203325485551235583762470),(447,409845160357314579),(455,32039633624114613744893967),(456,58830448975883),(461,10551893420373029634070),(462,1053962723422486682),(468,138550948626493),(471,1040445317067300887),(473,93695994163116321102151711),(474,1058472921126355058),(475,517946396431958042),(476,12766110783134438744090),(477,50583642456090),(478,2535585957496460517389697490157586),(484,1504245711217672206),(486,14430101706),(492,309521584070549423609117614102),(495,2072696),(505,132506655146159),(513,981897978128900186),(516,282281462117727569246406565910),(518,118211795902578),(519,120410819158130),(520,120410953375858),(521,1360118426701742121),(522,117661972979827),(531,1035945567341592590),(532,1010267275345448851108805279782),(534,9298276030116445962354),(535,124259109585010),(537,8634058098081557733406),(538,124259378307186),(540,47152719195987748139262007),(541,307045703955184262902547415072),(543,73752592536779443454320793),(546,12765556771658379026443),(547,1117024664487215150),(548,856757880895007686586643243027),(549,1540279456911474710),(550,1540279456911376406),(551,6936868843000473018281953585455155),(552,1585320401323098144),(553,14161666199),(555,8782565635006407006921444039057430),(562,138546586230899),(567,13208949747138566045766),(571,13892845727),(573,118761685901495),(575,129205972459695),(576,132503030833198),(577,1558296054712582170),(578,968391028141899890),(579,1013431426891849943),(580,1135030266030686301),(582,1121523315976560841),(585,123709622419609),(588,9150634522432981614804),(589,1558296054712647706),(592,37783396492986988374745143),(595,1558296054712647754),(596,1558295504352788506),(597,17594266599438),(598,53332488683552),(599,9150643533480057020530),(613,486447589735653418),(622,15827720796441594249231),(625,9150666051479267631254),(627,3481963),(630,569520125813064405312535650375),(631,12987070831177367224352),(632,1013430875927609497),(633,563016481593032760),(634,30790016974870),(635,986407080079573106),(636,2914833287466285522969),(637,1032479775902164654429017956383),(638,7140032177226189398194071995605024),(640,11437526291494759424041),(642,12765628834750780792858),(643,424),(644,100949106358957323512569887),(646,896306371617738378730550288463),(649,3579078225699801407514),(651,544983387359035417),(652,413),(653,58830449360938),(654,8634112154473709068347),(661,129208120270962),(663,15436898419),(664,15705333875),(666,111829918476949987696984103),(668,113652235457531251960594505),(672,8855477605104021061746),(673,562982392370012186),(680,479159448337096243073358752232683485192224),(682,10551947481160811274251),(683,7626800098753644282063944331755574),(685,6288294709540321106910483858055195),(686,104576695600647841765367834),(689,127008090284215),(690,896344759624742151614636867626),(693,124252666609715),(695,108207494967663784778072111),(701,6899870505871676227698),(706,8855473096552094556231),(715,102815948292142),(716,37783175023969513712836634),(717,7018013339112960050922479338176530),(721,10551929440923711389721),(722,4464621029226292117529),(723,563013732679901244),(724,1080994218401956011),(740,127008291586255),(742,1017933926738837618),(743,134705409581170),(744,134704335839346),(745,124808731189362),(746,134155586912370),(747,134155586650226),(748,134154512908402),(749,1974368),(750,1017933376915914866),(760,213858971279387),(761,136905641074802),(762,1121520564580032626),(763,15503843414),(764,76170591596771825752129568),(765,1017933926604423282),(766,4243233054552609906714),(770,9298276030116244635762),(771,842273746773524594),(776,9298176929482153582706),(777,420),(778,129205167005742),(779,76171477279255118197964914),(780,66499000275189672045895722),(781,981902930159517811),(782,1121523865061097589),(785,1058473471284658290),(786,4612203994514123972650),(789,57181517660198),(791,38219726894767858523100628846864089120),(795,15503581354),(804,26105495562),(805,13892976815),(806,26373931018),(807,26642366474),(808,213308745809960),(809,34456525915544702910005266),(810,27179237386),(811,27447672842),(812,224853617901608),(813,3449143),(814,1400676665629884454),(815,3514655),(816,3547451),(817,1117015867454496920),(821,3350807),(822,14905446625006609326090),(823,1053968764359983142),(825,309521584070576445756839034909),(826,1013430326775996573),(827,3383583),(830,69823103579780237658349599),(831,4427475311459307946008),(832,3547423),(837,3318049),(838,216057524879400),(839,218256548134952),(840,220455571390504),(842,3187043),(843,120409073901718),(846,3763342978612457521162),(848,17531343052985563827470346),(851,3187015),(853,113805292617750),(854,3547439),(855,9297870661063897899023),(856,168778524885032),(857,2140065535520911015946),(859,168780672630856),(860,3088695),(861,3383643),(862,15772377295),(864,3547447),(865,9298276032309361516649),(866,981847946860093466),(868,32989308665882),(870,1751930493697449994),(871,13872496542762679066649),(873,2535583480105187805648709883576352),(874,10551929453568162258970),(875,1085496717980950733),(877,3285347),(878,34760786714978245312839690),(879,94905289007684416478355482),(880,62565305775826626180014102),(881,224306009833544),(882,396364600662482975),(883,21944745994),(885,12618009843415447429145),(886,708172733762614003680923615263),(887,3911061066183835009034),(888,1040445321497026649),(889,3481935),(890,3514703),(891,6752305564330484818070),(892,3187027),(895,3383639),(896,470998320466051795553780915749505871372314),(899,3514711),(901,17594266632214),(903,15772278874),(904,1837521980254511180),(905,3514715),(906,224307956056143),(907,36574212297355938035589142),(908,1824024375511933004),(911,12282224794),(912,3514721),(913,27506272499040244306853919),(915,940939013525403965817992208413),(916,11585118278274758623261),(920,247715023680618510),(921,3449191),(922,3416427),(923,1013430327178428573),(928,9298240005718076661856),(929,481918149437308975),(930,1058472919313989746),(931,3383355),(932,53332421484570),(933,36573880323514957748928556),(935,463919145969901590),(936,3481969),(937,1053945129088696474),(939,3416435),(940,1761487),(941,8855495628299160141870),(944,7626493056676983223126425174900808),(946,4206118888923669422090),(948,554663028300166861996138160150),(950,1058469622188712090),(952,14698537165),(953,86441553801710807428620317),(955,1080987069697179706),(957,846849518089030855946956030024),(958,136351858475181),(959,68727262249052),(960,517972787932479526),(961,63779392733266),(962,4243215057748501389391),(963,123623216985036756824997898),(964,750222797004499309306321223690),(965,102816686727282),(968,1080977723512455265),(969,846820507706706249576388157522),(970,131956429406352),(974,355801964828868625),(975,8043600154838469697559),(976,1013430326775767197),(977,623996741244247920398138277975),(980,963870386419859479),(983,846820506821127387566534443087),(984,6936818041063652671602),(985,10551785325185745502233),(990,108202698242195238399959087),(991,8634112154473641828406),(994,563016481593065532),(998,569518312424578215683681878046),(1006,500184299868538469886584078382),(1019,3473467),(1020,311),(1021,4612194984015730008106),(1034,4612231017210728374301),(1043,7505070978810781986970028349177906),(1046,911200040096166688525549699102),(1047,1117015867252736089),(1048,1013430876934217881),(1049,72543814282106352517783641),(1050,7896134288640320413774),(1051,428),(1056,1121520566727778418),(1061,9298167939323516395550),(1062,927828387811295254),(1064,8670983144970533838963),(1073,563012083009683516),(1075,517972787932512298),(1076,2213875031462885261338),(1077,131951059410991),(1078,1117024662808625249),(1079,118211191816345),(1081,11142342353119804121105),(1082,2941215),(1083,3449209),(1084,47525012598428574313958704545582546975),(1085,119311441690777),(1086,1747449987975569480),(1087,13872496542763753201752),(1088,846853145309220564801958363154),(1089,26391433527334),(1091,9335110950026084720754),(1092,463901001410535438),(1095,109412398870107956041179215),(1096,129208120172658),(1097,3481959),(1098,517946946456313882),(1100,15772082351),(1101,9150666051479267770566),(1102,990912328974811250),(1103,15772278989),(1104,129205167055014),(1105,11142297321521979711530),(1106,12618090910408166268998),(1107,563003285842837578),(1109,1695815),(1110,9664602209),(1111,1695945),(1112,1040440377856114857),(1113,11142315338119512449038),(1114,127558852591791),(1115,123705729663121),(1116,416),(1117,6287836681397376554078439599128586),(1119,4237642543515028428393852329292736487647207468),(1120,76167934882819243250024472),(1121,14508844018487257410519054),(1122,10551974489564368805902),(1123,88521223381088),(1125,9150598470542459920441),(1126,8855491060922825105507),(1127,517963990832963606),(1129,1139531116141191322),(1130,3481903),(1131,846816880043695580120248672326),(1132,136351858401432),(1133,1099007517198532722),(1134,3449175),(1135,15533140412437671641110),(1136,544997684231733304),(1137,12322780866295170981919),(1139,563013732679901276),(1140,846825948315481241548315213846),(1141,9150593984536427307062),(1142,3416445),(1143,842273747780182166),(1144,213310893555784),(1145,93696215596118192817561625),(1146,623994324019996184869802205299),(1147,4612231007314721300512),(1148,3416411),(1149,123155906756641),(1150,9298240006267967332527),(1151,15503909071),(1152,2941271),(1153,83566574952471),(1154,34155733423769634748882954),(1155,15100354663),(1156,8634112177563386011744),(1157,100617260679327),(1158,13208413754460270542886),(1159,8633787858466026315806),(1160,1062978719843836079),(1161,569514684466311517818929283094),(1162,8855491084563197567006),(1164,66194370657973198062354454),(1165,1892559),(1166,1695819),(1167,563003285842886688),(1168,981863891188064346),(1169,106390084357094681826557981),(1170,68006320514335243818508319),(1171,777444480735476554943577784330),(1173,102816753819802),(1174,1135043461982617789),(1175,234211372563578890),(1176,3947837444795876573202),(1177,37782510941182860168790047),(1178,13208332681418425950255),(1180,13651153631026661179442),(1181,13892837530),(1182,4464580488031405129753),(1183,990912328639144095),(1184,563003285641101341),(1185,131955220553745),(1186,1035891143395065898),(1187,63473070155292609173970966),(1188,62480652945560966867165760774480781391),(1189,1080987066475610142),(1190,102816753819818),(1191,12685009069),(1192,11745444009),(1194,9298276030114096889970),(1195,128658296430691),(1196,113806702108714),(1197,13556916321),(1199,129208187412594),(1200,136351656902713),(1201,120411020517490),(1202,1843320),(1203,972895730905194646),(1205,307045703955184262902547406880),(1206,47834259308566),(1207,968389380955103382),(1208,14430126247),(1209,12618117929805699014681),(1210,12618009843414642122777),(1211,409860003831472150),(1212,123709890486426),(1213,120407194837145),(1215,48384350765078),(1216,9664602191),(1217,16107307087),(1218,41210733274188887150868609200074178592),(1219,123703447691379),(1220,118211594543254),(1221,120409074098335),(1222,1695830),(1223,842273747041992818),(1224,1099002568590942322),(1225,481935743771099215),(1226,136345952133207),(1227,10551893412126692425745),(1228,12766200861180406939674),(1229,26297235985448724523532298),(1230,16926990787607296603275286),(1231,10551893420373096783894),(1232,747734221765796391423100370962),(1233,1135026959375073312),(1234,3357685767219580567570),(1235,116004315774998),(1236,100061396852759),(1237,13356005721448725102666),(1238,86441110935733452277014553),(1239,3357699280217553043466),(1241,118211594281130),(1242,6288079354822128305727094372368439),(1244,12765709902292852490266),(1245,409868250168680467),(1246,1139539913509298381),(1247,87421443293329),(1248,1017928976990388338),(1249,120407261962397),(1251,481918149437284378),(1252,8486430115495793778730),(1253,102816619053134),(1254,66527433523256),(1255,8670956121171934175346),(1256,12282306713),(1257,11437373171306787553299),(1258,111834272426527470155358258),(1259,129204025581643),(1260,94909975052706117683920943),(1261,1134992874514653275),(1262,103366957998188231465033759),(1263,851283145722814619),(1264,14497276114),(1266,513468638280433674),(1267,8338770595064497520754),(1268,8634062632476034154611),(1269,931043344219167655751412547668),(1270,22750052362),(1271,103367622153040725921095702),(1272,100617193595030),(1275,113652309244507547402813528),(1276,297140974715081602774772285492),(1277,8670816494190054449266),(1278,15571149026),(1280,1139534963089514610),(1281,10671571097),(1282,129205167054999),(1283,1058469622188793970),(1284,12617969311018801094687),(1285,8080516178031825715357),(1286,9298276030114566692978),(1287,11437373169657520209951),(1288,3431468238265322266634),(1289,2039932),(1290,8892371075658583056529),(1291,120960976576539),(1293,1040451924875460722),(1294,113643491678320666228826199),(1295,10738720792),(1297,1058473471284396146),(1298,119861331779699),(1299,623996741243946144036853047321),(1300,11437526309087280939033),(1301,27506272503542194532245531),(1302,9298240006267967471818),(1303,986405979695562867),(1304,27506272508047443628711954),(1305,198467486580808),(1306,477437642238214154),(1307,129207382008015),(1308,1121496924475826326),(1309,12282232991),(1311,3763487111394866905098),(1312,986399382491603098),(1313,2454411749915450809171218067087383),(1314,1058472920589369458),(1315,34457559077345613054541842),(1316,931039717331005828323848421448),(1318,14430052505),(1319,14020088509751939129436),(1320,972895730905170071),(1321,1666456668710273139),(1322,102816418226321),(1323,824258249557745814),(1324,127008761372855),(1325,1013430323218956363),(1326,76171182131349938307481675),(1328,8670960626971792859293),(1330,12987052816778924843040),(1332,481917599077490714),(1333,114852565094406983399596124),(1335,127008761258150),(1337,1139531114798792861),(1338,86867525984283),(1340,287),(1341,16980508878),(1342,11437373169657520111647),(1344,11208482970),(1345,11437499269896189689875),(1347,139100906021032),(1348,121510733349021),(1350,118761685901471),(1351,91277847249875045982674961),(1353,123155772538913),(1354,139098691141665),(1355,12618090908207934595091),(1356,1085496717980852429),(1358,1085496717980688557),(1359,65288746528717261354746001),(1360,3579087235097609519114),(1361,87971601760283),(1362,4243160996958571937803),(1364,8744743097464490475634),(1365,67707963312575267686416417),(1366,103371422700243762840789017),(1368,990912328974418034),(1369,13892149319),(1370,87421711761553),(1371,13893156939),(1372,9150666051479267893455),(1373,1058470170803519662),(1374,9298140911124588765262),(1375,127007486197961),(1378,3173218325932796346439),(1379,10551929453568162258958),(1380,13208765035231608365154),(1381,36272091640008665385730100),(1382,127006881923177),(1383,7707625170669437038695704552898632),(1384,63140865398124028405534714427599429704),(1385,7707625170669437061222499319775321),(1386,103367400765086945107173401),(1387,1117015867454570701),(1389,129207314800733),(1390,15503843530),(1391,114859537981668596111482906),(1393,9298276029017134923869),(1397,12618036865563303231567),(1398,123155906789409),(1399,100615985537169),(1400,8523382164185217736858),(1401,1022419931562893483),(1402,14429708442),(1403,623996741871657931576532697202),(1404,1080977172481187894),(1405,103916399558813),(1406,1013428126947156118),(1407,1080977172481572918),(1408,1080987069697146934),(1410,7342497225312352008643822783447050),(1411,14020088505352482938909),(1413,222657211785243),(1414,123709890822301),(1415,102816485294234),(1416,13651153631026661310546),(1417,1139531114798727325),(1419,1058449279075868826),(1420,128655344058414),(1421,10671562897),(1423,13356097706),(1424,119302850756630),(1426,6494033124652764831889),(1427,8701777716707368020838010344628256),(1428,8670987648019868377263),(1429,343),(1430,94905289007702009469853725),(1431,1558295504352813130),(1432,8523382168583801094294),(1434,118761685827751),(1435,1396198901304148006),(1436,128654740144299),(1437,4612194984015260409898),(1438,1288114707726852110),(1439,583944648542483942448531215127709223174162),(1441,14429716639),(1442,11409866798),(1443,9150404781668655423511),(1444,1040449725651321031),(1446,111829918476942290041921591),(1447,129204025663563),(1448,7261360160768925175141195976376392),(1449,1842022277454192650),(1450,11437499272096421175334),(1451,76171182131347190535766170),(1452,76171182131347188388020378),(1453,119859249930267),(1455,11585118260682304167978),(1456,12282290222),(1457,13825351777),(1458,15034073201),(1459,20106541055307373028807192243696033815),(1460,15033311311),(1461,11437499272096421175318),(1463,118209782366383),(1464,16107962574),(1465,123155906691105),(1466,981897976048525402),(1467,1080987069696950302),(1468,199018786078797),(1470,132501755527201),(1472,1080977170870575134),(1473,113260301246479),(1474,20065697802),(1475,10738720921),(1476,8634112156672665083962),(1478,213862662881379),(1480,98410049232934),(1481,96768433111086),(1482,13892968618),(1483,132499272048727),(1484,9664471119),(1485,2072688),(1486,91277847448039477437923375),(1487,15034073105),(1488,15034073232),(1489,8633859946850014077069),(1490,1396198901371297830),(1491,4126059831970073725397927969633190445918314540),(1492,8080642290365123182706),(1493,13825605729),(1495,127008760971335),(1497,123705729687702),(1498,131957167710305),(1499,1080983771161567322),(1500,842273747646120104),(1501,833266547921584281),(1502,16107815009),(1504,16711942350),(1505,1843312),(1506,886401642377635721902182293551),(1508,15101182096),(1509,16107307105),(1510,102815075917981),(1512,11208491167),(1513,124258908258418),(1514,2072672),(1518,11812593833),(1520,11812593815),(1521,132503232192687),(1522,13577348635934797389872),(1526,990912328639144093),(1527,1117024664621359272),(1528,13355929156955920621615),(1531,1121523315976298665),(1534,2877899250978227609610),(1539,101167352111254),(1540,7895918098815776399390),(1541,132502896558225),(1542,15637799081),(1543,128657491878089),(1550,1135020365459718241),(1551,12282364079),(1552,13355924648408021327914),(1554,9298194954321929101383),(1555,725166961718075489),(1556,725166958765154332),(1557,13356577678601401155626),(1568,123707340349585),(1569,9298212923639857995875),(1570,2039904),(1572,1974396),(1574,9150404784419448447030),(1575,13872496542763753201720),(1578,990912328102273181),(1582,842274297670369430),(1583,103367622207080622914215958),(1584,127558852731046),(1587,120410617364555),(1594,1139513522210095258),(1595,10671570977),(1596,8265123242997524987979),(1600,945838393240854617),(1602,1085496717511073962),(1603,1135036313881682090),(1611,1824026575072108616),(1612,1837537373954220104),(1619,1842038771873669164),(1620,100617260679191),(1626,1823983689688825871),(1627,1058448728715903022),(1628,129206173704365),(1631,111829881547431942942285874),(1637,11812519982),(1641,108202661326189092844003375),(1645,102816082665617),(1646,1135020364117450849),(1647,1135039061318140001),(1648,12765628834200420605963),(1652,127008761258153),(1658,8043744286519219970071),(1665,65289853400915678606860438),(1666,111829881506892948957519927),(1668,119857237205085),(1669,1139531116342124698),(1670,16107962447),(1671,34457559077345613054541847),(1674,108203104088588605979025455),(1679,9298240005716868702286),(1680,940910601039015841510602686524),(1685,83571004678233),(1687,14905478146905801613352),(1688,1134986279256989793),(1689,111225787635561995961163824),(1690,1053955570086527073),(1695,1085468127255675049),(1697,126458200178759),(1698,138548934877277),(1699,109412029908202684592807978),(1701,74962293209726506155507880),(1702,16979337295),(1705,15100797081),(1706,16980230241),(1708,1135039055814991951),(1712,716158662750249039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567511 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c1758a110f89 0x1824268874a817b 0x1c2c0428c8108a2 0x203c13e858f017a) (w 0x178406687670e36 0x1fd412b85190eea 0x14e440885db07ea 0x203c30987330ece)) (q (w 0x1f414489570f06 0x205c0da85190bc2 0x162401840bd8032 0x2f440982fd189e) (w 0x1cd403e89571022 0x1fd428c88b90ece 0x178430f8019101e 0x20a2018c817036a))) (q (q (w 0xf9c388407d87a2 0x2dc09a8408817b 0x46e278833e8197 0x6d604280970665) (w 0x79e60381a7002d 0x69c0f382690575 0x79e1348a56834f 0x82e23489850fdd)) (q (w 0x238210cc9ed080d 0x13dc4b7845f057a 0x104411b423f8822 0x95e2318714846f) (w 0x299212fc09713dd 0x307c3ef426995b6 0x9f644c87de84e7 0x132410c42c98396)))) (q (q (q (w 0xe1c28289bb0952 0x197c0a087130086 0x117c1234219906e 0x932166c4c5123e) (w 0xbe1e483a5005e 0x93643d8967067d 0x201c19484dd106d 0x17a423c8d0e85b7)) (q (w 0x48c48f87490776 0xbae26289771266 0x1fd2192c4c50dc1 0x15b45ad880b05d6) (w 0x205c62485db0b5a 0x1a5443e42eb8062 0x117c23c8529048e 0x25ac21d80871012))) (q (q (w 0x203c40b803107c2 0x204c2b68b5b1016 0x21e406801905d6 0xf8423c8473071d) (w 0x1d24043891f1372 0x15b45ad8817101a 0x1fd440583291026 0x21e17588370e26)) (q (w 0x7f424580810a3d 0x1f8404b89031012 0x25dc5ad88070592 0x20dc32f87f51016) (w 0x2632043c031010e 0x21c11987e1012e 0x21e40587f512ee 0x10c1ed806f1541))))) (q (q (q (q (w 0xca4403899905b6 0x20dc389880b12ee 0x11cc68783ba83fb 0x268c262893308f2) (w 0x202c3a489771032 0xfd467086cc848f 0x11ec4e088f10fc2 0x202422f847908e6)) (q (w 0x18f4409896b0876 0x1d240fe82470c3e 0x2d6c40788170062 0x202c4bb88110a5a) (w 0x21c41b87130fea 0x1c545e141fd8032 0x10c037841d0cae 0x2d6c40389990a0a))) (q (q (w 0x202c4bb83291022 0x91e41b87130fea 0x168c1cf83cd1011 0xdc03087a5006a) (w 0x8c402a878f02f2 0xbd42c487bb17ca 0x1914409863f1032 0x19840fe880d048e)) (q (w 0x1d343ba865f0e26 0xca428c883701e2 0x202c5ad80871022 0x6440788170fea) (w 0x18610f8818806b 0x1fd407380e30c7a 0x2062043c5190e36 0x1f8431e80d7051a)))) (q (q (q (w 0x2143ef8043034e 0x21c38581cb0282 0x146441b871b0cbe 0x203401888170fea) (w 0x1af44068bbd100e 0xe040654087806a 0x138450384bb1012 0x1fd406980d90f76)) (q (w 0xb244d440d7893a 0x35c3858a071012 0x644078031100e 0xd435e8087006a) (w 0x20242348aea810f 0x13ac6858ab107ea 0x39c07187bb00c2 0x203c3fa80d301b2))) (q (q (w 0x20dc38385190e36 0x18f421d881280c3 0x35e30f84f708be 0x35c404896b1735) (w 0xdd440440d78c3e 0x206414686570126 0x504042804301ae 0x203c40b80610e16)) (q (w 0x1c6c2968031006a 0x21c41b865f0a32 0x8dc13740618032 0x69e01c87e081af) (w 0x2024234834b012e 0x205c030880701ae 0x642968031006a 0x13843dd4061810e)))))) (q (q (q (q (q (w 0x7f606980d90972 0x214322823f1025 0x104413781fd0e16 0x1eea10fc80f0fea) (w 0x34c06c80cb14b6 0x95c4a440cb893a 0x10c32286571026 0x102404980cb0282)) (q (w 0x1fd4403821f1012 0x14643b3849d101e 0x32e41b87070cbe 0x1e941c988c70235) (w 0x103c27082970976 0x3640fe87bb07ea 0x69a06cc80d01a6 0x35c40480d90daa))) (q (q (w 0x1c1c030880d0196 0x21c29688370cbe 0xc43fa8817006a 0x11242cd40318032) (w 0x1c1c32f8785068e 0x249201ac8370e26 0x21544218829068e 0x18b2030c0051012)) (q (w 0x26ba043c483169e 0x4cc021874f08da 0x1440484a9016e 0x2bac23689a48087) (w 0x13342648043093e 0x1c4c32f87070892 0x32e0028809106e 0xfdc1c1871913d5)))) (q (q (q (w 0x14643b383bb0906 0x1d7c39688370e26 0x127c57540d78db6 0x35c1d580430e32) (w 0x20dc38987070e5a 0x10a06bc0051012 0x10e28283870756 0x1c4c02183890689)) (q (w 0xffc3098733106e 0x14a206cc0051012 0x20dc389804301ae 0x120c06c83ba81af) (w 0x1cda06cc8370e26 0x69e225811b88be 0xaca08dc11b0899 0xe0439b84b508be))) (q (q (w 0xd1c08d8133016e 0x1c1c002880902a2 0x73a08dc4e1106e 0x68454f84370932) (w 0x62c00d824b05aa 0x2ef400a824900f6 0x1d3c37280850fc2 0x2dcc47d880f02a2)) (q (w 0x205c4068469025a 0x146a188071012 0x4b400c80a50037 0x22ac372407b8062) (w 0x20340d0c4690267 0x1f840028809102e 0x1ee018807b0466 0x152c06b80cb01b1))))) (q (q (q (q (w 0x1914399881308de 0x202c5ad80350c26 0x1ec40788171012 0xc40028d43100e) (w 0x255c23740cb8032 0x32c08d880e81af 0xc40528019100e 0xee4052c07b025a)) (q (w 0x20dc3898b5b1016 0x1812065c031000a 0x11bc28f8521086a 0x120c1fa88ab097e) (w 0x18fc1e783810952 0x20dc38980a502a2 0x32c32286130e66 0x202c03d8b5b102e))) (q (q (w 0x16d2065c0190062 0x18fc40c858900ae 0x16943d240d98f1e 0xe406c819112c2) (w 0x1fdc3a886bd1022 0x32c3228813120e 0x20240a8807b014a 0xc440b87f5000a)) (q (w 0x1904018c019101e 0x2960d68c6080f7 0x2eda065c1b30d39 0x23043d640d989de) (w 0x46e22f84910f3e 0x116422d840b1691 0x38c06582a683fb 0x2732065c25b16d6)))) (q (q (q (w 0x1dea10fc18d159a 0x21ec0fe423787ea 0x8fe56b8a4483fb 0xcfa123c8b31021) (w 0x92629582630dae 0xf4a125c2cd1011 0x153c4974257963e 0x171c034806f0502)) (q (w 0xb8c39982f30b96 0x21407886610c26 0x171c20f840480d3 0x12fc56842b38b96) (w 0x1dd42ba83810976 0x162445c87350a32 0x75c45d85a68593 0x196c16482ef05da))) (q (q (w 0xd4c07180e70c26 0x34c04b891908ce 0x64c57184ac83af 0x1a4328845f0236) (w 0x77c2e386cd0502 0x96c1db852303ee 0x184c1718733112a 0x12a034c70b0116)) (q (w 0xaca025c64f0cce 0x1bec0878317167e 0xc14086d10eba 0x7dc0ef85c70d9a) (w 0x225412d83b70a46 0x197c36a861305c6 0xe3858091106e 0x23c2087c38110cd))))))) (q (q (q (q (q (q (w 0x23ac4c2411b87ce 0x22742be89b283bf 0x13dc22f84ad097e 0xcaa164c26f0822) (w 0x25c09881950362 0x57a0d8c0051012 0x1b9c1a442eb8a4e 0x24c2176c0970122)) (q (w 0x196c153825d04aa 0x144447342ef8c26 0xbce1fa85df1412 0x65415387650549) (w 0x8e43584317804e 0xcac444826503ea 0x19b2132c13100e2 0x222401681f50caa))) (q (q (w 0xca604881350656 0xd3c43d8a510499 0xc5c0a1424d867e 0x50e34086c1027e) (w 0x199218bcc851751 0x3412024c0490c9a 0x1541954333946a 0x29942fb4055973a)) (q (w 0x7c21a2c8370e42 0x76c02a41f197a2 0x48e2f0812280ab 0x22cc187804f0401) (w 0x11a4339404f917e 0x11a406c8d588403 0x44e0898abd15c6 0x14943978ca71369)))) (q (q (q (w 0x171c18783f51012 0x1784250893905c2 0x3c4360825b0a66 0x46a170c61305c6) (w 0x46e1f6843b08e6 0xd2638486c111e5 0x334c02289d313c9 0x3c4360856d032a)) (q (w 0x29921a7c6130e66 0x146a1aac829157a 0xf041a3872d0a4e 0x11a453286d3192e) (w 0xd6641b872107b6 0x2c1a1b7c91f0da5 0xe262c4838389ae 0x114425f8a370911))) (q (q (w 0x21121c5c8370e42 0x146a1c6c7b715aa 0xb8c2e583f518ce 0x1ebc3d3438f8c26) (w 0x14d430543a78dd6 0xee612d85e116aa 0x24f21e0c4710409 0xc4c56543c58a96)) (q (w 0x66e0cd87de8793 0x1f7a0f5c1eb0fbd 0x6743ef41ab8356 0xf3645a87de833b) (w 0x1f7a122c2450fbd 0x253c3ef42438486 0xfde4a887de87cb 0x2aea203caf30fbd))))) (q (q (q (q (w 0x2f8c3ef440b842a 0x89e11387de882f 0x1f7a20ccb290fbd 0x29543ef441d9142) (w 0x10ae5b787de884b 0x1f7a21acbe10fbd 0x2f743ef4437981a 0x11564e787de88a3)) (q (w 0x1f7a236ccdb0fbd 0x1ec43ef44759a7e 0x123e5fb87de88f7 0x2e8a24bc2150ea5) (w 0xa4c3ef4499842a 0x127e60387de8527 0x1f7a250cb170fbd 0x85459c44b19222))) (q (q (w 0x132631b87de896b 0x1f7a266c9df0fbd 0x8540f7437386e6 0x11fe23f87de83df) (w 0x1f7a268cb950fbd 0x302c3ef44d38dee 0x135e47e87de89ab 0x1f7a1f9c3f30fbd)) (q (w 0x9043ef44d9940a 0x137632587de8483 0x1f7a008c0110fbd 0xa143ef411f823e) (w 0x67e0cf87de850b 0x7b226fc57b0fbd 0x5c3ef41ed842a 0x85643c87de802f)))) (q (q (q (w 0x1f7a164c2c90fbd 0x95c3ef41f183e2 0x13c6002880884af 0x13fe3418b8d0c55) (w 0x59402b80530441 0x42408286c880a7 0x74c18782f0820b 0x198417182c1174e)) (q (w 0x3c430984f30d82 0x9443a1410984b6 0x2a3a19ac30f066a 0x11ac513450380ae) (w 0x14d619a88be8a17 0x87a2a2c46b0bed 0xc43e4421f8682 0x6541a0890c8a8f))) (q (q (w 0x8c4115857387a2 0x152c2c085870b6a 0x5a4042832c8aef 0x34c0e38477029e) (w 0x1ccc2bb81d1076e 0x96c3a386130e9a 0xa543fa880f1026 0x15de35e852f0a8e)) (q (w 0x205a2bcc169170d 0x15de31e8b710aee 0x10ec404845f1519 0x203c23b815112d6) (w 0x46c39980c68af7 0x204a063c54b0c26 0x187c40b880d0af6 0x18f45b885470aee)))))) (q (q (q (q (q (w 0x9322bbc6470237 0x2a41ca824d890a 0x11f440487a5079e 0x202c4d1812308d2) (w 0xe5640c856d06e6 0x268c1c580f50391 0x21412687a508fa 0x20341dc82a503da)) (q (w 0x3c436085190ece 0x1fd440c861305c6 0x48c38741c9832a 0x7b4126438b8ada) (w 0xa540e48961013e 0x11a413489a2813f 0xe541c5809f1012 0x16b42a385190e36))) (q (q (w 0x2064406880f0aee 0x25ec4b0409f8236 0x48c1dc87bb1016 0x15dc2d6856d102a) (w 0x14643b3880d101e 0x184c17180f10d82 0xa543fa811b1032 0x5a469541c98a8e)) (q (w 0x53c0a689a301fa 0xdba0f6c0a90592 0x9a64048d4308d2 0x151c14a81c903da) (w 0x201c08d8819101a 0x1b432b41c9813e 0x3c436082a1054a 0x195a0f6c045032a)))) (q (q (q (w 0x74c18782f104b2 0x72402281ed194e 0x3c438d8661051a 0x206404f88070a32) (w 0x46c3fa880f101a 0xf8c4df878e808b 0x201c3a780850276 0x13c40a8829508ee)) (q (w 0xfa40b2409f901e 0xc443a5868d0d0a 0x2145518869061e 0xa942a985e90bd6) (w 0x11a40a889cd00c6 0x3c436088f3032a 0x1a14029411b89e2 0x1ab418783110d1a))) (q (q (w 0x27c2a3405381e2 0x203402284f108d2 0x27e31f8045902e 0xa820e4c18d1689) (w 0x313c5aa81ed8ad6 0x3c436085190ece 0x152c0ca853b0a42 0x202212cc6130e66)) (q (w 0x2e1c3d284711686 0x51c043416d82da 0x1dd440581c7099e 0x1eec41b87130a32) (w 0x202405484f6810f 0x21c6a987a508e2 0xee422f816d0752 0x1b0428c876711c2))))) (q (q (q (q (w 0x1fd430982e301e2 0x232c5c340879032 0x114407808712c2 0x27c40982950a8e) (w 0x11640b80450c8a 0x65c36a40878c76 0xd3c403409f8f92 0x18720a3c7f5101e)) (q (w 0xfd429e82dd0a92 0x21422d84590682 0x1ccc07886c1054e 0x283c4c641978c26) (w 0x2ef412d80f10d82 0xbc64bb870e8593 0x65e0cb84910f49 0x2024178829b0116))) (q (q (w 0x3c4340825b013e 0xaf43e4880f008a 0x20343e482c9177a 0x5ac3c742c98fea) (w 0x1c9c614416b8f76 0x204c40c84771016 0xb2404386bd101a 0x3c433085190eea)) (q (w 0x2dc43fa88370e26 0x202c53a85988593 0x2dc2178c81909e2 0x1fd400282f111ea) (w 0xbc6164852f010e 0x2034409847716c5 0xb240a882f1061f 0x92a164c0450c86)))) (q (q (q (w 0x1af404f880b16b6 0x3c434087c9101a 0x21c4068819177a 0x2dc204fc0450c86) (w 0xa7c0b5424b8d7a 0x2064405847707e2 0x21c3fa880d1026 0x92c04f816b8592)) (q (w 0x16bc29e409f96e2 0xf9c1e88acf0682 0x202c0ca84c507da 0x203c40988191346) (w 0x184c39985190eea 0x114321809e853f 0x1f2426280c8813f 0x1fd441b8713101a))) (q (q (w 0x1af404388191016 0xf4c2be8b448193 0x8bc006800b1382 0xb2414a80c9029a) (w 0x3265b8809f02a2 0x5445c389c31525 0x19fc1748412845f 0x29f456f82a7061a)) (q (w 0x13140d8809709f6 0x22e4278880d0f92 0x1b0435685190eea 0x2bc0ca80f10cc2) (w 0x201c35e880b11f6 0x203c3fa8819069e 0x13c416480870c02 0x21e0648045013e)))))))) (q (q (q (q (q (q (q (w 0x13c406486bd028d 0x21a0d8c2c9013e 0x3240a381b102d6 0x190c04f84f10592) (w 0x2d6c1664087808a 0x764552409f9016 0x51e1ae886e8193 0x1160228641010d)) (q (w 0x144423381b3051d 0x1b941d98a0f059e 0x13c440687c9012e 0x14643ba88fb015e) (w 0x21e12d80f10d82 0x2d6c40c84c505b5 0x5ae40687c91016 0x1f6c42b80970811))) (q (q (w 0x846108878e8363 0xdb2147c3730f91 0x205c406880b08d2 0xefc02285330593) (w 0x11447f86bd1012 0xb6e2bc87a4859f 0xb3c5b842e98f76 0x11401287c8859f)) (q (w 0xc36022801105e3 0x202428b8d530f49 0x1ed21a7c81704b6 0xd3c3fa408f811e) (w 0xc3618682cf05e2 0xc341788151061d 0xc34002834e861f 0xc363fa830f05e2)))) (q (q (q (w 0x1b045b585790275 0x1784234860d0ede 0x18f400888191012 0x15e44b0430f852a) (w 0xc3e40b8295061e 0x4440c82011011 0x203418787bb0c7a 0x1fd41868045102e)) (q (w 0x4ec196420185e2 0xc3e27882950af2 0xcb60b08b1b1525 0x8043fa825b061e) (w 0x1914186420185e2 0xd145de42018402 0xfd43d042f19a12 0x206417089391016))) (q (q (w 0x96c3e4856d0c7e 0x184c1718817059e 0xc3602280250fea 0x150c25f8a171015) (w 0x206421c82cb1272 0xb8c18687bb0c7e 0x1fd412d88170c26 0x32419942cb859e)) (q (w 0x14405831f012a 0x1784084409589e2 0x92c04a40c99032 0x13c42b6880d08d2) (w 0x184c17188370e0e 0x1cb40ec8654812b 0x100429283370c32 0xb8449c85c71016))))) (q (q (q (q (w 0x25431f88190bc2 0x1d1c309877505c6 0x15b43fa881704b6 0x13c402282010a66) (w 0x117c0bf40958596 0x24e408486cf07ea 0x15b431e88190bc2 0x1d9c12d80450a66)) (q (w 0x184c17187f50e8e 0x11a431e80c88213 0x14cc2b681091012 0x205c3fa80950402) (w 0x203402280250f92 0x32432280948193 0x32607a8a40812b 0x114295863d088d))) (q (q (w 0x8dc46d4109812a 0x21f438385df0d4e 0x20dc1f684ad00c6 0x14cc1df86bd1016) (w 0x18f44098b7108d2 0x2544488809101a 0x74c10e417f808a 0x1b8c0c685b3194e)) (q (w 0x1ab40b480d10ec2 0x12b426084c30ece 0x146407883ed05e2 0x187c35e89bd1016) (w 0x11a4295863d1026 0x1f2408488911012 0x25840228095004a 0x20340bf8b71052a)))) (q (q (q (w 0x18fc40b87f50c7a 0x111c29583f281a3 0x21448c41098a56 0x1eec07a817f829e) (w 0x206423489411346 0x74e4488809101a 0x14ac124855f13f9 0x940e987c883b3)) (q (w 0x74e0688045012a 0x1ca43dd81691a05 0x205a100c42f04a2 0x2a0453741d383a6) (w 0x102c2598397067e 0x74c1da82630c2e 0x943e480d10212 0x25414a80450a56))) (q (q (w 0x18c36081ec81a3 0x152451141d381e2 0x14ac0e989cd031a 0x14ac0e689fc83a7) (w 0x258404d80ce839b 0x203423481d3057a 0x54401287c9102e 0x8fc31e81cd09e2)) (q (w 0xa5402280d1000a 0x1df404441ed812a 0x7b211bc0cf0516 0x80457b41ed8c7e) (w 0x33c0e681d91016 0x74c15e89610136 0x206407884690cc2 0x14ac3fa8817101a)))))) (q (q (q (q (q (w 0x1f240f684f102a2 0x344002823f004a 0x73604a8295008a 0x185c20584b30295) (w 0x4240e683b504c6 0x14ac068815103da 0xa5401280950f92 0x7241534025808a)) (q (w 0x58c2bc8160812b 0x71c37582da81a3 0x2064405859907fa 0x246c0224163901a) (w 0x71e1a0896c808b 0x2022022c04516e1 0x2b720e6c01102c6 0xc9440541d38732))) (q (q (w 0x1120ecc80d1032 0x9432080250c86 0x201448e89aa804b 0x2e243ff88010c76) (w 0x11601288b90e6a 0x19420f6c63b0a8d 0x283c2f885e70366 0x14740af86d50766)) (q (w 0x2064147881112ae 0x3c43608681052a 0x7b412d88b90e6a 0x943ac88090fea) (w 0x255c07580028403 0x94407880d1022 0x8045b840038c3e 0x116022854681d7)))) (q (q (q (w 0x2d6c408806913a9 0xa54407880d1026 0x96c012861305c6 0x1f240f6804501d6) (w 0x1fd40018b76808b 0x3ac02287f502d6 0x283c0d9867e8007 0x13c407886c10766)) (q (w 0x57c2f387c904b6 0x171c45c87350bc2 0x96c30982e30a46 0x1140f68818808b) (w 0x203c3fa88fb015e 0xe01280031022 0x8a022c8ab0f01 0x13440e883d11592))) (q (q (w 0x1ff430987330eee 0x9440087ff1712 0x34c006814e8047 0x13440e883d1076e) (w 0xe001802316e2 0x7606980f50039 0x214a011c63f0005 0x261c28e4069919a)) (q (w 0x9414a80231032 0x2042001c7f50006 0x204c403880b0a1a 0x2fc2011c80f1032) (w 0x255c2b78b9d0b62 0xa5440788131022 0x1ccc07886ad0fea 0x9445c87350c26))))) (q (q (q (q (w 0xb2440440038006 0x14cc1df828f1572 0x14c400c863f16e2 0x32a075c0250006) (w 0x32e04b86d501ce 0x8ba073c63b01d5 0x414070880b0c7e 0x145c3d285790f76)) (q (w 0x96c00c88170f92 0x39c31d84f10fea 0x23fc5b140e18006 0x190c073c813101a) (w 0x1f2401880cb1012 0x1b0434080030a66 0x2ef2065c7f501e2 0x20340e680eb851e))) (q (q (w 0x1c1c0708003025a 0x4163fa80cb106e 0xbf428b82db0751 0x190c0708025102e) (w 0xc0088809025b 0x4143fa825b0196 0x6345d780868197 0x1f2401883b30c02)) (q (w 0x3c436084f10a62 0x3840018819004a 0x1f22043c0cb0fea 0x21c32180030032) (w 0x52c00e81628033 0x1c1c27881510fea 0x96c096401d906e 0x6400e84f10fea)))) (q (q (q (w 0xc200cc0e10196 0x20443e482531426 0x9400c87f51026 0x41c0c282c8803b) (w 0xd14404836d0756 0x14cc1df8ab90de2 0x204c406881707da 0x17f4001853116e2)) (q (w 0x96c01288110e86 0x187c31d80190fea 0x256c40640038c7e 0x20642c485750702) (w 0x1cd40ed88130006 0x943fa88111172 0x12dc40540878032 0x24e425f84a307ea))) (q (q (w 0x32e1c080d314d6 0x16242ba808712ca 0x204440c81db0bfa 0xb8c28c87751026) (w 0x6445c87350c26 0xc3fa825b004a 0x49c21884148007 0x23c2043c4eb1a16)) (q (w 0xf9c32485e306ca 0x3bc0768b4d114a 0x1c1c23480871016 0x34c30982e3106e) (w 0xc2c3dd83df17aa 0x96c2fe874302de 0x643fa88131022 0x13c40028151004a))))))) (q (q (q (q (q (q (w 0x2ad45e540038006 0x15d40658817188a 0x17f42c489d901a6 0x7440c825b03b6) (w 0x1dd43fa88131022 0xb8c07886610a32 0x6445c87350c26 0x17b2001c003004a)) (q (w 0x6647384ad0846 0xfd42bc80650f75 0x9bc4e087a51016 0x25ac21d880908fa) (w 0x187c407880d102e 0xc3fa82950f92 0xc441b87130a5a 0x1f2200ec813004a))) (q (q (w 0xc4012806583e2 0x287440640cb82a2 0x3b6065801c81c3 0x17bc14c841f0895) (w 0x329c013876314d2 0xb141608235125e 0x2e74195846913a6 0x205c0ca8259143a)) (q (w 0x1d9c30f880f101a 0x3c436086ad0a32 0xc0ed88370e0e 0x20443fa80ed09e2) (w 0x764098025003a 0x2d8a076c1ab1631 0x204c00e880d1236 0x3be323801d8c76)))) (q (q (q (w 0x76204fc26f013d 0x202404b86d503ae 0x1fd414a8b71013e 0x206440888130006) (w 0x3c4340852d101a 0x7c204fc025003a 0x27c3e48025184e 0x14643ba83890f76)) (q (w 0x9440888130fea 0x27e406801d1032 0x2b1c07180270095 0x1fd447f88090daa) (w 0x1a0404f880d1026 0x20344098b6301e2 0x11ac07589a28097 0x15e400887a51012))) (q (q (w 0xe243dd804b0f92 0x204c3fa85190eea 0x7440c80251022 0x350a025c09f101a) (w 0x1454372834107a2 0x12c00284f1101a 0x94025815100ca 0x1254207843e8097)) (q (w 0x1962e485f309ca 0x12e01280ed0095 0x1a4464b875f0031 0x2d7c11c82350306) (w 0x1fec330833907da 0x1804001880f01e2 0x20642c4880d01de 0x12c0ed8813003a))))) (q (q (q (q (w 0x27e01288110fea 0x325c40583630191 0xe043af8019098a 0x15d439686db0f76) (w 0x1f24293838916be 0x1fec3ba86610e6a 0x146407888b904a6 0x27c29981db0b12)) (q (w 0x3bc30087f50006 0x206401288111026 0x66025880d003a 0xac11c8235125d) (w 0x654195833913a6 0x27e07886c109e2 0x239c1f3841f1595 0x1bac4ba8365192e))) (q (q (w 0x149c396868b02ca 0x2d7c2ba804d013e 0x1c1c39a8bcb0712 0x94c3fd87750cc2) (w 0x146407888371172 0x12c0ed801909e2 0x204440c880d0b12 0x743fa80031026)) (q (w 0x660778601004a 0x354c00c401d8c7e 0xbd40b687ba8097 0x11c4404826f1016) (w 0x12c3d2896111c2 0x1fd4001852d101e 0x206440888130032 0x1dd401887c9102e)))) (q (q (q (w 0x1c4c07886610a32 0x12e0128295106e 0x25ca04fcd530f91 0x28a423880c9843e) (w 0x27e04f87a512c2 0x1c1c02580111012 0x1f2407888370d82 0x6414a8031102e)) (q (w 0x12e00c8643003a 0x64071c6430a8d 0x1e3c5f2804e81d7 0x13e2c481db10d6) (w 0x2c6c4b082590a69 0xc40b8819009e 0x1dd43a6850701d6 0x22e439a80f10d5a))) (q (q (w 0x7428c88111026 0x12c3fa8295004a 0xc32180188007 0xa2200cc63d0007) (w 0x96c00ec81708ca 0x190401280190fea 0x1914001404b8006 0x1ee03d87c8809f)) (q (w 0xbd417440eb8006 0x20644d1880b08fa 0x9bc134880681db 0x14b414a80ed06e6) (w 0x198428c87750096 0x1fd441b871301e2 0x2064012881101d6 0xc40683270032)))))) (q (q (q (q (q (w 0x25ec3dd404f809e 0x202447989230f4a 0x12c296829504de 0x3ac36085190e36) (w 0x6440780f11032 0x205c406804f004a 0x1eec10888088097 0x268c596846900aa)) (q (w 0x1ab440b804b1016 0x13c3fa80f10cc2 0x203c012881101d6 0x190440680191032) (w 0x12e00186450006 0x9c14c89ef0091 0x14c02889c70e86 0x2d7c19589d3058a))) (q (q (w 0x2e740ca811b11e6 0x32c40b87c903b6 0x198436086ad0062 0x13c441b870701e2) (w 0x1fd402580251022 0x203400c8819101e 0xc32280030c82 0x201c07a8d608093)) (q (w 0x3b453283731a8a 0x14643ba871b101a 0x20dc38980f10cc2 0x44404809f102e) (w 0x1243fa87c9102e 0x1c1c07886c10062 0x9400c8811106e 0x1bc44fb4011852a)))) (q (q (q (w 0x196439f828d100e 0x96c2f08501019a 0x12429980030b5a 0x14643ba87670e36) (w 0x19840ed8b5f0d82 0x6440c87f501e2 0x13e48d80488097 0x329c50d818f1749)) (q (w 0xd6419a88090cb2 0x1cd43608775093a 0x19840ed8b5f1172 0x146438d828d01e2) (w 0x291c039850480a3 0x131423984691326 0xf6c028880b1346 0x12c027880707aa))) (q (q (w 0x1fd441b87130092 0x205c2ed80191032 0x4401280031022 0x592025c0cb0023) (w 0x9c345824700ae 0x1404066892f0306 0x24e440a820500e6 0xc42fe825b0bc2)) (q (w 0x1b0435685190eea 0x76c5af861305c6 0x3c4330804b1022 0x6440c87f5004a) (w 0x13c440b880d08d2 0x6e4441404f8022 0x146162818f139a 0x1a1c34a82eb0d1d))))) (q (q (q (q (w 0x164449340538d06 0xc4436f838301be 0x3c433085190eea 0x1560ed846900a2) (w 0x1b0416380c91451 0x15e41b870701e2 0x15402b850302c9 0x11a4027805100a6)) (q (w 0x1ab40248533101a 0x4427888b90e6a 0x76c5af88170062 0x3c4330804b1022) (w 0x6440c87f5004a 0xc32080030c8a 0x2d12008c7e10007 0x29c5b0827309a6))) (q (q (w 0x9611980108033 0x29c0a78aef01f9 0x126559846e8063 0x38c025c02516e1) (w 0x201c6208980809f 0x12c01280519026 0x1772025c011009e 0x342401f404f84a2)) (q (w 0x1352029c80d1016 0x18f4025405596c2 0x326322804a813f 0x12a065c3d501fd) (w 0x13f4406407b80f6 0x20346a28032819b 0x37e49c8c1c8067 0xce025863d0065)))) (q (q (q (w 0x38e4058c5f0f49 0x3ae03d81511385 0x3b63c78025173d 0x3be00187e115de) (w 0x3d603d804b0c8a 0x3f631e84890d89 0x190406480f50065 0x3bc03d40338096)) (q (w 0x23644f8805e8193 0x30c17281810cc6 0x11741418009029a 0x2ac27b841112de) (w 0x324019807b0022 0x203449188188067 0x20243dd805f902e 0x27c28c871b0066))) (q (q (w 0xc45cc40338192 0x440198807101a 0x1ea008c02500f6 0x191400840258062) (w 0x20bc48c40118096 0x9601280ec8063 0x1ec19680eb0021 0x9402586450022)) (q (w 0x12c32280030fc2 0xb9c001c04b0c82 0x204c5f288168023 0x7ac1cc8256804b) (w 0x12e5b880338006 0x205c4ab80491289 0x12628388931022 0x1ee5b881d10096))))))))) (q (q (q (q (q (q (q (q (w 0x204c40781c906f9 0x141c44988171022 0x1ee025807b013f 0x217c42a862510c9) (w 0x2e605c80028157 0x1f6a061c63b00f5 0x148c42b40c98c4a 0x203c312881881d7)) (q (w 0x30c076c8131022 0xa061c1d10096 0x9ac00140ef84ce 0x3fe18d800281eb) (w 0xa082c3190005 0x7ac001411b83d2 0x3de07b8002825b 0xa07cc0f90005))) (q (q (w 0x3cc001414d85fe 0x57e180800281e7 0xa0b1c3050005 0xc0c0014165860e) (w 0x5b6190800282d7 0x78a0b7c3090005 0x4413041818022 0x6ce1368002830b)) (q (w 0xa0e4c1e50005 0xc7400141cd85f2 0x766303800283af 0xa0edc78b0005) (w 0x2d6400141e3880e 0x7a62fa800283cb 0xa0f0c01103c1 0x107400141eb8832)))) (q (q (q (w 0x7c62cb800283db 0xa100cbed0005 0x24ac00142059626 0x87e21280028423) (w 0xa117c94d0005 0x1f7400142479772 0x94e00886a08493 0xa09bc1370005)) (q (w 0x1154001425998ba 0x98663a800284b7 0xa131c9e70005 0x2804001426793f6) (w 0x9ae308800284d3 0xa136ca870005 0x84c001426f88da 0x9ce57d80028427))) (q (q (w 0xa141ca0d0005 0x2f34001428988f6 0xa6624b8002851f 0xa163cc550005) (w 0x9c400142cb931e 0xb3e250800284e3 0xa16dccb70005 0x282c00142e1927e)) (q (w 0xb9e258800285cb 0xa174c6150005 0x29cc00142eb9396 0xb7e16f800285e3) (w 0xa17ac98b0005 0x46400142f9899a 0x2c605880028233 0xa17fc0110ca5))))) (q (q (q (q (w 0x23bc0014301953a 0x7be0f780028607 0x1aca182c47f0005 0x135c00143078022) (w 0xbde17b80028613 0xa114c2290005 0x7fc001430d89b2 0xc3e587800283ff)) (q (w 0xa188c8870005 0x19d400142418482 0x47e08f80028633 0xa142c2850005) (w 0x298400141498292 0xc763ad80028637 0xa18fc4df0005 0x1a5c001405b80b6))) (q (q (w 0xaae15580028643 0xa192c01108ad 0x4458240038dda 0xca60088328864f) (w 0x9920a1c0110285 0xfdc0c540118022 0x1bc3df85ca84cb 0x992199c09100da)) (q (w 0x34c0f8c30f03e2 0x20243f083358daa 0x30c07886810eb2 0xce61c08256866f) (w 0x1f6c3ea85231356 0x139c19b87d70fa6 0x1ec061863b0a0e 0x7fa061cb710096)))) (q (q (q (w 0x203c40c80f70a46 0x30c409881115da 0x1dd4273807b0c76 0x1ee02585190a0e) (w 0x342c2d485d10c69 0x5b417884eb11a6 0x18c455840c381ee 0xd4c40b42f19322)) (q (w 0xbc440481df012e 0x1b540ef42f18c3e 0x34c0a685cd1012 0x1a0430f852d05e2) (w 0x1f24406881301e2 0x1ee20efc04b00f6 0xbc63f887f31246 0xcfa0efc1df0c8d))) (q (q (w 0xcde1e783930f22 0xe0442487410ae9 0x141c27383cf066e 0x90c31d884103a2) (w 0x77c0f4818b08a2 0x72403d804b0a5a 0x17340a682fa866f 0xd3e1218450868b)) (q (w 0x15d429b83c71041 0xc9469a858903fe 0xfd44b68585184a 0x1b5456380d3073a) (w 0x1a0428c8775012e 0x2e0428384e701e2 0x20240e8880d1602 0x77c296863b068a)))))) (q (q (q (q (q (w 0x77e03d804b066e 0x1f2440683350415 0x18ec0788681102e 0x1ec30f87591012) (w 0x3dc0f841ff83be 0xcd43e4420b85e2 0xcd43e8420b8416 0xdd4404820b0fd2)) (q (w 0x1464078871b0d02 0x77c03d804b0a5a 0x9bc3c641ff83fe 0x82e3f783f104ca) (w 0x1fa210fc21f1295 0x1a0410f83350416 0x7a43ac880901e2 0x1ec025852d03fe))) (q (q (w 0x8120efcb7103be 0x1ec32381030186 0x1f22061c04b03be 0x1ec06181030036) (w 0x6740e7401b83be 0x15d41c08a410ace 0x7c2c4850709ce 0x204c07b80dd0486)) (q (w 0x206408188fb16e6 0x7440e4818b0c76 0x62a00fc1e91022 0x3dc0b181d7044e) (w 0x7a400f810316e6 0x14b403d81df0036 0xf84175401b8096 0x12e5b08b44803f)))) (q (q (q (w 0x1ee16b819b0231 0x6c061c23316e1 0x37612284508037 0x17e28c871b00bd) (w 0x62c08287bb1012 0x90431e875901ba 0x20a20cdc16b0036 0x11a43ec885513ba)) (q (w 0x73e404879311d6 0x205c60e89571621 0xfd4082818b069e 0x4b41ce861305c6) (w 0x75e120816b0c7a 0x1f120efc1c31755 0x17120ffc8191a8a 0x82e3df87f3189a))) (q (q (w 0x75c18581ff102d 0x5ac406819b0c7a 0x1b543e4419b8036 0x1d6440482f103af) (w 0x1464078871b0d02 0x6c31e880d03ff 0x201c156851a843f 0x1a044ab88110f92)) (q (w 0x3dc10f81d101e2 0x66e0cd812d01a6 0x87e4578771067d 0x203410f8b2b039d) (w 0x17345e983f5081e 0x66e096852d0336 0x18f40e7c2510039 0x6c0cd812d044f))))) (q (q (q (q (w 0x2124484838e84cb 0x2fe05f8854855b 0x2fc2f08c4310ad 0x99406e828885af) (w 0x6c0cd814d039a 0x66e0ef880c81bb 0x14bc17385b70455 0x1f82132c0dd0036)) (q (w 0x3320ebc68103ae 0x96c40481d70e4a 0xbe40e1824504da 0x57c0b780d301ee) (w 0x62c0ce8b92819b 0x99406680f5082e 0x37400d82410066 0x105c07f81fe819b))) (q (q (w 0x2e411580f701a6 0x77c406801b01ba 0x6c06e822b101a 0x3fc113815e81ff) (w 0x3fe06680dd0036 0x67640481d701e1 0x5bc2e681d781a6 0x105c11541df8a5a)) (q (w 0x33407f81df01ea 0x2dca066c01b01ba 0x6c096805d80ba 0x3fe0e184dc81bb) (w 0x201c1ce8347134d 0x3dc3e4809701fe 0x3745768b73101e 0x6c06684f10fc2)))) (q (q (q (w 0x334320801a819b 0xc345b082b0819b 0x57c1368323045e 0xb941158481048e) (w 0x33206ec12d08ea 0x37c15641c38466 0x10ac26a8251102e 0x190430982e316c2)) (q (w 0xe741fa81d10c7a 0x37e06e89e901ba 0x37e06f8b611725 0x18f40d9826312a9) (w 0x66c06f41df8c82 0x70c06e852d03be 0xaea06ec0cd0036 0x8ac0a68b61086a))) (q (q (w 0x8cc0cd80cd01ba 0xb9a00dc0cd0036 0x33629782cf0c66 0x33406ec1d10091) (w 0x25c204fc0cd013e 0x3360078b35144a 0x4f440840df9996 0x191c04f8b70827b)) (q (w 0x1fac31287f2813f 0x141c27380228337 0x11a437289848387 0x1f241a0835d1012) (w 0x205c409861f07a2 0x5b41a7828883bf 0x20320ffcaed16e6 0x2ef404f81ff03be))))))) (q (q (q (q (q (q (w 0x37204fc647101a 0x25c4c240dd825a 0x1c2c3ac880908d2 0x77c5a3880883bf) (w 0x1f2438588130eb2 0x37404f80d30c3e 0x6843e4409f8c8e 0x27c27887e1102e)) (q (w 0x351c412409f89a2 0x2d1206ec853107e 0x1a043808809019a 0x33641b871301e2) (w 0x27e406809f1779 0x33d20d0c45f0515 0x20dc3858713013a 0x1b7441f409d9012))) (q (q (w 0xf441a0896d07fa 0x2b1c3b4802708ce 0x77e0788681012e 0xac04989050fdd) (w 0x27409f86d50282 0xae07886811012 0xce20ffc63b013d 0x148c31289ab03a2)) (q (w 0x20fc41d883d108a 0x14bc184850709ce 0x6141c286b6844f 0x1714233846104f6) (w 0x1fcc2fc8cbf1356 0x3943f787ed0f7e 0xac31783fd03be 0xefc11387591012)))) (q (q (q (w 0x184c171850709ce 0x15c2015c52f0612 0x1f5448a890f123a 0x141c27387d30fb6) (w 0x6c015852f0612 0x26e410a402b83fe 0x95c4048cf50702 0x1c2c47c86810eb2)) (q (w 0x1f2409688b901e2 0x6c09681f101a6 0xd3c490418583fe 0xd3c69841df907e) (w 0xe8c4d7421590c2 0xf3c1a0839f12da 0x2b3a113c09707a2 0x1fbc3f683e70b12))) (q (q (w 0x1b540748226845f 0x247c2628467045e 0x23b434081df042a 0x1d6440488b901e2) (w 0x7a430081c90316 0x23b456741df8a5a 0x22e425683e707da 0x1f5c42587db122a)) (q (w 0xac0c284d103be 0x7fc04f86010036 0x16668f80588057 0x1641f080dd10b1) (w 0x94c2a78b5081bb 0x148c0fb82810bca 0x347c4118d210efe 0xc241f083e71042))))) (q (q (q (q (w 0x224c28c87750a5e 0x61607484c50a0e 0x1a4412832710b1 0xb3407280e9030a) (w 0x139c29783090882 0xf0c5fe40698a0e 0x2b1c07280e9094e 0x1a4404870107fa)) (q (w 0x13144a1836b01ba 0x139c66f80d9176e 0x2be4340871b0e26 0x3c428c88370a0e) (w 0x1a62978b810612 0xb3406cc0d30555 0x3764098cdd16ea 0x3720efc30508b5))) (q (q (w 0x37600d81ff0056 0x3744048a790005 0x4fa06ec02b15f2 0x347c56740d981b2) (w 0x13141b583e107ce 0x204c5ba8cdd09de 0x14643ba871b0c02 0xac0348b8101ba)) (q (w 0xae04f801b03fe 0x3409581a10dc9 0xf4426e80150682 0x23ec5b98d0d100e) (w 0x54427887e10f92 0x2062015c80d0056 0xc33b871b09de 0x18f43ac880908d2)))) (q (q (q (w 0x6c01588171016 0x1aec19c89b88007 0x1d644048a650e36 0x202c00187f3098a) (w 0xac31e81f101a6 0x1f2409688170036 0x174406802b0c82 0x7aa001c12d0056)) (q (w 0x2d9c06c40698a5e 0x3c423c868107aa 0x205c31e89a3100e 0xc3e487e11016) (w 0x1904406801b0056 0xac096805d0056 0x17631e802a8007 0x205c4d184691319))) (q (q (w 0xac320801b00ba 0xac07f8b73101a 0x201c12f880e813f 0x195a06cc8170fc2) (w 0x74146855504ba 0x205c3f088071016 0x1c6c07886811032 0x6c02e87c90a32)) (q (w 0x2d4a00ec003013e 0x36414682190aaa 0x205c403880b1022 0x1c6c07886811032) (w 0x1f2441b87070a32 0x27c00d805d003a 0xac320880d0006 0x1904021884e803b)))))) (q (q (q (q (q (w 0x2dc38985150262 0xd1c1c388370dca 0x203c40588070f92 0x7427887e11022) (w 0x6c0158003013e 0x7ac00ec2330007 0x3ea015c01b0a5e 0xac021c2cb00b6)) (q (w 0xae001801b025a 0x1b8c43e83fb1325 0xf6c4dd86570c92 0x201c1c383d50aaa) (w 0x3c4340837b0806 0x37c122824680bb 0x1f3204fc2290856 0x15404f805d1812))) (q (q (w 0x2ef440b805516e6 0x7401580030036 0x26ec2aa832680ab 0x31e440f803509e2) (w 0x20e4424884f1212 0x139c02a87d1108e 0x7407885070d02 0xbda00ec01b0056)) (q (w 0x14b400e81b30856 0x76001801b0056 0xae31d86410611 0x11202ac52f1022) (w 0x62c1698119031a 0x176456807b04de 0x74418580d302c9 0x15402e881280f7)))) (q (q (q (w 0xc00e8641101e 0xfb40c24055901a 0x11044158059059a 0x1765c08bb707c2) (w 0x944690807b02f9 0x206c4138abd00b2 0x1dd438982e307c2 0x20dc309805d176e)) (q (w 0x6c409863b0a32 0x74297802b00aa 0x1ee291832680bb 0x17600e864100b9) (w 0xd1c1fe83870e45 0x203c40588070f92 0x1ea04fc4f11022 0x141c32f84e70aaa))) (q (q (w 0x31e440f88371376 0x1f4442388391092 0xac02a809f00ba 0x6e00e801b0a5e) (w 0x6c320801f1025 0xe4068003003a 0x6e07c812d0171 0x27a400ec3730005)) (q (w 0xc08f801b01f2 0x7e18283d08037 0x3f4024402b80d2 0x34c26881d11012) (w 0xf44006814f01e6 0xc08f801b0056 0x216c091885c8093 0x12242bc838c80ab))))) (q (q (q (q (w 0x1541c38993114e 0x16b440583fd0416 0x202405d83550226 0xb8c28c871b11ba) (w 0x15608f802b0c26 0xd1c65f83fd089d 0x20e4424805d903e 0xb8c02a87e9108e)) (q (w 0x2024024861311ba 0xc08f801b0056 0x202c23487848093 0x18f4436880f100e) (w 0x1f842858a1e80ab 0x15408f81511012 0x1240a884771012 0x156001801b023e))) (q (q (w 0x154423805d1071 0x11dc30988dd05c6 0x12440881510fc2 0x47c404801b0056) (w 0x214190401b8006 0x20244ca817e8093 0x203400180f9023e 0x15600180f918ee)) (q (w 0x168465c80c50c69 0x57c07a85cf0316 0x14fc42a405d84da 0x141c23484431126) (w 0x202c40c891f0776 0x63402e8489101a 0x7ac29081ed05d2 0x34c079822b003e)))) (q (q (q (w 0x47c404812d0556 0x17602a801b0006 0x53c296814d0bb9 0x13441e8811f001a) (w 0xc00d805500ba 0x2146a1844c8037 0x2024501814f105e 0x1ee08f88370e0e)) (q (w 0x1ea04fcd0914c9 0x27a03dc0030036 0x141204fc5190e36 0x216c41487c3098e) (w 0x34c079809f1086 0x202441b871300f6 0x17400d8055023e 0x2a4a00dc80d0006))) (q (q (w 0x54402ac28f170e 0x6e001801b00bb 0x6e00d80190005 0x1ee00180f90555) (w 0x25b448c84ed1069 0xc841fa80851012 0x7403d8a03073a 0x203400180f9023e)) (q (w 0x1ee31d801a803b 0x2edc2568ab513b5 0x190431d88330f2a 0x47c00d893b1406) (w 0xf3a04fc01d0006 0xfc41d883d021e 0x13440e8811f1012 0x53403d84890bba)))))))) (q (q (q (q (q (q (w 0x47c00f852d09a2 0x27c07980d3003a 0x2f0400d401d8006 0xc02e880d003a) (w 0x219c08a88128007 0x141c27388110aea 0x7441c0863f0c8a 0xc01980b9079e)) (q (w 0xe3c49c80ea8037 0xbf4185816b04a2 0x184c17188110156 0xfd431f801d8c8a) (w 0x2e40e8812d073a 0xdd200dc0030036 0x103c25c401f8c7e 0xc10f803389b6))) (q (q (w 0x2ac424389e0807f 0x175a02ec0030822 0xcc0b5807b925a 0xc155863f0a5a) (w 0x6c43f9409f8036 0x293a055cd1f0b12 0x12ec25f8acf0c06 0xe041d2836b0d86)) (q (w 0x1e4c05585750b6a 0x1c1c27388131022 0x20dc283874d0eea 0x1914118849d0a32) (w 0x27c07a818b08a2 0x7240e8839d07ea 0x17440482ab0c7e 0x6e001801b007e)))) (q (q (q (w 0x7c204fcac715fd 0x1914184401b8036 0xa055c52f0c7e 0x3243ea40c58c7e) (w 0xc2c17e40c98fa6 0x73c055816b01bb 0x191400180ab018a 0x9241bc40df8006)) (q (w 0x3f607a826081d7 0x202441b865f013d 0x15d42c48818813f 0x195c37e8881094a) (w 0x2b1c4b6802700e6 0x1c1c32f80970daa 0x204c28384e7106e 0x20243f087c91022))) (q (q (w 0x37c1e8834106ba 0x9e09680c503a2 0x332a07fc0970649 0x1fca07fc0ff031a) (w 0x1ea075c7e701d6 0x1144144407b839a 0x314216840d00f6 0x43e06f812d0a5a)) (q (w 0x3ac40480ff01e1 0x74406f810f1026 0x6c01383a1018a 0x245426540df825a) (w 0x1f543ed87cb0f9e 0x203c699881881d7 0x14643a68813102e 0x3ac06f82311022))))) (q (q (q (q (w 0x74400d80c5004e 0x2b1c3f0401b825a 0x9e41b865f1012 0x7c400186450035) (w 0x1fb40cd87ee8037 0x3fe36a898c81bf 0x1f5a087c8370cbe 0x34c07f40c98192)) (q (w 0x4b406f88370cbe 0x6c06280c903a2 0xc322812d03a2 0x1e64312879681ff) (w 0x20a089c6af0f36 0x122c089801502f6 0x1c2c4cb80851206 0x202441b865f0282))) (q (q (w 0x37c02c80c90daa 0x16641b865f0c7e 0x34c00180f70c8a 0x4b407f801b03a2) (w 0x141c273813c8107 0x4b407f808301bf 0x314643408383a2 0x1fba07fc52f0456)) (q (w 0x6343f587ed06fa 0x141c4498b45021e 0x1f5c2a5882c821f 0x14643a6810f0fa6) (w 0x205c11582310c8a 0x20c07f80d30006 0x1fba087c0c50036 0x1fc43f687f30662)))) (q (q (q (w 0x42c3d980788227 0x7dc0fc81130222 0xa432481e10cd2 0x374138827500b2) (w 0xc0a0870b0666 0x197c28c867101a6 0x43c30982e3106e 0x3143dd808301fe)) (q (w 0x19143e4801b01ee 0x2ac00140298006 0x3e0078b4480b3 0x6c06980690199) (w 0x1f24014810f0106 0x34c36a87e08053 0x20dc32f87591012 0x7b2034c01b0f92))) (q (q (w 0x2584481899d031a 0x77c3f0848b0f92 0x6c0698003061a 0x1e600d80d3033a) (w 0x1c2a041c00703d9 0x202406980ab9352 0xa403c852d003e 0x7e3e480030036)) (q (w 0x2431f828b12a9 0x240c2458afd02ee 0x12a2004c70b010a 0x243e587cf0866) (w 0x2f4c07d83f50fc2 0x53406988370e26 0x2ae05588088013 0x2ac0e8863f01d5)))))) (q (q (w 0x7c014852d0012 0x6c069806900f2 0x2600186450006 0x1f84481800f15f9) (w 0x34c001870b010a 0x6743e480090036 0x40a004c01b01a6 0x1974153400f81ee)) (q (w 0x258408b815e8037 0xa9c53e8251057a 0x3c436081ed031a 0x13c40a88097025a) (w 0x20c18687c90fc2 0x2402c82ab0206 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15436873774),(2,1761313),(4,9150620988540394520608),(7,986375190215540769),(8,18943791107252536569136287516289392667),(9,2332729673507765141262236626706454),(11,101716906524718),(12,12282224686),(13,31435871780642546117820438),(14,41875712484232015532942077305291423786),(15,9150643532928421969966),(17,896344759624742164816830513267),(18,13577920662906461806640),(19,963870377963151374),(21,1058472370899935278),(23,826975986097623567428745314318),(24,41210611671366030454820701297696833558),(25,1013430326977052786),(26,36574249258400280969076767),(27,8301967166263631487121),(28,14362992823),(30,15503646766),(31,8486488676034577055790),(33,981885335490510962),(34,932308351965782054),(36,14698143767),(37,12282314798),(39,1017933376915390515),(40,1080987619452969119),(41,8265123215510271090714),(42,123156041031713),(43,8522940745993075220505),(44,129208052244526),(45,100616723734642),(46,8486488680432623566894),(47,9298276029008342941725),(48,5030607102133806601611902011580447),(49,66528238829624),(50,75264155653174848323264626),(51,70730425570698803507068954),(59,34348054017427171135392283601465469089373557030966),(61,76171477238712274647343218),(62,136352730382414),(63,1116976276310638614),(64,995415378846400626),(67,626463856463079548295373340787),(68,101716906573991),(71,9150269673679834505239),(74,11437746967876500570134),(78,539806541374907979988367302682),(79,594275903989210207279928041486),(82,127558852731063),(85,963870377963151386),(88,100615649935474),(91,463918595677175822),(92,100066967896179),(93,16980377806),(94,1837530776884420695),(95,9150639029324633497699),(96,9150593986729276547159),(97,16107962551),(98,16980426798),(99,2515318406800869495211766445293600),(100,623994323983120677579142807582),(101,123323420671523352381489177),(104,123155973799969),(106,1013430872706261081),(107,108207716346633456483983430),(108,846825948758446330531533217823),(111,8634112174270958166058),(112,113647291730119498471891031),(113,103371201042080603333910550),(115,131956899315927),(117,623994323983066660774779109406),(118,9298240005718479364138),(119,12282405043),(120,432),(121,10671595675),(122,12148170866),(123,14698127515),(124,14698143899),(126,139100368879730),(129,86871888511009),(130,12685058205),(132,1117021915707228206),(134,5973401625),(140,136901547188390),(141,15772000427),(142,195611453197918226425913270294),(143,14429708334),(144,13872514559911175979096),(145,309521584070644009649404862496),(146,16711794785),(150,15771983918),(153,932293507216236575),(155,134154512949362),(156,26599578134303431016497166),(157,100065759387671),(160,1288047087694594062),(161,1072090532207275337998464704534),(162,1288046537603203086),(163,118211393192089),(164,8523359626942741372974),(166,12013887643),(169,86871888822305),(170,86871888756769),(171,355810211233259542),(172,86871620321313),(173,3579078225697653907481),(174,7859263348731836309649),(175,12617924778),(176,123155772473377),(177,12617859226),(178,103366039781530),(181,12617924762),(182,16980091037),(183,11946770586),(192,1342130966025822218),(193,222104838832168),(200,1013423726350508177),(201,13208413748962376736809),(203,5050852361140989566391968971669528),(204,614088083216759108328222883871),(206,963870386418876442),(207,132506654679086),(210,1058472919314014322),(211,846818997028947997464743002134),(212,8523219964218478682138),(213,15503515694),(217,12282388594),(218,8080367521303252688919),(222,127006882013353),(223,103367400792108542871592982),(225,76171182126845789864575091),(227,109407246106646),(228,11611234350),(229,355810211233259546),(230,12685041835),(233,129208120205519),(235,963870386419884064),(236,100616455241842),(237,12349530226),(241,124806382313518),(242,9298240006267967193242),(243,824258247879999602),(244,136904365744242),(246,15771942958),(247,8633923003842873409583),(248,11409768494),(249,9298240006267967193133),(254,8523382168583398432918),(256,120960977617053),(257,114852565094406978030247963),(258,139102919147677),(259,62476251402708054973642869016728633416),(261,7505115550092952816780514607906870),(262,856720399398518237010145697818),(263,9298240006267967348906),(264,12416622746),(265,1085496714423672977),(270,1360113478899417126),(272,1360113478899384334),(273,1360112928808026126),(274,4612167953620597448730),(277,11812552750),(278,8043730759781446647841),(281,1695927),(283,614083548195174838264646516872),(285,4169428061659701960721),(286,4132304886632550826000),(287,74962071826276326110314610),(289,97318121644078),(291,100617327837352),(293,131957167751387),(294,7933032308978427805810),(300,101167352086678),(307,1058449278807416946),(308,139103388999794),(309,1135031363327942770),(310,16980091048),(313,12684951709),(318,15772082222),(319,35364179619045444489150503),(321,1135043460707311730),(322,74961924031618763497300014),(323,986406526230118514),(324,846769099258085422),(326,123323420671536547729367072),(327,10738720925),(329,127558852730926),(331,12618117929806504124441),(332,128654807089199),(335,343044507361673531910620238909192190418976),(336,1396146674501828646),(337,1396146674501828630),(338,1396146674501730326),(339,1396146124410372118),(340,2072782),(341,15771844654),(343,6936863890031168714235038484578314),(345,916177787546131378791088799762),(347,5030631863352923613366808732680307),(355,120960977551517),(356,614085967374745421759193399328),(357,100616723710066),(358,64984374927203939310100506),(363,76171477274750962438660195),(365,129204562903086),(366,63779392602162),(367,139103993348269),(368,120960977617055),(369,3449203),(370,986388935117963421),(372,15771967534),(373,12281856078),(374,23576710133417695275835402),(375,284758549830665695489943715862),(377,465546989835112676602930390821519132729375),(378,14698340511),(379,1017933376915955826),(381,8634062633025789968498),(382,9298276037814301646908),(383,4206091864026900660242),(384,132506923581613),(385,100617461899414),(387,243222970603028490),(390,15771820078),(391,12148097178),(392,1139539910623338610),(394,4612231017210795745367),(395,596758131408097923638817374322),(396,123709756686493),(397,1058466873409642653),(398,1080993118688264238),(399,756691059396722734),(404,32040334496790677406572567),(405,463901001343385614),(406,123155973898273),(407,14206428078128464511811598),(409,916146359717950851494646571027),(414,8892371093803411013768),(417,37783175096029308653264927),(420,103669853607938883508887577),(421,66192267688615845080326166),(422,8302021233648617103513),(423,11342585902),(424,74961555096721893122908191),(425,66193153172863779785138198),(427,1396214294466838550),(429,8523328116583991533599),(439,309519467786268800557179781152),(442,9298276030116714438770),(443,563013732679770189),(447,409845160357314579),(456,58830448975883),(461,10551893420373029634070),(462,1053962723422486682),(467,56829162284100301369451494536578220087),(471,1040445317067300887),(474,1058472921126355058),(478,2535585957496460517389697490157586),(480,544998782669348889),(482,36574175471421784959795225),(484,2535598341431173753980246311804957),(486,127558852591662),(492,309521584070549423609117614102),(495,2072696),(498,12684992558),(505,132506655146030),(519,120410819158130),(520,120410953375858),(521,1360118426701742121),(522,117661972979827),(531,1035945567341592590),(532,1010267275345448851108805279782),(533,118209782366254),(538,11812397102),(539,15637749806),(541,307045703955184262902547415072),(546,12765556771658379026443),(547,1117024664487215150),(548,856757880895007686586643243027),(549,1540279456911474710),(553,14161666199),(571,13892845727),(577,1558296054712582170),(578,968391028141899890),(580,1135030266030686301),(582,1121523315976560841),(583,1121523315976249390),(585,123709622419609),(588,8633846428353745231919),(589,1558296054712647706),(591,101167351906350),(595,1558296054712647754),(596,1558295504352788506),(597,17594266599438),(598,53332488683552),(599,9150643533480057020530),(602,128654740119599),(612,15503540270),(616,13892927534),(618,132502292406318),(622,13892976686),(625,9150666051479267631254),(627,3481963),(632,704545),(633,563016481593032760),(634,30790016974870),(635,986407080079573106),(636,2914833287466285522969),(638,7140032177226189398194071995605024),(639,10662731543242737508390),(643,424),(644,100949106358957323512569887),(646,896306371617738378730550288463),(649,3579078225699801407514),(652,413),(653,58830449360938),(661,129208120270962),(663,15436898419),(664,15705333875),(668,113652235457531251960594505),(672,8855477605104021061746),(674,1040445319886348313),(680,479159448337096243073358752232683485192224),(682,10551947481160811274251),(683,7626800098753644282063944331755574),(685,6288294709540321106910483858055195),(686,104576695600647841765367834),(689,127008090284215),(690,896344759624742151614636867626),(695,108207494967663784778072111),(697,108206498352553511122034735),(742,1017933926738837618),(745,124808731189362),(746,134155586912370),(747,134155586650226),(748,134154512908402),(750,1017933376915914866),(765,1017933926604423282),(770,9298276030116244635762),(777,420),(781,981902930159517811),(785,1058473471284658290),(786,4612203994514123972650),(789,57181517660198),(810,27179237386),(811,27447672842),(812,224853617901608),(813,3449143),(815,3514655),(821,3350807),(823,1053968764359983142),(827,3383583),(830,69823103579780237658349599),(832,3547423),(839,218256548134952),(842,3187043),(853,113805292617750),(854,3547439),(860,3088695),(862,15772377295),(864,3547447),(870,1751930493697449994),(874,10551929453568162258970),(875,1085496717980950733),(881,224306009833544),(882,396364600662482975),(887,3911061066183835009034),(889,3481935),(890,3514703),(892,3187027),(895,3383639),(899,3514711),(901,17594266632214),(904,1837521980254511180),(905,3514715),(907,36574212297355938035589142),(911,12282224794),(912,3514721),(920,247715023680618510),(921,3449191),(922,3416427),(930,1058472919313989746),(939,3416435),(940,1761487),(944,7626493056676983223126425174900808),(948,554663028300166861996138160150),(950,1058469622188712090),(953,86441553801710807428620317),(960,517972787932479526),(961,63779392733266),(962,4243215057748501389391),(963,123623216985036756824997898),(964,750222797004499309306321223690),(969,846820507706706249576388157522),(970,131956429406352),(974,355801964828868625),(977,623996741244247920398138277975),(980,963870386419859479),(990,108202698242195238399959087),(991,8634112154473641828406),(994,563016481593065532),(1020,311),(1047,1117015867252736089),(1048,1013430876934217881),(1051,428),(1062,927828387811295254),(1064,8670983144970533838963),(1073,563012083009683516),(1081,11142342353119804121105),(1082,2941215),(1083,3449209),(1087,13872496542763753201752),(1089,26391433527334),(1092,463901001410535438),(1095,109412398870107956041179215),(1096,129208120172658),(1097,3481959),(1101,9150666051479267770566),(1103,15772278989),(1105,11142297321521979711530),(1109,1695815),(1112,1040440377856114857),(1115,123705729663121),(1116,416),(1121,14508844018487257410519054),(1122,10551974489564368805902),(1127,517963990832963606),(1130,3481903),(1131,846816880043695580120248672326),(1134,3449175),(1135,15533140412437671641110),(1137,12322780866295170981919),(1139,563013732679901276),(1140,846825948315481241548315213846),(1141,9150593984536427307062),(1144,213310893555784),(1145,93696215596118192817561625),(1147,4612231007314721300512),(1148,3416411),(1149,123155906756641),(1151,15503909071),(1152,2941271),(1153,83566574952471),(1157,100617260679327),(1158,13208413754460270542886),(1161,569514684466311517818929283094),(1164,66194370657973198062354454),(1165,1892559),(1167,563003285842886688),(1170,68006320514335243818508319),(1174,1135043461982617789),(1175,234211372563578890),(1176,3947837444795876573202),(1178,13208332681418425950255),(1180,13651153631026661179442),(1181,13892837530),(1184,563003285641101341),(1187,63473070155292609173970966),(1195,128658296430691),(1196,113806702108714),(1199,129208187412594),(1200,136351656902713),(1201,120411020517490),(1206,47834259308566),(1209,12618117929805699014681),(1212,123709890486426),(1215,48384350765078),(1217,16107307087),(1220,118211594543254),(1222,1695830),(1229,26297235985448724523532298),(1231,10551893420373096783894),(1232,747734221765796391423100370962),(1233,1135026959375073312),(1237,13356005721448725102666),(1238,86441110935733452277014553),(1239,3357699280217553043466),(1245,409868250168680467),(1252,8486430115495793778730),(1256,12282306713),(1259,129204025581643),(1268,8634062632476034154611),(1276,297140974715081602774772285492),(1281,10671571097),(1284,12617969311018801094687),(1288,3431468238265322266634),(1290,8892371075658583056529),(1294,113643491678320666228826199),(1301,27506272503542194532245531),(1302,9298240006267967471818),(1303,986405979695562867),(1304,27506272508047443628711954),(1305,198467486580808),(1306,477437642238214154),(1308,1121496924475826326),(1309,12282232991),(1311,3763487111394866905098),(1313,2454411749915450809171218067087383),(1314,1058472920589369458),(1316,931039717331005828323848421448),(1318,14430052505),(1321,1666456668710273139),(1324,127008761372855),(1326,76171182131349938307481675),(1330,12987052816778924843040),(1333,114852565094406983399596124),(1335,127008761258150),(1340,287),(1341,16980508878),(1342,11437373169657520111647),(1345,11437499269896189689875),(1348,121510733349021),(1353,123155772538913),(1354,139098691141665),(1355,12618090908207934595091),(1356,1085496717980852429),(1359,65288746528717261354746001),(1364,8744743097464490475634),(1365,67707963312575267686416417),(1366,103371422700243762840789017),(1368,990912328974418034),(1371,13893156939),(1375,127007486197961),(1378,3173218325932796346439),(1379,10551929453568162258958),(1385,7707625170669437061222499319775321),(1398,123155906789409),(1400,8523382164185217736858),(1402,14429708442),(1406,1013428126947156118),(1413,222657211785243),(1414,123709890822301),(1421,10671562897),(1424,119302850756630),(1426,6494033124652764831889),(1427,8701777716707368020838010344628256),(1429,343),(1431,1558295504352813130),(1432,8523382168583801094294),(1435,1396198901304148006),(1437,4612194984015260409898),(1438,1288114707726852110),(1441,14429716639),(1442,11409866798),(1451,76171182131347190535766170),(1456,12282290222),(1457,13825351777),(1458,15034073201),(1460,15033311311),(1464,16107962574),(1465,123155906691105),(1468,199018786078797),(1470,132501755527201),(1473,113260301246479),(1474,20065697802),(1480,98410049232934),(1483,132499272048727),(1488,15034073232),(1497,123705729687702),(1498,131957167710305),(1501,833266547921584281),(1502,16107815009),(1504,16711942350),(1505,1843312),(1506,886401642377635721902182293551),(1508,15101182096),(1513,124258908258418),(1522,13577348635934797389872),(1527,1117024664621359272),(1543,128657491878089),(1550,1135020365459718241),(1552,13355924648408021327914),(1557,13356577678601401155626),(1570,2039904),(1572,1974396),(1574,9150404784419448447030),(1575,13872496542763753201720),(1595,10671570977),(1612,1837537373954220104),(1619,1842038771873669164),(1620,100617260679191),(1626,1823983689688825871),(1641,108202661326189092844003375),(1652,127008761258153),(1674,108203104088588605979025455),(1687,14905478146905801613352),(1697,126458200178759),(1698,138548934877277),(1701,74962293209726506155507880),(1702,16979337295),(1705,15100797081),(1706,16980230241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567511 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc32281d101d9 0xa62688003003e 0x49c2ea843d0c09 0x345868159045a) (w 0xf4460781c50486 0x3d40e684dd0316 0xfc0e481030bba 0x14b4002815103e2)) (q (w 0xc004863f003e 0x53426840698052 0x1a408180f70bba 0x14b400480050052) (w 0x350c06b4029803e 0x1e60028069902e 0xc28388930c8a 0x20e00f80290012))) (q (q (w 0x147c22f8b2b0f25 0xc270831907ea 0xa408184f102a2 0x62a066c0090106) (w 0x7c406bc1c9069e 0x177407a88071306 0x140018645019a 0x7c014852d0012)) (q (w 0x53404a40298106 0x1f2404b85dd04a2 0x40c07b80f10d82 0x7c29680830052) (w 0x2400284f10fc2 0x12e2004c0030c86 0x3e40a7897908a6 0x7441fa801c803f)))) (q (q (q (w 0x18fc00f80b9073a 0x2400180f900b2 0xd0409d88e8803b 0x202423b83d102e2) (w 0x8c08f88370e0e 0x191431f850709ce 0x24001801d0056 0x1246a1896c803b)) (q (w 0x14b431f860507ea 0x3e401f82ab0066 0x2408f88090006 0x2e440af401f803a) (w 0xba4096824f07ca 0x258432281ed031a 0x8ac18688b71766 0x24001812d0fc2))) (q (q (w 0xa60b8814a8047 0x25ca015c5570fdd 0xce3d288171a86 0xfe0048d530005) (w 0x202409d804f0545 0x258401580f10d82 0x47c01f85190ece 0x8c296801f003a)) (q (w 0x190c00186450012 0x89440c40098006 0x2044403880b0f76 0x7e13e8008803b) (w 0xb72011c2330011 0xfd412885cb05ae 0xc31f839d0856 0x2402e861305c6))))) (q (q (q (q (w 0x3144f482828057 0x8c015852d0012 0x5c24f402b803e 0x2d8421580ad01de) (w 0x74406f40178012 0x5c296800905ee 0x5e00f80230056 0x5c06281c30595)) (q (w 0x2400f80230056 0xc32280030c86 0x1e4654870a802f 0x5340698b610466) (w 0x74406280c9002e 0x7c00485071126 0x14b400480c50506 0x12c0018645003e))) (q (q (w 0xe00186430012 0x5c5b0814d1215 0x2d845a280090006 0x25c4b640038012) (w 0x235c06088eb07fa 0x2641b87071012 0x1dcc40540179156 0x30ac408401f8fc2)) (q (w 0xae28384e70047 0xa01fc91b0005 0x2dc2024c531088e 0x2cec405404b807e) (w 0x16640888071032 0x204c22385210055 0xc31f82db03a2 0x122015c16f0096)))) (q (q (q (w 0x6f421a4049825a 0x1e3a02ec54106c2 0x139c09a85650f3a 0x3ac0558507013e) (w 0x16203cc7950c7e 0x1e45b988130c7e 0x14842e9839d00ba 0xa2448d844701ae)) (q (w 0x4b40e6804901ea 0xae015800303a2 0x7c202ec0db1015 0x17400e402b8056) (w 0x201a02ec7c90f76 0x1f24408880b0686 0x20e29883f280f3 0x2e409680030056))) (q (q (w 0x1e603c8818812b 0x78c2dc81c70799 0x25043f4409f812e 0x1eec04f87f311d6) (w 0x1f2431e8645063e 0x103c03d819f1012 0x18f41ce82fb07ea 0x4b401f802b0006)) (q (w 0x62a03dc09502d6 0x174082809f833e 0xc31e816b00f6 0xfc0e4812d0056) (w 0x7340cf828880f7 0x41406b40ab8006 0x5ac03d810316e6 0xac04a86450156)))))) (q (q (q (q (q (w 0x4b4041402b83e2 0x2fba024c0030092 0x1ee4b18293086e 0xa025c63f0095) (w 0x744409805900f6 0x12c024803f025a 0x78a02cc02b03ae 0x6741f982930b72)) (q (w 0xc02c802b01a6 0x308429085dc80b3 0x14408880b100e 0x74401f850709ce) (w 0x164015800f029a 0x202a007c12d0092 0x1322015c8190aba 0xc01e8003001e))) (q (q (w 0x139c0118812801f 0x190c5b840238a0e 0xc007891b007b 0x6f2007c00f0c82) (w 0x111c0a781e3001a 0x3c00181c90316 0x8a006c0030992 0x7442eb803f8a42)) (q (w 0x3d4144830f0522 0x624142831d01fa 0x3c001800d030e 0xc0e484c8801b) (w 0x246c025801c8093 0x3cc0248285063a 0xc00680d301f2 0x4ec153400d801e)))) (q (q (q (w 0x1240a4401d8fc2 0x126001800f023e 0x123c29081d10045 0xc74006863b0316) (w 0x8e0e480030092 0x744011803f03d1 0x12418e800d0c76 0x3600184c90006)) (q (w 0x3400181c9013d 0x17a011c0030992 0xa2408287bb0c8a 0x8c08f8809030e) (w 0x3c024863d0c82 0x8e0078c77001a 0x58401fcb27106d 0x6ac48d84d500ce))) (q (q (w 0x3e407986450912 0x1904084802301a6 0x202400680490c7a 0x64007811f0006) (w 0x25c46f4003801e 0x202440b87e108d2 0x1f842b989c8801b 0x224c0e8880f102e)) (q (w 0x3e40980030a0e 0x50200cc0370f75 0x15cc3f040238652 0x141c449880f102e) (w 0x12aa01bc9c91026 0x161c01240238046 0x1f8401182170b02 0x197c3e4856d101e))))) (q (q (q (q (w 0xdc28c874d106e 0x9600780030a5e 0x205c3f08bc51021 0x141c4498037901e) (w 0x9600180251026 0x18ac2df863f01c1 0x25c0ca854b054e 0x1d9c3e4880f102e)) (q (w 0xc309865b0a32 0x9440987e109e2 0x94410781648093 0xdc04b8195054e) (w 0x224c29787c9101e 0x184c32d88130a0e 0x12401284f10fc2 0x18ec007c003001e))) (q (q (w 0xafc0cb809c804b 0x954150855b057a 0x220c11c82350306 0x184c32d850711aa) (w 0x7cc0c04037832a 0x32d4352803703a2 0x202c51683811376 0x2e0c02086bd113e)) (q (w 0x15b4297880f0046 0x1f243f088370cbe 0x95437e82b2806f 0xbb449886570a1a) (w 0x7741778333012e 0x18943c0854d0a9e 0x20442b78957032a 0x141c449880f1032)))) (q (q (q (w 0x22e43ab87350fc2 0x9440980370f92 0x34ba007c00f0006 0xcac4418413196a) (w 0x960ca850711aa 0x95401281d102dd 0x29f4153825104ba 0x184c32d880f032a)) (q (w 0xc3f084f1012e 0x3e00788130f92 0x3a012c16d010d 0x197c01140378c7a) (w 0xb344064023906e 0x12609a86451016 0xa92025c14712c1 0x2a6435e804b0092))) (q (q (w 0x196c0ca856d0046 0x237a024c0030c26 0x1244048097172e 0x14bc0078b830d7a) (w 0x8c01b88190c26 0x203c40b80030ada 0xa82024c7e10f92 0x60a025c2550582)) (q (w 0x75429186550326 0xcac011833303ba 0xb8c28388930956 0x184c32d81950096) (w 0x77432b842880b3 0x222419583330372 0x14ec30982e30956 0x17e2838893032a))))))) (q (q (q (q (q (q (w 0x1cf437c8b0b0809 0x106c1b885590e76 0xa74279860b05ba 0x14643b3818f0536) (w 0x6e430540678bc2 0x8841118931058a 0x19ba025c0670096 0x1645c1807b9156)) (q (w 0x11c03e4059832a 0x216c49a805f0682 0x224c2d68059017e 0x1f24001880f0a0e) (w 0x18a41d88a1080b3 0x1d418382790f8a 0x20dc32f81410722 0x184c17185c70eea))) (q (q (w 0x1d9c28388930a72 0x32643e2405f8a32 0xc1c32b87e904f2 0x1d402f80410c8a) (w 0x31343f685c70a72 0x82c3f987bf0fe2 0xb8c02c87eb0f8e 0x141c30987671126)) (q (w 0x3c00180490a32 0xfd43c14037806e 0x3c32080368093 0x6dc0fa823c806f) (w 0x5a02cc8890656 0x11c40386450d7a 0x16b45be804d00b2 0xa9c12a82a5000a)))) (q (q (q (w 0x13c404b86130cb6 0x19043f08003032a 0x5e407800f006e 0x16b45be804d00b1) (w 0x11c03d880680b3 0xa94153825500b2 0x13c43f08097032a 0x203c00186130cb6)) (q (w 0x1f2401b800f002e 0x220c11c8812801f 0xda41764017831e 0xb45c28180806f) (w 0x1660488a82805b 0x1ee3d2889f028d 0x1b54404870b0116 0x2e0c06988370cbe))) (q (q (w 0x197c00780d30282 0x1f843e48003106e 0x345401b878080fb 0x1d6441040379046) (w 0x65402288108107 0x1140ca8036808b 0x50440480410106 0x34c36a870b0396)) (q (w 0x184c39980f10d02 0x1f400787c90006 0x23fc40340378fc2 0x1a0402386d51012) (w 0x6bc136404581e2 0x9440e882ef02ca 0x1f607886c1054e 0x1f400b8d2f0439))))) (q (q (q (q (w 0xa9c1528cb504ee 0x3c435686c100b2 0x13d416083de802f 0x4d4020892f04aa) (w 0x9fa02cc003031e 0x112c16e842306ce 0x1c40398a9709ea 0x25642c6858b00b2)) (q (w 0x20dc38380170436 0x204c09a80d30006 0xdc02288ff1012 0x11c40340178006) (w 0x16400b881080b3 0x29ea00bc63d0006 0x12ac04b880911fe 0x1f2401b80170c7a))) (q (q (w 0x23fc01b40178fc2 0x25c25540718552 0x74c31f82c880e7 0xdc00b83bf0a66) (w 0x1c4404863b0552 0x1c60398808802f 0x1e940fe876d16d1 0x50406988071026)) (q (w 0x12ac34080850116 0x1c601b807101e2 0x1cb422c85250091 0x2dc42f08b0b0916) (w 0x206440b87a51016 0x22c04b81411012 0x3c42558681010a 0xf42b6853300e2)))) (q (q (q (w 0x1263e48037002e 0x88411181f50059 0x1ac04b80670d5a 0x201c0e5884d01e2) (w 0x28ca016c8171032 0xb4001406787aa 0x19042d6856d0a66 0x1f2401b80170092)) (q (w 0xb402c8002805b 0x12640b1402d8f92 0x1eec0ba80498252 0x29ac18584bf020e) (w 0x204c3d2898305fa 0x206406988171022 0x22c28c877500d7 0x20dc32f81410956))) (q (q (w 0xf402c88070006 0x1c6001802d002e 0x205c40885e10095 0x1ab428c87670d82) (w 0x14cc40c809101e2 0xc0a086410b5a 0x20dc32f8ac70956 0x5c01b807100b2)) (q (w 0xb63e4802d0006 0xb2025c3af0955 0x311202cc03711fe 0x62009c80b0026) (w 0x1e3c00f80e302f6 0x197c1df88170592 0xefc00988370e0e 0x16440480030076)))))) (q (q (q (q (q (w 0xc02281350d7a 0xdc016804b0a66 0xa940dd85b48027 0x15d410d821705de) (w 0xf3c40883810b12 0x14643a680f10d82 0x204c00188b90e6a 0x12c0098045026a)) (q (w 0x5c01688190006 0xdfc51f4013806e 0x1da400480c106ce 0x23dc40b40099012) (w 0x203200bc80b101a 0x202404b881706a6 0x19143208198803f 0x25c1df8008808b))) (q (q (w 0x11432280411012 0x4c32085330956 0xb447f8809012e 0x1f843e48003006e) (w 0x23ac03b8a648013 0x31343f888090fd2 0x158c15b80a48027 0xb632181ad015a)) (q (w 0x46c0f28a5302dd 0x5ec1818a9f0316 0x34c17187a50926 0x17843098085011a) (w 0x205c0ab81a91306 0x18fc0018819100e 0xb442886431012 0x62a01bcb710012)))) (q (q (q (w 0x5bc10881a30236 0x2dc2022c2b50576 0x1cba016c009005a 0xc542aa85250f0e) (w 0x201c5c188171016 0x202441b865f1032 0x18fc3218037005a 0x14cc2b6800316e2)) (q (w 0x5ec067402d8f92 0x2cc15c87a5000e 0x21fc627845f057a 0x21342f08983010a) (w 0x204c40c8807102e 0x29ec28c8767101e 0xc0048b710c86 0x24c017402d805a))) (q (q (w 0xde1c08a2c805f 0x350c0e58035005d 0x2e0c40b8809109a 0x20dc37a880f100e) (w 0x1eec0bc8048805f 0x29ac18584bf020e 0x1dd453d881905fa 0x72c4c1851901a6)) (q (w 0xc4038811102e 0xb601e8b71005a 0x204a024c05f0f05 0x1904016c7c9005a) (w 0x24e41fa8b308097 0x2992022c04504a2 0x1144048469040e 0x214069880b07b6))))) (q (q (q (q (w 0x48c390876705c6 0x146430981570396 0x205c40c85e1106e 0x16b42b68533101a) (w 0x1e2022c0030c7a 0x14c452c880913d2 0x12c02281cb01a6 0xc004802d0c7a)) (q (w 0xb72022c02d0c8a 0x201a02cc06d00de 0x11f404c4045808a 0xa3415e866b00c6) (w 0x1104322880d04b2 0xa542b68301005e 0x205c2f080590a5e 0x1c844038157010a))) (q (q (w 0x255c024402f906e 0x31242f0802f1022 0xa545c1880f102e 0x114001802d0012) (w 0x2411987c90096 0x205c09088188013 0x5e00b8818805b 0x1eea012c0f70049)) (q (w 0xf0410187a5069a 0x201c40b88190736 0x197c04b81510006 0x13c428c8775106e) (w 0x2dc4428863f0012 0xf400487e1000a 0x14006880c805f 0x25b41eb899a801b)))) (q (q (q (w 0x118c1fe844901d2 0x204c46f880b0736 0x197c04b8807102e 0x184c41b87130e0e) (w 0x1f84002802f008b 0xf4001800909e2 0x18fc0128aec805f 0x96004800502a2)) (q (w 0x941cd83c100d5 0x1f8404b8807102e 0x14643ba88370cbe 0xf4001800909e2) (w 0x18ec03c403d805e 0xf4004802f09e2 0x1f84002803d008a 0xbe001800909e2))) (q (q (w 0xb141fc80670ab1 0x13cc504802d06d2 0x191440684690dca 0x1c1c3b38641102e) (w 0x9440c88370a32 0x14cc00484f1100e 0x1914006402d8b5a 0xbc01686130c82)) (q (w 0x2cba006c0090fc2 0x1cc2016c99b1462 0x13c43f080971706 0x3c06980030012) (w 0x294c15d400d801a 0xe6c04281ad09c6 0x190c40b85e10406 0x20dc32f80030f76)))))))) (q (q (q (q (q (q (q (w 0x184c17185190eea 0xbe00480251032 0x5ac1a088b104e5 0x24e41c0825111c6) (w 0x138440b83f5058e 0xbc32180f70632 0x184c37a82e316e2 0xc4038819106e)) (q (w 0x69a017c00d004a 0x1c1c18c83f502a2 0x116278803d906e 0x20641a18a350629) (w 0x203432188170c7e 0xff42248445177a 0x197c29988071016 0x13c441b87130e0e))) (q (q (w 0x462017c009005e 0x1084253404985b2 0x25b41b3802d077a 0xff441b8713119e) (w 0x91c08d89e8805b 0x285413982e502d6 0x191457688fb01ee 0xc0c0c5404b800a)) (q (w 0xb440880850426 0x23ec40c8a150686 0x111431e853315da 0x201c32f844907fa) (w 0x20dc38387131016 0x19145be804b09e2 0xbe0068009005e 0x12e05b8381145d)))) (q (q (q (w 0x2bb440380f7008e 0x1662788005101e 0x1a42138851006d 0x144038643008e) (w 0x16430987330a5e 0xc0178009004a 0x12400380ce806f 0x205c042845f05b2)) (q (w 0x202c01a81bf0f0a 0x544407880711f6 0x1e27888370e0e 0xf7409783bd0951) (w 0x18401a8853005a 0xff422484451032 0x197c31f86431016 0x1c41b87130e0e))) (q (q (w 0x34017803709e2 0x12a016c8070012 0x13c40028aed01ee 0x203c0018645008e) (w 0x240168807005e 0x202c4928006805b 0x203c4038347005a 0x24278800d005e)) (q (w 0x3607b8af0800f 0x2a2419f815d0401 0x23ec5768b7302a2 0xb42468646805b) (w 0x341cc83930a62 0x245768025000e 0x34119800e801b 0x1c0048aed01ee))))) (q (q (q (q (w 0x54c0c88154801b 0x1c004800d02a2 0xcec1af889a804b 0xb1c1cc8531082a) (w 0x94321831909c2 0x340038009000a 0x3dc01c800e801b 0x24002800d004a)) (q (w 0xff4355400d800e 0x2adc254402589e2 0x92016c8370e26 0x202c00387e1012e) (w 0x8cc006800909e2 0xd04016400d800e 0x246c003402592da 0x202c1fe8024805b))) (q (q (w 0x3c04b80d301ee 0x2bb400384f10fc2 0x1c1198009005a 0x1e3e4800d0c8a) (w 0x1e9423589191559 0x203441b87070276 0x2bd404d88090fc2 0x186a004c007029e)) (q (w 0x14c404400d8152 0x34c5b8800d001f 0x1c00480f901e6 0x1a004cb710466) (w 0x9600481510296 0x1c01280f30659 0x15400340098012 0x1904004402582a2)))) (q (q (q (w 0xbe31e8008805b 0x12fc1d383f505c1 0x1f8441b84ad0e0e 0x1a01ac63d0f46) (w 0x214018403795ea 0xc6404814f1636 0x20bc48c84f3011d 0x13f4009816912c2)) (q (w 0x20dc28c87210ece 0x2024018814b183a 0x202441780348027 0x2c6c0b4803e8063) (w 0x4c299814b0062 0x1c01b8809005e 0x4e01680090b5a 0xbe404882f0f45))) (q (q (w 0xbc58d85510295 0x1c8457a863d1012 0x1c0168013106e 0x1c38f880d0012) (w 0x202c09188188027 0x1a016c80d102e 0xb2009c0131276 0x3e42d686410c7a)) (q (w 0x15b400380090026 0x202c10688108013 0x20dc389880d100e 0x3e407980d30012) (w 0x263ac80070026 0x3e407980d3001d 0x9400480070026 0x205a007c63f0013)))))) (q (q (q (q (q (w 0x205a009c7a50782 0x206409d880b07b2 0x22012c9610f4a 0x4c3f0402d8c86) (w 0x1c7c01680371012 0xa40044013800e 0x92009c013000e 0x28ec5a18809001e)) (q (w 0x240b9801301f2 0x1eea012c02d000e 0x945e440298056 0xa440440258012) (w 0x1c6a980248053 0x3401440098012 0x3cc06988370e26 0x24003801301f2))) (q (q (w 0x65408e4007801e 0x1f84403880f0116 0x2c2004c7a50f92 0x267c0a0808501a6) (w 0x11c00382eb0006 0x29e400382eb0006 0x3e4268002801b 0x12bc0c5856112bd)) (q (w 0x3a009c52b0602 0x1c44887a911f6 0xc6c522851e804b 0xed40a8810309c2) (w 0x1ea4012800f000e 0x32a012c0071122 0xcbc38d81f50cb2 0x22c0ca86771226)))) (q (q (q (w 0x2446282c3057e 0x1e9440c8b83101e 0x1f2440687e1100e 0x50c078402991f6) (w 0xa016c08b0057 0xa601282a90052 0x1a8c17f80010301 0x7d432d868f054e)) (q (w 0x654489867b065e 0xb0c48182bf135a 0x1e945c1880f0012 0x1c3e487e1100e) (w 0x62b680250006 0x1e9440783490065 0x1f8432188170013 0xa4000800509e2))) (q (q (w 0x76a000c003004a 0x96003852b04d6 0x4014c00d0f91 0x76a018c8fb005f) (w 0x23403f4033800e 0x943e487a51a86 0x427880050552 0x601780310c86)) (q (w 0x201c3f084f90f91 0xbe47d80030f4a 0xc3f089031099 0x1c1c1fa82968063) (w 0x1e942388837128e 0x190c4b08817000e 0x1427887e10f52 0xbe3e4802f0062))))) (q (q (q (q (w 0x1f2401780050019 0x6cc14c80028063 0x29e41cd4035800e 0x1f243d28809011a) (w 0x34c00382eb0006 0x40178031006a 0xbe25f8ab08003 0x17341438251166d)) (q (w 0x2ec4d1403181f2 0x12b407c802e806b 0x18f400280071346 0x49440b847d16e2) (w 0xbe40687a50002 0xde54980f318ed 0x2f0440b80570011 0x2034017880908d6))) (q (q (w 0x263f087a50006 0x5cc5a1402f8c86 0x11c438b40399306 0x1c01c88090276) (w 0x1f843d288070002 0xbc40b89610012 0xd2004c0090c8a 0x29c05880f31526)) (q (w 0x1c004800105ea 0x20345e0881708fa 0x4028802f8f4a 0x601786450012) (w 0x46c19f8ce90315 0x7940f485fb072e 0x26003852b16ae 0x692017c0f91231)))) (q (q (q (w 0x9a416f818b06be 0xf1201ac0070a56 0x204c4078817032a 0x201cc7a50fc2) (w 0xb4407403f91fe 0xc3e487a50fc2 0x1c00083bf05d6 0x20342a2834a805b)) (q (w 0x1ea440487c90f4a 0x41df82eb007e 0x3112024c643000e 0x1f243d2880b02b6) (w 0xfc40480490006 0xca41664049805a 0x202423880568097 0x12440b803f00a3))) (q (q (w 0x41df82eb0fc2 0xb601687a5000e 0x1d1407a81c10315 0xfe1af85dd0c46) (w 0xefc17580570fc1 0x1e9423880070002 0x13c447d8643102e 0x191401c4049805a)) (q (w 0xbac27880030092 0x190c0038001077e 0x23ca016c02d11f6 0xbc4d140398ff2) (w 0x1e94086880d0276 0x190c31d83bf05d6 0x401688ff1012 0x23fc028402f800e))))))) (q (q (q (q (q (q (w 0x1f8401787a5102e 0x1c00083bf05d6 0x203435e829e805f 0x190c3f080070006) (w 0xefc175863b0c82 0x1c300802f0002 0x2024128801c8093 0xc07c80310532)) (q (w 0xefc17587e1005a 0x2032018c0070002 0x18040018643053e 0x1c1df82eb0fc2) (w 0x268c2628ad280a3 0x202c28c8775000e 0x14e40c88110b12 0xc2028c63b00a1))) (q (q (w 0x203c02881950ff2 0xc1df82eb0fc2 0x190401780490a5a 0x2632018c0070002) (w 0x205c07886c111e6 0x1c1df82eb0fc2 0xc43d2880f0006 0x2a52017c001005e)) (q (w 0xbc0a8802d051e 0x190c02b88168063 0x1f84278810d006e 0x1c1df82eb005e) (w 0xb6000802d0f4a 0x8d42ca89a10c51 0x1d42ec82ff0bbe 0x2d4161897f07ea)))) (q (q (q (w 0xa94409825104ee 0x1ab43608641003a 0x146407888170eea 0xb440781950072) (w 0x1e9409d80311032 0xbc3f084f10006 0x1c00083bf05d6 0x55c0a188208003)) (q (w 0x76001800701e2 0xa016c3d51485 0x2242015c0070056 0x13a418d402f800e) (w 0xde05184f68063 0x7640480970039 0x11a409c83f50025 0xc4068b83102e))) (q (q (w 0x25c40480070f92 0x190401788090f92 0x103c19e40398496 0xf8c3c68013002a) (w 0x1b5c01c87e90fc6 0x1c295802f047e 0x4e12586410002 0x16ec1188b831185)) (q (w 0x17642ff81870ad2 0xc5c06981d1029a 0x293414384851552 0x400384110146) (w 0x5600186410c7a 0x23ac3f9834706dd 0x743f487e30fd6 0x18f400380151012))))) (q (q (q (q (w 0x1f2412586410026 0x28451c40138d7a 0x5600381b30002 0xc440ed89d11775) (w 0x400380150c8e 0x24b419d8d4a802b 0x160c10484b3026e 0x62c08d859d04ce)) (q (w 0x2844e882d10162 0x18f4320802503b6 0x40038013002a 0x203c04b802a8027) (w 0x3a432b40158fc2 0x1c2c1bf83e70e22 0x20644058097123e 0x763f0880d1026))) (q (q (w 0x1f2401780259012 0x202201cc63b0026 0x20345de801500f6 0x1f2401c8001015e) (w 0x23fc01a80248073 0x4c406881316c6 0x25c00740258f92 0x203c0ca80c6801f)) (q (w 0x1c3f0880d102e 0xe401280030ada 0x12c01540398c3e 0x206400e80499012) (w 0x1f84406880f1016 0x204c01c87c90006 0x30c009856d004a 0x8a012c63d003b)))) (q (q (q (w 0x8e3f0880f1706 0x202c40c80150091 0xc3f0880d101e 0x126320801c8073) (w 0x207441588f71051 0x202404b8157103e 0x940098003005e 0xfa024c7e10092)) (q (w 0x14ac180804911fe 0x7600e8013000e 0x94009856d0071 0x10a00ec7c9003a) (w 0xb54168818b0236 0x1c00980010066 0x763218013803a 0xbc404800f0fc1))) (q (q (w 0x122c01b400f8d7a 0x1ef2012c001000e 0x944048ac710ea 0x1f8440788130a96) (w 0x201c5c186450006 0x3c00e88170026 0x8a007c6bd0006 0x1c00783b50ada)) (q (w 0x263200ec0030026 0x3c1da801d002a 0xa43e48013000e 0x203401a8d54801f) (w 0x203431e8bb48027 0x183c35c82a4803b 0x1a0407281448047 0x14ec00d873905fe)))))) (q (q (q (q (q (w 0xb14653872f0a52 0x107c504401b8582 0x21dc46e8a1d0ec2 0x8841f683e70d52) (w 0x8c003801b046a 0x11a400181950a96 0x2404504401b812e 0x32d429483ff0a76)) (q (w 0x1c65381830e5e 0x65401182c1058a 0xaba011c0970006 0x9604b874d0dfe) (w 0x7ec1d687891145 0x8c11a802517ca 0x25c2a5801b0082 0x74405800308d2))) (q (q (w 0x15b44068013101e 0x18ec40b861f09e2 0x1f84007863d1026 0x3dc00440138f92) (w 0x195c05e835a8013 0x6e003818d0e8a 0x6dc13b823505fd 0x6c53e82a70442)) (q (w 0x1c39880e901ca 0x2354309865b012e 0x120a00dc0030a0e 0x6c098889f14ba) (w 0x131445c88f916e2 0x40c40980091016 0x206427887e1000e 0x1904406800f0026)))) (q (q (q (w 0x8400582368013 0xc42fd833f14de 0x40c0a8800101ee 0x1411f852b16e6) (w 0x28aa005c007001e 0x144c4bf83d507b6 0x13c42348097100e 0x2c405891b0037)) (q (w 0x3c3f08009102e 0x177c1bb4009901a 0xfd41ff86ef0bb2 0x51424d84830082) (w 0xa9c12882770022 0x197c389865b14fa 0x202c26288370c26 0x15b45b283bf0d7a))) (q (q (w 0x13c404b80131032 0x244078195101a 0x1c001800f0fc2 0x2c32088128017) (w 0x334c0e889d68017 0x1bcc44982230a12 0x2e0c38487050d5a 0x654278880701b2)) (q (w 0x4cc001800f0fc2 0x203c005881708d2 0x13c43f0880d0012 0x2004c7c9001e) (w 0x79c044400b8142 0x46c00581d9056a 0x400381b300b6 0x4432180088023))))) (q (q (q (q (w 0x4e003800f0206 0x240a880310699 0x3c08180010022 0x13fc0b3401d800e) (w 0x205c11d81950a96 0x1c0018813101e 0x741da8001015e 0x143c3f081010ada)) (q (w 0x40c00880090c8a 0x1f240098007001e 0x118418989f88013 0xd2c473886308ce) (w 0x2ef447f8809012e 0x204c31d88191a8a 0x244088601000e 0x2dc2007c6410f76))) (q (q (w 0x4003801180ca 0x3e406800f0c82 0xdac1f384230791 0x35144a088e710c6) (w 0x1c409863b1032 0x1eec00488110c02 0x6d401540138c82 0x3c407801301ee)) (q (w 0x3e3f08007101a 0x18ec40680531025 0x1904004800f0c02 0x19f45b8400f8f92) (w 0x203440b80e71012 0x2132009c7e1001e 0x4a00ec807005a 0x2cf40da40138c7a)))) (q (q (q (w 0x197c003884d1706 0x23fc010c003106e 0x7e3f0800f003e 0x203440b801d1015) (w 0x7c00780030047 0xa64d1880c804b 0x2022012c8ff0049 0x7c0078025002e)) (q (w 0x2622009c7e10026 0x20346a688070146 0x7e00384110002 0x25c1a9802b10a9) (w 0x940158846804b 0x7c4048025812e 0x7e3f0800f0026 0xdd440480250fc1))) (q (q (w 0x242968007003e 0x2b1200fc00f0026 0x10ec1f6890d08e6 0x18f412688130746) (w 0x1ccc04280971012 0x74309802b077e 0x205c407880b032a 0xc0008007101a)) (q (w 0x187c00f800f0026 0x1b34478401d8fc2 0x93416683a301d2 0x11cc23c8809010a) (w 0xa400b80230056 0x205c40c880f1016 0xc0008007101a 0x7c00e800f0026))))))))) (q (q (q (q (q (w 0x1f2400687c90fc2 0x43208010801f 0x4600780070206 0x175c5e982f31025) (w 0x65415382510c82 0x2044008852d101e 0x196c40c880d012e 0x1c31d861311ba)) (q (w 0x13c43f080090006 0x246c5b84011801e 0x13c15340138c82 0x4c296880f032a) (w 0x14309865b0022 0x25c00380090006 0x1f2400787e109e2 0x2aac24c82048023))) (q (q (w 0x24001816d09d6 0x3c08180f716e6 0x17a45244013800e 0x754653873f0dc6) (w 0x148428d89ab16f2 0xc29989470c0a 0x7628c8767000e 0x203c5e9819506ad)) (q (w 0xe041b1801d0a5a 0x80425e84e51512 0x20342348a0907ea 0x25c00888171022) (w 0x237432d88b90e6a 0x1f8400480030c26 0x1c08180f709e2 0x4e00780131032)))) (q (q (q (w 0x4c40583d10035 0x203423486e50682 0x1f842788011102e 0x762008c7c9001e) (w 0xc111818d0016 0x141c46a81d1000e 0x7bc25a8b248017 0x1c02d80010006)) (q (w 0x444e880008027 0x6c13980128037 0x5440818b730022 0x3e0048007001e) (w 0x190c00740118c7e 0x25c01d84aa8027 0x6e40487e10f1e 0x5ec0c8401d8006))) (q (q (w 0x1f8401088ff003a 0x17200ec00f0002 0x122c47f80811062 0x240078001000e) (w 0x5ec00c8b82803f 0x202400d80270ee6 0x202c41b865f003e 0x3c00080030fc2)) (q (w 0x2f0a008c01d0022 0x21457e8341121a 0x540ca802b1012 0xc3f0880f102e) (w 0x4c30987330002 0x463e4800f0022 0x1c00880450205 0x3541ad4015801e))))) (q (q (q (q (w 0xe0455f83cb161a 0x149c44789ab100e 0x1340b386830d2a 0x1f8428780af000e) (w 0x18fc40c85330202 0x6600086451026 0x77428f89af1641 0x1e3c43983ef07d6)) (q (w 0x202c409801906a2 0x235445c87351022 0x25c00980150a0e 0x1f84278800902a2) (w 0x1c00881030c8a 0xf2009c003001e 0x1c08187e1012e 0x3e00884f1001e))) (q (q (w 0x196c1538195101d 0x14b4007804f0c26 0x13c400280970026 0xc00380110fc2) (w 0x34002c7c90012 0x16c00580048013 0xc02380090206 0x1f24003800505d6)) (q (w 0xfc458d878e8007 0xc000880d1026 0x407c8a02800b 0xc58d8000800f) (w 0x12005cba10013 0x5c4c6400d8c7a 0x2c3208007001a 0x240688003000a)))) (w 0x40018d530006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h67 h71 h73 h95 h96 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567511 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4061,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1100,Z2080,Z3071⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1306 18),Z2250,Z3467⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R u63 Z2392 63),Z3718⟩,⟨(R Z829 u96 96),Z1852,(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R Z1154 u55 55),(R u34 Z2128 34),Z3194⟩,⟨(R u67 Z546 67),(R Z1363 u59 59),Z2283,Z3517⟩,⟨Z715,Z1536,Z2488,Z3762⟩,⟨(R u67 Z951 67),(R (R Z1904 u69 69) u97 97),Z2788,Z3919⟩⟩,⟨⟨⟨Z314,Z4130,Z314,Z314⟩,Z1212,Z2170,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z609,Z1398,Z2330,Z3579⟩,⟨Z748,Z1746,(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨(R u82 Z1000 82),(R u40 Z1959 40),Z2922,Z3952⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z4164,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,(R Z1256 u17 17),Z2224,Z3339⟩,⟨Z628,(R Z1443 u96 96),Z2359,Z3639⟩,⟨Z792,(R u67 Z1792 67),Z2680,Z3848⟩,⟨(R Z1044 u17 17),(R u40 Z2019 40),Z2966,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z4068 u32 32) u96 96),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1113 82),(R Z2089 u33 33),(R (R Z3092 u59 59) u64 64)⟩,⟨Z516,(R u82 Z1325 82),Z2255,Z3472⟩,⟨Z687,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3724⟩,⟨(R u82 Z910 82),Z1867,Z2755,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u67 Z556 67),Z1369,(R Z2299 u61 61),Z3539⟩,⟨Z721,(R u63 Z1569 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3769⟩,⟨Z961,(R u34 Z1911 34),(R Z2802 u114 114),Z3929⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4136,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1224,(R Z2191 u59 59),Z3317⟩,⟨Z613,Z1410,Z2335,Z3591⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1768 u3 3) u33 33),Z2647,Z3816⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z414 1),Z1265,Z2229,Z3412⟩,⟨Z633,Z1452,Z2364,Z3651⟩,⟨Z804,(R u34 Z1802 34),(R Z2697 u114 114),Z3859⟩,⟨Z1058,(R u40 Z2026 40),Z2977,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),(R (R Z4074 u32 32) u96 96),(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u82 Z1121 82),Z2102,(R u128 Z3110 128)⟩,⟨Z524,(R u82 Z1332 82),Z2259,Z3491⟩,⟨Z695,Z1510,Z2448,Z3738⟩,⟨Z924,(R Z1877 u33 33),Z2762,Z3906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R u98 Z2152 98),(R u128 Z3215 128)⟩,⟨Z569,(R Z1388 u95 95),Z2311,Z3553⟩,⟨Z726,(R Z1574 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2872,Z3935⟩⟩,⟨⟨⟨Z361,Z4140,Z361,Z361⟩,Z1235,Z2200,Z3323⟩,⟨Z617,Z1423,Z2341,Z3598⟩,⟨Z777,Z1778,Z2655,Z3829⟩,⟨Z1023,(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z2948,Z3972⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1285 u73 73) u81 81),Z2233,Z3451⟩,⟨Z643,(R Z1469 u61 61),Z2371,Z3682⟩,⟨Z810,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 Z2031 40),(R Z2991 u50 50),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),(R (R Z4078 u32 32) u96 96),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1135,Z2117,(R u128 Z3116 128)⟩,⟨(R Z536 u3 3),Z1344,Z2270,Z3498⟩,⟨Z704,Z1532,(R u128 Z2473 128),Z3756⟩,⟨(R (R Z941 u3 3) u17 17),Z1892,(R Z2776 u50 50),Z3913⟩⟩,⟨⟨⟨Z302,Z4124,Z302,Z302⟩,Z1189,(R u98 Z2160 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z738,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u128 Z2903 128),Z3944⟩⟩,⟨⟨⟨Z396,Z4158,Z396,Z396⟩,Z1247,(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨Z621,Z1430,Z2354,Z3632⟩,⟨Z782,(R u67 Z1782 67),(R Z2670 u50 50),Z3837⟩,⟨Z1037,(R u40 Z2015 40),(R (R Z2961 u123 123) u125 125),Z3979⟩⟩,⟨⟨(R Z483 u2 2),(R u18 Z1293 18),Z2240,Z3462⟩,⟨Z660,Z1478,Z2380,Z3697⟩,⟨Z818,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u18 Z1082 18),Z2067,Z2998,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z4063,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,(R u82 Z1103 82),Z2083,Z3085⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1316 82),Z2252,Z3469⟩,⟨Z674,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4109,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1155 u55 55),(R u34 Z2131 34),Z3195⟩,⟨(R u67 Z547 67),(R Z1364 u59 59),Z2285,Z3521⟩,⟨Z718,(R Z1552 u96 96),Z2499,Z3763⟩,⟨Z952,Z1905,Z2789,Z3923⟩⟩,⟨⟨⟨Z315,Z4131,Z315,Z315⟩,Z1214,Z2172,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z610,Z1402,Z2331,Z3582⟩,⟨Z749,Z1751,(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R u82 Z1007 82),(R u40 Z1962 40),Z2932,Z3959⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z4166,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R Z1259 u17 17),Z2226,Z3341⟩,⟨Z630,(R Z1445 u96 96),Z2361,Z3641⟩,⟨Z795,Z1799,Z2681,Z3849⟩,⟨(R Z1048 u17 17),(R u40 Z2020 40),Z2968,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z4069 u32 32) u96 96),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1114 82),Z2091,(R (R Z3093 u59 59) u64 64)⟩,⟨Z518,(R u82 Z1328 82),Z2256,Z3473⟩,⟨Z692,Z1500,(R u63 Z2401 63),Z3733⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z2756,Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2145 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z557,Z1370,(R Z2300 u61 61),Z3540⟩,⟨Z723,(R u63 Z1571 63),Z2525,Z3771⟩,⟨(R u67 Z962 67),(R u40 (R u34 Z1916 34) 40),(R Z2805 u114 114),Z3930⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4137,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1227,(R Z2193 u59 59),Z3318⟩,⟨Z614,Z1414,Z2336,Z3593⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1769 u3 3) u33 33),Z2652,Z3823⟩,⟨(R u82 Z1011 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3969⟩⟩,⟨⟨(R u1 Z417 1),Z1268,Z2230,Z3430⟩,⟨Z634,Z1453,Z2365,Z3661⟩,⟨Z805,(R u40 (R u34 Z1810 34) 40),(R Z2699 u114 114),Z3860⟩,⟨Z1064,(R u40 Z2027 40),Z2978,Z4044⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z4075 u32 32) u96 96),Z159,Z159⟩,Z1126,(R (R Z2112 u73 73) u97 97),Z3113⟩,⟨Z525,Z1337,Z2262,Z3493⟩,⟨Z700,Z1519,(R u40 Z2450 40),Z3739⟩,⟨Z926,Z1880,Z2767,Z3908⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1185,(R u98 Z2154 98),(R u128 Z3218 128)⟩,⟨Z575,(R (R Z1389 u95 95) u123 123),Z2320,Z3559⟩,⟨Z729,(R u34 Z1719 34),Z2594,Z3787⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R u40 Z2878 40),Z3936⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4154,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1236,Z2211,Z3324⟩,⟨Z618,Z1424,Z2342,Z3606⟩,⟨Z778,(R u67 Z1779 67),Z2656,Z3830⟩,⟨Z1025,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2958,Z3975⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1286 u73 73) u81 81),Z2235,Z3456⟩,⟨Z647,(R Z1470 u61 61),Z2376,Z3684⟩,⟨Z812,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨Z1076,(R u40 Z2032 40),Z2994,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4103,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1141,(R u34 Z2119 34),Z3117⟩,⟨(R u67 Z543 67),Z1349,Z2275,Z3500⟩,⟨Z705,Z1533,(R u128 Z2477 128),Z3758⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),Z2782,Z3914⟩⟩,⟨⟨⟨Z308,Z4127,Z308,Z308⟩,Z1192,(R u98 Z2161 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z595,(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z741,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R (R Z2908 u104 104) u119 119),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4160,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1248,(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨Z622,Z1436,Z2356,Z3633⟩,⟨Z784,Z1789,(R Z2673 u50 50),Z3840⟩,⟨Z1038,(R u40 Z2016 40),(R Z2963 u125 125),Z3980⟩⟩,⟨⟨Z497,(R u18 Z1297 18),Z2241,Z3463⟩,⟨(R (R Z666 u69 69) u73 73),Z1479,(R u63 Z2385 63),Z3703⟩,⟨Z821,(R u98 Z1840 98),Z2736,Z3880⟩,⟨(R u18 Z1083 18),Z2070,Z3001,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4064,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1107 82),(R Z2086 u33 33),Z3087⟩,⟨Z512,(R u82 Z1319 82),Z2253,Z3470⟩,⟨Z675,(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),Z3721⟩,⟨(R u82 Z906 82),Z1860,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4110,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1156,(R u34 Z2134 34),Z3196⟩,⟨Z548,(R Z1366 u59 59),Z2294,Z3524⟩,⟨Z719,(R u63 Z1566 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3764⟩,⟨(R u67 Z953 67),(R u40 (R u34 Z1906 34) 40),Z2795,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z316,Z4132,Z316,Z316⟩,Z1215,Z2174,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z611,Z1403,Z2332,Z3585⟩,⟨Z750,Z1754,(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨(R u82 Z1008 82),(R u40 Z1965 40),(R (R Z2933 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1260 u17 17),Z2227,Z3384⟩,⟨Z631,(R Z1446 u96 96),Z2362,Z3642⟩,⟨(R Z798 u32 32),(R u40 (R u34 Z1800 34) 40),Z2682,Z3854⟩,⟨Z1051,(R u40 Z2021 40),Z2971,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z4070 u32 32) u96 96),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1115 82),Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨Z519,(R u82 Z1329 82),Z2257,Z3488⟩,⟨Z693,Z1507,(R u63 Z2402 63),Z3735⟩,⟨Z917,Z1872,Z2757,Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2148 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u67 Z558 67),Z1375,(R Z2302 u61 61),Z3543⟩,⟨Z724,(R u63 Z1572 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u67 Z963 67),(R u40 (R u34 Z1917 34) 40),Z2859,Z3931⟩⟩,⟨⟨⟨Z353,Z4138,Z353,Z353⟩,(R Z1230 u96 96),(R Z2195 u59 59),Z3319⟩,⟨Z615,(R Z1415 u32 32),Z2337,Z3595⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1770 u3 3) u33 33),Z2653,Z3826⟩,⟨(R u82 Z1012 82),(R (R (R Z2006 u71 71) u104 104) u111 111),Z2946,Z3970⟩⟩,⟨⟨(R u1 Z420 1),Z1274,Z2231,Z3439⟩,⟨Z637,Z1455,Z2368,Z3665⟩,⟨Z807,(R u40 (R u34 Z1811 34) 40),Z2700,Z3861⟩,⟨(R (R Z1070 u69 69) u81 81),(R u40 Z2028 40),(R Z2989 u50 50),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R (R Z4076 u32 32) u96 96),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1129,(R (R Z2114 u73 73) u97 97),(R u128 Z3114 128)⟩,⟨Z528,Z1341,Z2265,Z3495⟩,⟨Z701,Z1520,(R u40 Z2453 40),Z3741⟩,⟨Z935,Z1881,Z2768,Z3909⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,Z1186,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨Z584,(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨Z735,(R u34 Z1723 34),Z2598,Z3789⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4156,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1239,(R (R Z2217 u111 111) u123 123),Z3325⟩,⟨Z619,Z1428,Z2343,Z3613⟩,⟨Z779,Z1780,Z2664,Z3833⟩,⟨Z1027,(R u40 Z2013 40),(R (R Z2959 u123 123) u125 125),Z3976⟩⟩,⟨⟨(R u1 Z426 1),Z1288,Z2236,Z3458⟩,⟨Z648,(R Z1471 u61 61),Z2378,Z3686⟩,⟨Z814,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R u18 Z1077 18),Z2064,Z2995,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4104,(R u67 Z176 67),(R u67 Z176 67)⟩,(R Z1151 u55 55),(R u34 Z2122 34),(R Z3121 u123 123)⟩,⟨Z544,Z1355,Z2276,Z3505⟩,⟨Z707,Z1534,(R u128 Z2480 128),Z3759⟩,⟨(R u67 Z949 67),(R (R Z1901 u69 69) u97 97),Z2783,Z3916⟩⟩,⟨⟨⟨Z309,Z4128,Z309,Z309⟩,(R Z1208 u32 32),(R u98 Z2163 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z606,Z1394,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z746,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R u82 Z997 82),(R Z1955 u104 104),Z2912,Z3949⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4161,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1251,(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z625,Z1440,Z2357,Z3635⟩,⟨Z786,(R u67 Z1790 67),Z2678,Z3842⟩,⟨Z1039,(R u40 Z2017 40),(R (R Z2964 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z498,(R u18 Z1299 18),Z2242,Z3464⟩,⟨(R (R Z669 u69 69) u73 73),Z1481,(R u63 Z2388 63),Z3706⟩,⟨(R Z826 u96 96),(R u98 Z1841 98),Z2745,Z3881⟩,⟨(R u18 Z1087 18),Z2076,(R Z3015 u114 114),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z4067 u32 32) u96 96),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1109 82),(R Z2088 u33 33),Z3091⟩,⟨Z513,(R u82 Z1323 82),Z2254,Z3471⟩,⟨Z681,(R Z1498 u125 125),(R u63 Z2398 63),Z3722⟩,⟨(R u82 Z907 82),Z1866,Z2753,Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2135 34),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u67 Z555 67),(R Z1367 u59 59),(R Z2297 u61 61),Z3531⟩,⟨Z720,(R u63 Z1568 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3765⟩,⟨(R u67 Z960 67),(R u34 Z1910 34),(R Z2801 u114 114),Z3928⟩⟩,⟨⟨⟨Z320,Z4135,Z320,Z320⟩,Z1218,Z2185,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z612,Z1404,Z2333,Z3589⟩,⟨Z751,Z1763,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u82 Z1009 82),Z1971,(R (R Z2934 u59 59) u61 61),Z3964⟩⟩,⟨⟨(R u1 Z411 1),Z1262,Z2228,Z3385⟩,⟨Z632,Z1447,Z2363,Z3644⟩,⟨(R Z803 u32 32),(R u34 Z1801 34),Z2693,Z3858⟩,⟨Z1053,(R u40 Z2025 40),Z2972,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z4073 u32 32) u96 96),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1120 82),Z2096,(R (R Z3096 u59 59) u64 64)⟩,⟨Z522,(R u82 Z1331 82),Z2258,Z3489⟩,⟨Z694,Z1509,Z2435,Z3737⟩,⟨Z922,(R Z1875 u33 33),Z2761,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2151 98),(R u128 Z3214 128)⟩,⟨Z565,Z1381,Z2307,Z3547⟩,⟨Z725,(R u63 Z1573 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨Z970,(R u40 (R u34 Z1918 34) 40),(R u40 Z2871 40),Z3934⟩⟩,⟨⟨⟨(R u40 Z357 40),Z4139,(R u40 Z357 40),(R u40 Z357 40)⟩,(R Z1234 u96 96),(R Z2196 u59 59),Z3321⟩,⟨Z616,(R Z1420 u32 32),Z2339,Z3596⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1777,Z2654,Z3828⟩,⟨Z1021,(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z2947,Z3971⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1282 u73 73) u81 81),Z2232,Z3445⟩,⟨Z638,Z1464,Z2370,Z3670⟩,⟨Z808,(R u40 (R u34 Z1812 34) 40),Z2710,Z3864⟩,⟨(R (R Z1072 u69 69) u81 81),(R u40 Z2030 40),(R Z2990 u50 50),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),(R (R Z4077 u32 32) u96 96),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1132,(R (R Z2115 u73 73) u97 97),(R u128 Z3115 128)⟩,⟨Z531,Z1343,Z2267,Z3496⟩,⟨Z703,(R Z1526 u32 32),(R Z2458 u64 64),Z3745⟩,⟨(R (R Z940 u3 3) u17 17),Z1886,Z2773,Z3912⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4123,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1188,(R u98 Z2158 98),(R u63 Z3246 63)⟩,⟨Z588,(R Z1391 u123 123),(R Z2324 u111 111),Z3561⟩,⟨Z736,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2610,Z3791⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R u128 Z2900 128),Z3939⟩⟩,⟨⟨⟨(R u40 Z373 40),Z4157,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1242,(R Z2218 u111 111),Z3327⟩,⟨Z620,Z1429,Z2345,Z3620⟩,⟨Z781,(R u67 Z1781 67),Z2665,Z3835⟩,⟨Z1032,(R u40 Z2014 40),(R (R Z2960 u123 123) u125 125),Z3977⟩⟩,⟨⟨Z460,(R u18 Z1290 18),Z2239,Z3460⟩,⟨Z654,(R Z1473 u61 61),Z2379,Z3690⟩,⟨Z816,(R u98 Z1829 98),(R Z2725 u61 61),Z3874⟩,⟨(R u18 Z1081 18),Z2065,Z2997,Z4053⟩⟩⟩,⟨⟨⟨⟨Z184,Z4105,Z184,Z184⟩,(R Z1153 u55 55),(R u34 Z2125 34),Z3177⟩,⟨Z545,Z1358,Z2281,Z3506⟩,⟨Z713,Z1535,(R (R Z2483 u104 104) u111 111),Z3760⟩,⟨Z950,(R (R Z1903 u69 69) u97 97),Z2787,Z3917⟩⟩,⟨⟨⟨Z310,Z4129,Z310,Z310⟩,Z1211,Z2166,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z608,Z1397,Z2329,Z3578⟩,⟨Z747,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u82 Z998 82),Z1958,Z2921,Z3951⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),Z4163,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,Z1254,Z2223,Z3337⟩,⟨Z626,(R Z1442 u96 96),Z2358,Z3637⟩,⟨Z790,(R u67 Z1791 67),Z2679,Z3847⟩,⟨Z1043,(R u40 Z2018 40),Z2965,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z501,(R u18 Z1303 18),Z2243,Z3465⟩,⟨(R (R Z670 u69 69) u73 73),Z1490,(R u63 Z2390 63),Z3716⟩,⟨(R Z828 u96 96),(R Z1850 u104 104),(R (R Z2747 u119 119) u125 125),Z3882⟩,⟨(R u18 Z1094 18),Z2077,(R Z3017 u114 114),Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
