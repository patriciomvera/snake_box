import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2456489 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751783081) (lf 123709622395033) (lf 3539303)) (node (lf 113810124955783) (lf 136901614182553) (lf 129207851638955) (lf 117658213859356)) (node (lf 10537361555) (lf 14027399367) (lf 2040051) (lf 123157516910646)) (node (lf 1482921) (lf 123709085524113) (lf 3309861) (lf 128658296356966))) (node (node (lf 4765048839) (lf 12282388627) (lf 53332555800657) (lf 3375481)) (node (lf 5570224147) (lf 12953559197) (lf 139104127393965) (lf 10604027934)) (node (lf 12684861595) (lf 129206509461643) (lf 1693419987324829752) (lf 128655746220096)) (node (lf 127005338427527) (lf 1089988771796639890) (lf 3408193) (lf 127005338427527))) (node (node (lf 110512261177481) (lf 16443220149) (lf 958565) (lf 100065222246416)) (node (lf 954862087519248530) (lf 12953526449) (lf 132506722107568) (lf 13825761358)) (node (lf 15100797081) (lf 114912858300559) (lf 139104664527037) (lf 13825253454)) (node (lf 15772000427) (lf 1540279456911474710) (lf 3293515) (lf 15772000427))) (node (node (lf 17043571204107) (lf 66524816023607) (lf 66528037642343) (lf 10201096216)) (node (lf 100615985504407) (lf 47834057990151) (lf 1099011914909499570) (lf 1425475)) (node (lf 1008911880251736216) (lf 62128917192777) (lf 3547567) (lf 15033213024)) (node (lf 97318524510375) (lf 66526963769417) (lf 3244381) (lf 97318524510375)))) (node (node (node (lf 1335431) (lf 132504104607919) (lf 9150562459341049888920) (lf 3375473)) (node (lf 1187857) (lf 12013887643) (lf 129207784521898) (lf 133051376877596)) (node (lf 10671579283) (lf 15638077641) (lf 1990887) (lf 128655075131446)) (node (lf 1876149) (lf 8855378520966094717072) (lf 3326247) (lf 138553901154406))) (node (node (lf 11208351879) (lf 1482805) (lf 193520556769360) (lf 3506553)) (node (lf 10403094675) (lf 12684992669) (lf 1974385) (lf 131951999451166)) (node (lf 157232243359766) (lf 6241755211) (lf 1121530463204868280) (lf 138551351017536)) (node (lf 7046832169) (lf 6241853525) (lf 3522881) (lf 7046832169))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 2007269) (lf 117657408552976)) (node (lf 47830433718279) (lf 680003) (lf 7852679219) (lf 15033720928)) (node (lf 10537345169) (lf 114363102445710) (lf 16980476092) (lf 133054732320846)) (node (lf 15771984011) (lf 14430134471) (lf 3490127) (lf 15771984011))) (node (node (lf 43432789794823) (lf 66524816023593) (lf 132506789404841) (lf 15369175064)) (node (lf 100615985488007) (lf 113812943986823) (lf 66528306159669) (lf 1425509)) (node (lf 417827) (lf 132505178595533) (lf 3424537) (lf 133055940280416)) (node (lf 96768768688294) (lf 136903762043093) (lf 3473761) (lf 96768768688294)))) (node (node (node (lf 89070240874630) (lf 132504104607913) (lf 1654938) (lf 3506545)) (node (lf 11879456911) (lf 11946770586) (lf 110016824868412175078228012) (lf 10940039198)) (node (lf 1269907) (lf 58829174300683) (lf 1892535) (lf 138550679928886)) (node (lf 10846928731713944436742) (lf 63227757748243) (lf 3326259) (lf 138554169589866))) (node (node (lf 13356032135) (lf 4094074901) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 12013723795) (lf 9298023808193998979228) (lf 1657386792259289136) (lf 1425443)) (node (lf 10671546511) (lf 15906480331) (lf 207816020082794) (lf 15435874371)) (node (lf 15637749927) (lf 14564368595) (lf 3227973) (lf 15637749927))) (node (node (lf 11476885643) (lf 12416639155) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 47832446984211) (lf 1745097) (lf 16443662547) (lf 16107462768)) (node (lf 15100780689) (lf 62127843434573) (lf 3260675) (lf 14362124374)) (node (lf 7315365933) (lf 53332287348821) (lf 3277139) (lf 7315365933))) (node (node (lf 113809185431687) (lf 106115288719529) (lf 136904835670185) (lf 133051108442136)) (node (lf 1253401) (lf 127007486173319) (lf 139104664576213) (lf 16107552880)) (node (lf 1466531) (lf 114912858284177) (lf 3359007) (lf 15704342629)) (node (lf 1450033) (lf 123709622509721) (lf 3162467) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 53332555702301) (lf 3277173)) (node (lf 1204243) (lf 68723839311901) (lf 139104127639757) (lf 10603749406)) (node (lf 51131384569877) (lf 15772262603) (lf 66527500640313) (lf 123158187999296)) (node (lf 127005338443943) (lf 14295916691) (lf 3522871) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 16443154611) (lf 1089999767986790562) (lf 83572547584016)) (node (lf 14161436819) (lf 175926223011888) (lf 132506789224625) (lf 12885426211)) (node (lf 12953313437) (lf 1504246261309063238) (lf 8389566525) (lf 16643981379)) (node (lf 8560118009301034123400) (lf 1098997070630109332) (lf 3162439) (lf 8560118009301034123400))) (node (node (lf 24740957921293) (lf 1515577) (lf 15504007335) (lf 10939990040)) (node (lf 84022336846697872777953286) (lf 125358554317000) (lf 16309313747) (lf 16912449571)) (node (lf 15101075609) (lf 53331750412305) (lf 3350935) (lf 131955757547606)) (node (lf 12685025453) (lf 53332287348761) (lf 3473751) (lf 12685025453))) (node (node (lf 96217938911371) (lf 136902151184565) (lf 7315742819) (lf 11678220316)) (node (lf 1269787) (lf 5973286983) (lf 139104933028021) (lf 105565330604086)) (node (lf 1384611) (lf 132506252353741) (lf 3522847) (lf 16242221170)) (node (lf 62126769446929) (lf 136904298930389) (lf 3359079) (lf 62126769446929))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 136904298930329) (lf 3244397)) (node (lf 113811198697607) (lf 12685041835) (lf 129758144512202) (lf 123155772080156)) (node (lf 10537361547) (lf 14564270279) (lf 2040039) (lf 12214640694)) (node (lf 1876137) (lf 132505178546321) (lf 3326245) (lf 131956831289446))) (node (node (lf 9597689991) (lf 16308953267) (lf 1585320401323098192) (lf 3424633)) (node (lf 3422773267) (lf 16980123837) (lf 8855504637150434525356) (lf 15369224222)) (node (lf 1302559) (lf 15772246155) (lf 16712114409) (lf 131954281152576)) (node (lf 8486322021408760414342) (lf 1744981) (lf 3440961) (lf 8486322021408760414342))) (node (node (lf 110512261243017) (lf 16443154581) (lf 1876195) (lf 105562780467216)) (node (lf 1237015) (lf 106115490054320) (lf 1990771) (lf 14362001443)) (node (lf 12953313425) (lf 114363102478534) (lf 16980541676) (lf 126457662455886)) (node (lf 11745452171) (lf 1540279456911376406) (lf 3359055) (lf 11745452171))) (node (node (lf 17043571204103) (lf 66524279136297) (lf 62129454243881) (lf 113259898847256)) (node (lf 100615582834823) (lf 98531217785703672605851654) (lf 2007157) (lf 13825851470)) (node (lf 1008911880251736208) (lf 62128917192721) (lf 3522833) (lf 126458870415456)) (node (lf 97318524510351) (lf 66526963769369) (lf 3318163) (lf 97318524510351)))) (node (node (node (lf 1204363) (lf 132503030849681) (lf 14161633435) (lf 3441009)) (node (lf 44533509398543) (lf 12617924778) (lf 1941613) (lf 136349911810076)) (node (lf 10671579275) (lf 15638143177) (lf 1990871) (lf 131953610063926)) (node (lf 1026919682631073954) (lf 8855446076609772716176) (lf 3162419) (lf 131957099724906))) (node (node (lf 13355835527) (lf 4094074931) (lf 15101264080) (lf 3539321)) (node (lf 12013707411) (lf 16980091053) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 157232243359758) (lf 6241787981) (lf 1024115) (lf 13825065027)) (node (lf 7046897705) (lf 7852466261) (lf 3547567) (lf 7046897705))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 1892455) (lf 123154966773776)) (node (lf 47832447000599) (lf 811075) (lf 64329148424243) (lf 15436374118)) (node (lf 12953297049) (lf 113813011087502) (lf 3162371) (lf 136353267253326)) (node (lf 8633859947400709554314) (lf 14430134423) (lf 3539279) (lf 8633859947400709554314))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 136905372803273) (lf 126454038577176)) (node (lf 118208171532423) (lf 118210990497927) (lf 68727597867093) (lf 1876142)) (node (lf 811043) (lf 114912858316945) (lf 3522841) (lf 136354475212896)) (node (lf 96768768688270) (lf 119311441764505) (lf 3490145) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 132504104607889) (lf 14094516378) (lf 3539313)) (node (lf 14026940559) (lf 1548349) (lf 139104396091627) (lf 11678236702)) (node (lf 1269899) (lf 12175328511995280900106) (lf 1761463) (lf 12885450816)) (node (lf 10847144904496058220550) (lf 12470512450370236071954) (lf 3359031) (lf 133057014022256))) (node (node (lf 1122313) (lf 12416622771) (lf 133606435250403) (lf 3244411)) (node (lf 14161207443) (lf 1581121) (lf 132507057856721) (lf 1425571)) (node (lf 87421510402190) (lf 15906513101) (lf 2072701) (lf 15704342595)) (node (lf 12416589993) (lf 16443416787) (lf 3260741) (lf 12416589993))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 30238650327047) (lf 1876169) (lf 16443662515) (lf 16241279011)) (node (lf 15101075613) (lf 53331750412361) (lf 3285391) (lf 15369683030)) (node (lf 11879686315) (lf 66526426882133) (lf 3342675) (lf 11879686315))) (node (node (lf 96217938927759) (lf 101717107875993) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 10330573028832560988180) (lf 963883583378350214) (lf 139104664576181) (lf 16241770610)) (node (lf 1859747) (lf 132506252353743) (lf 3440927) (lf 15705350250)) (node (lf 62126769446957) (lf 136903762043081) (lf 3228003) (lf 62126769446957)))) (node (node (node (lf 4764852231) (lf 11289920812058490978322) (lf 68725987057693) (lf 3309941)) (node (lf 3422724115) (lf 11658900734476825231388) (lf 139104127639725) (lf 113260301500446)) (node (lf 51131384569869) (lf 13758980235) (lf 1693419988130267224) (lf 12885729344)) (node (lf 100616656707719) (lf 16309215443) (lf 3277117) (lf 138554706460786))) (node (node (lf 110510650499207) (lf 12685090997) (lf 827491) (lf 85771570872336)) (node (lf 15944596496403) (lf 175926222979120) (lf 132506990739664) (lf 12886237248)) (node (lf 15100797085) (lf 1504246261309063182) (lf 8389501021) (lf 16912449603)) (node (lf 11745468587) (lf 1761367) (lf 3293511) (lf 11745468587))) (node (node (lf 42333143965709) (lf 35737953558581) (lf 15503777959) (lf 11678187544)) (node (lf 87421443301523) (lf 1630279) (lf 16309313715) (lf 16912769148)) (node (lf 15101075601) (lf 62127843434513) (lf 3449251) (lf 133055269191766)) (node (lf 15906250925) (lf 66526426882121) (lf 3490135) (lf 15906250925))) (node (node (lf 113810124955787) (lf 106115288604825) (lf 7315742795) (lf 100066027552796)) (node (lf 17044376608787) (lf 7047028807) (lf 139104664330421) (lf 12214362166)) (node (lf 1417379) (lf 123709085556881) (lf 3178789) (lf 16644874360)) (node (lf 106114751783085) (lf 123709622493337) (lf 3424615) (lf 106114751783085))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 136903761928345) (lf 3342701)) (node (lf 113811198828687) (lf 12685041819) (lf 129758144512170) (lf 126454307012636)) (node (lf 1286299) (lf 15638012103) (lf 2040023) (lf 15369420854)) (node (lf 1482925) (lf 132506252353681) (lf 3211559) (lf 133056342933606))) (node (node (lf 11208302727) (lf 16308920467) (lf 193520556802136) (lf 3449251)) (node (lf 5570256915) (lf 12685058205) (lf 9298226494919463764140) (lf 126454441230366)) (node (lf 1288046537603203086) (lf 1053955576194228362) (lf 16712114393) (lf 133053792796736)) (node (lf 1384489) (lf 6241820755) (lf 3473729) (lf 1384489))) (node (node (lf 1812045835) (lf 1499191) (lf 1908965) (lf 9664225296)) (node (lf 30238650343447) (lf 581699) (lf 7852679267) (lf 14362632278)) (node (lf 15100797073) (lf 936862535504150670) (lf 139104597409980) (lf 128656685744206)) (node (lf 15772016811) (lf 1540278906820018198) (lf 3440975) (lf 15772016811))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 66527500754985) (lf 117657945423896)) (node (lf 118207768879239) (lf 98531217821732469624815622) (lf 68727597867123) (lf 14362722390)) (node (lf 1008911880117485712) (lf 101553901283135817486237712) (lf 3326229) (lf 128657893703776)) (node (lf 97318524477583) (lf 103972048106303450790821912) (lf 3375457) (lf 97318524477583)))) (node (node (node (lf 1335435) (lf 132504104607917) (lf 1720522) (lf 3457393)) (node (lf 10035389090457605750796) (lf 12617924762) (lf 68727060930667) (lf 138548935098396)) (node (lf 10671579275) (lf 8560262142083443769480) (lf 1990839) (lf 133053121708086)) (node (lf 1368103) (lf 1728595) (lf 3277107) (lf 133056611369066))) (node (node (lf 11208417415) (lf 7852171315) (lf 1859683) (lf 3162491)) (node (lf 14161191059) (lf 16980091037) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 157232243326990) (lf 7315628109) (lf 1024107) (lf 14362001475)) (node (lf 11879653543) (lf 7852499029) (lf 3178821) (lf 11879653543))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 57731273252903) (lf 128652524994576)) (node (lf 30238650327059) (lf 11953940565911115726914) (lf 7718199347) (lf 15704342563)) (node (lf 15100780697) (lf 1712209) (lf 3195139) (lf 138552290541646)) (node (lf 4094042157) (lf 972895731106496662) (lf 3211601) (lf 4094042157))) (node (node (lf 113809185431691) (lf 106115288719541) (lf 136905372803241) (lf 128653061865496)) (node (lf 118209782210711) (lf 127008023109831) (lf 112434676543674628493180980) (lf 15436464230)) (node (lf 1368227) (lf 123709085573321) (lf 3244315) (lf 138553498501216)) (node (lf 96768768655502) (lf 123709622509769) (lf 3514795) (lf 96768768655502)))) (node (node (node (lf 1006706695) (lf 8855234388183685070992) (lf 14094516378) (lf 3178869)) (node (lf 14027202705) (lf 35738221977629) (lf 132507057873101) (lf 100066161770526)) (node (lf 1286173) (lf 13893214411) (lf 1117025763931635894) (lf 113262583201856)) (node (lf 100617059377319) (lf 14430150867) (lf 3424567) (lf 136355548954736))) (node (node (lf 13745036271623) (lf 12685058227) (lf 1053968771944571042) (lf 3416479)) (node (lf 12013756563) (lf 1441187618913452080) (lf 132507057856689) (lf 12214255651)) (node (lf 10671595673) (lf 15906480269) (lf 8389566573) (lf 16107044931)) (node (lf 15637815465) (lf 16443449557) (lf 3293509) (lf 15637815465))) (node (node (lf 13624500363) (lf 12282388647) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 47830836371463) (lf 1745101) (lf 134706483716307) (lf 16241680498)) (node (lf 12953264273) (lf 62127843434569) (lf 3293443) (lf 126458199326806)) (node (lf 12684992683) (lf 53332287348809) (lf 3359063) (lf 12684992683))) (node (node (lf 113810124972175) (lf 136901614297257) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 10330573028832560988168) (lf 1035945575462789254) (lf 134706483601589) (lf 16644423800)) (node (lf 434217) (lf 123709085573265) (lf 3473695) (lf 16108003440)) (node (lf 35737416572945) (lf 119311441666201) (lf 3309923) (lf 35737416572945)))) (node (node (node (lf 2617434119) (lf 12282405043) (lf 12839492372788570325020) (lf 3342709)) (node (lf 1812127763) (lf 12953559221) (lf 139104396091597) (lf 117658348077086)) (node (lf 10478020865789331144716) (lf 15772278987) (lf 1693419988130267192) (lf 15369502784)) (node (lf 100617059360903) (lf 14430134419) (lf 3350935) (lf 138555109113976))) (node (node (lf 110511187370119) (lf 16443187381) (lf 860261) (lf 86871082516496)) (node (lf 46731190542357) (lf 1441187618913452080) (lf 132506990739632) (lf 1335363)) (node (lf 10671562897) (lf 1504246261309030414) (lf 68727329366077) (lf 117661569302606)) (node (lf 129204361732267) (lf 48934106488855) (lf 3342663) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 35737953558569) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 100615582834835) (lf 47834058006599) (lf 16309182643) (lf 12215238710)) (node (lf 864778000343957648) (lf 62128917192781) (lf 3482023) (lf 136353804124246)) (node (lf 15906349229) (lf 66526426882073) (lf 3539287) (lf 15906349229))) (node (node (lf 113811198697611) (lf 136902151184553) (lf 130307900334283) (lf 105563585773596)) (node (lf 17044376608779) (lf 7047094345) (lf 9298276040563618513076) (lf 113261912113206)) (node (lf 1482915) (lf 132505178579089) (lf 3195173) (lf 16912449637)) (node (lf 97318524526737) (lf 136903762026649) (lf 3457383) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 8265118743802991411352) (lf 3285391)) (node (lf 7600770206283894702214) (lf 12684976283) (lf 129758144315562) (lf 128653330300956)) (node (lf 10671579283) (lf 14564335817) (lf 2039991) (lf 126456051843126)) (node (lf 1876141) (lf 8855446076609906966728) (lf 3309863) (lf 136354877866086))) (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 193520556802128) (lf 3473785)) (node (lf 5570453523) (lf 16980091061) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 1288046537603203086) (lf 1679437) (lf 136905641238713) (lf 136352327729216)) (node (lf 3288670247) (lf 7852433491) (lf 3506497) (lf 3288670247))) (node (node (lf 1812062219) (lf 31339772698647) (lf 1941733) (lf 113259361976336)) (node (lf 47830836387863) (lf 614467) (lf 7852679251) (lf 15033172003)) (node (lf 15101075615) (lf 114363102478478) (lf 16980541628) (lf 131955220676686)) (node (lf 129204361715851) (lf 14564384979) (lf 3457359) (lf 129204361715851))) (node (node (lf 43432789794827) (lf 66524816023605) (lf 66528037642281) (lf 123155503644696)) (node (lf 100615985488019) (lf 118211393167559) (lf 66528306159701) (lf 15033811040)) (node (lf 319523) (lf 123709085573325) (lf 3326231) (lf 131956428636256)) (node (lf 792729753094504590) (lf 123709622509781) (lf 3440993) (lf 792729753094504590)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 1720474) (lf 3482023)) (node (lf 10035389090457605750792) (lf 12617859226) (lf 68727060930637) (lf 10603487262)) (node (lf 1302683) (lf 1663051) (lf 1892567) (lf 136351656640566)) (node (lf 56628540153895) (lf 63227757764691) (lf 3309875) (lf 136355146301546))) (node (node (lf 13355901063) (lf 7852204085) (lf 63229100089443) (lf 3187075)) (node (lf 10403111059) (lf 139101174472877) (lf 1657386792527724592) (lf 138549069316126)) (node (lf 10671579279) (lf 14027432139) (lf 942187) (lf 15033172035)) (node (lf 12416524455) (lf 7852433429) (lf 3195205) (lf 12416524455))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 47830836371475) (lf 1679561) (lf 16443662563) (lf 15704809578)) (node (lf 12953297041) (lf 53331750412365) (lf 3227907) (lf 123159664394326)) (node (lf 7315267629) (lf 1777753) (lf 3162451) (lf 7315267629))) (node (node (lf 96216999387271) (lf 101717107974297) (lf 132506789159081) (lf 131951596797976)) (node (lf 7896026202252887867526) (lf 118211393151111) (lf 139104933028083) (lf 15704899690)) (node (lf 1400995) (lf 132505178595529) (lf 3391773) (lf 15435874405)) (node (lf 96218677297294) (lf 136904298930391) (lf 3539297) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 8855301943827363070096) (lf 53332555767837) (lf 3195253)) (node (lf 7674638247921714299016) (lf 35738221912093) (lf 132507057873069) (lf 105563719991326)) (node (lf 33537051025421) (lf 129206509478091) (lf 2039929) (lf 117660629778496)) (node (lf 96218610196615) (lf 16309199059) (lf 3506487) (lf 138554572243056))) (node (node (lf 40133852274697) (lf 12148170901) (lf 1089997568963535010) (lf 3383707)) (node (lf 14161240211) (lf 175926223011896) (lf 132507057660081) (lf 12215148598)) (node (lf 10671595665) (lf 1695823) (lf 8389566557) (lf 16241279043)) (node (lf 15637881001) (lf 16443416725) (lf 3342661) (lf 15637881001))) (node (node (lf 24740957888523) (lf 828762948696850582) (lf 128108608643239) (lf 86871619387416)) (node (lf 47832447049751) (lf 1876173) (lf 134706483585203) (lf 16644333688)) (node (lf 15100747921) (lf 62128917192783) (lf 3326211) (lf 128657222615126)) (node (lf 15906218155) (lf 66526963769431) (lf 3424599) (lf 15906218155))) (node (node (lf 113811198713999) (lf 106115288703129) (lf 1925227) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 1646665) (lf 139104933028053) (lf 16912859260)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 3490079) (lf 16241279077)) (node (lf 62126769446953) (lf 136903762043033) (lf 3342691) (lf 62126769446953)))) (node (node (node (lf 4764917767) (lf 16308936883) (lf 1843297) (lf 3252619)) (node (lf 3422740499) (lf 12953559213) (lf 139104396091565) (lf 123155906297886)) (node (lf 10478164998020038606860) (lf 13893197963) (lf 1693419988130136120) (lf 126456722931776)) (node (lf 127005875364007) (lf 16309182611) (lf 3375425) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 12685058197) (lf 893029) (lf 11678122000)) (node (lf 10182981059645284720658) (lf 12953559217) (lf 132506990543024) (lf 13825064995)) (node (lf 12953313433) (lf 1504245711217672206) (lf 68726792364093) (lf 123159127523406)) (node (lf 11611234443) (lf 1540279456911474758) (lf 3162443) (lf 11611234443))) (node (node (lf 1171471) (lf 35737953558553) (lf 1908841) (lf 105563317338136)) (node (lf 87421443301511) (lf 56630687948871) (lf 133605898215603) (lf 12886327360)) (node (lf 1008893188419813520) (lf 53331750395921) (lf 3514795) (lf 138552827412566)) (node (lf 15906218125) (lf 66526963769429) (lf 3211609) (lf 15906218125))) (node (node (lf 96217938911367) (lf 136902151184537) (lf 130307900137643) (lf 113260167282716)) (node (lf 1270030489893355530) (lf 7047159881) (lf 9150688575524852891828) (lf 117659958689846)) (node (lf 1417385) (lf 132506252353737) (lf 3260709) (lf 16913309820)) (node (lf 132503030849709) (lf 136904298930377) (lf 3506535) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7a21fc43f0921 0xce23cfc63f03f2 0xc1c16c47a186ae 0x1e963cf84b08f47) (w 0x15c23d3c6370bf1 0x1eae2cf87a98c6e 0x11843b547ad8252 0x18dc2cf47af8ec6)) (q (w 0x1ece3d582b88f63 0x16a23dac36b068d 0x1ee615d87b78ac2 0x1eee2fd86250ae5) (w 0x15dc15d855f0b4d 0x1efe31286228f7b 0x1f0e28e87c18b46 0x188c305c6250c15))) (q (q (w 0x147c2b0862a8f8b 0xfd416c47c78af2 0x1f263d4862087eb 0x1f2e31186250bcd) (w 0x1f3e28f87cd8852 0x17923e8c4610a35 0x18dc31047d38f52 0x156c311851e8fab)) (q (w 0x1f5e3d386208c47 0x5dc2da85e30b01 0x15742fe47d9859a 0x1f563ea85928bfb) (w 0x1e8a3edc31d0819 0x18223d1c349065e 0xdc416c47dd8c6e 0x15842bc436b86d6)))) (q (q (q (w 0x16c430f86028af3 0x7ba248c2cd0922 0x13542414603838a 0x1f8616d834a8fbf) (w 0xd2a3f1c3630851 0x11843d247a38f46 0x5c411280108f4b 0x162e317858a8fcb)) (q (w 0x922076c0ed0265 0x1f742fc47e784c2 0x12b23f4c4ab0bf3 0x123423085210f8a) (w 0x1fae062812c891b 0x1fb60ea81d70a89 0x4b23f7c4930975 0x1ca23f8c2b90f56))) (q (q (w 0x9dc0c547f38542 0x1fce15687f28feb 0x1bf23fbc6c50021 0x423fcc6dd010a) (w 0x1fee36e86b700f2 0x169c3fec5ed0bd5 0x200630785c68fff 0x16522e4c5ed0b91)) (q (w 0x1f4c21345958ab6 0x201636d80109007 0x4235dc6bb0021 0xbb41a146c98d92) (w 0x1fd613d87f485db 0xfd2403c3150821 0xd9c16c43eb87d6 0x164e31b859287eb))))) (q (q (q (q (w 0x147a3eac7d50499 0x164c2cf48098f82 0x165a406c24d1017 0x15dc126880f8abe) (w 0x111c22485429023 0x205631285d69027 0x20661e188178ae6 0x188440dc6370ba9)) (q (w 0x15c63ee8570903b 0x93a40fc5950ae5 0x1772407c577101e 0x15862d483c50ac2) (w 0x17122d4c6b70021 0x20861e186b7902a 0x9843ae4823867a 0x1c3a412c7170dfe))) (q (q (w 0x209e38086ff07ae 0x15da414c81b0bc9 0x1ec42ea45778abe 0x1c64130876a8f63) (w 0x17ac213482b8e02 0x8040c5455f8abe 0x1d4c36286e5053a 0x1b6c3fa482d83b2)) (q (w 0x20be14f82a30efe 0x1b6c37b81fb0315 0x2140f548318efe 0x49e40c81269067) (w 0x15fc10d85530b19 0x20c410086f68aa7 0x1d4c362818a9063 0x20d62d682cc8d8b)))) (q (q (q (w 0x20de0b781710515 0x20e622384490a89 0x62a3fac8370fea 0x1fd436dc77f0db6) (w 0x160a3bfc27704f6 0x103a2acc1770ab2 0x1ffc15c45838166 0x1ffe08781328feb)) (q (w 0x4ca41bc1c503d1 0x121a41dc10b00f2 0x214099483d838a 0x210610482c2907f) (w 0x1794421c6370b85 0x49640f8124908b 0xcf4423c8010ae9 0x212e2fe85d89093))) (q (q (w 0x1a4c37188490259 0x1b9440c812c9093 0x208c34d484d8d26 0xc7c20648238d3a) (w 0x21460cf81ee909f 0x214e33c82990ded 0x1cf242ac7bd0259 0x175c2e383c3067a)) (q (w 0x15cc2ba855b0aba 0x422adc823025a 0x1b0400848238d66 0x215e11b80c08d83) (w 0x1f442cc1c303d5 0x12f4184847290b7 0x874145485d897e 0xc2c260485f853a)))))) (q (q (q (q (q (w 0x15743064861860e 0x1b941eb86f490c7 0x219e178834890cb 0x21a6187838d0829) (w 0xa2a435c39505b1 0xd341a4486d8432 0x129622384a490df 0x21c6287850b0f09)) (q (w 0x21c43aa85090eb5 0x152e317854a90e3 0x21ce0bb80030af6 0x147a43ac45f0a39) (w 0x14143ad487787c6 0x142c3ae48798a02 0x21f643c879910f7 0x21fe37f850d0eb5))) (q (q (w 0x21fc289850b0e19 0xa7c0e982c290ff 0x82426048818396 0x221601783489107) (w 0x221e08485830265 0x167c444c293056d 0x5bc0f7488b851a 0x984339488d82da)) (q (w 0x98436f488f84be 0x43c20748918dba 0x225618a834a9127 0x147a44bc36f05b1) (w 0x99443b489984ca 0x5cc221843690ef 0x14402984889137 0x227e2458484913b)))) (q (q (q (w 0x1042450c31d0695 0x13c24448a3863a 0x118429048a5809a 0x22a62498484914f) (w 0x16922e1c7dd0b85 0x138c2a1455d8aba 0x22ae0e281ea8fbb 0xaec2aec55d0c19)) (q (w 0x138c14985468c1b 0x22be2498542915b 0x1bfa458c2610d2d 0x10da459c5070a0a) (w 0x10da45ac5030a02 0xe2a45bc50d0a22 0xe2e1a5834705ce 0x22e6088839d0829))) (q (q (w 0x92a45dc3b509fd 0x92a45ec2b71016 0x49613280c5024a 0x151a3eec48b0fb9) (w 0x44420748bf89c6 0x152412085429183 0x75c0ed81ea9187 0x7540ec81ea918b)) (q (w 0x23164628549118f 0x68a464c1ad03d5 0x7ac0f781ad005a 0x4444686b29197) (w 0x99409f8664919b 0x1032467c245104a 0x13442a148d1872e 0xb64199840d11a7))))) (q (q (q (q (w 0xecc1d048d191a2 0x235e13882c291ab 0x128a46cc36f0691 0x80c0f648db896e) (w 0x237e245854891bb 0x147a2e7c62f0b9d 0x18bc2df48e189c6 0x238e1b9842a8b7f)) (q (w 0x239604080851045 0x151a444c8890519 0x13dc2a348e78546 0x99439348e98546) (w 0x204016813291d7 0x23be1cd841491db 0x14722fdc6250bf5 0x1f5613284610faa))) (q (q (w 0x85a217c42f08a9 0x6d423948f1830a 0xb62479c4bb097e 0xb6247ac3e707da) (w 0x1fc36f48f787fe 0x23ee1ee851e91f3 0x7ba47ec4e30a39 0xdb41fa48ff838e)) (q (w 0x2406084882287eb 0x16b232cc6590021 0x152e16680030a96 0x2f405d8037006a) (w 0x4201ac0f301ea 0xdfc16c403782f2 0x2f611182908177 0x196a0bcc3b50a85)))) (q (q (q (w 0x10d2481c6dd04be 0x10416c44358886 0x1fd421240418306 0x24162f686108feb) (w 0xd0a483c3190821 0xf642124909863a 0x243640582ba9217 0x13242a9c55302ed)) (q (w 0x205c1e0490f845a 0x31c09449118252 0x142c28784369227 0x10340298324886f) (w 0x207c0964915881e 0xa6415b49178496 0x8e426b84fe9233 0x202640482b69237))) (q (q (w 0xb4421581510711 0x43c146491d85aa 0x248610884bc923f 0x20a61e188290851) (w 0x248e20083fb05b1 0x14840f8845f0981 0x23da492c26b0576 0xde405d48f787f2)) (q (w 0x249e02a83248177 0x24a611c82410515 0x4ac3e9c7d30851 0x1482495c06506b2) (w 0x1f3623083e30f9a 0x244c06383d91031 0x232646481ee925b 0x24be029804b068d))))))) (q (q (q (q (q (q (w 0x17aa498c4990905 0xc8c24445eb920a 0x10a44228338920b 0x207e40f824a908b) (w 0x24ce1e088170259 0x12aa3e9c7d30251 0x2064094493586ae 0x2f249bc0d71033)) (q (w 0xd4c21441c98392 0x16de2db82cc9273 0x1b7a49dc0f90251 0x1f5c290493d84d6) (w 0x1bb43788461089e 0x1fa63f4844e8faf 0x1fa249fc0cb1051 0x176a3f4c46106ae))) (q (q (w 0x35c42449418bda 0xd3431f869300ca 0x1b8c21581570282 0x1f443e284aa9287) (w 0x251637686f108c2 0x1b7a2ccc5ab0b31 0x250c32d4947924a 0x21941ee86e71293)) (q (w 0xac1a1494b879e 0xd5c4a2494d868e 0x55431f49458de2 0xac4496892b0cb6) (w 0xa2c08781050d26 0x251424b80f90dca 0xb7c37a848b10ca 0x2082496c6ed0dca)))) (q (q (q (w 0x196c19c83dd0196 0x1b9c2158943069a 0xc7437182df125a 0x1034207830f08fe) (w 0x13d41da84f109a6 0x143436e86ed09c6 0x140437a850b0dca 0x12ac2f5842289eb)) (q (w 0x1e842e184aa9043 0xf744a4492d86ae 0x43c3494945879e 0x3e44a289371293) (w 0x118449686e7081e 0x143436e848b0de2 0x1b8c16f85010dea 0x103a4a7c50b0dca))) (q (q (w 0x175c31285731276 0x1a4a4a8c0d70786 0x219436e89511126 0x84416149518dca) (w 0x165c12582591122 0x35c1e185db0bda 0x43c142818b0d26 0x1b7437586b3043e)) (q (w 0x1b9c20789450432 0xb7c4a7849712a2 0x11f418e84e10dc6 0x1bd427a840d061e) (w 0x142c28086dd0dca 0x13d628486ed0a1a 0xbd61a1894d05e9 0x1032359c3cf0855))))) (q (q (q (q (w 0x13d416c894f8662 0x35c09444f58dd6 0x2556199842a92a7 0x16b24abc1570cb5) (w 0x10c416685f10c5e 0x1f44227835509d6 0x182431085ff0956 0x17542ed86370bda)) (q (w 0x16b616f8461077e 0x113a2eac39705b1 0x182c25545db88c2 0x16b41df83510bae) (w 0x17522d6c46105be 0xc3c24445d7892a 0x16c62d882cc8bdb 0x1b8c16f894b0b59))) (q (q (w 0x126419982f50dee 0x1ba435886e10662 0x1b94376848b08ee 0x196a2d6c6f10dea) (w 0x1b74448826502b2 0x1bac2d685d48be3 0x142427a838d0986 0x1404285850d0dba)) (q (w 0x182e42982b68b5b 0x1bac27a85d70b59 0x16b6277854289eb 0x10322ebc8530dbd) (w 0x31c32d46378632 0x16d4166494b8786 0x256613582b68b6b 0x146a248c1cf0921)))) (q (q (q (w 0x224415b495b8f96 0x183c2ba812a92bb 0x19419e85c78b8e 0x257e15c86de8c1f) (w 0x20a24b0c1130829 0x35c1254963818e 0x25764ae86de92cb 0x259e37685db0de1)) (q (w 0x1f0629087c1056d 0x24da4b4c4f10a85 0x251407c894905be 0x1bd428686dd081e) (w 0x1b9437182df0a02 0x25ae3ed86ed0a16 0xa324b6c2a31121 0x1f6c37142a18542))) (q (q (w 0x1404286895092df 0x1bb428586e505be 0x25464b586e712de 0x1e824b5c2df0671) (w 0x14244a8496f85be 0x25c640e83be92a3 0x20224b9c0f90521 0x194095497584d6)) (q (w 0x25e6032863e92ef 0x10d2055c0ab10ad 0x112427f443582e6 0x10e60b9843889ff) (w 0x72a113c171044d 0x5b40d141cb82de 0x13f622484fc8347 0x11d2251c4470945)))))) (q (q (q (q (q (w 0x111c2534475888a 0x11ce2228472894f 0x22ea03dc07b11c9 0x5cc45a48578892) (w 0x22de0b988b6916b 0x10da45dc4491235 0x1104276443782e6 0xb9616282e489db)) (q (w 0x86a189c2c70625 0x59c0c8421b82d2 0xe4e16483928323 0xb8a0b3c1670325) (w 0x5ac2184193858a 0xb8e22388da82d7 0x1dfa218c07911fd 0x233c3ae477f905e))) (q (q (w 0x22060b78880905f 0x243a446c88d1195 0xf6449f48cb8882 0x15562aa8002919f) (w 0xa2abc5570005 0x153c001454d8a9a 0xe2a880028a9f 0x5da2a8c57b02ed)) (q (w 0x15fc0bb457b8afa 0x5de2c081768afb 0xb322bfc5af0599 0x18cc29842cd8b66) (w 0x14c631685308b03 0x15a22b7c6350add 0x16ac2b145698c4a 0x15ae2d5856a8ac7)))) (q (q (q (w 0x14c22d5c62f0b71 0x18c430b45318c5e 0x1536318854c8b5f 0x15fa2bdc6310af5) (w 0x187c2f9457f8c62 0x153e30f854e8b67 0xa2d8c61f0b61 0x181c2be40038c0e)) (q (w 0xb3630382cc8afb 0x17022dcc5e30b75 0x178c2aa45bb8bc6 0x16d62f185b48aab) (w 0x159a2b2c59d0ac9 0x16742c445678b3a 0x16462ce85908b13 0x422abc59d0aad))) (q (q (w 0x5f4008416d82da 0x5ce0b9801082fb 0x420b7c16f0021 0x5ec008417182e2) (w 0x167635e801082f7 0x422e0c6910021 0x1b5400845e38d96 0x181e36880108be7)) (q (w 0x4230bc6d70021 0x240c540118d9e 0x36006818a8013 0x5aa007c00f0315) (w 0x10e20b5c43b0596 0xecc45d418b8886 0xb8e19982e28873 0x175221dc1691195))))) (q (q (q (q (w 0x16d22eac9510dd6 0x1f4230fc3db07a6 0xc64241462592e2 0x13d42ea84d90c5b) (w 0x11cc260462f92a2 0x23cc25281db02fe 0x3400481708c63 0x18d613582ba8c67)) (q (w 0x72a348c49d11e5 0x7540e546bd80a2 0xae2365c291051a 0x157425746cf8f6e) (w 0x19442646d18572 0x163e2aa858e8dab 0x1b5e28f881d0781 0x1b7a40ec31505e9))) (q (q (w 0x14b412f86f711ce 0xf042ee85990496 0x86411186dd0196 0x15cc3df85209177) (w 0x1a4c32d891307ba 0x1832465c14702b2 0x232c36f87a50f3e 0xdd437884610be2)) (q (w 0x1434376834d06e6 0x140437a850b0dca 0x51c4a386f08c1b 0x244c290869308c2) (w 0x164c2bb85a30c42 0x86412585970b2a 0xed432d84e10196 0x10ac2f883cf07f6)))) (q (q (q (w 0x1b9421a86ed0c1a 0x245428086f50a16 0xe5c20780f90c5e 0x143436e86eb05b2) (w 0x234429686f68aef 0x18bc37786eb065e 0x18fc06b86d48c1b 0xb7c0a081570d26)) (q (w 0x10ac37183cf0812 0x15dc16a860d103a 0x142c28086dd0dca 0xcfa2bbc6ed0a1a) (w 0x4ac349460d8b8e 0x15de28485768c5f 0x150c2a381dd0945 0xdd43cf84ae9197))) (q (q (w 0x214c15c48d1869a 0x9ac3e048db8f3e 0xe144bc833a91cb 0x218c25748ff869a) (w 0x3c0048822921f 0x171c19d491b801a 0x24fe032835b0b8f 0x15224a3c05f0255)) (q (w 0x11ec25749718546 0x210c032835b0676 0x25e62d288630b3e 0x25ee48c81050cf1) (w 0x3e44bec38d081d 0x31c488497f8782 0x260e1cf807a9303 0x182a092c2190249)))))))) (q (q (q (q (q (q (q (w 0x30c1e2460b8f6e 0x1b5e06586d6930b 0x1bac13c827d1235 0x12ac2e18338930f) (w 0x262e24584829313 0x129a4c6c3b30a8d 0x263e241848903ae 0x12aa4c8c0cb0781)) (q (w 0x1bdc43185430916 0x18941df84e50bb2 0x5b2272c46105be 0x99436b49938052) (w 0x1edc14982bc8daf 0xf740638932857b 0xadc456851e9267 0x1edc4cbc621132b))) (q (q (w 0x1b724ccc5dd1036 0x194093499b818a 0x14bc377412785be 0x23424cfc7db133b) (w 0x122c15c85a510c6 0x1bdc2a385430526 0xe244cf83b30a56 0x5640ab86df0f3e)) (q (w 0x1bac16c83dd0cb6 0x234637885770de6 0x1efc12584c90a39 0x31409485730b2a) (w 0x1bb428984610dba 0x5140ab86930cb6 0x1bc42bb86f30712 0x144c2f8899f0856)))) (q (q (q (w 0xe5420780f90a1e 0x15dc37986eb05b2 0x15cc26386229343 0x182a311c9131302) (w 0xe341e085dd1332 0x9ac31180f9081e 0x1a4c36f865b018e 0x24740a2815b02ae)) (q (w 0x1bcc37582d90712 0x268437288d10aee 0x17c1a5460b8856 0xefc07c82db0256) (w 0xc743d4881b0822 0x77415c84a30b3e 0x1bdc2a385430526 0x1b7c3cf86930a56))) (q (q (w 0xe341ba81590282 0x267248ec6f1133e 0x244c07c8411063a 0x31c1e085dd0af2) (w 0x128c16d88a09347 0x150c4cc81dd077e 0x9ac29586f70a8e 0x1a4c0a3807b0dbe)) (q (w 0xe6448e865b1346 0x182c4cf838d0766 0x10ac4d086e511a2 0x15dc37986eb05b2) (w 0x24bc4a688228c17 0x182c37a48d18816 0x92c265851e8c17 0x1efc28886dd0be2))))) (q (q (q (q (w 0x24cc2b986ed0b2a 0x31c0328913024e 0x51c32d869307ba 0xf744ba412782b2) (w 0x200447f44cb8cb6 0xe1431f89770aea 0x1a4c0a084ca91ff 0x150c14984e311fe)) (q (w 0x14ac37b84930a92 0xc3c07c81270dbe 0x1bcc206840f122a 0x18fc47186e30aee) (w 0x24ca093c42b070a 0x51c32d869300ca 0x124c4ce44cb82b2 0x247629586f70a86))) (q (q (w 0x2472499c52b0de5 0x1bac16c81270766 0x25da093c5770de6 0x23fc4a4491d908e) (w 0x1034207830f01f2 0x1b8c09386e5072a 0xb6430588e30856 0x1bda093c6f50dd6)) (q (w 0x2522305c52b11ce 0x23fe07c826b0c46 0x103c47f860b0dbd 0x14ac37b460b879e) (w 0x1b94305865a91ff 0xf9c1d883fb076a 0x1bd437582d9024e 0xb0a093c5770de6)))) (q (q (q (w 0x4344804215842a 0x240627b88ca8c17 0x10424a4c0f9081d 0x2686187897581f2) (w 0x10324d1c4f70a85 0x15824d2c38d061e 0x240c45e82b7099a 0x23a42a386df0526)) (q (w 0x32c29586f709ee 0x1b8c16f89430cb6 0x1b7428186ed07f2 0x158628286e50a0e) (w 0x1222481c31d131d 0x128c18e8411050e 0x13dc2a3854303ba 0x1584471852b0dee))) (q (q (w 0xfe42bb86f3116a 0x49e37582d9024e 0x12c21fcc4970979 0x196a2aec2bb0aba) (w 0x53436f879f0c6a 0x9042a4456182a6 0x263e12084fe8c6b 0xa322b0c1510ac1)) (q (w 0x15224d3c0f90432 0x246a4c7c543131e 0x26a60ec891b8dd6 0x152a4d5c01b05c9) (w 0x1edc2e549ad80d2 0x263a4d8c2b7135f 0x4fc2eb49b382f2 0xc0425d45d7826a)))))) (q (q (q (q (q (w 0xc2425e49b5860a 0x26ac19c49b7897e 0x7c415d49ab8676 0xf0c00b833e9373) (w 0x8bc27642e185c2 0xce2117c51b0a42 0x155a4ddc32b0652 0xcf419c8049002e)) (q (w 0xf0c0508392802f 0x5c2e949bd877e 0xefc1e180a10726 0x2861988324802f) (w 0x1bcc1df838d12a1 0x16c42f0841c937f 0x16c624a862c883b 0xcf419c80490625))) (q (q (w 0x12c419684908093 0x103a248c4610956 0x152424283b3050e 0x178624988af131e) (w 0x1ba423b84910de2 0x226c37b86f50dc2 0xa1c2a4462d8896 0xe544c749c1881e)) (q (w 0x143c44d84851382 0x19c2ab49c18926 0xb742bc85b70256 0x1f4c42285ef019e) (w 0x105c20c80130852 0x44433c86931046 0xc8c07c8105021e 0x1ba4206840f061e)))) (q (q (q (w 0x10424e1c6b10dc2 0x271e08989c58646 0x1efc1df84c70fa1 0x27262f285e71036) (w 0x83c48d84fb131d 0x8e427f420f88d2 0x1fbc10784be9397 0x1bc431f8493115e)) (q (w 0x83e1a6835706b2 0x3e408789530d25 0x17c187833a939b 0x273e08781330822) (w 0x274606180d70d26 0x103c087893b0d25 0x206c4e883c1071a 0x17bc2f285791086))) (q (q (w 0x144436e820f0852 0x14ac37b88650dca 0x83e379852f0dde 0x124c47982d1131d) (w 0x1bac1a683570de2 0x1394271862493a3 0x272421189c3071a 0x219437a85e10de2)) (q (w 0x1b9437682df1136 0x14bc377820f13a2 0x83e379852b0dee 0x139614882ab0395) (w 0x1392312c5790251 0xcc42a1854909ae 0xa3a272c3250816 0x135c14649c38546))))) (q (q (q (q (w 0x142410749c98a8e 0x274e267848493a3 0x26dc279846f1351 0x124c45787ef0a92) (w 0x26a61a683570de2 0x1a4c28689370db9 0xb7c20780f9021e 0x219410789d10dda)) (q (w 0xe9c3e849d58dca 0x206c3df8017077e 0x108c2f285e71086 0xa324ebc2df06ae) (w 0x106c21249d9820a 0x2776082867913b7 0x224428f8539056d 0x18842ee87b70dbe))) (q (q (w 0x53c02e45399036 0x84c4db8097092e 0xd6431f803b0a72 0x1754378805f069a) (w 0xc644b7833f0672 0x208c208850d061e 0x83c1cf86f5138e 0x14b437785d91002)) (q (w 0x20542f386f713ba 0xb7c4ea838d077e 0x219437289d10dda 0x17544d483388077) (w 0xb7c2088907061e 0x124c3ef88ae829f 0x17d42dd80488427 0xd5c4eb816b1376)))) (q (q (q (w 0x102c10986f112ce 0x1ac437086ef029e 0x17642fe88010986 0x1bb416f838d077e) (w 0xa4c151895c829f 0x154286828f0427 0x1edc19b841109ca 0x19c2a544e58bba)) (q (w 0x26ec20b83530a73 0x33c21284290256 0x19e434980131276 0x44c082810f1046) (w 0x53c23b84e501f2 0xe7c35886e10dd2 0x176440085dd0af2 0xe341df88150bce))) (q (q (w 0x1bd401d86ed05be 0x274443289d5041e 0x10dc2f0403b8dca 0x266c32d414f8dd6) (w 0x30c1e683eb0a26 0x1a4c42287d305b6 0x3e4087830f0632 0x83e375840f081a)) (q (w 0x12ac30887fd0851 0xd5c4c7848b09cb 0x1bd437886ed08c2 0xd5c10783950a1e) (w 0x14bc377814f0de2 0xec379852b0dee 0x18243168426841f 0xce440088430bd2))))))) (q (q (q (q (q (q (w 0x208c07283cd05b6 0x143c088830f0dda 0x1bc41ab840f081a 0x16ee37b89c7029e) (w 0xa3c2f0c235044d 0x257623f87df8522 0x10642a5499b8822 0x334213812b00ce)) (q (w 0x3e4082893b0cf2 0x1b744e786931336 0x15e442187fd0a26 0x12ac30986090c22) (w 0x1ac437086e90916 0x271c411801306ae 0x263c379852f0dde 0x39428786ed08c2))) (q (q (w 0x16ec1ce83951046 0xf841ef83e30cb6 0x53c378820f079e 0x14bc37b86ef138e) (w 0xec37a86f30a56 0x83e1428548829f 0xee01d850b029d 0x53e183830b0fdd)) (q (w 0xe82081c103051d 0x18dc2a5c411016e 0x252a2ddc2d50632 0xefa4a5c3cf0802) (w 0x236c36f499b871a 0x255c429895891b7 0x15862b086df11b6 0x32c15d87b10785)))) (q (q (q (w 0x1004430865b03e2 0xcdc1bf842b128a 0x1bd42f886dd0aee 0xec37386f30a1a) (w 0x35c1ee86d490a7 0x56c349865b0c7e 0x214c36f814702b2 0x1b7428486ed05be)) (q (w 0x1bcc37286f50a1a 0xec37386f70a56 0xd4424784aa8dab 0x123c30f89be891f) (w 0x11844b3816b0bea 0x218c28486ed05be 0x167c2d2881b0f4e 0x1bd437086e90ac2))) (q (q (w 0x1bcc29686ef0dca 0xec37386f70a56 0x1bb2247c6d50de2 0x212416f85618a12) (w 0x18fc063806506b6 0x5640ad86930cb6 0x1b54378848f028e 0xcdc372852b0de6)) (q (w 0x123e37b803b0dce 0x10ac1bf8379024d 0x142c49986f686f3 0x12644ce448f891e) (w 0xb54379848f131e 0x17d601d86e7024e 0xa3434980f912ed 0x196c27f82390282))))) (q (q (q (q (w 0xaec149826b0a8e 0x184c3db85790572 0x1bd436f879f095e 0x18fc247803b0dce) (w 0x13fc23f89288dab 0xa8c1c68547081a 0x14bc37786d50996 0x1bc41a683810c7e)) (q (w 0x1bd437983790856 0x1b9c247898f0916 0x214e2fa82d10076 0x2dc46dc3250821) (w 0x24ce48a83a10016 0x2516063897f0c45 0x51431f835b0da9 0x9ac4cc89450d26))) (q (q (w 0x123c4c7848b0dbe 0x17d4200865b05a2 0x214c1e7803b0dce 0x1032429c6f30dea) (w 0x13fc1c6892908fe 0xa8c31f85470996 0x124c378885302b6 0x123c19b898f1266)) (q (w 0xb3c37a803b0dce 0x214e37285f505a2 0x13fc0c0823d0429 0x1bbc151849b0a8e) (w 0x263c24586d50a5e 0x1bc41a682d10de6 0xfb4215838106f2 0x1b9c2fa848f10a6)))) (q (q (q (w 0x3240c842158076 0x114c2c481f70196 0x1e9c2fb82bb0786 0x18840b587b71036) (w 0x9ac29087d70c56 0xf7437886ed08c2 0x64645682b68193 0x114e1c684d71175)) (q (w 0x17d620889270521 0x3e42fa45f7821e 0x114c2fb86931302 0x196c3778915071a) (w 0xfb4200814f0dca 0x123c19b8379079e 0x1b9c10a8577059e 0x32436f43798076))) (q (q (w 0x3260a081470cb6 0x196c30481590f49 0x212419e80c71086 0xb7c064869300ca) (w 0xcdc23b85090dda 0xde437884c30dea 0x15dc1c0863f069a 0x32601d86e7042a)) (q (w 0x17dc32d83dd08a5 0xb3c48a86ef0282 0x14342f844538aee 0x114c34989790576) (w 0xe3426586df0f3e 0x18fc06486ef122a 0x1bd419b842b0702 0x1b9c10a8577059e)))))) (q (q (q (q (q (w 0x3261bc86f10076 0x854064850b0dc9 0x147c3ee84ae8193 0x168c2d287bf10c6) (w 0x1e7c1ad826b0576 0x5140a3863f0dbe 0x14840ad893c88a7 0x206c03286210c7e)) (q (w 0x118416f894b109a 0xf3c2298693018e 0x1bd424783790de2 0x100432d83ed0dca) (w 0x1b9c10a85770192 0xee10a85610076 0x2612064c06710e5 0x7c44af4215871a))) (q (q (w 0x246c23589b71242 0xa4c18c81d505b2 0x120c24284f709f2 0x1bac24988af0a92) (w 0x1242df883486f3 0x1bc423587ee8093 0x150a229c34d06ae 0xecc457448f893a)) (q (w 0xd5c22986f105b2 0x25ac37244538dd6 0xde42cf85051086 0x132e01d85030dda) (w 0xae402f811b0119 0x19e431f879f0266 0x4d409e80c30dbe 0x196c1e28427027e)))) (q (q (q (w 0x1edc2b188150bd2 0x172c2e2880107b2 0x132c378896f108a 0x114c208830f071a) (w 0x1bb416f8907081e 0x1414372803b0a06 0xec281889b021e 0x14ac29786f70dde)) (q (w 0x46e37386f30d26 0x33e1c880cf0789 0x14e21c8c4950905 0xcfc1c78353069e) (w 0xb8406783bf0672 0xfa416c42e185be 0xff416c438f87e6 0x254a229c40507d3))) (q (q (w 0x26b2265c38d1292 0xb8419f83d100ce 0xd3c1a982df019e 0xb8624a84ba819f) (w 0xce229cc54b0819 0xb7c4a085c9019e 0x152e18c8930819f 0x158624d82ab0a91)) (q (w 0x17a627c82a70a8d 0x33a2fac5030075 0xde424185a7061e 0x1ac437086e90926) (w 0x233c36e40cf8076 0x9d614082750cb6 0xe1c156805d012d 0x148c23881b50a8e))))) (q (q (q (q (w 0x24ec4be83c486f3 0x172c2e28579102a 0x13dc29c830f12de 0x196c01f83790a52) (w 0x17c03283d90c7e 0x1b7406b88491052 0xcdc28389c70a96 0x1bc41ab82750246)) (q (w 0xb7c379889b019e 0x246c37285f50dda 0x1b9c37785610bd2 0x89a13ac6f70076) (w 0xde6145828f016a 0x14bc01d850504e9 0x9d608d86f30a56 0x196c202854b07d1))) (q (q (w 0x33c378835712c6 0x17d4376889b05be 0xec37986eb0dca 0x9d401d8505079e) (w 0x14ac29786f70dde 0x33e37986e70236 0xce4168830f0a71 0x1b942dd82df024e)) (q (w 0x43c48986928237 0xf141c6840f01f2 0x196c2bc88150196 0xb7c4a185cb0b8a) (w 0x141c37686dd0236 0x1bbc19b86e50a06 0x1bcc215834d0a5e 0xec28280cf0076)))) (q (q (q (w 0xfbc2dd899c8237 0x1bac067811b11ee 0x262a067c6f30076 0xb54093411b861e) (w 0x2ec170412785a2 0xb860ee854684eb 0x4a21c3c5090869 0x14b437743e9818a)) (q (w 0x17d6087828e88e3 0x33a2fbc49f0a89 0x14e201dc03b0a02 0xbd2067c90305aa) (w 0x1f6a358c3430606 0x1ec31746d58762 0xc5429c46e980be 0x10141fe82d90f4b))) (q (q (w 0xc1c36a840687fb 0x14bc377831d0d62 0x1bac281850507fa 0xc1e379803b0dc6) (w 0x105407c860b0c5d 0xb6c02f83bf071a 0xff61a18347129a 0x1016038806d1045)) (q (w 0x1f6a203c49b0a89 0xf644c8460b8766 0x1ac648082d88c5f 0xb6236ac2d50f49) (w 0xc7406747a59346 0x1f5e07c86e8819f 0xc7417a82d10a71 0x21262f584ae8fbb))))))))) (q (q (q (q (q (q (q (q (w 0xb0c0f8884d884e 0x151a429c9870546 0xb6420884f7050e 0xdc43cf884c90e7) (w 0x1bc4067885310e6 0x12240eb848b0a0a 0xc742418333069a 0x1bac45a803b0dc6)) (q (w 0x1edc4bd8410819f 0x261c36f84270bde 0x1bdc305852904b2 0xdbc24984b305b2) (w 0x1f741a68333019e 0xc74241848903ae 0x1414281803b0dc6 0x1b9c18386eb116a))) (q (q (w 0x64a067c6f3133a 0x7e1e083bf003e 0xc1e16c8499131d 0x12243cfc04d068d) (w 0xc5c1c847dd8642 0x10441ce87d68723 0x208a3ebc31d0fb6 0xc743ee894d1172)) (q (w 0x213605b88d08fbb 0x214e18e87db0822 0x2dc1df86e90fc1 0x1f6c208838d01f2) (w 0x1f2c21247e1863a 0x21ce4ce86f28f97 0x22b60f981f70ab1 0x157c30848bb8576)))) (q (q (q (w 0x120c1a6848b0956 0x1bc4230831d0fba 0x1bac21b803b0dc6 0x1bda3eec50f0dda) (w 0x1b9c3ee852b1382 0x1f7606786f50de6 0x63e232818f08a1 0x2672232c2a30515)) (q (w 0x4b23eec6f30fba 0x55444848cf81ae 0x21943f086e491a3 0x1bbc37380cf0fba) (w 0xec37186f30a5e 0x179440d85ef0af2 0x108c1a688529203 0x219401d86e31202))) (q (q (w 0x1bbc37380cf0fba 0x26fa067c6f30a5e 0x20841a6834305b6 0x206c3df87d10a6a) (w 0xc7423085e50bce 0x18fc1cf84048fbb 0xd341b18415068e 0xc743ee842313ba)) (q (w 0x1bc4261803b0dc6 0x44437447dd8dda 0xc841a346e981f2 0xd2417484051046) (w 0x1052190c40506e2 0x1ed2480c39f0222 0xc8420282d9062e 0xcc425d43218dd6))))) (q (q (q (q (w 0x1ed61b48896880b 0xb6236fc7f50dbd 0x1fd6249814f02f2 0xa4244bc1b30981) (w 0x1f743774903844a 0xe442ea47dd8a5a 0x1b8c238895109b2 0x1bd437b87dd0076)) (q (w 0x142c372850110ca 0xdbc48443918a12 0xec37183910bab 0x1b9437a86f70fba) (w 0x140428588650a12 0x1b7a483c6e7019e 0x1a4c32d813f0bae 0x130406b80cb03e2))) (q (q (w 0x241c16d83050786 0x1b7421285e51036 0xec371839106de 0x219437a86f70fba) (w 0x142428586e50a02 0x11c437380cf0a1a 0x13d446943058dee 0x234432d439192a2)) (q (w 0x148227ac6dd04ca 0xd8c31f84f50f96 0x118428588650a1a 0x1bd428486ed0de2) (w 0x25b429044f58a02 0x122c2f385490f7e 0x118427a88210846 0x1424376850d0de2)))) (q (q (q (w 0x140437a850b10ca 0xe444da85d48847 0xa1420743918926 0x151c2eac4e109eb) (w 0x20722ebc4f1072e 0xda62eb82d906d2 0xa3c26987ed0395 0xc7c10989cd051a)) (q (w 0x206c1b4836f07fa 0x17bc2f287b70af2 0x143436e86eb084a 0x1bd428588650dca) (w 0x108c1c884350a02 0xc14284803b0dc6 0x186a067c6e7019e 0xf5c21443058b6a))) (q (q (w 0x17c16d886e8723 0x1ff409683c30852 0x188431485791036 0x206c3f043fd8c56) (w 0x10a42f785e50af2 0x1b8c429834d0dce 0xc7423844238076 0xec37186f70822)) (q (w 0x1bdc20d8679020a 0x10a2238c0cf0dce 0x12744c7463f92b6 0x140c432467985aa) (w 0x143c37286e70846 0x1b8a36fc6f3133a 0x1f76379803b133e 0x17bc1a585790dd1)))))) (q (q (q (q (q (w 0x104437284290792 0x214c18e8423069a 0x1f7401d86e30dce 0x1f5a1e4c6f3133a) (w 0xbdc1c5862d0ae2 0x235416c83210a0a 0x124c14385470c16 0x10442448483016e)) (q (w 0x1bac3ed831d0a96 0x11c401d86e30a66 0x108436f889b0dda 0x33c1e483a90dce) (w 0x128a067c6f3133a 0x142c067432185aa 0x201c426840c8717 0x142406743c9862a))) (q (q (w 0xf2619983c88843 0x104418f81cb0521 0x1b8c2ea84dd109a 0x150c2a381dd0076) (w 0x120c1b783688907 0x151c0ee83c90946 0xec37186eb0a86 0x11c40678423086a)) (q (w 0xda6210838b0dca 0x11921e4c0d707f9 0x147c12c88911102 0x103c08786930792) (w 0x134426986dd109e 0xec37186e70a1a 0x138c1c586e50846 0x33c1b484ef0dea)))) (q (q (q (w 0x17ac258436988e2 0xff61b187e30793 0x2192210c2e90691 0x33c1c583690a02) (w 0x1f9414640cf8dce 0xe3440a83c486d3 0x35c46784150ae6 0x17c349892f0dca)) (q (w 0x1ec41182db05ce 0x25341a183470dba 0x1bbc18e850d1202 0x1b8c09383f50a5a) (w 0x15dc37b86eb0076 0x1ee06788ff0de6 0x49c1fa885310e5 0xec37180cf0dd6))) (q (q (w 0x147c10988be8687 0x15cc3d487bf0b3e 0x103c4c186928427 0x32c10986e9025a) (w 0xf3c28686dd0be2 0xffc1f686e50dea 0xd2402f84010cb6 0x10ac1a185770606)) (q (w 0x33c09383f500f6 0xee375803b0dc6 0x151a03dc0c5122d 0x2e41d040cf89e6) (w 0xd8c42487e2824f 0xb4059816c8427 0x14b418e87088687 0x108e0e1828e8717))))) (q (q (q (q (w 0xa42238c26b0e1d 0x102c1a54483838a 0x15de11a82908ae3 0x342d445d5851e) (w 0x19022f8c705001e 0x414147462d86b2 0x1b9e10481e88dbf 0x5722f8c0090be1)) (q (w 0x6c40f446e99246 0x1bb603781ec8dd7 0xa3a377c20b03d5 0x68c0f747d7838a) (w 0x1f860e387dd9192 0x7ba3f6c2350a8d 0x2dc20648218062 0xec420748238822))) (q (q (w 0x10d427085149093 0x214e10f828a909b 0x42c432c1070b51 0x122c187883c90df) (w 0xc16182822e90e7 0x41415689c9081d 0x17c638285f09103 0x209a448c2250519)) (q (w 0x1c3a468c5030a1e 0x22ce1f183d91166 0x68a469c07703d9 0x6c40d1445b88b6) (w 0x241e0cc81e891ff 0x242614780b50515 0x1b743fc80730c59 0x13441d984fe8c5b)))) (q (q (q (w 0x244e11c82268ff3 0x217248bc48b095d 0xac2490c17f03fe 0xaea493c1d9046a) (w 0x2c40b8480d901a 0x24ee0e187de9263 0x24f60b7816d03dd 0x1222406c25f1019)) (q (w 0x7742534943863a 0x25260ed84a2928b 0x103a46cc2e911b1 0x103a4a5c2d9072e) (w 0x12842a44951931a 0x256623584ba92af 0x256e24283310911 0x12c24afc35b0c1d))) (q (q (w 0x71401d496786b6 0x13961ab84e492d7 0x25ba4b6c0d70781 0x1a9434d86971362) (w 0xcea4bcc69d0d52 0xb7c19f497b86ae 0xa3a4bec7470f06 0x25164ad8485128a)) (q (w 0x25fe32882070e49 0x1de400680090be5 0x8040fd80089303 0x8040fd89809307) (w 0x8040fd8632930b 0x240b781e89317 0x34004816d001a 0x26460878290931b))))))) (q (q (q (q (q (q (w 0x7ac0f4804b1325 0x26760e1816e9327 0x26324cfc9091325 0x267c147498d801e) (w 0x17024d1c1bb133f 0x3c3518009001a 0x3c35d49a98d46 0x6ec0e18009135b)) (q (w 0x344d649b18e3a 0x12924d6c71d0012 0x129625e84c10666 0x4ca4dac07f118d) (w 0x5f24dbc0db020e 0x147a4ddc07900fe 0xf5c38b47cb8f96 0x12140ee828a937f))) (q (q (w 0x27060e088b704a2 0x273638f82df0e2d 0xa2a4e7c5090a16 0x6bc0f449d18476) (w 0xaac1bc41b38366 0xb86170854293ab 0x127c49049d78872 0x277624d84849243)) (q (w 0x231c14749df837a 0x7c448349e18376 0x8ce11989d093c7 0x1d1a27ec54909f9) (w 0x7ba4e8c35906c6 0x2ec26049e5833a 0x27a61b187cc93cf 0x3ac4f5c07f0265)))) (q (q (q (w 0x27be1ce840e93db 0x70c08789ed02de 0x27ce19888f493e3 0x12224fac2a70515) (w 0xb430149f7838a 0x2136284884c93f3 0x27ee284818b08b9 0x242427081c5070d)) (q (w 0x7b205bc891016e 0x65c37643878342 0x65c03781e68ddb 0xe0416c48918406) (w 0xb40f6437b86f6 0x7fc4d449fd804e 0x1c42e049a9840a 0xd5c213406d80da))) (q (q (w 0x27fe23084ac80e3 0x1ade1df86b70671 0xb0a36fc2ad0dbd 0x18d44574a018546) (w 0x115c0f446358926 0x13e415385449407 0x281e29786aa940b 0x1a4a44bc46d112d)) (q (w 0x2ec21546939352 0x282624985449353 0xb62259c4b30a85 0x7c43dc4a0b8706) (w 0x2836082840e8f73 0xd1a36bc3dd0dad 0x144c3324347863a 0xf7432e4a0f8cba))))) (q (q (q (q (w 0xc2423a4a118e1e 0xf5c1ee866688eb 0x19cc1ec876a8ccf 0xf8c33246678cce) (w 0xb541c44a138e9e 0x284c3ae4a1585a2 0x13c0f746678cce 0x1d941ec866c9427)) (q (w 0x19c41ec8768942f 0x13602681e89433 0x141c28989bf0e4d 0x13602681ec937f) (w 0x7b250dc5090d55 0x12920d8c1b50362 0x1e442c4a1d88da 0xa3c0e18930943f))) (q (q (w 0x7144944a21851a 0x36c06f85a89447 0x22d622188b481b7 0x10da45bc443116d) (w 0x76c17144378886 0x116e018845a85c7 0x1b2468c51111a1 0x38406d406d80ea)) (q (w 0x36e007863280eb 0x24821b7c36f12b1 0x61c4e04633830e 0x25661ec89629243) (w 0x20724b1c17f1439 0x89405b481d859e 0x896005893a816f 0x272a49dc1d70945)))) (q (q (q (w 0x142438349c189a6 0x1d341ac86549397 0x18ec1ac867e943b 0x19fe13682c28c77) (w 0x111c25e4a25931a 0xb7c3c44a27888a 0x1444c94a298e9a 0x28b603f81709457)) (q (w 0xb4416a83890855 0x20604088d8945f 0x28c607380e91279 0x28ce325835b0e7d) (w 0x129a442c0831109 0x1e6251ac48512b6 0x1e3a51bc78508c2 0x24f251cc78108c2))) (q (q (w 0x260c0068a3b801e 0x185a51ec1fb0402 0x1dec004800d001e 0x245e4318916947f) (w 0x267a202c32f0809 0x6f40f44a41838a 0xddc1b9815e9487 0xcd619a805c86ef)) (q (w 0x2632522c077012d 0xa32523c29f053a 0x84446b46bd8d7a 0x292624f854891af) (w 0x5ca525c1c50909 0x110c004800d001e 0x293e10e80da949b 0x1d22528c00f02d9)))))) (q (q (q (q (q (w 0xb0a529c65106b6 0x78614e885f03c2 0xb0a2cdc57d0b35 0x1bfa52ac27d0402) (w 0x118428e4a579422 0x3f407d855694b3 0x2976082841094b7 0xa4414782a9149d)) (q (w 0x298603781ee94bf 0x16da531c2230515 0x13f42a24a65915a 0x299c19084fe94cf) (w 0x229430143218a8e 0xc840ed8a6694d3 0x28d40ed848494d7 0x29be1b984c094db))) (q (q (w 0x264a538c201120d 0xb7c34d4a738222 0x5e16f801694eb 0x29c250dc52b1435) (w 0x6cc5264a71838a 0xa9c1464a778466 0x34004801094f3 0x242253dc773001e)) (q (w 0x240b74a7d8376 0x65c0f44a7f801e 0xa8c420803a9503 0x2a164c9803a9507) (w 0x5b40b786e7130d 0x127c006800f0012 0x2a0c13e8279088e 0x261e15185448dcf)))) (q (q (q (w 0x246c1048a271319 0x246e541827d04f2 0x2a0c25e85270bed 0x1b9c48d82af041a) (w 0x149e05c840e841b 0x17de06b80c50cc9 0x17dc32e80c70dfd 0x246e00789808dcf)) (q (w 0x11424c0c0d70499 0x2772262c51d098a 0xb7c30641c18382 0x2a0e12f82b693bb) (w 0x1bba2c8c5910c39 0xb7c19e46ef80e6 0x2a26464803a950f 0x1b7a545c19703d9))) (q (q (w 0x7744cf4a8d838a 0x7f410186c4951f 0x24e61f089389523 0x14f628e853d0959) (w 0x2302549c077068d 0x1ac42c4a95873e 0x2a5e03e81ea90b3 0x25ea54cc31d1045)) (q (w 0x1ed44a64a9b861e 0x2a7e2cc8248953b 0x2a8610281ff0d89 0x2a8e24a8317090d) (w 0x2a9624a8319090d 0x259a553c42d113d 0x634127496783f2 0x2aae13d86c49553))))) (q (q (q (q (w 0x2072556c05f03d9 0x6340f34aaf86ce 0x2092559c05f1563 0x33c3624ab58a02) (w 0x237e46f84ae956f 0x299255cc5a510c6 0xa447f4a6586ba 0x2aee1fa842a91ff)) (q (w 0x151a55ec363095d 0x138c52c4abf89de 0x21d63df88749583 0x151a561c4f70f69) (w 0x1b9c34e4ac589e2 0x12240288410958f 0x2b2e295875a9593 0xf962bf85df07c9))) (q (q (w 0x177e0e981db090d 0x1d5a1bec37d1415 0xeac2764a0b8a5a 0x13021d5c51d0a42) (w 0x248c21543838706 0x2b3e02785de959b 0x2b463c7852d0f39 0x19ea569c261056d)) (q (w 0x163c10d4ad584c2 0x1c4429687088b1f 0x2b66296872095af 0x17c256dc8cf0df1) (w 0x129256ec2a50552 0x70c0814adf8376 0x2b8602f87f08207 0x109c1eb83590e95)))) (q (q (q (w 0x278401d4ae3884a 0x269e4d3824a95cb 0xac2573c52b0e19 0x2ba6146829103aa) (w 0x3fe2a7856d01fd 0x1d922a7c52b0f31 0x20c0f6456d8a5a 0xb1416483c495d7)) (q (w 0x6340f6803a95db 0x163a577c1f100be 0x13022c7c1690146 0x20c1c34af188da) (w 0x2bce0f4803a870f 0x7d612e81f50575 0x2bd606b881f12a5 0x232214dc59b0535))) (q (q (w 0x224401d459b80fa 0x2be6539803a95ef 0x2bee296852b0f19 0x298257ec96b051d) (w 0x2bfe01d8a61838a 0xa42580c2030dd9 0xd4c4144b0392d6 0x7ba16ec2dd07aa)) (q (w 0x86455443538106 0x2322554c29103d2 0xf5c3294b058106 0xe42571cae3084a) (w 0xe4231dc68b0c76 0x18ec20d879d143a 0xd5c327463b95c6 0x25ca327c9d10c8e)))))))) (q (q (q (q (q (q (q (w 0x14ac2f94973838a 0x5b2571c805143b 0x14b43884b078386 0x1e6c29787909613) (w 0x153e2a7879c9617 0x2c3612f80cb1179 0x2c3e0dd81fd03d5 0x11c644784710cb9)) (q (w 0x223e44788eb0cbd 0xeec37380cb0cad 0x29fe0068a7e91d7 0x2c4601f828101ed) (w 0x1d22589c22d0b1d 0xa2a58ac7450a5e 0x1de448d46bd8d7a 0x292258bc52f1237))) (q (q (w 0x9843204a498556 0x243c2ba4b198ca6 0x2c6e23784c0921f 0x154050c47f0141) (w 0x2c7e2978792963b 0x24d2590c52f0ee5 0x3022f5c0710bd6 0x1c2054c0a9076e)) (q (w 0x2aa060c3570792 0x105c2db40ab876e 0x1eac48c43c98832 0x110421e851a9647) (w 0x345278a788883 0x44c08886c0964b 0x2c9e20d86888d83 0x5e421881b002d)))) (q (q (q (w 0x2ca63cb852d0f15 0x1a2a595c2a50d89 0x9843a5468b95aa 0x3c3034ad58dfa) (w 0x93a596c00d0012 0x14bc3ab4b2f8432 0x1aba599c75b1663 0x24fa59ac6a70a5a)) (q (w 0xc8c01b4b37861e 0x2cb63ba8b2c9673 0x1192503ca070d4d 0x118438f4b3b94fe) (w 0x19d41ec875e967b 0x2c2e57d8b0a967f 0x28341468951024d 0xd643284127820a))) (q (q (w 0x14ac3c949518e92 0xcc42084b418f2e 0x340048a509687 0x13f4157840694a3) (w 0x1d0a157c2af0936 0x271c585440788c2 0x271e295875e89fb 0xcd250bca170ead)) (q (w 0x90c05441df83be 0xcd612288ea8153 0x9d2157c185055d 0x289c42e427585ae) (w 0x21761d88a2e85af 0xc12093c2ad024d 0x13c446543058882 0x78613681e08883))))) (q (q (q (q (w 0x1042475c3590675 0x111c06d4a2f809e 0x217e42f84850516 0x103c1d082d511b5) (w 0x2d160b8829091b7 0x2cea5a3c1d714fd 0x29d43524b3b81b6 0x10ac3058a1494eb)) (q (w 0x182e2a3885709fe 0x252636a894912e1 0xa2a5a4c801150d 0xa7451f425184a2) (w 0xa7448d4b4b853e 0x2bb43964b4d853e 0x2d460ee8a34969f 0x2d4e3ab83dd0cd9))) (q (q (w 0x1f164ff87c50fa1 0x20da5aac2010075 0x2c2c01d8b57832a 0x8840b84b5996aa) (w 0x2d76071825696b7 0x217a5afc06f02bd 0xb0c0fd885f838a 0xb045204b619136)) (q (w 0x2c2c01d8b5916c2 0x71451a4b598a22 0x144444d8b0b053e 0x2c2a5accb590076) (w 0xb5c513898d092e 0xec420820904da 0x9b62888b5911ae 0x289c5238b571615)))) (q (q (q (w 0x9b415f8b590076 0x1db41eb875e84db 0x9b6286826c857f 0x1e7216bc52b0f2d) (w 0x253c2a447978a56 0x2bc46a89491266 0x29e40f084fb04ae 0x8045358547149e)) (q (w 0xa8c41c82c103f6 0x9420f0c26d0076 0x19fc1388a67168e 0xa8c41c81e11402) (w 0x8045ab41e184da 0x9c615182af10be 0x226c138851303c1 0x28920f0c26d0076))) (q (q (w 0x9c646b82090c66 0xec138850d03c1 0x78613682a31072 0x1d9a136c31d12e9) (w 0x9c63ca875907ae 0x1320f0c51103c1 0x5bc51a42af832a 0x1aec13586588583)) (q (w 0x217e27e8a1c8cff 0x2c2a27ec4fd15c5 0x8840888291038a 0x13f6286803b09fa) (w 0x235e14782ab1649 0x25261488a791361 0x6fe46b81bf1649 0x235e173880705b1)))))) (q (q (q (q (q (w 0xa3c146822102dd 0x245e48b8486943b 0x1e2a512cb210ef1 0x111c0df4a278a5e) (w 0x70c5348485032a 0x284e5098410948f 0x291c51281bf032a 0x70c14882231136)) (q (w 0x29ae286878494d3 0x13f2482c1c71209 0x29a6089803b14d2 0x2c860e282210521) (w 0x2c960b8816f0521 0x2d66390852f0e49 0x2d86336852f0ce1 0x1f025b1c0b31181))) (q (q (w 0x8845b1825704b2 0x29fc0ca8b5907ae 0xaac2868b33144a 0x28741488a790526) (w 0x21123e0c2211642 0xd5c16f84e50236 0x2d9623087c08237 0x2c843c0852f14d5)) (q (w 0x784592851316ca 0x29ae534803b09fa 0x46c244831d0d81 0x17cc2978011038a) (w 0x5cc3fb83d70a1a 0x4442f1851308c2 0x46e01d8a6914d6 0x226c3c98a47144d)))) (q (q (q (w 0x178e0e182910446 0x291e3c5850d163d 0x13f42f186071642 0x181a27ec11b0076) (w 0x13f408985e38222 0x1e4076411b8236 0x14bc191878e81db 0x13f628687990822)) (q (w 0x1e3c297850d0f31 0x13f430b86f51642 0xe7c20744fd8236 0x41c08586168deb) (w 0x29ae089861694d3 0x46e27e811b0222 0x2d1227ec0550f3d 0x95a3cfcb21038a))) (q (q (w 0x1a4416c40dd81ba 0xabe10282ae8d23 0x2c7e102819503d1 0x28725a2c0550821) (w 0x2d1414744238846 0x81458d4a1d943a 0x1ed258dc2d90f6a 0x8e43f64b65872a)) (q (w 0x22bc31a87f88fdb 0x27364e687148c6b 0x1e7a565cacb0ebd 0x226c585803b120a) (w 0x1e14297878096cf 0x2dae15781be96d3 0x1ed422f82050981 0xc943e08399001e))))) (q (q (q (q (w 0x104433c8b6b164a 0x289421182a7081e 0x2d9c289863303c2 0x103a3e0c11b0076) (w 0x46c5b387c10c6a 0x11bc020830c8c6b 0x18d628686348083 0x1f06394841b0cf9)) (q (w 0x18d444e811115c5 0x5ba571cb0b1136 0x4244ec8a9113a 0x2274592c5f30a5e) (w 0x226c31a81110226 0x18d6286811b15c6 0x10aa44ec30f0c19 0x8ec12b4ae386da))) (q (q (w 0x2dae24c854296cf 0xad25b6c1c30521 0x1edc30486210a7a 0x232a15ac6010f4e) (w 0x44c208453d91aa 0x2dc618d840c96df 0x2dce16a83310a71 0x111622284470975)) (q (w 0x104218dc31b16dd 0x2302497c31f125e 0x2dc448a4b75873a 0x2dde191840c96e3) (w 0x18da5bcc3c7129d 0x12125bdc8f5078e 0xc5447a4b7d92d6 0x2e0618f8b6e96ff)))) (q (q (q (w 0x23d218bc31711e9 0xc5c17688f3092a 0x7a2176c8e307da 0xfb4183431783e2) (w 0xcd619a8ac69707 0x2b1e1b3844107e9 0xe6c31b4b8586e6 0xf9c409830711ea)) (q (w 0x2e264f88290970f 0x2e2e16a83971229 0xb060b9817b0581 0x1c2a01ac5690069) (w 0x259e37e864112ce 0x2e36083810b0c0d 0x1ac25c7c1c30fb9 0x16c3ec4b9186da))) (q (q (w 0x1be202cc11f00b2 0x19432a405b911e 0x1f66104803a823f 0x2e4e54180c50f59) (w 0x200e1ac880312ed 0xea408c8110251 0x81401d4b958416 0x2e662ed86a4972f)) (q (w 0x36a5cdc4710575 0xda25cec21f0376 0x2e7414643698206 0x8145454b9d851e) (w 0x4040b7828a973f 0x40608183690fca 0xadc0f88293133d 0x1940fc88548207))))))) (q (q (q (q (q (q (w 0x11e623c89fe86d3 0x1902081c1030575 0x215634a870b12be 0x267c10f820101b5) (w 0xa8c41c81c508ca 0x2e8e4cf803a9743 0x2aca53bca770075 0xaec096824d03e2)) (q (w 0x2ace3db85790b32 0x94c0b8802703dd 0x9c4f24ba58442 0x2ea60f5803a974f) (w 0xcd637383350d29 0xf125d5c1ff0075 0x8c1864817902e 0xa40d1430d8056))) (q (q (w 0x9e44c64bad83d6 0x23fc0f5427984fa 0x19409648ff83d2 0x2ec60fc87f0975f) (w 0x210c19e4bb380ca 0x7e4328433d8b3e 0x2ae655c82ba976b 0x1e6a52fc10514bd)) (q (w 0xa4c245853f0a92 0x2ede2dd8b0a8a7f 0x2322515c00b1455 0x2eee01d8bb9838a) (w 0x1efc2cf819111f5 0x64613585730f52 0x23d41f783311365 0x167c4ca4bbd8ef2)))) (q (q (q (w 0x26562b987a90f7e 0x1da24cbc59f132d 0x22742064bbf8856 0xd341ab8bbe913b) (w 0x1de41f78b82977f 0x164410d4b8387ce 0xbf4117459189da 0x14c441a422f8b6e)) (q (w 0x1c940f88ae09783 0x172c2b1808e95c3 0x2f0e0878410811f 0xf025e2c19d0c05) (w 0x1f40b84bc79036 0x2bc1484bc986a6 0x44c5094bcb8442 0x7a456781ee9427))) (q (q (w 0x2b3e0e18253149e 0x8840b8825506a5 0x2f3e0e287dc979b 0x70c46489e10019) (w 0x170e2e1833a97a3 0x2f0c49983310979 0x142438f4bd388da 0x121424b894497ab)) (q (w 0x2f5e11d8546928b 0xea5ecc5e90d89 0x27f40994bdb810a 0x340048a3a97bb) (w 0x28ee47f803a801b 0xde25efc1b30075 0x2eb40f44be18466 0x2146428803a975b))))) (q (q (q (q (w 0x14a25f1c83f0075 0x236244bc46d112e 0xcd4094430d861a 0x2f9e0f7803a97cb) (w 0x213627088b71099 0xea02dc47100b5 0x124c48a4be98c06 0x20f401d4beb893a)) (q (w 0x247648e833a97db 0x103c18780f90b8d 0x269419f45c7881a 0x15d440a8801078a) (w 0x2fbe46780d70ae6 0xc3c5f8c0f90c19 0x14a25f9c40d081e 0x14a227cc4f917ae))) (q (q (w 0x2c5c53d44b38966 0xdbe1b787a4962f 0x225ebc4b51475 0x13dc44b84450bd2) (w 0xe641dc4bf5893e 0x2fd458b823f02fa 0xc7c27b8547112e 0x124c28082f505b2)) (q (w 0x141440e836f093e 0x2e5c00742f5888a 0x1404222892f164a 0x13e4260849f0926) (w 0xdbc17a846b061a 0x11142818505103a 0x1da4297876485eb 0xdbe2248ac2861b)))) (q (q (q (w 0xf645b08281162d 0xadc2d387fd0852 0xc3412c8b591666 0xd3417085010a0a) (w 0x8ec14988af06e6 0xbd41b785470966 0xc360ff89a285eb 0x1b8a1b7cbeb0a85)) (q (w 0xbd445a88a9038a 0xee42808b148773 0x314406446b85ea 0x13e61438410893f) (w 0x40a371c2030075 0xac301480d838a 0x268e0fc82b8912f 0xf02561cad50e29))) (q (q (w 0x12ba063c3dd018e 0xaac4ab4b1783f2 0x41c293829092af 0x2c9603c807f0fee) (w 0x2fd60438a9103d1 0x10545fbc31d1665 0x1c00580b917ea 0x3e41478291046a)) (q (w 0x167c3d4869d0256 0x2fd602f87170572 0x2ad24d7c9af0675 0x203401d4bf98a1a) (w 0x280e25c8a0297f7 0x1b125fec31d0829 0x7a4483845707f2 0x7821fcc1c51542)))))) (q (q (q (q (q (w 0x1ef40954bff8a0e 0xaa61548b2a8f7b 0x267a595c4690981 0x30060dd829f03f6) (w 0x1b12179c02b05e5 0x1d7a14fc29d053e 0x207c1f44c038a5a 0x199437f869d066a)) (q (w 0x301e0cc81ec980b 0x2902604c7a912ed 0x24f20eec1dd03b6 0x2e41134c0b9516) (w 0x303e1b18426981b 0x50c3a789e90c91 0x9dc5554c11828e 0xadc115855284ef))) (q (q (w 0x10ec28e862b0f6e 0x11422a9c1f703e6 0x16943d3886308f2 0x11842a982bb0b3e) (w 0x1d4404f85010eba 0x151a23cc75b0d86 0x1d5a47ec46111fa 0x27fa23cc75508f2)) (q (w 0x218c2a98451154e 0x167c2d284610f4e 0x11e40e2810310fa 0x1d54124824d013e) (w 0x21f204fc7510d86 0x40e15b829311fa 0x20343ab852d0ebe 0x27c2c9859f0c42)))) (q (q (q (w 0xd5c214409f8eaa 0xf3c201874f08f3 0x14245fc809e8aa7 0x1c5c37286ff0eb6) (w 0x126418c883c813f 0x23f645a84848933 0x180c0f581ad17b1 0xd342154aa7838a)) (q (w 0x17c4bd833b0e9e 0x22d4244830f154e 0x126422988fd0936 0x1b943a98b33038a) (w 0x97c33288250986 0x126e42187170dfe 0x1b940e288b51285 0x2ccc412849b0e7a))) (q (q (w 0x126e2618acb0986 0x20724e3c9c7013d 0x7ac5878a7f0332 0x17a4548807703da) (w 0x1f8c2148649069a 0x114c2a9874f0e7a 0x1b943a983cf0806 0xb840418aa68aa7)) (q (w 0xb4427b87f70d62 0x12a43a985391046 0x2fdc36a8b810dca 0x14bc21f4a918986) (w 0x12c40e788ad0c0a 0x10a41f282ff126a 0x1064548873d06ae 0x1cb43618751082e))))) (q (q (q (q (w 0x14cc304825b04c2 0x27c24d85e5138e 0x209438b86ff04be 0x1dc1a38b30839f) (w 0x303c39e834d0c92 0x1d3c0e78071084e 0x27c24d85e50dca 0xd6c46f41cf8d02)) (q (w 0x13dc1fa434783f2 0xd1c39e842b0a8e 0x19240fc82b90526 0x167c3a981cf02ae) (w 0x17944e385530c12 0x97c332809f0936 0x73e41287170dfe 0x7440a68abd0e9d))) (q (q (w 0x19240fc82b90536 0x14cc0e781150292 0x126c2cf8609138e 0x97c12e825b0cca) (w 0x1c5c37f86c30ea2 0x7144364149813e 0x73e2c98b330492 0x5242cf880d1665)) (q (w 0x1b9438b809f0986 0xa6e02f860283a3 0x29cc34e81ad0256 0x1b1424180f9021e) (w 0x71415582a70432 0x164c59981cf0492 0x1b9437f81d10f52 0x5260a4809f0986)))) (q (q (q (w 0x2b2a0e7c1a106a5 0x27e04f84c30292 0x1d4c52a810f1739 0x19944178c108293) (w 0x5260a4875d027e 0x1dfa0e8c1fb156d 0x1d7c0e882c31802 0x80413d82c283a3)) (q (w 0x14b4044815f03a2 0x45420f87570292 0x1d7433388a683a3 0x164c5ce862104fa) (w 0xcd4408824d01f2 0xb0c34e815504b2 0x1d4c37f82070286 0x1b943ad85090eaa))) (q (q (w 0x50e20f809f1662 0xb0c3ae82590f99 0x2e72124c20114aa 0x52c3328249020a) (w 0x19241b181d10d02 0x1d543a986ff0286 0x2cc4372875b0a12 0xa8c6014143813e)) (q (w 0x27c3ab814303a3 0x1d7427187d48287 0x1994284875511ce 0x56419a852d0ebe) (w 0x27c0a1874f028e 0x1bfc3ab8b310eb6 0x50e598875b0a02 0x120c145882d14e5)))))))))) (q (q (q (w 0x12a45d08a3509b6 0x1b940a18c01038a 0x29c444d4249813e 0x714151829f146a) (w 0x4ac34e427d9802 0x1fb41248aca868f 0x92413e828b06f2 0x12a404f8143038a)) (q (w 0x122c4c3409f8dca 0x218c1ad84af1596 0x4ac1a985750e7a 0x12c10f869d0fee) (w 0x192449489bb01f2 0x1b143eb828b1212 0x7c4100882d040e 0x180c60081e900be))) (q (q (w 0x27c0c686e5038a 0x1032124cb330287 0x30143bf827f13ae 0xb0c29682590ebe) (w 0xc3c124821f1306 0xd4c324873d127e 0xa2405a87f700de 0x63437287530432)) (w 0x12c0a18757013e 0x124c69d01f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1053922586415644778),(11,68623707732133345900019043124610875426),(15,846849518089030855946956030024),(26,4694442991860514126867617576783566700420407306),(27,92918531571846),(29,174),(32,4888595568657767060404891605606545),(36,55497419007051623021921723318199173186),(38,96768768655499),(44,25942769225121322710630496421726878012262676906001),(45,1116998272919207993),(54,932325396946477086),(56,1585329197751697487),(58,716156463526002742),(61,2066283061724846432270),(64,1085481323139948679),(71,12359678843745009254408),(79,963870383399419942),(80,1067466375008968842),(84,134700644655253),(85,134702188167317),(91,1099011912359075987),(93,1085492869623087313),(94,133602945089690),(96,4169432588352093806640),(99,12618117929806504124441),(100,136126074233601554334350604022784301588486),(103,139104529907893),(109,1026919683100868776),(110,6789226075724599992467),(118,7932924206644854997131),(127,19948530528354027813552134),(128,1094478075289378950),(129,7626978369066935180017591514570808),(141,9150666050926625734753),(143,9297807599670978142223),(146,54103894787535516960235534),(147,139104463011997),(161,8670933591078833365078),(164,40379641285523682231679098118478676023),(167,1139543212648243401),(179,1324114368224616454),(181,194621209395299),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,139104060383445),(189,95117554827398),(190,99515601338502),(197,16242262243),(199,13208413748962376736809),(200,10589570575541299847193),(201,12027736546106405347334),(209,1035927981128999046),(216,128104850071694),(217,101716571013289),(223,9335079422628663083147),(224,139103993348269),(228,1094503914349478027),(229,1053937981860438154),(231,1040445325121503367),(232,963876435813818454),(238,130307899908269),(239,130302598029450),(240,16644579511),(250,1441187618577784849),(262,139104932995265),(263,139104060072091),(265,4169450602750334599185),(266,1540347081171591238),(269,1378164161628233746),(274,1089971177127100555),(275,1089971177462849682),(279,4549863866991713334727723922855662039916445762),(281,12416622762),(292,35560763857820471873310142022409920598),(296,103366509650090),(310,15772278811),(312,9150666047630171045977),(314,8892389116998885998797),(315,7896075759992140144726),(316,75264044855604722401665196),(333,129204361674767),(335,963876435814318166),(336,106114818744474),(340,963874235381686358),(343,1085468127255666827),(346,888878731603387024313852297264),(350,1950162546862784560),(351,9298167937122211668057),(352,9298240006262598221958),(358,14794739153262386675778),(363,138554572169328),(366,436896997912944662),(368,16980541613),(369,130307833077937),(370,12027736550504451858438),(374,614091105937177056825759629519),(377,963883583378350223),(378,9335174030109896728768),(386,62476231120297846563851675032787419202),(387,76473708765686172980248776),(390,132503769047213),(393,1486246156249423882),(395,96218677297201),(397,1679499),(400,626472622208523650349258932396),(410,963870386419859479),(414,1445699466153213966),(417,116009685147786),(419,10552501467349310980110),(425,932341341542989959),(436,34155069282441684479819793),(437,1026937277300465809),(439,1139544862318280910),(443,8892272009660182266008),(444,1089974476131958954),(445,1026944424327389329),(446,1085492868750647441),(449,1085495067035435153),(451,1040445325188653191),(453,932356735510749238),(455,1121521666105204940),(456,1585333595798167632),(457,1522279351851835410),(469,931043344219167655751412285492),(476,76473745654670719966511182),(484,123314123386407213708361757),(500,1288059732078313497),(501,1026940026482163865),(506,1026944424327389391),(508,596758131850873848794443014230),(510,4169432588351825117201),(514,132506722083019),(515,8486430081957669707854),(526,307039356319737415769300418588),(528,936862535436583047),(529,846777347004907654),(535,13208386729563971436582),(536,1058442130840871051),(538,15705358563),(539,1859799),(540,136355885244595),(541,526949196901974034),(544,9335147007963584700620),(546,16175112400),(553,1121521666105114777),(557,109413622153383),(562,139101174382762),(565,9335174030109896605774),(568,1116992773347090489),(569,1117020816129196200),(570,1117024664621293736),(572,1585329197751664719),(577,129204563075226),(582,309521583996834513706558095408),(583,139104597450957),(584,4103505916690493054526937070523963172245274690),(588,139103993176239),(591,2398324453952576544793),(593,1080994218401956012),(594,9298244509318241452204),(595,1135039063399170220),(601,76473745668184817383645368),(610,931039112868091513011654033446),(613,1288077327754256415),(626,4169450606599229603919),(630,13724936101522781667380),(634,14094409907),(636,13557538987),(638,114363102224523),(639,1117027414004367540),(659,12013748371),(664,213863334035562),(668,133055269994698),(670,626470808745980219519321866386),(671,1089933789302071357),(677,139103993348301),(678,14499438098204019736582),(679,138555110080632),(680,14315123789751604543522),(682,14942159955973048975366),(683,15089733908562725388294),(684,15089887040847405711394),(685,529900602323420399103912361998),(686,4169432579004432842800),(687,235851754471504),(688,16980467885),(689,3547409),(690,3350805),(691,3350807),(692,3449113),(693,3547417),(694,128657893859424),(695,3416349),(696,950373334117474446),(699,103915996922010),(700,3547423),(701,14499591230488700059682),(702,14794739135668052885538),(703,14499591248083033849922),(704,217711624732778),(705,10336002195),(708,3350823),(709,3186995),(711,34456821063449881121734662),(712,37481017459623292949651474),(713,3383607),(714,3449143),(716,3547447),(717,932341341543014539),(718,80273610948675),(724,819735405792378934),(725,3187015),(726,139104933011692),(727,3219829),(728,132506923581645),(729,3252579),(730,14942313105852063088706),(731,15052993570294320398402),(732,3318087),(733,133056679297229),(735,3187019),(736,711649014735487006),(737,1661872248267030542),(739,945799907514769422),(740,3514703),(743,3187027),(746,12148097178),(747,139104530219221),(749,13208413754460270772294),(751,129206173704365),(752,1089975025887764626),(753,1080949131982192752),(756,16980582581),(757,4169450606599229636687),(758,129207784259659),(760,819754099772031030),(761,1089951383434608754),(762,12617859231),(763,963853886832238615),(764,3023207),(765,3449191),(766,3481959),(769,129204361674894),(771,1080944184179867760),(773,5132063721132225748185070303608976),(774,2914918868503522131982),(775,2951834874649078087697),(779,1116972981198831736),(783,122408203798455938494070850),(785,299616249371394748043229347865),(786,238046348001302),(790,6715330993792620306486),(791,12618009843415447429145),(792,5111781311226121239412233716990152),(793,9335169526511208620205),(794,9150620989088540336225),(795,15772303565),(797,871585959134056323021737304151),(799,4464634540575601393744),(807,1080977169931051089),(812,684627416971264024),(819,1117015867252736089),(828,1139547061408899277),(831,58034047809302028981575737),(837,9150404801458388541468),(840,626472622171585122908642083016),(841,1085466478122352670),(856,76473745650166571388731592),(857,15101198425),(859,26599578134329822517215302),(861,864771402066083904),(862,1053945678844510380),(864,113260100632654),(866,963869287847886934),(868,1008886590141939808),(869,1053940181017772170),(871,238048629981232),(872,4169450593402942357552),(874,133055269953741),(875,4464634531228745654297),(877,1135006073687965820),(879,16979935389),(881,11879653521),(883,963870386016215063),(884,564568667998292496122727596176),(885,1049435481946013865),(886,792729753027223687),(887,1085463728873529489),(890,16308715667),(959,869296444452053116),(971,138555109081203),(975,8670793969592901386374),(976,12322934001327489499206),(977,8412692695292820635790),(978,9335174027361922941128),(979,3383655),(980,3383583),(981,2629919),(982,176473696845846),(983,9150621011627119288416),(984,2810177),(985,157784281153584),(986,1085492868750647503),(987,3547457),(988,238056146214968),(989,2941215),(990,2398328957551734112270),(991,3449209),(992,9298023790046486437952),(993,1445722008624889912),(994,36574286196933771584536624),(995,1292599621294161976),(996,3088671),(997,4464634536726975152184),(999,4464634536726706651192),(1000,13872496542763753201752),(1001,3579064711049407315990),(1003,129205234163866),(1004,16174817457),(1005,15772303567),(1006,8486322025257252274310),(1007,1089971176791556242),(1008,71032878224384719387189382),(1009,1585329197751664657),(1010,133602676392070),(1011,11437526296992653131814),(1012,299615645646426784365235789894),(1013,1288059732078305294),(1014,16980025523),(1015,1139543212648366288),(1016,2398346971950243561486),(1017,103914385932352),(1018,9335137998015148269772),(1019,963850593868234838),(1020,136355885244596),(1021,6715330995444975190070),(1022,3514721),(1023,10671538318),(1024,3481935),(1025,3579082724898160984081),(1026,1134987379708313724),(1027,13893214362),(1028,4464634531777360658488),(1029,2629943),(1030,1441281085119406136),(1031,1292563332980850710),(1032,2066283055127776673814),(1033,2072805),(1034,3449175),(1035,1292580927314640918),(1036,3247018808625449877526),(1037,3383639),(1038,1035945575999725773),(1039,1292563883072307222),(1040,896312544523829383),(1041,1654931),(1042,9150548936445525671993),(1043,9150593984536427307062),(1044,3579064714900986707990),(1045,9150593972441799458873),(1046,963876435814391894),(1048,1135013221050491004),(1049,932341891634380959),(1050,14315123807345938333762),(1051,129204428857510),(1052,16980418748),(1053,96217938968715),(1054,129758144315567),(1055,932341340804694166),(1056,1085473625686343855),(1057,3383631),(1058,3579064711052628934726),(1059,2744607),(1060,14564368538),(1061,2941271),(1062,74962403921718345767469234),(1063,14094557323),(1064,127005875323022),(1065,133603280724138),(1066,594266230811594686652995780634),(1067,1117027414004408500),(1068,96768768483467),(1069,113811266068619),(1070,8855450582408893153424),(1071,1135040156803317885),(1072,132505715417264),(1073,3481969),(1074,6715331000392441970742),(1075,1040445877024571527),(1076,10335445067),(1077,1026938926702100680),(1079,819742553758810166),(1080,7651246166),(1081,129204361207883),(1082,1896143544348737592),(1083,13872496542762679066649),(1084,16711041110),(1085,136355750281302),(1086,8053997654),(1087,7651115062),(1088,16980533405),(1089,1085495067505336495),(1090,936862533691826311),(1091,10671513742),(1092,1441249747628728376),(1093,1855580913346814008),(1094,8486322025257252348046),(1095,1116998270905163831),(1096,788223404620783751),(1097,1720479),(1098,113813212414094),(1099,1058455325584441479),(1100,13872496542762075086873),(1101,16242229475),(1102,7747988333813561507854),(1103,129207784259693),(1104,129206509420686),(1105,15772278938),(1106,129207784038539),(1108,1139543212648317098),(1109,129204428857486),(1110,123616834470152191827386402),(1111,139104597450987),(1112,7084261359569871495198),(1113,819708464468508697),(1114,2040035),(1115,1859767),(1116,14430060691),(1117,1012731670370424791560442249250),(1118,2398346976349900914710),(1119,16980082805),(1120,1720467),(1121,16980476085),(1122,139099966382222),(1123,103915594293390),(1124,96218677321870),(1125,1139544862251368652),(1126,80273879416966),(1127,1288077325875011598),(1128,127008626122806),(1129,932341891634348177),(1130,1103514963975757970),(1131,8412683688093565903002),(1132,1085481323139809415),(1133,73148646126795141430788234),(1134,788222854663643278),(1136,1693488158186602552),(1137,132506252411087),(1138,4464580488581832212505),(1139,16980541633),(1140,139104932765889),(1141,12322861933837510909966),(1142,932336942758183047),(1143,133605092835482),(1144,8855301946026721869968),(1145,74962293209726508034818248),(1146,1026944424662982860),(1147,1121521666642092236),(1148,864778549227216960),(1149,13872496542762007986201),(1150,136905037275306),(1151,8597218666330316988586),(1152,16309108883),(1153,133602072543379),(1154,129207784300683),(1155,1040428282691272873),(1156,12617859219),(1157,1585320401323089945),(1158,170978420654128),(1159,1292595222710714416),(1160,3247018815222519644182),(1161,1103514961828012178),(1162,128656954998988),(1163,128457039213589584102948912),(1164,1441220604597829661),(1165,1089970077414260850),(1166,24181431311139646203895822),(1167,12617924767),(1168,129205032902829),(1169,1026944424662892697),(1170,931027632500442595834974445593),(1171,9298023808193931911324),(1172,16443154602),(1173,3579064710499651502097),(1174,34156139369260888311283782),(1175,13960339595),(1176,98416425255046),(1177,8929278091650200617164),(1178,13577312604388730871887),(1179,3247018808627060531226),(1180,1585333595798102089),(1181,1080994218401956011),(1182,788210208669253766),(1183,4169319985712931749905),(1184,3514711),(1185,129207784562858),(1186,9298217483318471245978),(1187,157239759593498),(1188,76471642442086551982915648),(1189,1094500067468443802),(1190,114363102478471),(1191,15906521293),(1192,8929151952371149709393),(1193,1288077325875011610),(1194,130307229155533),(1195,16980222125),(1196,3579060207452397232153),(1197,129207784546474),(1198,73148756901833528474550418),(1199,4169319983513908494353),(1200,14094516363),(1201,9298280541963685331113),(1202,11437373169657520209951),(1203,911196412064095052748571549750),(1204,139104530301141),(1205,1925291),(1206,12617969311018801094687),(1207,100949475365906288218857546),(1208,16980476097),(1209,129204563075099),(1210,1654811),(1211,1288072926217846801),(1212,326709291889925485768097604504793173655582),(1213,12322934001327489499150),(1214,827016490278240978391219650574),(1215,8929021365024385925136),(1216,11437373169657520111647),(1217,8412584591307564245127),(1218,73147133340642768407642226),(1220,34156139369251542462447686),(1221,68915892971992665942253714),(1222,8412526042313250930856),(1223,1139547061408858324),(1224,11946770591),(1225,792729753094414482),(1226,10589570575541366956088),(1227,15201256593968754860088),(1228,12655605911796836737080),(1229,1540347076943732806),(1230,96218744242310),(1231,103365905604778),(1232,614427),(1233,1441214007528095761),(1234,680011),(1235,11437828033219884441622),(1236,1085492869623120084),(1237,827042477460455760500823244872),(1238,864790096045736000),(1239,1445699466153246734),(1240,7084360468456138932288),(1241,1139547061408858329),(1242,851276548451590279),(1243,87421443268750),(1244,175933739245624),(1246,103375628089503363965288518),(1247,864791740279365696),(1248,136355885252787),(1249,139101174317210),(1250,15771844747),(1252,1139544310549020826),(1253,133602877423670),(1254,8486466157489234174016),(1255,1094480267869478976),(1256,1080977166776803345),(1257,1103515515208163498),(1258,9335142472474495918250),(1260,12617924765),(1261,1585335794821431325),(1262,31133049944370581283749902),(1263,1139539913509036205),(1264,96218878525582),(1265,1040427732599906353),(1266,824254950485901447),(1267,8892375604000980631728),(1268,36574175471427282584936465),(1269,788217356300238983),(1270,968370137823658119),(1271,14429667475),(1272,118209245438111),(1273,8744783635362990448843),(1274,139100369076394),(1275,129207784521903),(1276,1058442129834098823),(1277,1053969871657287846),(1278,96768768532615),(1279,13577348635934797389872),(1280,139101174431920),(1281,72846377854976078946623658),(1282,139104932954293),(1283,133056611729438),(1284,1139544862318485692),(1285,128657222770774),(1286,1720477),(1287,83568655515672),(1288,9150404799260976144438),(1289,96218677297291),(1290,1080981022584717456),(1291,8634085150470546735193),(1292,8929233021562488823895),(1293,127004197232670),(1294,103366375194758),(1295,96768768598155),(1296,846772947549085830),(1297,134705946468527),(1298,16242262245),(1299,131957099749488),(1300,9298194954321929101383),(1301,96768768565387),(1302,6604722595743782789258),(1303,10335936651),(1304,6752296548333794738314),(1305,8265069165717538734161),(1306,9298240006267967209642),(1307,9150675058121249792105),(1308,9150639029324163661929),(1309,1049465169229775018),(1310,8412584591307564245134),(1311,1116991675178483832),(1312,129205234172079),(1313,1058442681200779430),(1314,62871780364736984255660168),(1315,131957100306544),(1316,16980517037),(1317,129758144512175),(1318,124806650757288),(1319,1026921332368310440),(1320,1026919682631073959),(1321,8929151952371149840465),(1322,1121502422705234089),(1323,9150548930945954291766),(1324,13872496542763753201720),(1325,123615100178952994481725446),(1326,1654941),(1327,1026921331764297885),(1328,1058442130840756359),(1329,133603280740522),(1330,153824247165813226898073070772647151149090),(1331,9335169527061367193780),(1332,1116980129165262968),(1333,1116977929538027640),(1334,9298240006267967250602),(1335,1085495068646301872),(1336,1058472918978519209),(1337,96768768688283),(1338,8486430102296889712670),(1339,124806986301610),(1340,139100369076378),(1341,1053941280395296874),(1342,103365838479507),(1343,1026919682631098536),(1344,792729753094529159),(1345,1441187618913443865),(1346,96768433021074),(1347,12322888959833724805134),(1348,11409891470),(1349,792729753027199111),(1350,139103992930461),(1351,1067449880455520426),(1353,1058460275534323857),(1354,1990803),(1355,932341891634380939),(1356,15772278931),(1357,12323339334091253866510),(1358,8892357580805170086023),(1359,1950089428668399654),(1360,8892294512816187367510),(1361,1085496716705767594),(1362,132506923409578),(1364,93698245062271110415310870),(1366,96768768655375),(1367,1035951623716331725),(1368,792729753094307879),(1369,1072108970797933207916078424086),(1370,8966081495708430155833),(1372,76471494575347752812085296),(1373,1026944424595849423),(1375,139104933011644),(1376,13873054991866326212664),(1377,9150512907648506642489),(1378,139104530112700),(1379,626471110977435130874136502479),(1380,129207784521867),(1381,138554707198038),(1382,1026944424058912921),(1383,581900733988161334595084804235),(1384,138555110015096),(1385,1441218405574606903),(1386,9150512902143969075257),(1387,138554170064950),(1388,128655746375744),(1389,86445280471873255691771918),(1390,851280396406726710),(1391,76171219020335033976479915),(1392,599221013984257034767646842902),(1393,123709555335369),(1394,11611095182),(1395,133053121798198),(1396,9298023803246062305434),(1397,932341891634348167),(1398,188022327369750),(1399,3288653839),(1400,1121528812326486185),(1401,11812552870),(1402,3209985700644520189978),(1403,93469830946951),(1404,11812552859),(1405,16242262141),(1406,15772123290),(1407,129203757523079),(1408,96218610016391),(1409,15772041370),(1410,932341341543014535),(1411,788223954242388102),(1412,138550679789622),(1413,16913416426),(1414,3210026235790281293849),(1415,96218878451854),(1416,75263602025642968384438417),(1417,35365286378642323902906374),(1418,133056612122702),(1419,13577312604387119996945),(1420,9150404794861318774800),(1421,72846193301955953479245993),(1422,130305953980587),(1423,1085468127255675049),(1424,1058446529491320979),(1425,1292601816894603293),(1426,7895994686951637770326),(1427,8928926761944420720733),(1428,138554573144176),(1429,1085494517749383337),(1430,1080962878159519856),(1431,1396214294466838550),(1433,133056612188246),(1434,138554169868318),(1435,7489887044116760707089),(1436,1058457524204880006),(1437,9335079428127026675880),(1438,8486367031562886520896),(1439,9298122867041077305433),(1440,138554707411056),(1441,15906480282),(1442,11476877451),(1443,1067478468093370536),(1444,15680196381248863199246),(1445,1116998823144915064),(1446,1089977225380692082),(1447,188030850195478),(1448,76171182140359338062487722),(1449,8634040080387332194393),(1450,12953460905),(1451,1058446529558601897),(1452,133056612008000),(1453,100617327558790),(1454,6789226075724599992455),(1455,67706302970499545359835271),(1456,133056611680280),(1457,1237139),(1458,8892357582454706020559),(1459,6973693518111768363158),(1460,133056612319334),(1461,139104597401805),(1462,97868280184971),(1463,1654923),(1464,128656954998923),(1465,133056813514957),(1466,1761427),(1467,15772303499),(1468,130306692276429),(1469,1058471271858905303),(1470,15839617250),(1471,8412728726839155613899),(1472,1695883),(1473,76473487373226592777724018),(1474,76473524262212790373720271),(1475,76473708734155477292343496),(1476,968371788164882586),(1477,133606367994062),(1478,1080951332146298992),(1479,8486322025255373201542),(1480,5132066196407620016684225017798860),(1481,2398346975798534291481),(1482,16174686353),(1483,16174686377),(1484,886434587192676242981432901662),(1485,11807033199947460124720),(1486,8966144543903720997018),(1487,1085463728806281351),(1489,12617908394),(1490,6752314571529672384650),(1491,824254950485975175),(1492,11812552846),(1493,16174686381),(1494,8486322025807343861928),(1495,1288072926217814033),(1496,34154552751075877976154126),(1497,34155069282443883503075345),(1498,8928872712701510950961),(1499,138554707198157),(1500,129204361699470),(1501,15771967630),(1502,76473487328186198323191922),(1503,8929196971874681757775),(1504,307043588039793474880213155906),(1505,1654943),(1506,1058446529491222663),(1507,1860035030454779926),(1508,62568515887658852229988495),(1509,100616723685523),(1510,7637776303665599299722),(1511,8671005642625087815814),(1512,8412526041762085585035),(1513,41377130308687419240535678224335970463),(1514,133603548512320),(1515,8892398124748231852202),(1517,13892837519),(1518,6494042131302062342279),(1519,12416532649),(1520,1089974476333301930),(1521,113810125045910),(1522,86446092128651537480409114),(1523,11409866894),(1524,15771943054),(1525,1139543212782403790),(1526,15839617226),(1527,3210089291682622464014),(1528,5718846487907151372302),(1529,945799357154975758),(1530,2698681482633311464918956160046509186263515184),(1533,175937631559736),(1534,129206710821018),(1535,1581239),(1536,12953444525),(1537,138552827273302),(1539,1040428282691264654),(1540,1860030078893899793),(1541,6494042136799083610250),(1542,1089987120515678387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456489,get4 s2456489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14242a38ac10ea9 0x1d742968b330ebe 0x78c161825904f2 0x1efc124828b0376) (w 0x1d4c02f812b0ae6 0x3e40a187570dca 0x189431542498d3a 0x96413b851d066a)) (q (w 0x118453f82010586 0x151c3ae84e309e6 0x1d5434e87530a02 0x1b9414581bb0a12) (w 0x9e60a187571806 0x2d410f898b03cd 0x1b943a982790512 0x92407c809f031a))) (q (q (w 0x79e08781431666 0x1bfc28481490ea9 0x5260a18b330dca 0x9dc3328aad00f5) (w 0x2e7410082c304b2 0x27c0c687530dfe 0xa3c0dd828d0432 0x52434e86e503ce)) (q (w 0xc8452a8a7e80f7 0x5260dd85470472 0x7440a1807b1665 0x7b203dc1430eae) (w 0x27c0c686e500e6 0xcd44d383e88287 0x7c437f81430d3a 0x2ad20a1c1570cca)))) (q (q (q (w 0x14243aa810300f6 0x14b42978b330ebe 0x1ec38b859f0c42 0x1ea40a1410388ee) (w 0xadc14981030b26 0x1c5c15d81f90c92 0x122c49a874f00f6 0x1924469873d0a92)) (q (w 0x63415d81f103f2 0xadc14986e5013e 0x1ec296875f0e2e 0x138c28e862710c6) (w 0x1c5c15b82930a8e 0x1d54230852d0ebe 0x1ec23b8b330a12 0x255449a874e8207))) (q (q (w 0x12a42a188cb0916 0x232c199881c8287 0x50c39e81d18a86 0x147429084e3079e) (w 0x168c2d287bf10c6 0x14b43af84a90206 0x2ccc284875508c2 0xa145a1410388ee)) (q (w 0x13bc55f85ad1196 0x14bc081887c8287 0x1ec23b8b33156a 0x4ac2f089728207) (w 0x2c943d4869d17ea 0xde414982b90b3e 0x1ec38b85e90a02 0x7a40f8860300be))))) (q (q (q (q (w 0x1d5c04f818d038a 0x29b20f3c6e50206 0x7140f484a9116a 0x40c3ab809f031a) (w 0x2fd20f3c1e70dca 0x1ec14985e1164a 0x7140f481f10c06 0x40c3ab809f031a)) (q (w 0x298410b42498dca 0x12c3fb8181030a 0x12a43eb890906f2 0x7140f4860300f6) (w 0x40c3ab809f031a 0x1fc34e42778dca 0x12c09587f704f3 0x17c2f0848301f2))) (q (q (w 0x1ea404f818d0c06 0x79c412880d0b3e 0x1ec38b81030eae 0xd1a13ec2770dca) (w 0x120a13fc0f9020e 0x9dc13e827f0492 0x634301805f0493 0x20342cf87a9013e)) (q (w 0x40c3ab81e7104a 0x9de372807b0e2e 0x122c29a85430ebd 0x133c23089ff0a3a) (w 0x7c413b85090eaa 0x27c0c681c503d2 0x218c2d187bf0eba 0x79c412880d0b4a)))) (q (q (q (w 0x1ec38b81030eae 0x142412442778dca 0x121424589ff0eaa 0x16943d4886304ee) (w 0x1d74412880d0b3e 0x7a402f81f103ce 0x40c3ab81c50c06 0x27c0c6807b0e2e)) (q (w 0x24a42a2407b8dca 0x714454409f854e 0x117418082f28207 0x11a40cc8b2b03da) (w 0x1d640818b3283cf 0x2a3c252424980f6 0x1f0c48c4277897a 0x9f628b8717104a))) (q (q (w 0x27a124c2491595 0xfe40e28acb0926 0x1d64124818b1136 0x11407f424980f6) (w 0x9fe43a85a2808b 0x9e2124c2490dc9 0x2dc2bc87f70fd6 0x1f3c21484e30bde)) (q (w 0x19943ae874f0cce 0x2b144f340b780be 0x134260834d016e 0x964106875303da) (w 0xb0c0d781b704f6 0x1b1437282a30422 0x1ec3ac82490dfe 0x84618686e4816f)))))) (q (q (q (q (q (w 0x9e603d87590546 0x9e405b84f311cd 0x272420940b78492 0x414087816284f3) (w 0x1ed41be832504f2 0xb6423789e70982 0x70c2788753093a 0x13cc550899f038a)) (q (w 0x151c27986c50a92 0x1ec3ac80b70492 0x4b40698a5a84f3 0xc3603282f38256) (w 0x1a7450f83251785 0x1cf432483c9061a 0xd343da837d084e 0x11bc4f384c10e9e))) (q (q (w 0x10d42eb82d905ee 0x1d44457848f0a12 0x1d4c37f872d0d86 0xa9c55082ad0d02) (w 0x169c3fe859f0f52 0x9242808825056e 0x1c5c149807b0eb2 0x9fc15b4347816e)) (q (w 0x15043ae8825097a 0x2a841a384e309de 0x9e414982a70d8a 0x1c5c124807b0eb2) (w 0x84205bc6e5016e 0x1ec3ac80b70556 0x8460e28a0a816f 0x20b414f846911fe)))) (q (q (q (w 0x1ec3ac80b70ebe 0x2dc60142798076 0x13ac29b805884ff 0x11cc13e82f7031e) (w 0x1e9c2b7850110fa 0x167c2d0842d01f2 0x192411484850906 0x2a8425a89270572)) (q (w 0x1d545d681f10416 0x1bfc39686c30ea2 0x2dc3af82490986 0xa4c22f807b0eb2) (w 0x1d5c0e282790e2e 0xaa4340803b04fe 0x1baa02cc2490a12 0x1d5c0e28059040a))) (q (q (w 0x1ec3ac803b04fe 0x1d5c52086e480b3 0x16405b875f0a5a 0x846108828a831f) (w 0x63c01d8aa1043e 0x2dc3af824900b2 0x228202cc07b0eb2 0x17c39e86030062)) (q (w 0x1a743fb812b12ee 0x3e408781110226 0x300c3d487570906 0x2dc14982b90b3e) (w 0x924550821f03e2 0x82438b820b0c92 0x87c108807b0eb2 0x92403d87591542))))) (q (q (q (q (w 0x63e37280b70ebe 0x1302108cadf04ed 0x8440e281eb0126 0x1d640c780b700b2) (w 0x21a13bc6e500f6 0x7ac5158993020e 0x1f9426d88a484f3 0xa413b82790906)) (q (w 0x8440e281e903d6 0x1d6412480b700b2 0x9de372818f00f6 0x216c1a089010fed) (w 0x7a40f580290982 0x2dc02c8211038a 0x63c03d87590492 0x263202cc2770dca))) (q (q (w 0x1ee2a482a70556 0x1b7205bc9670df1 0x239c318418f8412 0xdcc47182d5076a) (w 0xb645bc84088423 0x2cac23788e30422 0xdcc25f84c102b2 0x926297870c8423)) (q (w 0x130443084730a12 0x1c1410888e306e6 0x5720c7c18f0e12 0x218404088d90122) (w 0x10d42d485d705b2 0x1c342848a951102 0x127449789230a5e 0xdcc384870511c6)))) (q (q (q (w 0x2063848b09031e 0xc2c0c7c5090d21 0x2b5c47189b302f2 0xdcc38280810976) (w 0xf441ea85b68103 0x846032891c82f3 0x14282850111b5 0x9243844277800e)) (q (w 0x167c310892484f3 0xe9c26389bc84fb 0x16da13fc5d3077e 0x89a14fc35506a2) (w 0x1c22154c39d0736 0x142413c430b8a5e 0x120c016893084f3 0x134c47343478c06))) (q (q (w 0x151a1a8c2a3051a 0xa3405883511226 0x2b9c38840b18546 0xe2c1a543558162) (w 0xf0c16f82db0dfa 0x130c284887f0e0e 0x276c2f2881b06aa 0x4c406180b10e22)) (q (w 0x1c0445981390cf6 0x2c609f865d028e 0x70c11285091119 0x16a405988928263) (w 0x21bc41f80850262 0x12e40d882168273 0x59456e8b9c86ab 0x14043828081040a))))))) (q (q (q (q (q (q (w 0x1c444b483f48103 0x1c2c4f4848d0e02 0x1c3c52b805b0102 0x27ec38382490a02) (w 0x2c438482e306aa 0x197441f8705068e 0x21404a864103e2 0x27f4442835303a6)) (q (w 0x23b407580df005e 0x11d2017c005107e 0x140c22e84b90362 0x4e4087802e8103) (w 0x21bc098883a805f 0x1772058c8870b52 0x13741e1828d057a 0x9dc2078a5700b6))) (q (q (w 0x1be4003800511b6 0x9e438382df00b2 0x30c00286fd068e 0x3ac4fe81f100b2) (w 0xbc09981470282 0xb7c4e540b18162 0x2c608780b08273 0x2c403f807910c9)) (q (w 0x1c34241830a82cb 0x594207839f0172 0x2c403c807f0b52 0xce41878bc28163) (w 0x74e16f884302cb 0x120c00e842f0e11 0x26405c83c501b2 0x1fc3fd88150bf6)))) (q (q (q (w 0x1d419c87ff0b8a 0x2f0c112838d061e 0x130c091810f1126 0xbc37e82df0cba) (w 0x179421383c90ace 0x19ec320835903a6 0x1c1c32e8135027a 0x1c0c46888b307aa)) (q (w 0x1c0401786fd0df6 0x278c15c401d8162 0xa4c15385f10df2 0x7143eb85611386) (w 0x14bc29587090e22 0x1c1c2f787b7021e 0x7421485e503a6 0x1bf4058870106b2))) (q (q (w 0x2d8c46d401d805e 0x43c3ff8225068e 0xbc00e864100e6 0x1ffa00ec3bb0986) (w 0x1fc00e805901d6 0x16a41ce889280eb 0x16403a886f044a 0x1bd200ec4c3003a)) (q (w 0x1d600e870d020e 0x25c09b82cf00b9 0x16a40cb802508e6 0x82c0e181ed0982) (w 0x19043858b0f0dde 0xd34316835906ae 0x2c4380802f0dfa 0x7438685010a12))))) (q (q (q (q (w 0x1fc2d4409980ea 0x1d603a883b0ffe 0x26403a80c31051 0x142c28088270e02) (w 0x142438382df0162 0x21fc01786fd0e1a 0xfb45c3401d803a 0x103c21c828c805f)) (q (w 0x181a03ac2a311ce 0x67421189090226 0x2640e185e28133 0x2cb204cc19d0846) (w 0x65404c82a70556 0x2642868b408133 0x2c612a82908133 0x3660e180991425))) (q (q (w 0x7a40d981d91659 0x94412b40eb8476 0x1e4c41b8a26826b 0x74e5138792826f) (w 0xc3c35489dd0e8d 0x17c03f808301f2 0x180c0e287d70912 0x74e44d878303a6)) (q (w 0x210c3c585ed12f9 0x17c15c859f0a5e 0xa4c141835303de 0x1e4c09b81f103a6) (w 0x144428987591136 0x88430380990a1a 0x3665ff872301b2 0x36412b80eb0269)))) (q (q (q (w 0x71452340998132 0x2db204cc09901b3 0x39c0748607171a 0x1eb415b40e78132) (w 0x2e9c025860681d7 0xae209ac09903de 0x7c414e87230f5a 0x1dd44638993001a)) (q (w 0x12c07c86a90526 0x4d40ca819d0c0e 0x2f2c06180e70522 0x1fc435440e78132) (w 0x7c44c580790e46 0x7bc0f48ba500be 0xa4c073821d04a6 0x2645e580c30eea))) (q (q (w 0x7bc0258ba481cf 0x39c145828f04a6 0x1aaa04cc0d90132 0x103a06cc70d119e) (w 0x2c140b840e789a2 0x13c4644135864a 0xddc49d4135826a 0x10ac4a7847f122a)) (q (w 0xa8c2a48465081a 0x74e1028906826f 0x1d6a124c7f50771 0xc7456442518a1e) (w 0xcb417f85b684a7 0x12bc25884290752 0x55c3b48357084e 0x1a406686510aae)))))) (q (q (q (q (q (w 0x4ac094897700ce 0x19c43d488630ffa 0x2e4c2cf85a50b4e 0x1ddc39b86d30572) (w 0x9562e184ae80cf 0x12aa13bc8d70691 0xd342878505146e 0x9e63c989710916)) (q (w 0x9e215ec1130be5 0x1aac4bb857510c6 0x26a40ad86510856 0x1d243bc839511ea) (w 0x141403a427981f2 0x21e44c7407584f2 0xd213cc2d512aa 0x99449f85730622))) (q (q (w 0x78438680c507d2 0x1e4c0a980f90d12 0x19e4338878d0822 0xfc45c18bbd0f32) (w 0x194413c83cf07de 0x1cdc369832702b6 0xeec35587490eee 0xd403a840c806b)) (q (w 0x21f4092813684f3 0xeec07c840b10fe 0x1940ac867102a6 0xd447a815b0ca2) (w 0x9e435587490ef2 0x49403a840e824b 0xf407b4035806a 0x2cc05680f6807b)))) (q (q (q (w 0x114c14085050742 0x10e16882cf0086 0x1ef203ac08501b1 0x24343f3412584c2) (w 0x28dc258415b84c2 0xbfe230855c84f3 0xc2e1fd8401060d 0xc4626484cd0dad)) (q (w 0xcb6062825f0499 0xd1e300862b0989 0xd5606b8817119d 0x7a41bbc1ff01b5) (w 0x19c21c5c21d163e 0x1bc21d4c6750a56 0x28cc3b340998132 0x32c1e143b58c9e))) (q (q (w 0xf463f684648773 0xea03bc0770691 0x29f401d43e5833a 0x23dc571893287f3) (w 0xa1c19043fb85b2 0x20c0ce88c503de 0x103c46085f30076 0x2e0446584fb0766)) (q (w 0x10062838b0b0daa 0x6541028aeb006d 0x13ec1d9891b1182 0x17cc04188d88827) (w 0xb64120828d0222 0x104c211c4ff1382 0x24ca209cb810daa 0x10be33c89150766))))) (q (q (q (q (w 0x144428986330826 0xfa2209cb0b144a 0x2d841f1843f932a 0x17cc5038261007a) (w 0x27c407c876916b2 0xb644d4884100a2 0x8f44948243051a 0xf2c1e3839d0482)) (q (w 0x10bc3fc84390766 0x2c2c5128679122a 0x906209870d0f32 0x1ed421184fd1251) (w 0x2e7c006424389fe 0x213c2f98083118a 0x90c27d83b31182 0x2c2c51282410cf2))) (q (q (w 0x14e420289328483 0x148c27b846b066e 0x904282820d0a4a 0x28427c42419616) (w 0x12cc0d781b3009a 0x14141b789330762 0x130424785430a8e 0x29ca026c46d040a)) (q (w 0x11ac42480a1850e 0x130402683370f6a 0xb8448d820508da 0x289410685e90a8e) (w 0x1042121c2411616 0x66414381ed0682 0x81459581d303ce 0xb8604188da83cf)))) (q (q (q (w 0x18d414381ed000e 0x14541578b1f032a 0xd06102818b03ce 0x2e7a1b7c10f1711) (w 0x10442f983250106 0x79c28a43b1844a 0x2840c583b116ea 0x1ba447143b1840a)) (q (w 0x7b44698769010a 0xabc0ca8341064a 0x289420883b10a26 0x239c12186790f32) (w 0x246c10280a1055a 0x2c2c12085470556 0x9844ca89528487 0x9042a342af87ae))) (q (q (w 0x9065858243054e 0x2752121c7ed044d 0xfdc36a4341830a 0x289458a846b08a6) (w 0x26a21d8cb0b041a 0x21ac48a43c791ea 0x90401d43cb8cf2 0x24ec2a0828a8483)) (q (w 0xb3c465898f1226 0xd04251440585a2 0x21e420244139276 0x9145858241000e) (w 0xa1c464891a8847 0x152420780830556 0xec2098a051266 0x2c2c12082cf048a)))))))) (q (q (q (q (q (q (q (w 0x1c21183bb0742 0x2c2c122840505a2 0x9e2202c0070482 0xd2428881f1069a) (w 0x9e60ce808303da 0x38c12b89c11195 0xb3c12c826b0ce2 0x184a211c79905a2)) (q (w 0x9e421181ed0f72 0xba401d819d0106 0x141c0f08b591266 0xb3c12087931616) (w 0x144c202870d05a2 0x150a0f0c4050e1a 0x2c2c003840f11aa 0xadc149854884f3))) (q (q (w 0x281c4a987a90b3e 0x98413c80f9021e 0x104c3cc897116b2 0x28940f082410d62) (w 0x9e6599870d1616 0x246a202c98f1615 0x108e15582871122 0x1014502842f8a92)) (q (w 0x3e4503893f0ca2 0x2c5446d8893061e 0x1b545b983a10a72 0x9043c9827905aa) (w 0xec5858007000a 0x29e428284fe84f3 0x150c00382d51226 0x9e458584110662)))) (q (q (q (w 0x7cc06680c88663 0xaec094812b03ee 0x147431587b70af2 0x143c2a38a3709c6) (w 0xa9c2f4879904c2 0x1ddc39b86d30452 0x2c2c00982410f26 0x281c07c82790e1a)) (q (w 0x32658a8b59021e 0xa4c2118bb500cd 0x1e4c27f80f90a8e 0xec3868b0b0482) (w 0x2d640878a0705aa 0x141419880c9162a 0xbbc44a406784f2 0x15e418640c98106))) (q (q (w 0x280430985b712fe 0x8f449a83e107be 0x1e6427f8a370c7e 0x138c3b483570a0a) (w 0x25c447380350916 0x2c5403382b30a1e 0x41450386890192 0xb541938331021e)) (q (w 0x1e4c3bb87370da6 0x9e43868b0b0482 0x2a2c03d40358076 0x28dc1a6855d03e2) (w 0xbbc28782610692 0x25c448a8b590106 0x1ac420983950f32 0x9e401d803505b2))))) (q (q (q (q (w 0x78412087930e1a 0x100201acb0b144a 0x289412082d90a26 0x19c06486d480cf) (w 0xd2033c03503c2 0x230c21740358a26 0xc3c503893f0ca2 0x2dcc29c80f9021e)) (q (w 0x1e4c16a803511b6 0x2c2c00380050482 0x14f201ac067162a 0x90416c8915072a) (w 0x2c2c51281e1000e 0xd601d803500ce 0x15446584390521 0x44c20784110636))) (q (q (w 0x19e08882bc80ab 0x104203dc2ab1235 0x6fc148831b026a 0x2c2c00582250386) (w 0xec01a8067144a 0x1edc4d18650826b 0xce450c85cb1622 0x2efc21582df0d6e)) (q (w 0xcbc281852516d2 0x9043c98b15064a 0xc3c05680b3071a 0xa4c5ba8b330822) (w 0x13fc14682ab1236 0x103c05c8a790732 0x19c58581350be6 0x1ec454140b3806a)))) (q (q (q (w 0x10c3b48b610c5e 0x2cc40382d907f6 0x289427f85070e1a 0x2dd45998399071a) (w 0xaac53c891b0526 0x17cc20780b9051a 0x2c2c01a8067026a 0x232c5b985428167)) (q (w 0x2dd41208b0b0166 0x2ce01a81350be6 0x2d6209ac2df16d1 0x52414640b38166) (w 0xec05982a31386 0x2894585803500ce 0x2dcc1fd40358482 0x2ce2a384f70a92))) (q (q (w 0x2c2a0a4c3d70849 0x82c26041bf8a8e 0x35408b804483c3 0x1945d7808d013a) (w 0x140c5b4404592ee 0x15d44008a87011b 0xe54207409d919e 0x37611080dc81ab)) (q (w 0xa141418bcd11b5 0x37401b80e304ae 0x284a06ec19504e6 0xec0ca80dd0386) (w 0xd429782ab14f6 0x3762898b0b054e 0x20fc28881351629 0x31c0618a07021e)))))) (q (q (q (q (q (w 0x167c40d83bf0782 0x9ac40482b7098e 0x2ccc06e8b6116a6 0xa8c5ac82930a26) (w 0x14bc283878f1616 0x2e4206ec03b006a 0x10ac3a2846b0daa 0x45c16f808c822f)) (q (w 0xf143c783cf142e 0x32c26683110782 0x3c45128b33161a 0x97c15b859f1036) (w 0xd429780dd0e12 0x2c2c1518b590526 0x1e2a078c505011b 0xf3c23087651352))) (q (q (w 0x202428e887702ce 0x3542a684c90b0a 0x3f407d88bd0032 0x2e4c062812d01f2) (w 0x89c1b78a07065a 0x234078878f16ea 0x69439986cd144a 0x1ea415382ab14f6)) (q (w 0x168c3df859f0b26 0x374384825f056e 0xd429782ad0d0e 0x2c2c1518b590526) (w 0x23ac3b2408d8076 0x17c3268141162a 0x30c099813d107e 0x13242cf88bd1086)))) (q (q (q (w 0x19b41498809056e 0xc3c087803b011a 0x37438482611786 0xa8c5ac80350a5e) (w 0x28406a40f19616 0x255417184a3078e 0xaac1f885430856 0x2fc02b811c826b)) (q (w 0x15942ac8a5b0aae 0x10a421282fd0792 0x148402c81350eca 0x1ff406980cd01ae) (w 0x281c45e856f0f7e 0x139c2d085a30b4e 0x3c427184c909d2 0x98401d8809056e))) (q (q (w 0x1b343b88a250f1e 0xa8c5ac82930e66 0x29ec0d282ad0d0e 0x1c2458582a70556) (w 0x14bc046866d01ba 0xb7c4cd4057806a 0x291205fcb15081e 0x128c02e87a506e2)) (q (w 0x89401f80bf0daa 0x7c40fc80a10c9a 0x17943db881b0572 0x2d6415682930bde) (w 0xa9c1558a7b0546 0x15c2828b3301ba 0x2c2c512808d0cda 0x2fe01a852f0f16))))) (q (q (q (q (w 0xfc5c0805d1489 0x19343a286d50406 0x10a43f18479069a 0xaac53d878b017e) (w 0x19b428282ad054e 0x2c2c01a852f011a 0x17602b850316d2 0x12f419b85410099)) (q (w 0x17423682050762 0x19b415382ab14f6 0x15c01a852f011a 0x156a026c03b1616) (w 0x35c19b82df00ca 0x281c2828b33022e 0x19345b48141069a 0x100c0ab85030856))) (q (q (w 0x289402b804d0eca 0x3743848b0b0546 0xd4297808d0cda 0x15e16f8bee809b) (w 0x13fc16883cb1429 0x15c02c81350a0a 0x1c241538a25066e 0x14bc046866d01ba)) (q (w 0x1341e7842b006a 0x98417f405d9616 0x128c3d281f90f1e 0x238c1b3836d0f16) (w 0x10ac1a6805d0e8a 0xa8c5ac82ab144a 0xf3c06e87091616 0xd4297864d009a)))) (q (q (q (w 0x16dc1af842680bb 0x1ea43fe82f30792 0xf7c15b859f0b4e 0x27205fc26107c2) (w 0x7e43c583b106b2 0x141459980d70fe2 0x1743b280bf0f1e 0x1ccc36687710c9a)) (q (w 0x1a1c1518b590526 0x3743848b0b055a 0xd4297808d0cda 0xd740bc405d809a) (w 0xd34578878b115a 0x2fe39986cd0ee2 0xf2423588ad0f15 0x96c05f8427013a))) (q (q (w 0x1ea42cf85e5056e 0xf5406b88cf0fe2 0x1b343b885051666 0xa8c5ac82930e66) (w 0x1a1c15382ab14f6 0x3743848b0b055a 0x14bc3b2804d079e 0xb9c020409d806a)) (q (w 0xb641a687450f16 0x109c193834f06ba 0x3e41e485b701aa 0x1ea43fe812b05e6) (w 0xadc02c859f0b4e 0x9841eb83e107be 0x28943b2809d0f1e 0xa4c39986cd0ee2))))))) (q (q (q (q (q (q (w 0xab434382a316b2 0x1341e780dd0e12 0x14bc1558a7b0406 0x55c58582a7006a) (w 0xd4297808d0cda 0x1e2c06b8bb08083 0x62c28781e71666 0x29ec1518b590526)) (q (w 0x1c2458582a70556 0xd4297864d01ba 0x106020805d16d2 0x143c3c783d71665) (w 0x13401a852f0a06 0x13fc3da88ca80bb 0x201c28a80d504ee 0x1e94021840e813b))) (q (q (w 0x17404e846b0946 0x1d144648287100e 0xaac53d82a3144a 0x19b406e8b0b054e) (w 0xf3c01a852f011a 0x2b45884043809a 0x103c11283a10686 0x6e429484f70142)) (q (w 0x6c4140803f0406 0xa9c1558a7b0a0a 0x23433680dd1616 0x194326804d079e) (w 0x14bc020805f0086 0x1244038403f806a 0xe0c1e5405d86ae 0x1ff40d8805d0f16)))) (q (q (q (w 0x1642d285a710c6 0xf5c1f083df056e 0x2da401f878f04c2 0x1ccc3b88a2515f6) (w 0x1c241518b590526 0x80c19b804d01ba 0x17c02180650c9a 0x14bc1558a7b0082)) (q (w 0x301c58582a7006a 0x10c032864d0406 0xd429782ab14f6 0x10402f8b0b054e) (w 0x1ac43fc840e807f 0xd9c1b682871196 0x1943a288e31192 0x1d9421581570c9a))) (q (q (w 0x2894020805f007e 0x2c2c15382ab14f6 0xd4297808d0cda 0xda01fc04d079e) (w 0x10609989b701be 0x1e2c54381f9011d 0x2d642818bd316d2 0xa9c1558a7b0546)) (q (w 0x2c5401a852f1616 0xa0407b80331666 0xd640f183d70f1e 0xe643b282911666) (w 0x50405680b9073a 0x2c54207864d16c6 0x1fc04280730022 0x43c112804100be))))) (q (q (q (q (w 0xaac53d803f140e 0x19b406e8b0b054e 0xf3c01a852f011a 0x4ca019c03b009a) (w 0xfe087807f01d2 0x2d845a9826b0c45 0x281c07c80350a5e 0x2d72020cb33021e)) (q (w 0x141c3c7804104de 0x61435e819d0a26 0xa3408981110022 0x10e01a852f0066) (w 0x38c0cd827304ad 0x1345a38548809b 0x44c08880110516 0x1043c7404d851a))) (q (q (w 0x13414685070a26 0xd429780330086 0xada021cb0b144a 0x13648580f30232) (w 0x2e7a02ec5070f1d 0x72c190851305c2 0x28941478b4703ae 0x87453380050442)) (q (w 0x102046cb0b0066 0x14bc3c7808d0a26 0x23e2838043006a 0x58a046c5070119) (w 0x2ac42b80f70072 0xcc12c8507037e 0x38c021821d0566 0x2765858127011e)))) (q (q (q (w 0xd343268039012d 0x10a40f8808b00be 0x15cc2f382bb0256 0x22fc28f408b8b46) (w 0x299c0ef808b0f7e 0xd42978b0b0f1e 0x27428380050066 0x87401a852f0eca)) (q (w 0x10c04680f9011e 0x22e0918b0b024e 0x1e2c5b481f90f89 0x193448a88e30a22) (w 0x138c21c88570f1e 0x2cc0ab8b730916 0x2c2c04585490a8e 0xcc01a852f144a))) (q (q (w 0x22e0478043043a 0x152421582e31745 0x23414480331616 0x23e04583cf0086) (w 0x23c3b283d700b9 0x2ccc01a852f0116 0x2340878a070a26 0x44c50e405d8086)) (q (w 0x10c110805d0022 0x2d6401980350a5e 0x10fc3c7404397fe 0xfbc02ecb6100b6) (w 0x1c2458583cf07e2 0x14bc07c82b30086 0x22e0878a07006a 0xdec1ba83951229)))))) (q (q (q (q (q (w 0xf341778914811b 0xe544d48412811f 0x2340ae80e5011e 0x10c04589550856) (w 0x44082810f0566 0xcc2a481110226 0x2c2c51280350a5e 0x238c0fc878a8117)) (q (w 0x55c49182bb0c9a 0x1ea402082610b3e 0x2dcc4a9878f122a 0x22c59980b311aa) (w 0x3e40218709144a 0x281c01a852f0222 0xcc2a38549021e 0x104c58540419616))) (q (q (w 0x285c12f804c8117 0x179404583b116c2 0x1ea419b85690b3e 0x254c48a878f0ae6) (w 0x23545b982af01ae 0x3e402187091666 0x281c08286870222 0xcc2a38549021e)) (q (w 0x14bc02087651616 0xe3c17a404d806a 0x13045b283cc8117 0x1474336845f01ca) (w 0x10c3848a2510ee 0x23617780350a5e 0x30c02f85710799 0x23e07c81290256)))) (q (q (q (w 0x1efc2cf89b90119 0x281c04785730f52 0xcc2a384e3021e 0xbbc02087651616) (w 0x13408881130022 0x14bc021870904c2 0xfa45b0408d806a 0x2341e783eb132a)) (q (w 0x2c2c045878f04c2 0xacc0218709144a 0x281c01a852f01f2 0x172045c04d021e) (w 0x2c2c1e783f307d6 0xacc0218709144a 0x281c01a852f01f2 0xf202ec04d021e))) (q (q (w 0x21dc11e866d01ca 0x236271878f09fe 0x4a433680c30079 0x8f4315857907d2) (w 0x17428284ff011a 0x22c5f5839505b2 0x3e40218709144a 0x281c08881130022)) (q (w 0x151c0548549021e 0x1d940828b0b0066 0x13401a852f0082 0xcc2a480430826) (w 0xe40b0403d9616 0x243c4bb4039812e 0x1e3a045c1f900bb 0x7c455c82610a0a))))) (q (q (q (q (w 0x22c326806f0072 0x1af40648b1506ae 0x1284199849d0f16 0x1043b2804d007a) (w 0x151c24581df1226 0x1c240198b0b0a92 0x4407c82b30086 0x14bc08281110226)) (q (w 0xf60878a07006a 0x90a020c0830075 0xf4207828d0172 0xf602180331616) (w 0xa34026cc0d081d 0xecc09b8b5e811b 0x13fc42b827b173e 0x260c52a82c30642))) (q (q (w 0x44c14480110396 0x234088810f020a 0x25c41bc81d7168e 0xd6c02e408d91ce) (w 0x2dcc064864d162a 0x7c41038a070022 0x43c089878b0826 0x210450080f90222)) (q (w 0x8e411e828d0d7a 0x239c245808d030a 0xcc5128b0b12e2 0x14bc01e87210086) (w 0x2d4c1e04033806a 0x111c5a340358eae 0x10e4bc869e807b 0xca02ecbc70b3d)))) (q (q (q (w 0x268419f408d8a1a 0x17642bc88010256 0xca047c3bf0bba 0xab44ec40978a02) (w 0x8042968a7a813b 0x14b440240a99062 0xb5413a40118022 0x2b616a84408157)) (q (w 0x2dc2059c53310bd 0x77452540bf909e 0x33622288f28193 0x922069c37305d9) (w 0x100c18540dd841a 0x3a60858bd081c7 0x18d2045c35b0115 0x44c51740f18a2e))) (q (q (w 0xbe1f7802e822f 0x2512074c07901d1 0x1ecc0954119838a 0x48e2858058823b) (w 0x49e046803312a6 0x4d613085010f1d 0x4de3d4859f056e 0x1a1c3848299024e)) (q (w 0x23401987210f22 0x59a09ec10501f2 0x29c1e28161889a 0x18642c2821b0756) (w 0x69c2be857b0b1a 0x16406b898115ea 0xadc0e682950a16 0x25c3ce82610576))))))))) (q (q (q (q (q (q (q (w 0x1efc2ca88150b3e 0x1df409385730f52 0x1ca434687110db2 0x130c046813d0a5a) (w 0x4c08280f90066 0x4f608981110022 0xafc1ee81590ce9 0x93a0bcc79d0776)) (q (w 0x17441c980a702c2 0xe941e482cd0b12 0x58617d84250832 0x19d40b081590ed9) (w 0x146c28f81ab04ca 0x20641c6884d09c6 0x130c3ce81790782 0x1efc09e80130066))) (q (q (w 0x2d3c3d485e50b2a 0x440938573102a 0x35c07c81130222 0x1df4082868d0776) (w 0x21320bcc0330a02 0x19b41c688fb09c6 0x1e3c1dd8033006a 0x6560ac87648317)) (q (w 0x138c28f819b87ae 0x66c4b641ab8f1e 0x62c0d5884d071a 0x1e3c06b83bb0066) (w 0x66e0cd878e8317 0x19b40cd89db0329 0x25c3c7818b04ca 0x17940bc852d0d0e)))) (q (q (q (w 0x15cc3d487bf102a 0x4f408280f9024e 0x4541148ae8824f 0x11c00d80ff0b1e) (w 0x1ea44a988cf0146 0xa4c15b88bd0b3e 0x35c3948261051a 0x4f60ac86d90e76)) (q (w 0xafc09e80c70ce9 0x35c1dd896d078a 0x1ca41308888818f 0xf7433a813d82b2) (w 0x4f20bcc3bb057e 0xe3406385dd0f6e 0x130c093879d081e 0x4f60468ad70066))) (q (q (w 0x8b400ac0150b1d 0x99436b80f512ca 0x2c4a0c5c04701ae 0x26044b2851f0032) (w 0x70c37b4019808e 0x8ba0cac0130022 0x6542aa85570c36 0xa4434680fb082e)) (q (w 0x6413087290542 0x1db421284290656 0x5e40c58675027a 0x18844a988cf008e) (w 0x15e42b585990bca 0x31c2ee881b0f6e 0x1e74207838d073e 0x2b5c09380330986))))) (q (q (q (q (w 0x1df436c873b011a 0x3ee18787a0818f 0x1ea407f8047119d 0xadc45e859f0146) (w 0x142401940ff81ae 0xcc28080c6827b 0xcc09b812c818f 0x163c3d48952826f)) (q (w 0x98448c88bd0b3e 0x1404152878f0d0e 0x35c01984c30452 0x5e6149852d0e66) (w 0x1b34019813501fd 0xa4c09b80630e66 0x2b5c093828d01ae 0x3fe063852d011a))) (q (q (w 0x7e43c789631651 0xadc15c826103e2 0x3fc4a987a90b3e 0x5e45748a7f022a) (w 0x4dc03180610ee6 0xa4c14881d50e42 0x2b5c06b8127051a 0x186063852d011a)) (q (w 0x42031c0e709c1 0xcc031839f1602 0x2c8a07fc2910386 0x3f43c7895304c2) (w 0xa940bc85010d0e 0x4400980ff14f6 0x4f421a8063073e 0xcc39080610c9a)))) (q (q (q (w 0xa340ea80c70a5a 0x2b5c09382910386 0x1bb2030c03b011a 0x1941aa40fd8152) (w 0x20c54540ff85be 0x3fc07e864c822b 0xe7c00881150e8a 0x10d43c08063071a)) (q (w 0x1dcc53f81c30066 0xa7405480c70a5a 0x49c148828d03aa 0x18401d808d15ae) (w 0xca030c0330a12 0x18402c80638a16 0x17415b4061811a 0x19d4065872904be))) (q (q (w 0x31e06f89ea80bb 0x37e08781c30022 0x1e7207ec56d0ed9 0x17633a805d07ba) (w 0x32c15b87b10069 0x14b433687210f1e 0x2cd201ac88f00ba 0x1b2a02ec0611126)) (q (w 0x2cd40878291168a 0x2a45ee412780c2 0x4401a807f053a 0xe7c09381c301be) (w 0x16404b805d071a 0xa4414981d500c6 0x18459a810f123e 0xd6046803315ae)))))) (q (q (q (q (q (w 0x1484391846117a9 0xadc4d88727040a 0x177440d87b70c42 0xb8c215405d8782) (w 0x1741e786670a86 0x29e41dd803303da 0x23402d82930522 0xe3401a828d0546)) (q (w 0xeec01980e7109a 0x1404099802d0186 0x2341dd80ef0066 0x17609985830266) (w 0x186207839f02dd 0x70c019805d00fe 0x26c2c8405d8522 0x3cc125822d075e))) (q (q (w 0xf7406582651132 0x18842ee85990ad6 0x43c02e409b9036 0x31c030405d8076) (w 0x43c148803b0386 0xf0202ec05d0066 0xf5c3e540619332 0x37e58e840c818f)) (q (w 0x128c21582cf0811 0x4040af89e707ea 0x6dc06f811511a6 0x804500877f035e) (w 0x25c40eb803d0d7a 0x20e4232805d0a66 0x13c427784f30546 0xd41dd88e709a2)))) (q (q (q (w 0xa9c526403d8066 0x17c46e40df8556 0xb7c07f83550ca6 0x7442478b1a81df) (w 0x6b458381ea8203 0x15c077805f032e 0xe341dd81010e96 0xcc1cb839f0ef6)) (q (w 0xaac1538a3f0f0e 0xd4284803b0a8e 0x234387805d0d5a 0x2db2077c033012e) (w 0x134407741018226 0x3e444440ef8066 0x35c2ee89110f6e 0xdac0b1411592da))) (q (q (w 0xd22093c77b07ea 0xb6417481270082 0x49e3bd840d062a 0x28fa099c2cf1229) (w 0x194c15582871122 0x253c03285490076 0xb7c09982d917e6 0x44430b81270e96)) (q (w 0x39c44087870226 0x213427984f10a12 0x3bc280877b0d5a 0x1741dd80350066) (w 0xae44d640ef807a 0xec05081f10406 0x253c2a482930556 0x3e409487a90b3e))))) (q (q (q (q (w 0x1c8c49f8642824f 0xec05081f10572 0x4a43d4859f024e 0x1524149830f01f2) (w 0x10341978691129e 0x2bdc32041278a12 0x1c2c2f885a9127e 0xa1c348812701ae)) (q (w 0x1524187832f0556 0x145c16c894f081a 0x44408980f90a12 0xcdc01e808d0266) (w 0xd427884f30892 0x145c1dd884d01ce 0x10a073c03301de 0x1a4414988090d66))) (q (q (w 0x253c187832f0a92 0x98448a840d059e 0x142407386950d2e 0xcdc01e805d011a) (w 0x2134278844909c6 0xd407785170776 0x22c434a40438066 0x49e09c83be81cf)) (q (w 0x6940b341339036 0x2400980ff1022 0x230c35d864301f2 0x1540ab832f0822) (w 0x255c21589551352 0x187c32f87190b0e 0x145c1e783dd07ae 0xc9c38d871301ae)))) (q (q (q (w 0x233a02ac71d05b2 0x15e42cc86210032 0xf0448885dd1036 0xcc261871300aa) (w 0xb7c0b3405581ae 0x5d44c083c50b0e 0x163c2c9881b0aaa 0x22f42cf81690146)) (q (w 0x3e41468293056e 0x233c4a9804700d2 0x10f41d5406981ae 0x59c2c285af0afe) (w 0x8ac41c82d9064e 0x8416f81a70526 0x25941e282bb056e 0x165440a859f1302))) (q (q (w 0x1a42b987a90f7e 0xf6c1e980d70a66 0x55c3224021822a 0x1984397835500ca) (w 0xf741eb8021058a 0xd42618055022a 0xe7c1c680ef007a 0x860198043072e)) (q (w 0x55c197897510a9 0x209c508842b1352 0x15638283bb079e 0x145c02a8999077d) (w 0x1c1437c82d90272 0x17401a808d0042 0xe5c1c680ef007a 0x49a010c0330086))))))) (q (q (q (q (q (q (w 0x3bc01a80331332 0x23437c8043071a 0xef419e4055807a 0x7e41b480650576) (w 0x26a4320834d0e16 0x209c50881570856 0x23437c8055079e 0x3bc28b803d0776)) (q (w 0xb4c0198043072e 0x134446540558042 0xb3c02180350066 0x14243b140a38042) (w 0x15e4034412785be 0x49c39783c50bba 0x130c05189a90e32 0x10c1cb838d007a))) (q (q (w 0x35c01082d30066 0x3bc1eb83cf00aa 0x6408a87128043 0x15e42cc8621119e) (w 0x25b448885dd1036 0x130c02a80d70042 0xe34077803d0066 0x142453a40198086)) (q (w 0xcdc4cb881b077e 0x1a92010c697071a 0x7e42ae84610a12 0x10ac354863d069a) (w 0x195c34f89a902ae 0x841e783dd07ae 0xd400c86a30d2e 0xe5c077803d00ba)))) (q (q (q (w 0xae200cc0330086 0x1edc2bc8563008a 0x1c2c1a6861303f2 0x14644d4842b016e) (w 0xcdc1dd83cf104e 0x98435a87050df6 0x23a010c5171632 0x2c6401080650272)) (q (w 0xe2010c2610a2e 0x82c2d484bf03be 0x23c02f803b0202 0xdf4284870705be) (w 0x1c141cb839f071a 0x11e409985e48073 0x1c0404e80390e16 0x174073802102ae))) (q (q (w 0x16c019838d072e 0xd4021803d0a2e 0x234077801904c2 0x9840108157104e) (w 0x10c1cb838d0776 0x39c28b805b0066 0x17401e80ef0032 0x82c6054021811a)) (q (w 0xec39181011292 0x1794467847900be 0x177440d80f90af2 0x1c641eb896d1222) (w 0x2f5201cc0d702ae 0x1be401c864301fe 0x6402d80e70042 0xcc021838d073e))))) (q (q (q (q (w 0xf402e8035011a 0x10aa00cc0ef0a2e 0x248a010c8e3158e 0x26c07c865f100e) (w 0x1c74299896d1222 0x1ba201cc3cf01ae 0xe41c6840d062a 0xcc261809d0042)) (q (w 0x1be4077805d006a 0x6438a871d011a 0x98c0b04039807a 0x16542f2851f0a36) (w 0x4c2b987a90f7e 0x3e435d8953126e 0x103c05f84e30cfa 0x130c1c6884d141a))) (q (q (w 0x1c6c38985170776 0xf5c04686f901ae 0xcc01e8a9501de 0x2364403894a8087) (w 0xc7c02f87230d76 0x179420888cf0fc6 0x177440d80f90af2 0x2a54021896d1222)) (q (w 0x1be406b871d0066 0x190c00c8715011a 0xf401c871907ae 0xf3c3e3403981de) (w 0x55c010895300b6 0x103c38c84e301f2 0xcc1c68043109a 0x3bc28b83bb006a)))) (q (q (q (w 0x1c5438e808d0df2 0x10e01c803d0032 0xdc402f84210d75 0x10444a588cf063e) (w 0x177407c8579100e 0x35c38e896d1222 0x2a5401c808d0df2 0xcc01e80190e2a)) (q (w 0x8438c40398086 0x1c5401c83cf07ae 0xf401a80330e3a 0x1eba01cc01901de) (w 0x192c0fc855d0a12 0x9c4210834d06d6 0xcc467805f11b2 0x209c1eb803d1056))) (q (q (w 0xeec0778517011a 0x10c3d4888a8087 0x252c1cb831f0d92 0xe4403840f0822) (w 0xf3c010882b152a 0xf5c01e8033006a 0x10e0778517011a 0xf12022c44d0325)) (q (w 0xeac10d8045014e 0x15442dc861d0b16 0xa5c0d381770ab2 0x167c15b82bb0456) (w 0x1ea400987bf102a 0x204436486830ae6 0x44c082895315ea 0x20ac06b804301f2)))))) (q (q (q (q (q (w 0x843b086c7104e 0xd429984c3011a 0x6428b803d0776 0xf6c1eb83cf0072) (w 0x4e0198a9501de 0x7e42ae8509080d 0xd3405d86470e8e 0x2b5421581571716)) (q (w 0x204c009873f0cc6 0xcc1e783dd07ae 0x3bc28b8035011a 0x132a009c0390032) (w 0x10e06b8061132a 0x138c2c7822b1011 0x259400d884d008e 0x164c1e1838d119e))) (q (q (w 0x265c4cc8061132a 0xd401984c3055e 0x35c07785170776 0x1bf456a8042808b) (w 0x3bc28b8035011a 0x10e00980390032 0x3e428f87c912a5 0xe34426840f09c6)) (q (w 0x145c1dd8033022a 0x156009803901de 0xd841e487b71175 0x1f3c063862b052a) (w 0x1b3a034c51f1012 0x22b42ac862b052e 0x105c1b085b7060a 0x23e0a484290656)))) (q (q (q (w 0x1efc3e884e303a1 0x1c1c230808f0bce 0xeec29980330986 0x274345826904ce) (w 0x1ad437d8517006a 0x984046870b0e06 0x10c009850901de 0x2132047c0390066)) (q (w 0xd401984f1072e 0x26e07785170776 0xd42a183331299 0x1c2c04780688147) (w 0x1c0c35a86fb0026 0x28c271809d0cf6 0x201c07c82af0b52 0xc6c01a80ef0072))) (q (q (w 0xc540468033152a 0xabc2d48a9d0086 0xc5418d880701f2 0xe404d80ef011a) (w 0x204c0198043152a 0x10446c40a3806a 0x204c3da892f0b52 0x232c2718068814f)) (q (w 0x19ec053870b011e 0x23437d86b50e06 0x2a54009803901de 0x28c16c809d0066) (w 0x10c01a88130136 0x184164804480d3 0xd403480d704c2 0x116009803901de))))) (q (q (q (q (w 0xe4077826100a9 0x3e44918be480ab 0x1a6206840f062a 0x201c1a280f9128d) (w 0xb6c3738923062a 0x1a41c683bf0782 0x1a61dd8999132a 0xc5418d894d0b51)) (q (w 0xfd4034805b1246 0x204c02a87010042 0x4c0218a95008a 0x17401a808d0066) (w 0x26c0778517007a 0x202c3f340138072 0xa54116844d056e 0xe344de84ed003e))) (q (q (w 0x21342d585cf0c36 0x138c41a85b5083a 0x147c19583ad05fa 0x18ac0a484290a42) (w 0xcc26185dd0bde 0x145c1dd80350a66 0x1a6434b86950032 0xf400980e70d42)) (q (w 0x3bc1eb808d00ba 0x17340fa83648073 0xf242bf88ad0ab2 0x1aa2021c4170656) (w 0x10c17b8361031e 0x145c0a48429069a 0x1a8434c868f0d46 0x10ec3f3404387ae)))) (q (q (w 0xf0400f80d1089a 0x16f413f838d05f6 0x6a42718559109a 0x206c3df85210a3e) (w 0xa5402185e50bce 0x145c1dd80350066 0x1a8434786950136 0x7342cc83d70032)) (w 0xe43db82b70576 0x3bc00980e70d2e 0x7e046805d007a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1135035758756839558),(9,128654806540319),(10,282270278151781426149585928201),(11,68623707732133345900019043124610875426),(12,128654806540367),(14,100067303481398),(15,1053940175849840669),(16,76473524262212790373777615),(23,1139539913442271447),(25,1982698),(26,16913350834),(27,92918531571846),(29,174),(30,128655813918807),(31,100617059295367),(32,13892706439),(36,55497419007051623021921723318199173186),(38,1089971177462849690),(43,3800421135786149404686),(44,14362787926),(45,1116998272919207993),(46,128654807130199),(48,626434233131464576856293310486),(49,1917143),(51,133051309932658),(54,932325396946477086),(56,1585329197751697487),(58,5801368372192018433410412634103822),(59,936862535235526801),(61,9335142476322786574450),(64,571996610170284746407102693518),(69,34156139256653302219358225),(70,1917111),(75,2040042),(76,16107626608),(77,128657156096087),(78,16980000925),(79,139104060088490),(80,103915661418651),(84,76170960581241830085353644),(85,1085496718383653069),(86,1139544312495554773),(88,100616723816602),(89,133050705952893),(94,133602945089690),(96,4169432588352093806640),(100,129207784300717),(102,9150670557827942711496),(103,139104529907893),(105,74962293205221808694550735),(106,14430150810),(108,86447125146319662665621518),(109,1026919683100868776),(110,76473745654670720771915854),(111,139103456174248),(113,76473487373228242582053017),(115,7084369466306188484638),(116,1026919682832326795),(117,2398346976348290105366),(118,7932924206644854997131),(120,1035928528602734689),(125,12323339334091253866566),(126,138554170409056),(129,1139543212648317103),(139,1171595),(140,9298217483318605488282),(141,9150666050926625734753),(142,2398346971950243594254),(143,9297807599670978142223),(145,16308944982),(146,36572404367796484641603598),(152,6715403057437596565643),(158,1917159),(161,9335174031211019190451),(164,1585333595798208599),(167,1139543212648243401),(173,4464404830053416173606),(178,1504289692085510214),(181,194621209395299),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(189,95117554827398),(190,99515601338502),(200,10589570575541299847193),(209,1035927981128999046),(217,101716571013289),(224,139103993348269),(228,1094503914349478027),(231,1040445325121503367),(233,1085494515534741673),(240,1085495067505189009),(263,139104060072091),(264,2951834876848101343249),(265,4169450602750334599185),(266,1540347081171591238),(274,1089971177127100555),(275,1089971177462849682),(281,12416622762),(296,133056410042454),(297,129207784562827),(298,34156139261164601313984526),(310,15772278811),(318,124528251687765581851271193),(333,129204361674767),(335,123314603015258981840576578),(340,968389930576674995),(346,888878731603387024313852297264),(351,9298167937122211668057),(352,9298240006262598221958),(363,138554572169328),(366,436896997912944662),(370,12027736550504451858438),(377,1012721392766761445256419581966),(387,76473708765686172980248776),(393,1486246156249423882),(395,96218677297201),(410,963870386419859479),(416,1139543758846927018),(419,130568453148416927244681254),(424,139104529948826),(425,932341341542989959),(426,3210102802481504575502),(436,34155069282441684479819793),(443,72846193157825370428661928),(444,1089974476131958954),(451,1040445325188653191),(453,72846193171336169176514726),(456,1585333595798167632),(457,1522279351851835410),(468,138554706690072),(469,931043344219167655751412285492),(474,1080987069696835665),(476,12617969311017995788313),(484,123314123386407213708361757),(488,139101174407338),(498,12282290311),(500,1288059732078313497),(501,1026940026482163865),(508,12617883795),(510,4169432588351825117201),(536,1058442130840871051),(539,1859799),(553,1121521666105114777),(557,109413622153383),(562,139101174382762),(568,1116992773347090489),(572,1585329197751664719),(577,129204563075226),(584,4103505916690493054526937070523963172245274690),(588,139103993176239),(591,2398324453952576544793),(595,1135039063399170220),(626,4169450606599229603919),(634,14094409907),(659,12013748371),(664,213863334035562),(668,133055269994698),(671,1089933789302071357),(677,139103993348301),(679,138555110080632),(680,14315123789751604543522),(686,4169432579004432842800),(687,235851754471504),(693,3547417),(699,103915996922010),(700,3547423),(704,217711624732778),(713,3383607),(714,3449143),(716,3547447),(717,932341341543014539),(718,80273610948675),(724,819735405792378934),(725,3187015),(728,132506923581645),(729,3252579),(733,133056679297229),(735,3187019),(736,711649014735487006),(739,945799907514769422),(740,3514703),(746,12148097178),(749,13208413754460270772294),(751,129206173704365),(752,1089975025887764626),(756,16980582581),(757,4169450606599229636687),(760,819754099772031030),(761,1089951383434608754),(762,12617859231),(763,963853886832238615),(764,3023207),(765,3449191),(766,3481959),(769,129204361674894),(773,5132063721132225748185070303608976),(774,2914918868503522131982),(775,2951834874649078087697),(779,1116972981198831736),(795,15772303565),(797,871585959134056323021737304151),(812,684627416971264024),(831,58034047809302028981575737),(841,1085466478122352670),(861,864771402066083904),(864,113260100632654),(872,4169450593402942357552),(877,1135006073687965820),(879,16979935389),(881,11879653521),(886,792729753027223687),(890,16308715667),(971,138555109081203),(975,8670793969592901386374),(976,12322934001327489499206),(977,8412692695292820635790),(979,3383655),(980,3383583),(981,2629919),(986,1085492868750647503),(987,3547457),(989,2941215),(990,2398328957551734112270),(991,3449209),(992,9298023790046486437952),(1000,13872496542763753201752),(1001,3579064711049407315990),(1003,129205234163866),(1004,16174817457),(1005,15772303567),(1006,8486322025257252274310),(1007,1089971176791556242),(1008,71032878224384719387189382),(1010,133602676392070),(1012,299615645646426784365235789894),(1014,16980025523),(1015,1139543212648366288),(1016,2398346971950243561486),(1017,103914385932352),(1022,3514721),(1023,10671538318),(1024,3481935),(1025,3579082724898160984081),(1026,1134987379708313724),(1030,1441281085119406136),(1031,1292563332980850710),(1032,2066283055127776673814),(1033,2072805),(1034,3449175),(1035,1292580927314640918),(1036,3247018808625449877526),(1037,3383639),(1039,1292563883072307222),(1040,896312544523829383),(1041,1654931),(1043,9150593984536427307062),(1044,3579064714900986707990),(1045,9150593972441799458873),(1049,932341891634380959),(1050,14315123807345938333762),(1051,129204428857510),(1052,16980418748),(1053,96217938968715),(1054,129758144315567),(1055,932341340804694166),(1057,3383631),(1058,3579064711052628934726),(1059,2744607),(1061,2941271),(1064,127005875323022),(1065,133603280724138),(1068,96768768483467),(1070,8855450582408893153424),(1073,3481969),(1075,1040445877024571527),(1076,10335445067),(1077,1026938926702100680),(1080,7651246166),(1081,129204361207883),(1085,136355750281302),(1086,8053997654),(1087,7651115062),(1089,1085495067505336495),(1095,1116998270905163831),(1096,788223404620783751),(1097,1720479),(1099,1058455325584441479),(1101,16242229475),(1102,7747988333813561507854),(1103,129207784259693),(1104,129206509420686),(1105,15772278938),(1106,129207784038539),(1108,1139543212648317098),(1109,129204428857486),(1111,139104597450987),(1114,2040035),(1115,1859767),(1116,14430060691),(1118,2398346976349900914710),(1119,16980082805),(1123,103915594293390),(1124,96218677321870),(1126,80273879416966),(1127,1288077325875011598),(1136,1693488158186602552),(1137,132506252411087),(1138,4464580488581832212505),(1139,16980541633),(1140,139104932765889),(1143,133605092835482),(1144,8855301946026721869968),(1146,1026944424662982860),(1147,1121521666642092236),(1148,864778549227216960),(1149,13872496542762007986201),(1150,136905037275306),(1151,8597218666330316988586),(1152,16309108883),(1153,133602072543379),(1154,129207784300683),(1155,1040428282691272873),(1156,12617859219),(1161,1103514961828012178),(1162,128656954998988),(1163,128457039213589584102948912),(1165,1089970077414260850),(1167,12617924767),(1168,129205032902829),(1169,1026944424662892697),(1171,9298023808193931911324),(1172,16443154602),(1173,3579064710499651502097),(1174,34156139369260888311283782),(1176,98416425255046),(1178,13577312604388730871887),(1180,1585333595798102089),(1182,788210208669253766),(1183,4169319985712931749905),(1184,3514711),(1185,129207784562858),(1191,15906521293),(1192,8929151952371149709393),(1193,1288077325875011610),(1196,3579060207452397232153),(1197,129207784546474),(1198,73148756901833528474550418),(1199,4169319983513908494353),(1200,14094516363),(1202,11437373169657520209951),(1205,1925291),(1207,100949475365906288218857546),(1208,16980476097),(1211,1288072926217846801),(1213,12322934001327489499150),(1215,8929021365024385925136),(1217,8412584591307564245127),(1218,73147133340642768407642226),(1220,34156139369251542462447686),(1221,68915892971992665942253714),(1223,1139547061408858324),(1224,11946770591),(1225,792729753094414482),(1227,15201256593968754860088),(1230,96218744242310),(1231,103365905604778),(1234,680011),(1236,1085492869623120084),(1237,827042477460455760500823244872),(1238,864790096045736000),(1239,1445699466153246734),(1241,1139547061408858329),(1242,851276548451590279),(1247,864791740279365696),(1249,139101174317210),(1250,15771844747),(1254,8486466157489234174016),(1255,1094480267869478976),(1256,1080977166776803345),(1257,1103515515208163498),(1263,1139539913509036205),(1264,96218878525582),(1266,824254950485901447),(1270,968370137823658119),(1271,14429667475),(1273,8744783635362990448843),(1274,139100369076394),(1275,129207784521903),(1276,1058442129834098823),(1279,13577348635934797389872),(1281,72846377854976078946623658),(1284,1139544862318485692),(1286,1720477),(1287,83568655515672),(1291,8634085150470546735193),(1293,127004197232670),(1296,846772947549085830),(1297,134705946468527),(1300,9298194954321929101383),(1302,6604722595743782789258),(1303,10335936651),(1304,6752296548333794738314),(1306,9298240006267967209642),(1307,9150675058121249792105),(1308,9150639029324163661929),(1309,1049465169229775018),(1310,8412584591307564245134),(1311,1116991675178483832),(1312,129205234172079),(1313,1058442681200779430),(1316,16980517037),(1317,129758144512175),(1318,124806650757288),(1319,1026921332368310440),(1320,1026919682631073959),(1321,8929151952371149840465),(1323,9150548930945954291766),(1324,13872496542763753201720),(1326,1654941),(1327,1026921331764297885),(1328,1058442130840756359),(1329,133603280740522),(1330,153824247165813226898073070772647151149090),(1332,1116980129165262968),(1333,1116977929538027640),(1334,9298240006267967250602),(1335,1085495068646301872),(1336,1058472918978519209),(1337,96768768688283),(1338,8486430102296889712670),(1339,124806986301610),(1344,792729753094529159),(1346,96768433021074),(1347,12322888959833724805134),(1348,11409891470),(1349,792729753027199111),(1350,139103992930461),(1353,1058460275534323857),(1354,1990803),(1355,932341891634380939),(1356,15772278931),(1357,12323339334091253866510),(1359,1950089428668399654),(1361,1085496716705767594),(1362,132506923409578),(1364,93698245062271110415310870),(1367,1035951623716331725),(1368,792729753094307879),(1369,1072108970797933207916078424086),(1373,1026944424595849423),(1377,9150512907648506642489),(1380,129207784521867),(1382,1026944424058912921),(1383,581900733988161334595084804235),(1384,138555110015096),(1385,1441218405574606903),(1386,9150512902143969075257),(1387,138554170064950),(1388,128655746375744),(1389,86445280471873255691771918),(1392,599221013984257034767646842902),(1394,11611095182),(1398,188022327369750),(1399,3288653839),(1401,11812552870),(1402,3209985700644520189978),(1403,93469830946951),(1404,11812552859),(1406,15772123290),(1407,129203757523079),(1409,15772041370),(1415,96218878451854),(1419,13577312604387119996945),(1420,9150404794861318774800),(1422,130305953980587),(1423,1085468127255675049),(1424,1058446529491320979),(1427,8928926761944420720733),(1428,138554573144176),(1431,1396214294466838550),(1434,138554169868318),(1435,7489887044116760707089),(1436,1058457524204880006),(1437,9335079428127026675880),(1438,8486367031562886520896),(1439,9298122867041077305433),(1444,15680196381248863199246),(1445,1116998823144915064),(1446,1089977225380692082),(1447,188030850195478),(1448,76171182140359338062487722),(1450,12953460905),(1451,1058446529558601897),(1453,100617327558790),(1459,6973693518111768363158),(1461,139104597401805),(1463,1654923),(1466,1761427),(1467,15772303499),(1469,1058471271858905303),(1470,15839617250),(1471,8412728726839155613899),(1472,1695883),(1474,76473524262212790373720271),(1479,8486322025255373201542),(1482,16174686353),(1483,16174686377),(1484,886434587192676242981432901662),(1485,11807033199947460124720),(1492,11812552846),(1493,16174686381),(1494,8486322025807343861928),(1495,1288072926217814033),(1497,34155069282443883503075345),(1499,138554707198157),(1500,129204361699470),(1501,15771967630),(1504,307043588039793474880213155906),(1506,1058446529491222663),(1508,62568515887658852229988495),(1511,8671005642625087815814),(1514,133603548512320),(1515,8892398124748231852202),(1517,13892837519),(1519,12416532649),(1520,1089974476333301930),(1521,113810125045910),(1523,11409866894),(1524,15771943054),(1526,15839617226),(1528,5718846487907151372302),(1533,175937631559736),(1534,129206710821018),(1535,1581239),(1536,12953444525),(1540,1860030078893899793),(1542,1089987120515678387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x574181806d0f45 0x1a8c557892305b2 0x1a7c0108a950a12 0x1a6c04e8677003e) (w 0x6404d80130d46 0x1741dd80350066 0xcc0468123007a 0x26cc4f984108027)) (q (w 0xa8c41c8b3a8033 0xd608f86ae803f 0x7aa01cc7ed01b5 0x6f45d6403d94da) (w 0x11606087148087 0x156003800b010d 0x1e5202ec0e70d59 0x1a6385872304c2))) (q (q (w 0xdda036cc010075 0x98445e408f840a 0x2765e481ee8137 0x28e08681090d75) (w 0x29e38380d70d49 0x1c5205bc1970075 0x1d2a05dc72306ae 0x12bc1ab874313fe)) (q (w 0x27fc2fc85da817f 0x31e0d081ee8183 0x9f2068cbfb0cbd 0x29d45cc40ef87ba) (w 0x2c5a07fc6a90d5a 0xa24009410186b6 0x2ae05588f4821b 0x12f425f8a030909)))) (q (q (q (w 0x47e5bd842a822b 0x48e019821f0025 0x49e3808af50d3d 0xd640328b490ae9) (w 0x10dc2444133975e 0x4de03f803a826b 0x4e651786f50d75 0x4dc051415f91f2)) (q (w 0x142c38b40a382be 0xd5428686f882bf 0x15e42868ada82c3 0x1054187833f0b96) (w 0x59e285871700be 0xe340b380f91139 0x142c4e6869700be 0x142447c80410e2a))) (q (q (w 0x17c02089cd02c2 0x142c38b88f90d2e 0x1f9424141618a12 0x4e60b0813882cf) (w 0x2734306830f1045 0xeec34b805f0e2a 0xe7c3ed86bb0896 0x4e407c804b0d76)) (q (w 0x57c5ea80a302c2 0x4e614e88528147 0x48c52886ed0fc9 0x2c3c0f680130066) (w 0x2f120afc8591156 0xec28680330106 0xe6409803882d3 0xcc18e882302dd))))) (q (q (q (q (w 0x226a0bac50d02d2 0xcc18e84890a22 0x21420bac1750a1a 0x226c20880510096) (w 0x5d418f803304a6 0x1f45c740518a1a 0x7fc0f44175800a 0x23c20bbc19d0376)) (q (w 0x5d401d41798302 0x63e5a884848317 0x3260e280c91469 0x288407481c30aed) (w 0x10c451686028327 0x226a0cac4831642 0x82451e803d0272 0x185a01ec1c51156))) (q (q (w 0xc3c48b419b80fa 0x294c4bb82110aea 0x19c35581cf0e92 0x71414780f90bea) (w 0x7c4103897f034f 0xacc5388b4d1482 0x6a6064889b0f26 0x3141f48265103d)) (q (w 0xfc40718bb68357 0xf0a071c0331246 0x2f020d7c2df07ae 0x1ddc39b841b082e) (w 0x12ba0d8c03308ee 0x1f5a0dbc6090a7e 0x6e614986f3021e 0x2020dec3d704a1)))) (q (q (q (w 0x73c433834b0902 0x20c1c382f10342 0x11c11880148103 0x254c07980f50496) (w 0x15e42b5859901b2 0x1aac38680d70e6e 0x1c940fc81a6802b 0x1bcc0ab81590ca2)) (q (w 0x9b43e940f38526 0x2a4c32840f58ed2 0x6f407a834d06c6 0x140c3cc80f30ed2) (w 0x1f5a079c0d70de6 0xf5c1ab87d301f2 0xda207ac2930de6 0x19440ac872504c2))) (q (q (w 0x1d2407a876902ae 0x140c3cc80d701e6 0x3cc288870c81e7 0x9440dc86ab0f26) (w 0x18ac45f88fa81e7 0x21c413283dd002a 0x561498bff0e1a 0x1efc1d584670aa1)) (q (w 0x168c30a8295052e 0x1b7c40685310d12 0x54392826b038a 0x140c3cc80f30ce2) (w 0x1bcc3bb86d30896 0x6e43c9853308ee 0x63412e8a9e802b 0x12b4530870d0c26)))))) (q (q (q (q (q (w 0x6942318651149e 0xa5c3a485510116 0x864245831d052a 0x7c407c80670d12) (w 0xa2c52589f70a62 0x71452087d70dbe 0x11dc3bc87770da6 0x1bcc4ef85330526)) (q (w 0x7141e8837881e7 0x3cc39280f597fe 0x6e435587930526 0x1bcc00a889b0f0a) (w 0x24c4083848281e7 0x27e20acc6f30be6 0xcc379815900fe 0x42c002819282b3))) (q (q (w 0x5660ac87790de6 0x2ffc5dc8ae116ad 0x120c3ef8293159e 0x2c06187790fae) (w 0x1aac03386f30386 0x566019800502b2 0x1e4a0c9c2b90e49 0x9c30141a58416)) (q (w 0x2bc241402d805a 0xcc01685f31262 0x64a057c6f302b2 0xee20acc1f10412) (w 0x7c4539419387ba 0x4ac3d4859f0572 0x2ee402f812f0d56 0xa4c07c86f3038a)))) (q (q (q (w 0xa9c03d41a78e4a 0x58c566815c80f7 0x256c539820b096e 0x1de444d80c91496) (w 0x1ec37981c50242 0x38c07b41b9834e 0x58c0ae823b047e 0x180c530891b0046)) (q (w 0x29cc01681a103b2 0x69c090877900ce 0x43c0dc86f3038a 0x4860ac86f281c7) (w 0x5660ec81db0a91 0x109a0d3c1c50065 0x167c2f282b9036e 0x45624b8114836f))) (q (q (w 0x1bcc0fe82031235 0x98440686f28373 0x6740cf80f0837b 0x1bcc02f807481e3) (w 0x26ac000831280eb 0x1242d585bf05ca 0xf7c20c8491106a 0x1ff421484271272)) (q (w 0x16942d3884310c6 0x2ff2000c3570b3e 0x1260198051181a 0xa4401485270be5) (w 0x71408b8a7303d2 0x45e37980331156 0x1bcc4a883570349 0x14ec2af419f866e))))) (q (q (q (q (w 0xae4368879b0b4e 0x6e44bf8793054e 0x7c437980890416 0x85a0d2c293022e) (w 0x6fe0ec8181053a 0x122c4218a9b1079 0x1c9402f86d1036e 0x6fc48d82011772)) (q (w 0x7c401986f30952 0x67c0d281d90526 0x2c9c21341a5822e 0x1ec3fe82a50f36) (w 0x48410285a71236 0x1bcc0cf81a50f26 0x48608b81d90526 0x19c24182350091))) (q (q (w 0xc744fb889b039e 0xcc0e281210e92 0x30240db41218de6 0x1e4c39289d10e92) (w 0xde44c2865102d2 0x7c43bc81b9011e 0x3e41458909022e 0x17d435587d700ce)) (q (w 0x1bcc01981c50242 0xb7419481b0834b 0x1d244a8833b1006 0x298404e805f0ca2) (w 0x2004127818d0c06 0x254c2b985750b2a 0x69410e870d01ae 0x86403380f91212)))) (q (q (q (w 0x7142fa86ab0516 0x4843eb81050d12 0x6c20d2c6f30066 0x183c495841905f2) (w 0x17d435580f91006 0x1f5c0828689038a 0x67c37980330242 0xfdc07b419f822e)) (q (w 0x127c0ad86710f32 0x25fc530818d004a 0x7c401986f30ca2 0x20c1a540af815e) (w 0x1c320adc31d05de 0x8741198237015e 0x1d240cf86510372 0x1aac0d2875b02b6))) (q (q (w 0xa2c2fa80670432 0x1bcc0e281210fae 0x2982057c1170066 0x19c45141178342) (w 0x26ba033c6f30102 0x17c13082b714a6 0x241c5dc87250372 0x71403d82a70546)) (q (w 0x1e64288870d002a 0x19c3a486f30a06 0x8e42a340818f26 0x204090c28b06f2) (w 0x144437981c5061e 0x1bcc0e281208103 0x1c9452986d08243 0x48403d82a30406))))))) (q (q (q (q (q (q (w 0x1164245883703e2 0x19c04089f7107a 0x1e4c37980150a22 0x40429a88fa802b) (w 0x5140a086510ce2 0x218c03a80d90e92 0x169402f87a90f7e 0x984301859f0b46)) (q (w 0x140c3cc8459037a 0x1e4c12880af0ed2 0x6a439280c90f36 0x144438686f3002a) (w 0x92c0658670802b 0x167c35585930282 0x1c9413082bb15ea 0x7c410480f90432))) (q (q (w 0x1da452087d70516 0x19e37981c5015e 0x175448d808f0229 0x19c5a680e30906) (w 0x14440e987990e1a 0x1bcc3bc81c50a06 0x121200ac01504a2 0xca033c4bd08ae)) (q (w 0x3243794015802a 0x3d203ac0151136 0x7e4368407b8546 0x122c03d872501e6) (w 0x1e4c32880751496 0x1bcc1a6837f0702 0x5444d80af0ed2 0x53c4d440758066)))) (q (q (q (w 0xffc28a407b85a2 0x2bc3b4842b07da 0x1d603a8245002a 0xe2404a809302bd) (w 0x14541ca811f0fb6 0x5444d83070a96 0x1da43bc85170de6 0x226c37980c9015e)) (q (w 0x43c3554081802a 0x3e418786510422 0x10343a4834d070a 0xe54069842b081e) (w 0x16c416c851507ce 0x1da43bc85170102 0x91400a889b015e 0x362040c0750066))) (q (q (w 0x50432886ab00ca 0x203412f867102ae 0xce42e587b70af2 0x1d2421582df069a) (w 0x256c4a1830f11ee 0x1de40e289f710fa 0x91400a889b0f0a 0x2043cc86f30066)) (q (w 0x24e39280af0ed2 0x1d2402b805f0079 0xb644a186ab11d2 0x16ec0e2814710fa) (w 0x226c3c287790a0a 0x1d43798033002a 0x2bc3b480810f32 0x12d447f403d8126))))) (q (q (q (q (w 0x1ec28380cc80af 0x14438640758926 0x40c019407b807a 0x20600a889b0de6) (w 0x9ac1ee8017132d 0xe241d181570ce2 0x1de439b86d305b2 0x2ffc39280150f0a)) (q (w 0x21fc1a6807b0e92 0x16ec04085070f32 0x144c01980af0ed2 0x262200bc03d0e1a) (w 0x263c29c848b061e 0x144c1a6801705a2 0x1d243c2887f05be 0x2043c98a3700f6))) (q (q (w 0xf43868507002a 0x3cc23088e4802f 0x1e641e786710f26 0x141c215892300ea) (w 0x1de400b80330a96 0x226c3c280af0ed2 0x1c345ff8725002a 0x38c2414017807a)) (q (w 0x125c58f8a4f0516 0xcc52581c50192 0x5444d86f30ef2 0x5c01e870d17fe) (w 0x19a418383a8802b 0xfbc1f383ed0a16 0x641cd840e802f 0x14b4336401987de)))) (q (q (q (w 0x83a03ac017007b 0x88c1548019129e 0x5c47a80130246 0xcc03a86750cd2) (w 0x142c00a4017802e 0xf601e86748033 0x1d633480171351 0x195c03283950b8d)) (q (w 0x18e44718663069a 0x5c03a842b070a 0x1d41ca8892802f 0xeec5074017802e) (w 0x1403c8b8e80eb 0x27b45ba865880f7 0x1d4122850f00f6 0x16545974075821e))) (q (q (w 0x1d603a865a80f7 0x1ea42cf80d10065 0x157457783468103 0x47c068834d0f6e) (w 0x3e4040812b0066 0x1d432b865f0cd2 0x283c447850b002a 0x141433984610776)) (q (w 0x5c337850f0cd6 0x10444ae898e80eb 0xcc1d480d516ea 0x1d4282850b0a26) (w 0x206016803a80eb 0x196a049c0c90cb5 0x142c03a82a301ea 0x10dc031809300c6)))))) (q (q (q (q (q (w 0x142400a4017802e 0x24e280801480eb 0xa8c520810d133d 0x19437e40af86a2) (w 0x1943a540cd8c82 0x33c00f40d18ca6 0xa8c057820103f6 0x8e45118012815f)) (q (w 0x7e100801f11ce 0xb0c5ff81a717c1 0x7e15180af003e 0x2bc00f81bb0681) (w 0x2be01d801f97fe 0x33e16f83591051 0x34e4b8847f07a1 0x35605a84d31225))) (q (q (w 0x5a06cc0b50a4d 0x150a00bc5f7018a 0x228403140c593a6 0x29aa071c2ef0106) (w 0x27dc3c740f3839e 0x143400a889b0a5e 0x4a029c05302ea 0x35c4a9857300f6)) (q (w 0x228407c810f0d5a 0x6340b4807b8e1e 0xc404180e30eba 0x3cc029861706a6) (w 0x4a408786ac80a7 0x4b435640f581f2 0xa4208ac05f010a 0x8d42cf87a901ea)))) (q (q (q (w 0x231c0f88a3f0572 0x2d2c393829303d6 0x16540f88aa881eb 0x1ab42b981110fe2) (w 0x21404181150c2e 0x1c3c07a805f00fa 0x1445a587270526 0x14403d4085851e)) (q (w 0x4444c981e5031a 0x214071875d0062 0x1440f280f30fba 0x14604281111326) (w 0x1441a9819b03dd 0xa42028c0850222 0x44448181810092 0x23242cd80830c2e))) (q (q (w 0x14406b875c80f7 0x7643568bad0a1e 0x24c451f870f107e 0x242414885d50442) (w 0x1ec003800b0222 0x2a5c041817a80a3 0xa3c51f81d9118e 0x14c028807b0baa)) (q (w 0x23bc3ae405180a2 0x1e545d9805381ae 0x262c04786530e4e 0x7bc0f4806b009e) (w 0xa4448180510e96 0x3a4356828f0526 0x2f4387877b0baa 0x14c4078bae80f7))))) (q (q (q (q (w 0x1ab414882190e96 0x1c3c3bd85d501d2 0x194c0f5804f031a 0x140d181ad10b2) (w 0x14e028807b017a 0x1ee4c18a811695 0x28fc45582ab15a1 0x17540f481970052)) (q (w 0x233c43d4029851e 0x167c44887a901a2 0x7c40ec82b9147e 0x1ab414980510052) (w 0x2f42ea828f0e1e 0x17543bd807b0e4e 0x232451f4029851e 0x1f94014807f136a))) (q (q (w 0xa442ea828f00a6 0x1b4444f80328053 0x2794037865306b6 0x1c9c1c583170f2a) (w 0xa4c2f08bff033a 0x226c028874b0ef6 0x14e14780070052 0x14e02985270c2d)) (q (w 0x226c02989050065 0x28fa014c2910052 0x14e2ea828f0556 0x1ee49f847b0115) (w 0x71401484330a9d 0x2ee44f08a3e810b 0x462068c1c50baa 0x17540298a3f010a)))) (q (q (q (w 0x14442f04053838a 0x654026408580aa 0xa3c2ea8291010a 0x80c0cc850901a2) (w 0x1440298029120e 0x28242a7404d838a 0x5e4057854e80a7 0x14241bc8a4100a6)) (q (w 0x14242888913038a 0x288c10f8052810b 0xa14520877b011e 0x34c0bc4053809a) (w 0x226c1bc89f70192 0x22a068c285038a 0x262c393893f10e6 0x14c3ca80d1043e))) (q (q (w 0x2d43a580f90ef6 0x1ab402682851482 0x14e0e280510ca6 0x226c3ca8b3713ed) (w 0x2140298a630716 0x1fc03786ad0ca6 0x2d4520861703ca 0x12c07c877b050a)) (q (w 0x714028874b009a 0x21608e872680a7 0x264c0f881bf1306 0x17c356808700aa) (w 0x12c07c80510ef6 0x14c1458293009a 0x1fc534408b838a 0x1bc088861681a3)))))))) (q (q (q (q (q (q (q (w 0x134068804b0116 0x7141058a728097 0x212045c04b009a 0x1544c981f10412) (w 0x14402f804b0116 0x14c145829301f2 0x13406886ad038a 0x136293891e8097)) (q (w 0x34402682830025 0x1e403f86170096 0x103c05c8990809b 0x1fc30b80d1009a) (w 0x2bc568404d80f2 0x4c3f2803280a7 0x12c005c00b000e 0x1bc0358616810b))) (q (q (w 0x14e025805280d7 0x29ca045c04b0065 0x4c091808f0512 0x1dec07c807b0f2a) (w 0x103a03dc74b0f1e 0x22c03d801309ba 0x1ac32980530e4e 0x134356804b010a)) (q (w 0x20c0058616809b 0x136025804d00fa 0x1d12029c7bb08a9 0x1e02035c74d0a5a) (w 0x1ac16f8a290a5a 0x1f60d0803a80f7 0x290a042ca390f15 0xe6c00a408b83fe)))) (q (q (q (w 0x34628680148173 0x52069c21f0029 0x137c00a40e38fca 0x3ce26c801481d3) (w 0x5207ac4db0029 0x130c113411589aa 0x47626183a08233 0x5208fc39f0029)) (q (w 0x135c00a412189ba 0x56e2618514829f 0x520afc4c31135 0x2b400a41698392) (w 0x606261898e815b 0x16ea0cac9010029 0x130c4d941978986 0x66e26182248333))) (q (q (w 0xde20cfc9cf0029 0x130c30541a38986 0x2ce26180b2834b 0x5205ec0bd0029) (w 0x8400a41438286 0x69e26187de8043 0xd02019c4c30065 0x4e400a41a98986)) (q (w 0x28e05180148273 0x30320b3c1670029 0x2e1400a41ad8986 0x5860b080148363) (w 0x52024c4c30091 0x2c643214015818a 0x6de08789ec818b 0x59a05cc0b9081d))))) (q (q (q (q (w 0x16a20dcc1c5034e 0x2c8400e41bd8a26 0x43c0db81bd0016 0x6e401980b8803b) (w 0x6dc00e824516ea 0x1e4098401d821e 0x43c00e80ed1076 0x1403c87e0803b)) (q (w 0x2e61b08a64800b 0xea076c3571089 0x14ac0198711151a 0xcd40308ad68263) (w 0xc7437c805b0276 0x283452e8153071a 0x186387805914ae 0x29741ca8b7f1575))) (q (q (w 0x5340308705141a 0x6444068ad680c3 0x2ebc3d486dd0b3e 0x1bf400c8059066a) (w 0x1a54387806100b6 0x54432081310276 0x53432e81530df2 0x2eb2030c1310126)) (q (w 0x66a098c17f0376 0x1fc063410b8216 0x4ee06c8482818f 0x5c44c8414d820e) (w 0x42c0e280c7029a 0x31e01d80330a22 0x1dca085c52b0e51 0x111c221852d16fa)))) (q (q (q (w 0x6240c381830db6 0x7600e803a829b 0x12c20a6c8130299 0xafc3ce41518c12) (w 0x5bc0b9848882a7 0x60e0a682d882df 0x23d20c3c14d07d5 0x5344354189829a)) (q (w 0x6de0a688f68323 0x3a0dcc14d1245 0x534004400f829a 0x6ee0a684528013) (w 0x260a06dc14d01b5 0x5343da41bd829a 0x70e0a68a4e837f 0x297a006c14d0019))) (q (q (w 0x53406e41c9829a 0x860a6802081bb 0x2aa0e5c14d0715 0x53404740ab829a) (w 0x5360a681b0811f 0x14a20d8c82b12c9 0x2d3a0e6c9290466 0x4f20e8c72d01ae)) (q (w 0x143c396413d88ee 0xb14455805f06aa 0x75609e87330592 0x9845a78ab30bb9) (w 0x140c396873901ae 0x4f439981c50a1e 0x1b840ea82090e26 0x19840a0872e83ab)))))) (q (q (q (q (q (w 0x7761ee83d703af 0x206c457862111c1 0x1c4c13081dd077e 0x1ce416482c5015e) (w 0x1a64287872d0a06 0x4f609e873303aa 0x4f40eac52b0e75 0xaec389413d80ea)) (q (w 0x117c26081f10412 0x18842148521069a 0x177440d87b70bca 0xb2416283d7077e) (w 0x64c40d80ee83bb 0xdcc0a386610e26 0x1ce40ee872f0282 0x4a2077c2c50126))) (q (q (w 0x17742bc80d704da 0x3bc34c80d7169e 0x78432240ef8e5a 0x113c032834d08be) (w 0x20042fe833f0672 0xb1406b8b4f0bb2 0x1cc439682cb058e 0x63414d4147827a)) (q (w 0x2004126833f03bb 0x2d3c2ee85d90b32 0x11520efc2c7058a 0x20042fe833f03ba) (w 0xb2c16382c50bb2 0xf5c049873883bb 0x7741df81410e5e 0x32c33082c50592)))) (q (q (q (w 0x1cac0a3869903be 0x4f4398872d01de 0x40c0ea40ef8032 0x4f4077814182be) (w 0x6439640ef8dc2 0x17c34c83550282 0xb2416288ab1066 0x2ca0eac1c5027a)) (q (w 0x7340498009001e 0x71455180b38376 0x15c47e41bb8e76 0x3740dd41cd838a) (w 0x97c39c8661039a 0x824102871304c2 0x71455181d503fe 0x4f412283370dc2))) (q (q (w 0x2cc33040dd81de 0x1c4c130825f0e72 0x7fc1048205092a 0x1fbc26084bb0e76) (w 0x1ce2059c1c501de 0x292c3898261116a 0x91447f80570412 0x6202bc1c5027a)) (q (w 0x11541238b4f0282 0xd3419c85c50bf6 0xb140ee80570166 0x1cc407782cb058e) (w 0x37439586e1027a 0x2ce090840e80af 0x640a38699021e 0x37602b80130066))))) (q (q (q (q (w 0x29240418a8b0011 0x48c39d80e3011e 0x1ccc29680130066 0x1cac122817500ae) (w 0x15e370813d01ba 0x1cc406ec5db0e71 0xb2c16280750126 0x1cbc0ab866081df)) (q (w 0x75c34c413d8c8a 0xefc0e8819307ae 0x50639682c9058a 0x17642fe809301b9) (w 0xb1441f80c315da 0x15c39a87310596 0x37637080190e5a 0x1ce42ed884b0281))) (q (q (w 0x37608780dc8283 0x7442ec85fd01dd 0x1cd400c80dd0d32 0xc744fb40dd80ae) (w 0x57c37080ef8066 0x51434c40dd81ba 0x11844c4414583a2 0x14142158739069a)) (q (w 0x292c24c848b0312 0x640af80330192 0x15c39a82c7058a 0x51e370872b0e62) (w 0x17ec2ed85050e71 0x51c39787a10b8a 0x1cc416582c7058a 0x37439580570e6a)))) (q (q (q (w 0x5040a18012828f 0xb14399852d0e76 0x50602b87350596 0x1cbc1ad81450c89) (w 0x17244a087a10672 0x15c39a82c7058a 0x50e0a380dd0e56 0x1fc2ce810702cd)) (q (w 0x20540e88699000a 0x180c02f833f0b8a 0x1cac3708245058e 0x11540c6814701ba) (w 0xb1416581430bfe 0x14ac39981078e62 0x41c0a041458a5a 0x1672083c1470e62))) (q (q (w 0x19145308203001e 0x122c0f485e90202 0x292c48281c50382 0x1c4c083815f0066) (w 0x6340a2873b003e 0x18442ed84550e72 0x37439581430bfe 0x1cd416582c50e62)) (q (w 0x4f206ec6e100ae 0x200412f80650f42 0x17742ec8ab306aa 0x1c4c34c81d101ae) (w 0xb14396801f018e 0x15c39a82c9058e 0x37428786e101ba 0xcc0e2852b0e76))))))) (q (q (q (q (q (q (w 0x2a642ce401f8dc2 0x1cac0e7831d16de 0x1b8401981c5003e 0x7e06e807501ba) (w 0x15e00f80d10df5 0x7c441b8a730161 0x40c24587350182 0x1ce445b87311496)) (q (w 0x1cec0e285070a22 0x15c370852b0066 0xb14165801f0df6 0x1e7c088816c803f) (w 0x57c02bc19d120a 0x24432440b18896 0xcfc12a82df06b6 0x1e7a048c1f100be))) (q (q (w 0x692060c9050d82 0x29840bc82b90526 0x210c04887150182 0x27fc30986090f6e) (w 0x3245ff85070096 0x122c30185130952 0x57c4fb830f1496 0x7140f481f10896)) (q (w 0xf5c02540918162 0x298432385070426 0x144c39f873d0182 0x7c4525848b0c06) (w 0x1a7a060c1c503d2 0x1cc16f879f17e2 0xd5c1da874f00de 0x7c404880c104aa)))) (q (q (q (w 0x7a4245830f00be 0x292c4fb85130c06 0x12a448280b1038a 0xa2a039c44b02be) (w 0x66c01d409196ce 0x306064803a8163 0x8141e6845b112d 0x7144fb89930816)) (q (w 0x69a080c03b01bb 0x144c5ba8033038a 0x11c43de41078076 0x1954394818700ca) (w 0x82c0f8820901ba 0x63c01d8a73005a 0x201435784370a0a 0x41c07c8111021e))) (q (q (w 0x1d3419183190a26 0xb62958033063a 0x19d40c380e50201 0x61410c84a70356) (w 0x68c14584850f2e 0x144c38884370a0a 0xb42fa86af0632 0xc8c088880501f2)) (q (w 0x4d4083852b0066 0xb6019896b0066 0x69a032c05f1199 0x6041e68b1d0816) (w 0xc7401682d105d6 0x2fa206ecb750066 0x3740c883cd0062 0x1414289831900be))))) (q (q (q (q (w 0x3760198b7500ca 0x2ee4006803913e9 0x3740cc8b1d0076 0x704282831d00be) (w 0xb4019850f02be 0x3765e7803a8073 0x24f44fb81a102bd 0xe445c803b0c06)) (q (w 0x2fa201cc05f0066 0x2c0a072c05f02da 0xcc49880e50222 0x1fb408c41018072) (w 0xe40408100820f 0x71c09a40398066 0xcc01c83230076 0x27842ea800c8073))) (q (q (w 0x10a080c1c51772 0xf64214404382fe 0x17c07c81008233 0x2c0a09ac8cf12a6) (w 0x2c0c005413d81c6 0x233a0a0c0d90222 0xea0a1cad30f56 0x7c00141018202)) (q (w 0x51600f83c88007 0xa7a0a3c01f05e5 0x7c05c4167803e 0x600f80008173) (w 0x26fa00fc99d0075 0x205c4a9416d97fe 0x2cfc067417581ae 0xb7c0b240cf8ebe)))) (q (q (q (w 0x224a0b2c75f06b2 0x171440a87ff042a 0x5963af82df02ca 0x1fc402813b0015) (w 0xec0b2812f00f2 0x1abc06b813280ff 0x54a03fc75f00fe 0x210c2f284290a0e)) (q (w 0x107c01a8a87025f 0x1c443af83590112 0x107c097403580fe 0x2a1c02f87fe8113) (w 0x1c443af83590112 0x30c044c03500fe 0x33c07080888187 0x1fc38880350186))) (q (q (w 0x1fe42e811c806b 0x2c7c0e580910011 0x22044c19d02ee 0x2240bc81b31242) (w 0x7a40378bff004e 0x692048c19d038a 0x144c064807f09ea 0x144412b850702be)) (q (w 0x7a404481790122 0x1bc04181c501a2 0x6740038bff004e 0x1be01d819d0c06) (w 0xea041c3570b8d 0x52c3434089837a 0x2bc3c840918836 0x24c3c740918122)))))) (q (q (q (q (q (w 0x1f443c540c387ae 0x24c1a4878f037e 0x32616d82df0e8a 0x1efc06480750f01) (w 0xe9c1d1805f0bce 0x11c00185d10726 0xf0c467801b0d9a 0x15e44a980a50066)) (q (w 0x179440d83c10bde 0x1c2406b8091084a 0x1d5c09f86a717fe 0x1d5c01980c300c6) (w 0x141450b400380c6 0x19b41f1878f083e 0x220c042401b8006 0x464290834d08be))) (q (q (w 0x165c2c987fd0c42 0x643ab80cb0496 0x25c3c782650036 0x2ffc38480030cda) (w 0x1d400982190066 0xea001c03b0066 0x4d401d401b8206 0x4d2031c579008f)) (q (w 0x21601d880d0f56 0x1d92039c0730075 0x27dc01d40038006 0x2960ff81308123) (w 0x254a021c1fd0085 0x1d2a061c0d7101e 0xe42038c0710292 0xd5c2d380010ffa)))) (q (q (q (w 0x326558803a8003 0x195203bc0770075 0x6e407b4035806a 0x139423d80ec8197) (w 0x6bc23c8782819f 0x4542a540e187ae 0x1f72076c63716d6 0x103a07bc34b1042)) (q (w 0xea081c11f016a 0x1e401d4005800a 0x456483803a80f3 0xea08cca310075) (w 0x2c7c01d411d961e 0x4be482803a823f 0xea006c00d0075 0x73c01d413183a6))) (q (q (w 0x4d624c803a8267 0xea01fc03f0075 0x72c01d40a18142 0x2a6054803a8277) (w 0xea04ec09d0075 0x45c01d408f811e 0xa6014803a822f 0xea026c04d0075)) (q (w 0x14401d404b8096 0x22e045803a80a3 0xea078c0f10075 0x3bc01d40a5814a) (w 0x15e02b803a81df 0xea07bc0f70075 0x125c033403b8086 0x18a43fe84788087))))) (q (q (q (q (w 0x162033c4610a42 0x4245f1413f8032 0x2f6c5c08119119a 0xd601a87888213) (w 0x270c23280b5020d 0x15e401c8146816b 0xf8430989cd028a 0x139449a892d0bd6)) (q (w 0x2cf438a871b0d72 0x1c9c38c86f90cfa 0xc7405a87230d2e 0x122424586df061e) (w 0x25ac0af8b7d0182 0x2dc4e2813c8233 0x29345aa8af315f2 0x3044b5806d0272))) (q (q (w 0x1e9c05d8150828b 0xc40f884511142 0x2ea406e816b031a 0x28c2d9846117ce) (w 0x1c8c39387190e3e 0x11dc29980af0b02 0x2284022414992d6 0x41401881f10f82)) (q (w 0x4045f38ba901ba 0x1c6438f80a308c2 0x5240a287230e4e 0xff2018c96b0232) (w 0x2bcc32181f102da 0x118408d80f115fe 0x26439387190e3e 0xc64b5803117fe)))) (q (q (q (w 0x12ac27484e70171 0x1efc4318a59017e 0x2fec23085a30b4a 0x1d2c35f87410e7e) (w 0x2df42458ad50e8e 0xe44bd404582be 0x182416f884300b2 0x2e62308935125a)) (q (w 0x1640f880390f79 0x69c04280f915f2 0x1c2c0a086a900d2 0x59a06ec2b312d6) (w 0x51c19d8a5909ce 0xe43d488430f7e 0x2fec02c859f0b46 0x1b1c341882b010a))) (q (q (w 0x2e4380869f0ec2 0x18c3ae40b98566 0x20c25780390c26 0x2be4205835703e2) (w 0x1c3c01486ad0ed6 0xc7406e80450172 0x2df42458489061e 0x25ac0af80c10dbe)) (q (w 0x45fd40398062 0x1d8c000c68504c2 0x1c1c3c3876f0e86 0x1b7c18e80dd0072) (w 0x57c06084890a66 0xe6018896b08ee 0x654048804102e5 0x25ac0c5831d01ee))))))))) (q (q (q (q (q (q (q (w 0x21400c873c808b 0xacc56186fd0d36 0xb7c09f4063808a 0x2143ac40838fd2) (w 0x1c2c00c86a900d2 0xb7c42240b98566 0xc3c00c805907ae 0x20c1ab848b17da)) (q (w 0x6404280588107 0xacc380869f1056 0xb7c029804681bb 0x2f9c00c818d00b2) (w 0x20c38786ad0096 0x2025c0b912d6 0x12c38387870ede 0x5ac03180b901ba))) (q (q (w 0x14cc36f85810b66 0xe4018896b08ee 0x11c29d87108003 0x1ff407f80bf00e2) (w 0x169c3d487a710c6 0x2e406e859f0b4a 0xa4c05081f10572 0x3d402c828b0522)) (q (w 0x4060842d0032 0xc44b58039008a 0xc603980988003 0x1d8c3a1835704a9) (w 0xc7402f81f10062 0x122c5f48af3061e 0x57c5be80570912 0x344000809912d6)))) (q (q (q (w 0x34402240018002 0xc618e809102be 0x1c7c023884712dd 0x1be439186970e32) (w 0x11c34d40398e2a 0x36408340458dfa 0x39457b800c808f 0xce419f83b500be)) (q (w 0x29c094404b92d6 0x11402582df14ea 0xae42cf87a91086 0x28407c811103e2) (w 0xa2c1488293054e 0x141402c8039008e 0x12240e0830f016a 0x25ac0af80c1025e))) (q (q (w 0x404980310002 0x103a000c0010a0e 0xe62ea8291035a 0xca006ca890019) (w 0xa2405940458002 0x11e02280010026 0x10400681591751 0x4091801301c6)) (q (w 0x12e5c08047008a 0x474036810502c5 0x44020800d15ca 0x2e04025800b0246) (w 0x62005c0470002 0x26940ba4011808a 0x3843c382df12de 0x2b0c40a88010bca))))) (q (q (q (q (w 0x15cc2ba87a900d2 0x10606b895315ea 0x209c23082df019d 0x1c3c38386fd0e12) (w 0x19a025c0590e16 0x1a94356805d07ae 0x2112029c6a90d36 0xc3c38a80bb139a)) (q (w 0xf5c14984110136 0x35c07c8029051e 0x86402580530082 0xa3a014c0590026) (w 0x26c093829301f2 0x1dac38c882b01ae 0x86401487010d3e 0x322014c0590026))) (q (q (w 0x24c014404180be 0x1140008011015e 0x93a014c00b008e 0x15e406b88cf0082) (w 0x2b643f940418b32 0xa4c0f889270572 0x5542968034808b 0x102001c0fd0006)) (q (w 0x10610c87b7008a 0x17743d088690789 0x35c14780410b96 0x200407d840c8083) (w 0x254c0ba8575071a 0xf4001804101f2 0x4c03d835712b2 0x2ca407e806b166a)))) (q (q (q (w 0xa4008805915ae 0x23400080470016 0x25ac00940018002 0x2e4b580328007) (w 0xe00182890166 0x57c00d802d02b5 0xa606c81a68023 0x22a2008c0110001)) (q (w 0x254c34b402d81be 0x1edc2bc82b90df2 0x20ac04287188083 0x17bc31d87010d3e) (w 0xb400c80590082 0x7c43ec8b95172e 0xa4c07c81050142 0x2b22022c28b0522))) (q (q (w 0x4f459c8b7701e6 0x36c5798a85016e 0x1140698103011e 0x405280310022) (w 0x17c09240118006 0x3434989ad0be2 0x365cb87d903e2 0x2582022c0110065)) (q (w 0x2dc01b804f0242 0x23c06d8af31752 0x11400980d30206 0x405280030022) (w 0xa60148b028023 0xd43a6404592d6 0x2be45ca852b0eda 0x25ac018801b008a)))))) (q (q (q (q (q (w 0x404988b50a0a 0x4404980330022 0x4ec0af80568023 0xd64b58b03017a) (w 0x5f404083e504ad 0xa2c01682b10466 0x44457c8bab0386 0x47c0e480350226)) (q (w 0xb60468bff12d6 0x1c8a000c0110002 0xa1400940118172 0x3e402f8100806b) (w 0x302023c129025a 0x12e04980af02be 0x13e00782ab07f1 0x76000801d02b5))) (q (q (w 0x1409e81370201 0x43c0598012800b 0x74087800500a7 0x5a409e401d8002) (w 0x46c3b1808d00e6 0x43c084802d0132 0x7600e8001007e 0x2c0c09b807916b5)) (q (w 0xa4002402d8202 0x4002c10f12d6 0x404b801c8003 0x3ba000c01d0a0e) (w 0x27bc00f401d82be 0x69a00fc15b0072 0x7e00f80070016 0x4c014c0b31605)))) (q (q (q (w 0x7c2078121003e 0xe60ab80c4803f 0xae201fca3b14dd 0x18433d87110532) (w 0x9c1e640578df2 0x85c1808bbb1672 0xbc21580950712 0x400d80b502b6)) (q (w 0x76c4ad84890062 0x10aa00dc15f16fa 0x2f5c25b815b0156 0x2be4205801b0182) (w 0x57c000848916fa 0x2c00f80330222 0x9e0bc82b08037 0xbe018810d003d))) (q (q (w 0x6e4181807702b9 0x2bc0a681830042 0x1b40544021815a 0x2cd40618ad680bb) (w 0xa2c10c809d031a 0x2abc02c8021006a 0x408281110032 0xbc00d801f01f2)) (q (w 0x34c00940218062 0x84052803f001a 0x4018802f00a2 0x3600d801f01f2) (w 0x3ac40c819f0e29 0xf3c0dc833500b6 0x184c257834d0856 0x151a010c0590082))))) (q (q (q (q (w 0x1ab2017c28b01aa 0x8430986a513fe 0x122c01782930082 0x3b40088059002a) (w 0x3e400080af0032 0x2be40f8800d0036 0x1be200ac01f12d6 0xcd402d80eb1022)) (q (w 0x5e457f818d02ae 0x8614981d90562 0xee01d86e301b5 0xfe561893f0189) (w 0x17c051830f0f7a 0x36c2538bbb17da 0x254c066405181a6 0xfc57a40618256))) (q (q (w 0x1843d4859f00ae 0xec02885df061e 0x86406980e90c6e 0x7c44b580210516) (w 0x6402c80110182 0x1abc23082b48043 0x1ab407f80e70d2e 0x4402c80210d4a)) (q (w 0xb040a2842d0032 0x2be40f880150182 0x408281130222 0x25ac00d801f01f2) (w 0x2e6c0b04011801a 0x1ea40c6859f17d2 0x16c00b80471022 0x10ac0dc815c802b)))) (q (q (q (w 0x2a940828b7d096e 0x25ac57c8b950fb2 0x8c0128be8802f 0x5407586f88043) (w 0x64c32b401580b6 0x5434a86ad14ea 0x10406585dd066a 0x20411f82930042)) (q (w 0x3d40b98a4d0516 0x1f645cb801714ee 0x44457c8aa503e2 0x3400f80f90226) (w 0x6402c80a512d6 0x4600d80010022 0x2be400ac01f021a 0x4e4057805d003e))) (q (q (w 0x8e00a80110036 0x15240a7894f1229 0x9600982850a8e 0x2bd44af80390079) (w 0x2ca456b807b0356 0x86402c8ad100d6 0x9407c80350516 0x4400c80150046)) (q (w 0x400f801b001a 0x340088025166a 0x23a006c01f0036 0x540098af901a6) (w 0x4400d801f001a 0x460228032801b 0x12a00ac00d0126 0xcc0068001002e))))))) (q (q (q (q (q (w 0x34049801502be 0x85c5ef8528802b 0x150404a83890612 0x6dc0ed802f0856) (w 0x256c5be80c1150a 0x74019811112d6 0x57c00a800d0002 0x5c01940158022)) (q (w 0x57c0008011002a 0x14a006c00d0126 0x34087801b0052 0x4e58180128023) (w 0x42002c0050019 0x2292002c005012e 0x2c0c05e8b5b02be 0x14000806f0202))) (q (q (w 0x19fc3de400d92d6 0x7c42838a3f02ae 0xdc35d88cd010e 0x1704032817b02fa) (w 0x2ffc088811315f2 0x25ac002800100de 0x23400680f90062 0xb40464001800a)) (q (w 0x40878001000a 0x160d887008003 0x454371804900a9 0x17540808001009e) (w 0x360098003034e 0x2bca008c5d50091 0x2bf400781d908b2 0x3406081a70baa)))) (q (q (q (w 0x452006c0010006 0x44043800d0dc6 0x40405881a7000e 0xcc00180130002) (w 0x22a001c00100ea 0x175406d808f0086 0x400181311606 0x403a80330016)) (q (w 0x1e4b5810d0007 0xc74088811302dd 0x1c00081330006 0x1640a186ba8017) (w 0xa2c28780af0526 0x16a42e081710582 0x1c000861700ca 0x3600181130222))) (q (q (w 0x1c0434f81430e31 0x32a007c3b50722 0x5742a18181076e 0x3c03f840d08fa) (w 0xa4c02c80410bde 0x6d40d1845d0a1e 0x4d410b817917be 0x41407c80af0352)) (q (w 0xc57c81f10222 0x17c0108081022e 0x1f45f3802b009a 0x2c0068001000e) (w 0x9c14e8088801f 0x24fc32a401183b2 0x4e29582d70e9a 0x4c00aca1b0d5d))))) (q (q (q (w 0x65c2538487061e 0x143c00881a3030a 0x2be40068117001e 0xc07c8001020a) (w 0x36019800b000e 0x22a4249809f1499 0x4604388cc801f 0x167c14982b90215)) (q (w 0x16c57a40138f52 0x8dc00280570196 0x18ec009828b0432 0x1ea42ca859f0bca) (w 0x5411980610ae6 0x84004850f00b2 0x2eac00780110102 0x2be40f887d9172a))) (q (w 0x4140888113154a 0x34098800301f2 0xcc0058001000e 0x4288800100ea) (w 0x1d2001c0010a06 0x18001018e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h59 h61 h80 h93 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1213,Z2267,Z3792⟩,⟨Z344,Z1440,Z2745,Z3950⟩,⟨(R u93 Z650 93),(R u98 Z1826 98),(R u127 (R u123 Z3045 123) 127),Z4041⟩,⟨(R u82 Z907 82),Z2055,Z3495,Z4153⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1273 93),Z2446,Z3858⟩,⟨(R u1 Z421 1),(R u93 Z1529 93),Z2799,Z3973⟩,⟨(R u80 Z700 80),Z1894,(R (R Z3096 u59 59) u64 64),Z4074⟩,⟨Z962,(R Z2114 u97 97),Z3615,Z962⟩⟩,⟨⟨Z186,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R Z510 u66 66),(R u80 Z1649 80),(R (R Z2910 u119 119) u128 128),Z3994⟩,⟨(R u80 Z810 80),Z1988,Z3221,Z4106⟩,⟨(R u93 Z1058 93),(R (R Z2193 u47 47) u59 59),Z3668,(R u93 Z1058 93)⟩⟩,⟨⟨Z302,Z1401,Z2652,Z3926⟩,⟨Z544,Z1764,(R Z2963 u125 125),(R Z4020 u23 23)⟩,⟨(R u80 Z826 80),Z2028,Z3339,Z4133⟩,⟨Z1156,Z2240,Z3745,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1217,Z2273,Z3826⟩,⟨Z353,(R u93 Z1490 93),(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u109 Z657 109),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),Z4045⟩,⟨(R u82 Z914 82),Z2060,Z3506,Z4157⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3863⟩,⟨(R u65 Z437 65),(R u93 Z1534 93),Z2859,Z3977⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1910 34),(R Z3123 u128 128),Z4078⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3619,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨Z521,(R u34 (R u1 Z1668 1) 34),(R u61 Z2919 61),Z4000⟩,⟨(R u80 Z814 80),(R (R Z2009 u111 111) u119 119),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4111⟩,⟨(R u93 Z1069 93),(R u123 Z2210 123),Z3686,(R u93 Z1069 93)⟩⟩,⟨⟨Z318,Z1412,Z2680,Z3933⟩,⟨Z555,Z1779,Z2969,(R Z4026 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z3434,Z4138⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3761,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1226,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3831⟩,⟨(R u80 Z387 80),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2778,Z3962⟩,⟨(R u109 (R u93 Z663 93) 109),Z1868,(R u127 (R u123 Z3062 123) 127),Z4049⟩,⟨(R Z938 u23 23),Z2080,Z3561,Z4161⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1305 18),Z2513,Z3868⟩,⟨(R u65 Z446 65),Z1552,(R (R Z2884 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R u80 Z755 80),(R u98 Z1937 98),(R u61 (R (R Z3149 u29 29) u45 45) 61),Z4091⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3635,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u123 Z1371 123),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z528,(R u98 Z1736 98),(R u123 Z2941 123),Z4010⟩,⟨(R u80 Z818 80),Z2014,Z3323,Z4116⟩,⟨(R u18 Z1094 18),Z2224,Z3703,(R u18 Z1094 18)⟩⟩,⟨⟨Z333,Z1425,Z2693,Z3937⟩,⟨Z565,Z1791,Z2997,(R Z4030 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3460,Z4143⟩,⟨Z1182,Z2256,Z3765,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,Z2344,Z3847⟩,⟨Z406,Z1516,Z2787,Z3967⟩,⟨Z690,(R u109 Z1886 109),Z3091,Z4070⟩,⟨Z950,(R u109 Z2097 109),Z3579,Z4165⟩⟩,⟨⟨Z172,(R u82 Z1323 82),(R Z2539 u97 97),Z3895⟩,⟨(R u65 Z452 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2904,Z3987⟩,⟨(R u80 Z806 80),(R (R Z1979 u47 47) u55 55),(R u61 Z3184 61),Z4099⟩,⟨Z1021,(R Z2166 u110 110),Z3642,Z1021⟩⟩,⟨⟨Z261,Z1394,(R u123 Z2635 123),Z3921⟩,⟨Z533,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2952 123),Z4015⟩,⟨(R u80 Z822 80),Z2020,Z3328,Z4120⟩,⟨(R u82 Z1113 82),Z2230,Z3721,(R u82 Z1113 82)⟩⟩,⟨⟨Z340,Z1433,(R u61 Z2705 61),(R Z3943 u23 23)⟩,⟨Z618,(R u34 Z1801 34),Z3004,Z4035⟩,⟨(R u82 Z901 82),Z2051,Z3467,Z4148⟩,⟨Z1202,Z2261,Z3784,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,Z2268,Z3813⟩,⟨Z345,(R u93 Z1478 93),(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨(R u93 Z652 93),(R u98 Z1827 98),(R u127 (R u123 Z3049 123) 127),Z4042⟩,⟨(R u82 Z909 82),Z2056,Z3496,Z4154⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1274 93),(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨(R u1 Z423 1),(R u93 Z1530 93),Z2802,Z3974⟩,⟨Z724,(R u109 Z1898 109),(R u123 Z3099 123),Z4075⟩,⟨Z967,Z2117,Z3616,Z967⟩⟩,⟨⟨Z187,(R u82 Z1334 82),(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),Z2912,Z3995⟩,⟨(R u80 Z811 80),(R (R Z2005 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4108⟩,⟨(R u93 Z1063 93),(R (R Z2195 u47 47) u59 59),Z3680,(R u93 Z1063 93)⟩⟩,⟨⟨Z305,Z1403,Z2654,Z3928⟩,⟨Z546,Z1769,Z2965,(R Z4022 u23 23)⟩,⟨(R u80 Z827 80),Z2031,Z3399,Z4135⟩,⟨Z1158,Z2242,Z3756,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1218,(R u109 Z2320 109),Z3828⟩,⟨Z363,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2753,Z3959⟩,⟨(R u93 Z658 93),(R u98 Z1839 98),(R u127 (R u123 Z3056 123) 127),Z4046⟩,⟨(R u82 (R Z916 u66 66) 82),Z2063,Z3553,Z4158⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1293 18),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3864⟩,⟨(R u65 Z440 65),(R u93 Z1535 93),(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1916 34),(R u63 (R u61 Z3125 61) 63),Z4079⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3620,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),Z2594,Z3909⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z2922,Z4006⟩,⟨(R u80 Z815 80),(R (R Z2010 u111 111) u119 119),Z3317,Z4112⟩,⟨Z1072,(R u123 Z2212 123),Z3688,Z1072⟩⟩,⟨⟨Z329,Z1413,Z2690,Z3934⟩,⟨Z556,Z1781,Z2977,(R Z4027 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,Z3439,Z4139⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,Z3762,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1228,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3832⟩,⟨(R u80 Z388 80),Z1500,Z2781,(R Z3963 u23 23)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z1877 u45 45),(R u127 (R u123 Z3063 123) 127),Z4065⟩,⟨(R Z940 u23 23),(R Z2089 u45 45),Z3572,Z4162⟩⟩,⟨⟨Z141,(R u82 Z1316 82),Z2525,Z3869⟩,⟨(R u65 Z447 65),Z1606,Z2897,(R Z3982 u23 23)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1943 98),Z3177,Z4093⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3637,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z529,(R u98 Z1737 98),(R u123 Z2942 123),Z4011⟩,⟨(R u80 Z819 80),Z2016,Z3324,Z4117⟩,⟨(R u82 Z1103 82),Z2226,Z3706,(R u82 Z1103 82)⟩⟩,⟨⟨Z334,Z1428,Z2697,Z3938⟩,⟨(R Z588 u16 16),(R Z1794 u97 97),Z2998,(R Z4031 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2045,Z3463,Z4144⟩,⟨Z1197,Z2257,Z3769,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1260 u29 29),Z2345,Z3848⟩,⟨(R u1 Z414 1),(R Z1525 u29 29),Z2788,Z3969⟩,⟨Z691,(R u109 Z1887 109),(R (R Z3092 u59 59) u64 64),Z4071⟩,⟨Z951,(R u109 Z2102 109),Z3602,Z4166⟩⟩,⟨⟨Z174,(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z460,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z3988⟩,⟨(R u80 Z807 80),(R (R Z1982 u47 47) u55 55),(R u61 Z3185 61),Z4101⟩,⟨(R u93 Z1051 93),Z2170,Z3649,(R u93 Z1051 93)⟩⟩,⟨⟨Z262,Z1395,(R u123 Z2640 123),(R Z3922 u23 23)⟩,⟨Z539,Z1746,(R u123 Z2953 123),Z4016⟩,⟨(R u80 Z823 80),Z2021,Z3333,Z4121⟩,⟨(R u82 Z1115 82),Z2231,Z3722,(R u82 Z1115 82)⟩⟩,⟨⟨Z341,Z1437,(R u61 Z2708 61),Z3944⟩,⟨Z619,(R u34 Z1802 34),Z3010,Z4036⟩,⟨(R u82 Z902 82),Z2052,Z3488,Z4150⟩,⟨Z1210,Z2262,Z3787,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2269,Z3817⟩,⟨Z346,(R u93 Z1479 93),(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R u109 (R u93 Z654 93) 109),(R u98 Z1828 98),(R u127 (R u123 Z3050 123) 127),Z4043⟩,⟨(R u82 Z910 82),Z2057,Z3500,Z4155⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1280 93),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u1 Z424 1),(R u93 Z1532 93),Z2804,Z3975⟩,⟨(R (R Z745 u16 16) u31 31),(R Z1901 u97 97),(R u123 Z3100 123),Z4076⟩,⟨Z970,(R u34 Z2122 34),Z3617,Z970⟩⟩,⟨⟨(R u1 Z199 1),Z1341,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),(R u61 Z2917 61),Z3996⟩,⟨(R u80 Z812 80),(R Z2007 u119 119),(R (R Z3225 u125 125) u128 128),Z4109⟩,⟨(R u93 Z1064 93),(R (R Z2196 u47 47) u59 59),Z3683,(R u93 Z1064 93)⟩⟩,⟨⟨Z309,Z1404,Z2656,Z3929⟩,⟨Z547,Z1770,Z2966,(R Z4023 u23 23)⟩,⟨(R u80 Z829 80),Z2034,Z3420,Z4136⟩,⟨Z1161,Z2247,Z3758,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1223,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3829⟩,⟨(R Z377 u16 16),(R (R (R u93 Z1496 93) u95 95) u125 125),Z2755,Z3960⟩,⟨(R u109 Z659 109),Z1850,(R u127 (R u123 Z3057 123) 127),Z4047⟩,⟨Z917,Z2064,Z3559,Z4159⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2488,Z3865⟩,⟨(R u65 Z441 65),(R u93 Z1536 93),(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1922 34),(R u63 (R u61 Z3126 61) 63),Z4081⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3632,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),Z2604,Z3913⟩,⟨Z524,(R u34 (R Z1729 u2 2) 34),(R u61 Z2931 61),Z4007⟩,⟨(R u80 Z816 80),Z2011,Z3319,Z4113⟩,⟨(R u18 Z1087 18),(R Z2218 u111 111),Z3690,(R u18 Z1087 18)⟩⟩,⟨⟨Z330,Z1421,Z2691,Z3935⟩,⟨Z557,Z1789,Z2990,(R Z4028 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3445,Z4140⟩,⟨(R (R Z1180 u95 95) u119 119),Z2254,Z3763,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1231,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3842⟩,⟨(R u80 Z399 80),Z1512,Z2782,Z3964⟩,⟨Z671,(R u109 Z1880 109),(R u123 Z3068 123),Z4067⟩,⟨Z948,(R u109 Z2091 109),Z3575,Z4163⟩⟩,⟨⟨Z146,(R u82 Z1319 82),(R Z2537 u97 97),Z3875⟩,⟨(R u65 Z449 65),(R (R Z1628 u31 31) u64 64),Z2898,Z3983⟩,⟨(R u80 Z804 80),(R u98 Z1950 98),(R u61 Z3182 61),Z4095⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u123 Z1382 123),(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨Z530,(R u98 Z1739 98),Z2946,Z4012⟩,⟨(R u80 Z820 80),Z2017,Z3325,Z4118⟩,⟨(R u82 Z1107 82),Z2228,Z3716,(R u82 Z1107 82)⟩⟩,⟨⟨Z335,Z1429,Z2699,Z3939⟩,⟨(R Z590 u16 16),(R Z1796 u97 97),Z3001,(R Z4032 u23 23)⟩,⟨(R u18 Z891 18),Z2046,Z3464,Z4146⟩,⟨Z1199,Z2258,Z3773,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u93 Z1262 93),(R Z2354 u45 45),Z3849⟩,⟨(R u1 Z417 1),(R u93 Z1527 93),Z2793,Z3970⟩,⟨(R Z692 u16 16),(R u109 Z1892 109),(R (R Z3093 u59 59) u64 64),Z4072⟩,⟨Z960,(R u109 Z2103 109),Z3613,Z4167⟩⟩,⟨⟨Z176,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨Z472,(R (R Z1632 u16 16) u64 64),(R (R Z2907 u119 119) u128 128),Z3991⟩,⟨(R u80 Z808 80),(R (R Z1983 u47 47) u55 55),Z3195,Z4103⟩,⟨Z1053,Z2179,Z3651,Z1053⟩⟩,⟨⟨(R Z298 u66 66),Z1399,(R Z2643 u119 119),Z3923⟩,⟨Z541,Z1751,(R u123 Z2954 123),(R Z4017 u23 23)⟩,⟨(R u80 Z824 80),Z2025,Z3335,Z4122⟩,⟨(R u82 Z1120 82),Z2233,Z3724,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1438,Z2732,Z3946⟩,⟨Z620,(R u34 Z1811 34),Z3013,Z4038⟩,⟨(R u82 Z903 82),Z2053,Z3489,Z4151⟩,⟨Z1211,Z2265,Z3789,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,Z2271,Z3823⟩,⟨Z348,(R u93 Z1481 93),(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u93 Z656 93),(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),Z4044⟩,⟨(R u82 Z912 82),Z2058,Z3505,Z4156⟩⟩,⟨⟨(R u65 Z125 65),Z1285,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3862⟩,⟨(R u1 Z426 1),(R u93 Z1533 93),Z2805,Z3976⟩,⟨(R (R Z746 u16 16) u47 47),Z1905,Z3112,Z4077⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3618,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1349,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),(R u61 Z2918 61),Z3999⟩,⟨(R u80 Z813 80),(R (R Z2008 u111 111) u119 119),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4110⟩,⟨Z1065,(R u123 Z2199 123),Z3684,Z1065⟩⟩,⟨⟨Z315,Z1407,Z2665,Z3931⟩,⟨Z550,Z1777,Z2968,(R Z4025 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,Z3430,Z4137⟩,⟨(R Z1176 u95 95),Z2250,Z3760,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3830⟩,⟨(R Z378 u16 16),(R (R (R u93 Z1497 93) u95 95) u125 125),Z2767,Z3961⟩,⟨(R u109 (R u93 Z660 93) 109),Z1852,(R u127 (R u123 Z3061 123) 127),Z4048⟩,⟨Z926,Z2067,Z3560,Z4160⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),Z2499,Z3866⟩,⟨(R u65 Z443 65),Z1541,(R (R Z2883 u55 55) u64 64),Z3980⟩,⟨(R u80 Z752 80),(R u98 Z1932 98),(R u63 (R u61 Z3135 61) 63),Z4085⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3633,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z525,(R u98 Z1735 98),(R u123 Z2940 123),Z4008⟩,⟨(R u80 Z817 80),Z2013,Z3321,Z4115⟩,⟨(R u18 Z1089 18),Z2223,Z3697,(R u18 Z1089 18)⟩⟩,⟨⟨Z332,Z1423,Z2692,Z3936⟩,⟨Z562,Z1790,Z2992,(R Z4029 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3452,Z4141⟩,⟨(R (R Z1181 u95 95) u119 119),Z2255,Z3764,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1234,Z2342,Z3843⟩,⟨Z402,Z1514,Z2783,Z3966⟩,⟨Z679,Z1881,Z3071,Z4068⟩,⟨Z949,(R u109 Z2096 109),Z3578,Z4164⟩⟩,⟨⟨Z159,(R u82 Z1322 82),(R Z2538 u97 97),Z3881⟩,⟨(R u65 Z450 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2901,Z3984⟩,⟨(R u80 Z805 80),Z1958,(R u61 Z3183 61),Z4097⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3641,(R u82 Z1011 82)⟩⟩,⟨⟨Z255,(R Z1388 u95 95),Z2624,Z3919⟩,⟨Z531,(R u98 Z1740 98),Z2948,Z4014⟩,⟨(R u80 Z821 80),Z2019,Z3327,Z4119⟩,⟨(R u82 Z1109 82),Z2229,Z3719,(R u82 Z1109 82)⟩⟩,⟨⟨Z336,Z1432,Z2700,Z3940⟩,⟨Z615,Z1799,Z3003,(R Z4033 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3465,Z4147⟩,⟨Z1200,Z2259,Z3774,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u93 Z1268 93),Z2435,Z3854⟩,⟨(R u1 Z420 1),(R u93 Z1528 93),Z2794,Z3972⟩,⟨(R Z695 u16 16),(R u109 Z1893 109),(R (R Z3094 u59 59) u64 64),Z4073⟩,⟨Z961,(R u109 Z2109 109),Z3614,Z961⟩⟩,⟨⟨Z184,(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),(R Z3900 u23 23)⟩,⟨(R Z483 u2 2),(R u80 Z1646 80),(R (R Z2909 u119 119) u128 128),Z3993⟩,⟨(R u80 Z809 80),(R (R Z1984 u47 47) u55 55),Z3197,Z4105⟩,⟨(R u93 Z1057 93),(R (R Z2191 u47 47) u59 59),Z3661,(R u93 Z1057 93)⟩⟩,⟨⟨Z300,Z1400,Z2647,Z3925⟩,⟨Z543,Z1763,Z2958,(R Z4019 u23 23)⟩,⟨(R u80 Z825 80),Z2026,Z3337,Z4123⟩,⟨(R u82 Z1121 82),Z2235,Z3726,(R u82 Z1121 82)⟩⟩,⟨⟨Z343,Z1439,Z2736,Z3949⟩,⟨(R (R Z643 u29 29) u45 45),(R u34 Z1813 34),Z3015,Z4039⟩,⟨(R u82 Z906 82),Z2054,Z3493,Z4152⟩,⟨Z1212,Z2266,Z3791,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
