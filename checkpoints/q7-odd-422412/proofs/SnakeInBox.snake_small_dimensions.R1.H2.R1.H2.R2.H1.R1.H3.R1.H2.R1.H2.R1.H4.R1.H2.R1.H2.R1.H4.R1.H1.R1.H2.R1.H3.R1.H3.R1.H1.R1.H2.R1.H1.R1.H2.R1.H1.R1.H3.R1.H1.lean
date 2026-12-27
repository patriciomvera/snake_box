import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2400970 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1499311) (lf 133056343859362) (lf 3539327)) (node (lf 14161191059) (lf 129206509478091) (lf 70926084186217) (lf 126454441230366)) (node (lf 88521357631641) (lf 8265082710607389065360) (lf 3187075) (lf 133053390143546)) (node (lf 62126769446929) (lf 119311441764505) (lf 3359063) (lf 62126769446929))) (node (node (lf 10134610055) (lf 1745097) (lf 127558852591782) (lf 128652524994576)) (node (lf 30238650327047) (lf 15906480331) (lf 1990771) (lf 14630469667)) (node (lf 1859747) (lf 133605361361107) (lf 3326223) (lf 123159127523406)) (node (lf 133603213615283) (lf 9150593986187708924056) (lf 3162467) (lf 133603213615283))) (node (node (lf 43432789811215) (lf 118210990497927) (lf 136904835670185) (lf 131951596797976)) (node (lf 1253401) (lf 114363102478478) (lf 16712114419) (lf 1425475)) (node (lf 6715398561535624495238) (lf 16443449557) (lf 3277107) (lf 128657491050586)) (node (lf 1396146124410372118) (lf 15101239453) (lf 3539307) (lf 1396146124410372118))) (node (node (lf 114908697059465) (lf 14564270279) (lf 129758144315562) (lf 15704752234)) (node (lf 10551960966121102950414) (lf 132505178595533) (lf 136905641238713) (lf 123157516910646)) (node (lf 129204227498123) (lf 972895731106496662) (lf 3227973) (lf 136354877866086)) (node (lf 136901614182553) (lf 6375989279) (lf 3277173) (lf 136901614182553)))) (node (node (node (lf 1204363) (lf 4362543153) (lf 893029) (lf 9663963152)) (node (lf 945853788350218387) (lf 129207314800843) (lf 13577380161132188991536) (lf 136350046027806)) (node (lf 123705863954577) (lf 63227757764691) (lf 3252619) (lf 14630469696)) (node (lf 132503030849681) (lf 136903762043081) (lf 3490135) (lf 132503030849681))) (node (node (lf 13355901063) (lf 56630151028807) (lf 66527500755017) (lf 86871619387416)) (node (lf 118207768879251) (lf 1695823) (lf 1666395641519816754) (lf 15435874339)) (node (lf 1482915) (lf 133605361344659) (lf 3473695) (lf 131955220676686)) (node (lf 133603213598867) (lf 14698569931) (lf 3424615) (lf 133603213598867))) (node (node (lf 113809185431691) (lf 127007486173319) (lf 1117024664621220008) (lf 1335452)) (node (lf 7969822190145161576596) (lf 53331750412365) (lf 16443662517) (lf 15033811040)) (node (lf 12416524455) (lf 48934106488855) (lf 3473719) (lf 15033213024)) (node (lf 12416639143) (lf 1745053) (lf 3342701) (lf 12416639143))) (node (node (lf 936836693155233928) (lf 15638077641) (lf 1639370194860933196) (lf 10603487262)) (node (lf 87971601760398) (lf 114912858284177) (lf 136904768684216) (lf 131953610063926)) (node (lf 8633859947400709554314) (lf 53332287348821) (lf 3162439) (lf 136355548954736)) (node (lf 1116994424628641944) (lf 12987084341976450662432) (lf 3375481) (lf 1116994424628641944)))) (node (node (node (lf 1543626759) (lf 11806492703664302850080) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 954862087519248530) (lf 981897982156300426) (lf 132507057856689) (lf 12215148598)) (node (lf 123705863905425) (lf 63227757748243) (lf 3326211) (lf 15704342592)) (node (lf 1080961229026328744) (lf 123709622493337) (lf 3391835) (lf 1080961229026328744))) (node (node (lf 110511187435657) (lf 56630687883271) (lf 13282196226605860028488) (lf 102264782405656)) (node (lf 118209782161559) (lf 12322848423588720623630) (lf 134156727894226) (lf 16107044899)) (node (lf 98967590600866) (lf 5973385299) (lf 3195173) (lf 123159664394326)) (node (lf 16443154611) (lf 1843419) (lf 3228009) (lf 16443154611))) (node (node (lf 113811198713999) (lf 1035945575462789254) (lf 1630362445917470762) (lf 1278016)) (node (lf 3959676947) (lf 62128917192783) (lf 2039929) (lf 16107552880)) (node (lf 12416524425) (lf 12617996333166656798742) (lf 3277117) (lf 133055940280416)) (node (lf 35737953558553) (lf 6510338135) (lf 3457393) (lf 35737953558553))) (node (node (lf 1204243) (lf 15638012041) (lf 132507057873069) (lf 102265185058846)) (node (lf 53328528793625) (lf 132506252353741) (lf 25636634718) (lf 113262180548666)) (node (lf 15906250925) (lf 66526426882073) (lf 3162443) (lf 15906250925)) (node (lf 3959840811) (lf 123709555343520) (lf 3219847) (lf 3959840811)))) (node (node (node (lf 4764917767) (lf 811075) (lf 128108608643271) (lf 119856431841296)) (node (lf 47832447000599) (lf 7315497035) (lf 132506990739632) (lf 1335360)) (node (lf 811043) (lf 102158438020455122562727954) (lf 3514795) (lf 14630469699)) (node (lf 63225878470707) (lf 136904298930329) (lf 3440993) (lf 63225878470707))) (node (node (lf 13624270987) (lf 118211393167559) (lf 136904835915977) (lf 119856968712216)) (node (lf 118209782210711) (lf 114912858300559) (lf 2007157) (lf 16644333688)) (node (lf 1324114368157466630) (lf 1745107) (lf 3326245) (lf 136353804124246)) (node (lf 31339772796967) (lf 1794253) (lf 3391851) (lf 31339772796967))) (node (node (lf 113810124955783) (lf 5973352521) (lf 130307900137643) (lf 14631010394)) (node (lf 155037179789330) (lf 53331750395921) (lf 13872528070710125199416) (lf 12214337590)) (node (lf 1400875) (lf 118211661586583) (lf 3522881) (lf 16107044965)) (node (lf 136901614297269) (lf 6376087631) (lf 3473779) (lf 136901614297269))) (node (node (lf 417811) (lf 58829979623499) (lf 16175177901) (lf 117658348077086)) (node (lf 35736342700049) (lf 123709085524113) (lf 8657969249) (lf 12483076154)) (node (lf 11745452175) (lf 103971162662587912732344344) (lf 3490127) (lf 11745452175)) (node (lf 2588736) (lf 106994141352965631956762658) (lf 3408255) (lf 2588736))))) (node (node (node (node (lf 1138823) (lf 1499295) (lf 133056612294818) (lf 83572547584016)) (node (lf 12013723795) (lf 113813212455051) (lf 62129722695761) (lf 128653464518686)) (node (lf 88521357631633) (lf 8855446076609772716176) (lf 3195139) (lf 136351925076026)) (node (lf 167133284016144) (lf 123709622509769) (lf 3408215) (lf 167133284016144))) (node (node (lf 11208351879) (lf 1745101) (lf 127008761233574) (lf 131951059927056)) (node (lf 47830836371463) (lf 1712333) (lf 64329148555347) (lf 14631067738)) (node (lf 19596607522) (lf 133605361377491) (lf 3277083) (lf 13825253454)) (node (lf 133602810945683) (lf 1794139) (lf 3309923) (lf 133602810945683))) (node (node (lf 43432789794823) (lf 127007083520135) (lf 1117024664621465768) (lf 136349643374616)) (node (lf 101715631349911) (lf 114363102445710) (lf 136905641320661) (lf 13825851470)) (node (lf 8486322021408760414342) (lf 2007253) (lf 3359031) (lf 131956025983066)) (node (lf 12416639155) (lf 1843405) (lf 3178861) (lf 12416639155))) (node (node (lf 97317584773263) (lf 15638012103) (lf 129207784521898) (lf 16107405424)) (node (lf 10805829783) (lf 114912858316945) (lf 136905574121688) (lf 12214640694)) (node (lf 102816082649227) (lf 118761685827734) (lf 3260741) (lf 131957099724906)) (node (lf 833265998702641304) (lf 1843297) (lf 3309941) (lf 833265998702641304)))) (node (node (node (lf 1335435) (lf 4362543137) (lf 958565) (lf 10939924496)) (node (lf 86321931657363) (lf 120410416439435) (lf 13577380161132188794928) (lf 1425443)) (node (lf 88521223381137) (lf 63228026200147) (lf 3260675) (lf 15033172032)) (node (lf 132503030833297) (lf 119311441666201) (lf 3178841) (lf 132503030833297))) (node (node (lf 13356032135) (lf 56630687948871) (lf 66528037642313) (lf 10200834072)) (node (lf 87421443301511) (lf 44535523139655) (lf 1666395641519685682) (lf 15436374118)) (node (lf 1417385) (lf 981902380739747986) (lf 3490079) (lf 133054732320846)) (node (lf 6863008549520194945170) (lf 14698561738) (lf 3457383) (lf 6863008549520194945170))) (node (node (lf 87420906365063) (lf 127008023044231) (lf 1925227) (lf 1425564)) (node (lf 7969822186296669536392) (lf 62127843434573) (lf 16712114389) (lf 1425509)) (node (lf 15637749927) (lf 47834326425623) (lf 3506487) (lf 126458870415456)) (node (lf 12282388631) (lf 1679517) (lf 3285391) (lf 12282388631))) (node (node (lf 936845489248256136) (lf 14027399305) (lf 1639371844329701452) (lf 10940039198)) (node (lf 1318945) (lf 132506252353743) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 8633913990596238000266) (lf 53332287348809) (lf 3211591) (lf 8633913990596238000266)) (node (lf 1531963) (lf 12987084341976450596896) (lf 3424633) (lf 1531963)))) (node (node (node (lf 2617368583) (lf 581699) (lf 1612345848116297766) (lf 9664200720)) (node (lf 1237015) (lf 1053962173263995018) (lf 132507057660081) (lf 12482723875)) (node (lf 319523) (lf 63228026183699) (lf 3350935) (lf 16107044928)) (node (lf 1080961229026328720) (lf 136903762026649) (lf 3490139) (lf 1080961229026328720))) (node (node (lf 900803498022609030) (lf 98530627489893313900199942) (lf 136905372803303) (lf 10201071640)) (node (lf 118208171532435) (lf 12322848423588720590862) (lf 134156727894194) (lf 16107462768)) (node (lf 1368103) (lf 7852433491) (lf 3227941) (lf 14362124374)) (node (lf 12416622741) (lf 15101288605) (lf 3260777) (lf 12416622741))) (node (node (lf 96217938911371) (lf 1646665) (lf 1630362445917274154) (lf 1278019)) (node (lf 6107160595) (lf 53331750412305) (lf 66528306077785) (lf 16241770610)) (node (lf 15637881001) (lf 12617996332616565440534) (lf 3350935) (lf 136354475212896)) (node (lf 66524816023607) (lf 6510338127) (lf 3482023) (lf 66524816023607))) (node (node (lf 188435) (lf 8560262142083443769480) (lf 15906726093) (lf 10603724830)) (node (lf 35736342749201) (lf 123709085556881) (lf 8658034801) (lf 117660227125306)) (node (lf 11879702699) (lf 66526963769429) (lf 3342667) (lf 11879702699)) (node (lf 12550824107) (lf 1859683) (lf 3416479) (lf 12550824107)))) (node (node (node (lf 4765048839) (lf 630857) (lf 128108608413863) (lf 123154966773776)) (node (lf 30238650327059) (lf 7315529805) (lf 132506990543024) (lf 13825064995)) (node (lf 1368227) (lf 120410953392339) (lf 3547567) (lf 16107044931)) (node (lf 63225610002451) (lf 136903761928345) (lf 3490145) (lf 63225610002451))) (node (node (lf 13624500363) (lf 127007486189767) (lf 136904835915945) (lf 123155503644696)) (node (lf 118209782145159) (lf 113813078204559) (lf 66528306159701) (lf 12215238710)) (node (lf 127005338443943) (lf 16443416787) (lf 3211559) (lf 123159932829786)) (node (lf 1396146674501828646) (lf 14698520733) (lf 3441003) (lf 1396146674501828646))) (node (node (lf 113811198697607) (lf 7047094345) (lf 129758144512202) (lf 15033663584)) (node (lf 10738704532) (lf 62128917192777) (lf 13872528070710125068344) (lf 113261912113206)) (node (lf 163831125205026) (lf 118761685926086) (lf 3547567) (lf 16643981413)) (node (lf 136901614297257) (lf 6376087583) (lf 3506547) (lf 136901614297257))) (node (node (lf 679955) (lf 58829979639883) (lf 15906480301) (lf 119857371365406)) (node (lf 53328528744465) (lf 132505178546321) (lf 8657969217) (lf 126456320278586)) (node (lf 11745419407) (lf 103972048106303450790821912) (lf 3162451) (lf 11745419407)) (node (lf 1532087) (lf 106994141370980030466244642) (lf 3441023) (lf 1532087))))) (node (node (node (node (lf 1204359) (lf 1433759) (lf 827491) (lf 10470162448)) (node (lf 14161207443) (lf 129207314784459) (lf 62129454063665) (lf 131951999451166)) (node (lf 123705863954589) (lf 1728595) (lf 3219847) (lf 13825065024)) (node (lf 132503030849709) (lf 136904298930391) (lf 3424599) (lf 132503030849709))) (node (node (lf 13355835527) (lf 14228750536) (lf 1908841) (lf 136349106503696)) (node (lf 47832447049751) (lf 15906513101) (lf 64329148424243) (lf 15033172003)) (node (lf 1384611) (lf 120410953375891) (lf 3359007) (lf 126457662455886)) (node (lf 133603213631667) (lf 6107586635) (lf 3359079) (lf 133603213631667))) (node (node (lf 1216014781417381894) (lf 127008023109831) (lf 1080992019110232232) (lf 10604478494)) (node (lf 6789122479188201341064) (lf 113813011087502) (lf 136905641320629) (lf 14362722390)) (node (lf 8486322024707295297670) (lf 1745045) (lf 3408183) (lf 133055537627226)) (node (lf 101717107957927) (lf 15101173917) (lf 3244397) (lf 101717107957927))) (node (node (lf 114909770817679) (lf 13490512009) (lf 1941613) (lf 16241623154)) (node (lf 10805829775) (lf 123709085573321) (lf 136905574121656) (lf 126456051843126)) (node (lf 129204361715851) (lf 118211594469526) (lf 3293509) (lf 136355146301546)) (node (lf 1116994424628740264) (lf 53332287299617) (lf 3342709) (lf 1116994424628740264)))) (node (node (node (lf 1335443) (lf 4362477601) (lf 1892455) (lf 11678122000)) (node (lf 99516339658901) (lf 129206509461643) (lf 13577380161131920359472) (lf 1425571)) (node (lf 123705863938201) (lf 63228026216531) (lf 3285391) (lf 827456)) (node (lf 132503030800529) (lf 136903762043033) (lf 3211609) (lf 132503030800529))) (node (node (lf 84122371432583) (lf 47834057990151) (lf 13282160193960349040712) (lf 11678187544)) (node (lf 118208171548823) (lf 44535523106831) (lf 1666395090623021106) (lf 15704342563)) (node (lf 1482921) (lf 1089990970819895442) (lf 3522847) (lf 136353267253326)) (node (lf 8929043885775664726162) (lf 15101288661) (lf 3506535) (lf 8929043885775664726162))) (node (node (lf 113809185431687) (lf 963883583378350214) (lf 59930565173323) (lf 12215091254)) (node (lf 7969822190145161576584) (lf 53331750412361) (lf 16712114357) (lf 15436464230)) (node (lf 12416589993) (lf 12617996333166656897094) (lf 3522871) (lf 128657893703776)) (node (lf 12282290327) (lf 1008926177527169180) (lf 3375473) (lf 12282290327))) (node (node (lf 936845490254913678) (lf 15638143177) (lf 16175177963) (lf 11678236702)) (node (lf 18144022437905) (lf 123709085573265) (lf 2007277) (lf 12482773050)) (node (lf 11879686315) (lf 66526963769431) (lf 3293511) (lf 11879686315)) (node (lf 3959840811) (lf 106390194929471083827036192) (lf 3449251) (lf 3959840811)))) (node (node (node (lf 4764852231) (lf 614467) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 30238650343447) (lf 1679437) (lf 132506789224625) (lf 12483584058)) (node (lf 352291) (lf 102157552558725185994768402) (lf 3449251) (lf 16241279040)) (node (lf 1080961229026295952) (lf 136904298930377) (lf 3318163) (lf 1080961229026295952))) (node (node (lf 900812294652502150) (lf 98531217785703672605851654) (lf 132506789404873) (lf 113259898847256)) (node (lf 118209782145171) (lf 12322848423038629232654) (lf 134156727763122) (lf 16241680498)) (node (lf 56628540137479) (lf 7852466261) (lf 3260709) (lf 128657222615126)) (node (lf 16443187381) (lf 1794261) (lf 3309929) (lf 16443187381))) (node (node (lf 113810124955787) (lf 5973286983) (lf 1630361895557480490) (lf 13825704014)) (node (lf 6107389983) (lf 62127843434513) (lf 66527500640313) (lf 16644423800)) (node (lf 15637749897) (lf 119311441748119) (lf 3375425) (lf 15435874405)) (node (lf 66524279136281) (lf 6510338079) (lf 3391859) (lf 66524279136281))) (node (node (lf 3422740499) (lf 1663051) (lf 15906726061) (lf 10603749406)) (node (lf 53328528793617) (lf 132505178579089) (lf 8658034785) (lf 119859250413626)) (node (lf 97318524510351) (lf 66526963769417) (lf 3408207) (lf 97318524510351)) (node (lf 12550815914) (lf 63229100089443) (lf 3359103) (lf 12550815914)))) (node (node (node (lf 11208302727) (lf 11953940565911115726914) (lf 127558852821190) (lf 9664503824)) (node (lf 47830836371475) (lf 14027432139) (lf 132506722107568) (lf 13825761358)) (node (lf 1400995) (lf 133605092925651) (lf 3383707) (lf 117661569302606)) (node (lf 11289920815357025861650) (lf 8265118743802991411352) (lf 3514795) (lf 11289920815357025861650))) (node (node (lf 111062084075659) (lf 113812943986823) (lf 136905372803273) (lf 126454038577176)) (node (lf 6715326495144419672198) (lf 114363102478534) (lf 1675403390463279188) (lf 12483674170)) (node (lf 127005875314855) (lf 14295916693) (lf 3162411) (lf 14630559834)) (node (lf 1396146674501828630) (lf 1794205) (lf 3457387) (lf 1396146674501828630))) (node (node (lf 113811198828687) (lf 7047159881) (lf 129758144512170) (lf 1278053)) (node (lf 1302559) (lf 62128917192721) (lf 13872528070709319761976) (lf 117659958689846)) (node (lf 129204361732267) (lf 972895731106496662) (lf 3178821) (lf 128658296356966)) (node (lf 136901614297241) (lf 6376054863) (lf 3178869) (lf 136901614297241))) (node (node (lf 5570453523) (lf 12175328513094859710530) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 53330676293657) (lf 132506252353681) (lf 8657838145) (lf 128655343566906)) (node (lf 792729753094504590) (lf 123709622509781) (lf 3277139) (lf 792729753094504590)) (node (lf 1532079) (lf 133606435250403) (lf 3473791) (lf 1532079))))) (node (node (node (node (lf 1335431) (lf 102266796621982) (lf 860261) (lf 86871082516496)) (node (lf 14161436819) (lf 129206375243915) (lf 13577380161132188991568) (lf 133051511095326)) (node (lf 123705863954585) (lf 50033618231379) (lf 3227907) (lf 14362001472)) (node (lf 132503030849705) (lf 123709622509721) (lf 3473751) (lf 132503030849705))) (node (node (lf 11208417415) (lf 1630279) (lf 66528037642343) (lf 10470227992)) (node (lf 47832446984199) (lf 1941709) (lf 1666395641519816786) (lf 15033720928)) (node (lf 1417379) (lf 133605092909203) (lf 3440927) (lf 128656685744206)) (node (lf 133602945163411) (lf 1558297154224275530) (lf 3408231) (lf 133602945163411))) (node (node (lf 87420906365067) (lf 118211393151111) (lf 1117020816129196200) (lf 1277987)) (node (lf 7969714099905612644488) (lf 1712209) (lf 16443662549) (lf 14631157850)) (node (lf 11879653543) (lf 1761367) (lf 3424567) (lf 136354072559706)) (node (lf 101717107957911) (lf 1843357) (lf 3309933) (lf 101717107957911))) (node (node (lf 792721505079378056) (lf 14564335817) (lf 62129722712141) (lf 16644276344)) (node (lf 10671546511) (lf 132505178595529) (lf 136905573990584) (lf 128655075131446)) (node (lf 6862972516324592599178) (lf 1777753) (lf 3342661) (lf 133057014022256)) (node (lf 1116994424628740248) (lf 12987084341976450662480) (lf 3252619) (lf 1116994424628740248)))) (node (node (node (lf 89070240874630) (lf 35737953509409) (lf 57731273482311) (lf 100065222246416)) (node (lf 117108525703317) (lf 129207314768011) (lf 132507057856721) (lf 12214255651)) (node (lf 123705863938193) (lf 50033618214931) (lf 3293443) (lf 15435874368)) (node (lf 797232803100295312) (lf 136904298930389) (lf 3359067) (lf 797232803100295312))) (node (node (lf 92919001391241) (lf 56630151012359) (lf 13282196222757368004680) (lf 100065759117336)) (node (lf 118207768879239) (lf 12322848423588720623686) (lf 134706483716307) (lf 15704809578)) (node (lf 1482925) (lf 1744981) (lf 3178789) (lf 119861129461846)) (node (lf 12416622771) (lf 15101288653) (lf 3211625) (lf 12416622771))) (node (node (lf 113810124972175) (lf 1035941177416278150) (lf 1630362445917470794) (lf 12483526714)) (node (lf 7969822190145161560200) (lf 62127843434569) (lf 1117027414004367540) (lf 15704899690)) (node (lf 15637815465) (lf 12617996333166656897046) (lf 3244349) (lf 131956428636256)) (node (lf 1515577) (lf 6510338139) (lf 3441009) (lf 1515577))) (node (node (lf 936845490254913672) (lf 14564270217) (lf 132507057873101) (lf 100066161770526)) (node (lf 35736342749209) (lf 132505178595473) (lf 1999084) (lf 12482797626)) (node (lf 15906218155) (lf 53332287348761) (lf 3342663) (lf 15906218155)) (node (lf 483379) (lf 15101206689) (lf 3187075) (lf 483379)))) (node (node (node (lf 2617434119) (lf 680003) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 47830836387863) (lf 5436448843) (lf 132506990739664) (lf 524323)) (node (lf 417827) (lf 102158438002440724053245970) (lf 3482023) (lf 16643981376)) (node (lf 1466419) (lf 123709622395033) (lf 3375457) (lf 1466419))) (node (node (lf 11476787339) (lf 98531217821732469624815622) (lf 132506789404841) (lf 117657945423896)) (node (lf 118208171532423) (lf 114912858300615) (lf 133605831098546) (lf 16643981347)) (node (lf 1324087979878400006) (lf 14564368595) (lf 3309861) (lf 131955757547606)) (node (lf 1499191) (lf 14698586269) (lf 3342697) (lf 1499191))) (node (node (lf 113811198697611) (lf 7047028807) (lf 130307900334283) (lf 14362574934)) (node (lf 6107389971) (lf 62128917192781) (lf 13872528070710125199448) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 119311441649815) (lf 3506497) (lf 15704342629)) (node (lf 66524816023577) (lf 6376087639) (lf 3424627) (lf 66524816023577))) (node (node (lf 5570224147) (lf 50033081294923) (lf 16175177933) (lf 113260301500446)) (node (lf 53330676293663) (lf 132506252353737) (lf 8658034753) (lf 123157785346106)) (node (lf 11879702695) (lf 66526963769369) (lf 3457359) (lf 11879702695)) (node (lf 2588730) (lf 106993846205060452603936802) (lf 3383707) (lf 2588730)))) (node (node (node (lf 13355786375) (lf 1679561) (lf 127558852821158) (lf 126453501706256)) (node (lf 47832446984211) (lf 1679563) (lf 1085497268139327664) (lf 14362001443)) (node (lf 1466531) (lf 118211795902611) (lf 3244303) (lf 119860592590926)) (node (lf 133602945179827) (lf 9150562459341049888920) (lf 3539297) (lf 133602945179827))) (node (node (lf 1171471) (lf 127008023060679) (lf 136905372803241) (lf 128653061865496)) (node (lf 7896026205551422750854) (lf 936862535504150670) (lf 1675405039932047444) (lf 1425472)) (node (lf 127005338427527) (lf 1777877) (lf 3211569) (lf 126458467762266)) (node (lf 1396146674501730326) (lf 1843413) (lf 3506539) (lf 1396146674501730326))) (node (node (lf 6420178585566483398790) (lf 14027399367) (lf 1062978719843958954) (lf 15436316774)) (node (lf 2214846479) (lf 123709085573325) (lf 136905641238745) (lf 119858981978166)) (node (lf 102815948431499) (lf 118761685926038) (lf 3195205) (lf 131956831289446)) (node (lf 136901614280857) (lf 6376054815) (lf 3228021) (lf 136901614280857))) (node (node (lf 12013707411) (lf 120410416455883) (lf 1974385) (lf 10604027934)) (node (lf 53330676293649) (lf 8855446076609906966728) (lf 3162371) (lf 131953878499386)) (node (lf 1450033) (lf 136903762043093) (lf 3342675) (lf 1450033)) (node (lf 1532063) (lf 128658297348258) (lf 3506559) (lf 1532063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a23b5c32306b5 0xf4c157476d8812 0x864208476f85a2 0x46420947718426) (w 0x99c11247738226 0xb1412f82c08eeb 0x1de62fb85a48eef 0x1bea292c5f70a49)) (q (w 0x109c3a9477b81aa 0xddc320477d8e96 0x1c0a3bfc7690e9e 0x1e063a3868901aa) (w 0xb023c1c03700bd 0x146c2ac478585c6 0x17aa3c3c2110ab3 0x17b42e747898bda))) (q (q (w 0xff420e45cf8bd6 0x1e2e1c582248bd7 0x1cfa3c6c42709ad 0x17d4278477b8ef6) (w 0x17dc2f4451d8a3a 0x1e462fb85968f1f 0x165c3c9c5f70be9 0x1e5e1f6879589e2)) (q (w 0x181a3bcc7790bd1 0x14da3ccc68505ba 0x87409185650b2a 0x1e7628b85aa8f37) (w 0x1d0c37f80d50d09 0x1e4e3c985e88f3f 0x1e363c687a189e2 0x11222a1c78f0a85)))) (q (q (q (w 0x84161478f8296 0x1e9614e87748f47 0x17dc2e647a78586 0xb8c17482248f53) (w 0x14de29b81228f57 0x14b23d6c2830449 0x179c2e247af8a36 0x11a610e84690ac2)) (q (w 0x14cc284854f03ed 0xb7433141f78246 0x14ce2ff84f08a13 0x14b4278851b0c01) (w 0x14b606a867c8a37 0x2bc1b1454f8e76 0x1e9e3d382c48f63 0x1ece1e783d50cf5))) (q (q (w 0x1ecc39d83db0cf9 0x3dc079861a8f67 0x1c0c1b687968f6b 0x12323dbc6f30dee) (w 0x173410883ed09aa 0x3a26ac5550b2e 0xb0a3dcc11f0352 0x74c0dd47bb85da)) (q (w 0x97c13383628f7b 0x121c3d485a48f7f 0x93c17082248f53 0x25407047c184be) (w 0x6bc0d547c381e2 0x1f1e0b784ee8f8b 0x1f2638483b10e15 0x1e923e5c46d092d))))) (q (q (q (q (w 0xe3427447a5866e 0x1f3e26084b48f9b 0x138a3e8c39707e1 0x16742cd47d3887a) (w 0x15de2e985768fab 0xfc23ebc39909d5 0x13f433947d985ee 0x13f431d47db8cfa)) (q (w 0x16742bc47dd8c66 0x194427e865a8af3 0x145628a85468fbf 0x163a2a3c3d70cf5) (w 0x13f437b458f8bee 0x13f438447e18dda 0x1a8c00747e38e76 0x1a6634c800e8d47))) (q (q (w 0x3a353c6a7001d 0xb9411246958d2a 0xfc43f2c3c3077e 0x1fa612282bc8fcf) (w 0x8922fdc5fb09e1 0xe5c1c887eb8786 0xefc11247ed8fce 0x1e2a3f8c3c30fdf)) (q (w 0x1fb438f478b8702 0xf641ee872e8fe7 0x1fde16f82248feb 0x1fe633b83df0e39) (w 0x1fe41f083dd0cf1 0x152e28c854a8ff3 0x149c2c2c5ed0b09 0x16023fec3510ff7)))) (q (q (q (w 0x1ffe2f485818bee 0x3a293c5150a4d 0x174c2fe46918d22 0x200e1dc82249003) (w 0x1b8436e836d0dd5 0x201e2c08596900b 0x1d4a404c5190a55 0x202e370870b03a6)) (q (w 0x146628c859b07d5 0x14d40ce850d0a81 0x14362ae821c833b 0x144e09185130a71) (w 0x1bca29cc4c109cd 0x1b0a2a0c6f707a2 0x12ca029c05500a6 0xff422e459b8982))) (q (q (w 0x16462f98590901b 0x10f43f8480f8b06 0x1ce2409c4e91023 0x1304271473989ee) (w 0x13cc27d8716902b 0x13cc27c8752902f 0x206e23b849a9033 0x207638584f50e2d)) (q (w 0x207427e84f70ea5 0xaf401c805e903b 0x1ff4070481f8586 0x208614f803c8ffb) (w 0x1cba2a3c5470cf1 0x151e2a383df07b6 0x1052411c30d0e7d 0x1a340074825884e)))))) (q (q (q (q (q (w 0x1a7634e800e904f 0x1272414c3f50d05 0x52c24e47c18f82 0x16742ff482b828e) (w 0x146e28d80e08bff 0x20643a784f50ed1 0x99c136849c9033 0x145e28b85d0905b)) (q (w 0x20be362836d0da9 0x20c6173843504e5 0x173e24385cf09b9 0x79e0f4812d03cd) (w 0x19a0f4c5ed0bad 0x4bc0f24067806e 0x5340c745d78256 0x17542f985449067))) (q (q (w 0x2dc059800e8a8b 0x20de16382c2906b 0x14bc41cc5ef09fd 0x241dc1230002) (w 0x15ac281c5050a06 0x20f62f985d48a0b 0x17562ea85f30b4d 0x13fe28084ff0001)) (q (w 0x14060e881d30c85 0x190e35d81d30d7d 0x89241fc1d50c51 0x484200484185ce) (w 0x210e14482c48803 0x211601b803908c5 0x1952423c1d30421 0x11b422e4849877a)))) (q (q (q (w 0x213625c84ee9097 0x74c339484f89b2 0x200e1da880290a3 0x13ba2dec5d30b79) (w 0x17cc2dc485388ca 0x17ce21a84968b73 0x15ea42ac3bd0cad 0x15c22bdc55d0bde)) (q (w 0x17441345718bde 0xa241d5485780b2 0x216e0ea871690b3 0x89242ec23b0585) (w 0xd941af823906fa 0x218611c836290bf 0xce411248638706 0x219e19183aa90cb))) (q (q (w 0xb122d4c5ed0b51 0xebc11245ed848a 0x21a611c8224875f 0xd7c435c33f0449) (w 0xaf2436c2a30f7e 0x9841af486f8472 0xd8a439c24f10e3 0x81435f47a58f4a)) (q (w 0x53c22348758ce6 0x8920a7c4970936 0xd92223c37d0706 0x9844354877848e) (w 0x89243cc36506be 0x984112487b872a 0xeb61d683ae90fb 0x64a43fc2390fe1))))) (q (q (q (q (w 0x21b20c9c1950256 0x65611c82a310ca 0x1c42436c2391005 0x78a440c70f07ea) (w 0x6bc0f14883829a 0x139c0a98444910b 0xce41ad488789c6 0x222e26584e29113)) (q (w 0xaf2446c2e50fed 0xf6432c488f85d6 0x20e42ae48918caa 0x3a2aec21d0002) (w 0xbdc1124125824a 0x1c7c1eb871c9073 0xf5c36347f58fea 0x74431648938d8a))) (q (q (w 0xb741f648958d76 0x2266191835e912f 0x12c23d8c78b0f61 0xc86190889b8686) (w 0x139a44ec2890579 0xd9244fc4e302a6 0x674091487190e2 0x228614f83aa833b)) (q (w 0x1e4e278879309b5 0x17e2451c79507d1 0x229627883a70b22 0x1082453c2770ab9) (w 0x12c2454c26904be 0x149c07048ab87fa 0x7c42564527837a 0x99401a48ad88aa)))) (q (q (q (w 0x5460a88035803e 0xfb2457c4330939 0x1572403c351100e 0x892458c30f060e) (w 0x12721c8c3970722 0xe3c43d48b3884a 0x20e6178883890f7 0x176a45ac24506c9)) (q (w 0x22de2c984a70b3a 0x9f428885530ae5 0x11cc22d45738002 0x1b1a45dc2811173) (w 0x35435e48bd8646 0x152e2a58588917f 0x109c460c46d0da1 0x231623881309187))) (q (q (w 0x139c44f8887035e 0x232627988c0918f 0x1042465c2d1090d 0x19b2461c5ad1186) (w 0xb341f648bf917e 0xfb416886d0919b 0x17d42fb859708da 0x3c431648cf89e2)) (q (w 0x234e22b889a91a3 0x17fe27885ff0b11 0x17e427848d586a2 0x159e2b3821c8bf3) (w 0xd7c05c81fb117d 0x80c45f48d78682 0x13c440085aa91b3 0x200636884270822))))))) (q (q (q (q (q (q (w 0x12d446cc1a511b1 0x231444348d791ae 0x139a462c1a1113e 0xd7c04188c50f8a) (w 0x2316261837f096a 0x109c208877909b9 0x11b43bcc6cd0da2 0x236e0ea8365044e)) (q (w 0x3c05e80550589 0x18b446d808306ae 0x1aec34683670702 0x131c25883f3096a) (w 0x11b4321877886af 0x3823bcc35b044e 0xb1c1f282c1007e 0x14ac2fb85cd090e))) (q (q (w 0x230c208859d0b4a 0x1b3423286d1084e 0x2b4336846d079e 0x24c3bc83770c5a) (w 0xd5c1ad835f044e 0x1b5426384b107e6 0x1b1c46b868d118a 0x152432181bc86af)) (q (w 0x109c20885ab0ba6 0x14ae36686bb0da2 0x3ac01f86430a4d 0x14ac17583f10582) (w 0x24c35d866d07b6 0x14ae3d484108a4f 0xbac36885a5884e 0x149c02a82c1058e)))) (q (q (q (w 0xd6c0418227001e 0xd5c364844710be 0x12c425a83f3032e 0x235c46286d5098e) (w 0x1b3411184650d1a 0x3c445143578d8e 0x11b418145278cda 0xe4c3168527009e)) (q (w 0x149e1f1822306ce 0x221c2d5c48f09c5 0x221a293c4c30a4e 0x1b222fbc38f111e) (w 0xb1426185f70a4e 0x6f2293c251057a 0x2940e785d30a92 0x121c33680c50ba2))) (q (q (w 0x109c027806500c2 0xb1c36686d10606 0x65c1f1846508da 0x3c02980be80c3) (w 0x22fa032c68d0106 0x3d43cb45498f72 0x19b42a480490c1a 0x79c0ab4549858e)) (q (w 0x124c03081310066 0x1fc0d18471091e 0x154027800f0606 0x1aec0a280650a92) (w 0x1b5436282a90d1a 0x22fa019c82f07c6 0x69c0d2800f00a6 0x88c34684b50066))))) (q (q (q (q (w 0xaf416284c70552 0x13c2019c52704a2 0x17442e980538bfa 0x223c3688427090e) (w 0x149c36a80330d92 0x224c12882bd058e 0x1b1c366846506ae 0x109c16885ce8067)) (q (w 0x1aec0ea88c100c3 0x22fa032c62d08ca 0x1b5403281a50172 0xe041bf86c9096a) (w 0xd6c1b384470682 0x196366822306ca 0x5163168393110d 0x201a0d2c367110d))) (q (q (w 0x5140f3c09901fa 0x1aec36882d10456 0x69436683d90986 0x51623684c30d7e) (w 0x221c07883930c59 0xd5e1ec866d119e 0x149e2fa879107cd 0x6960d2820306ad)) (q (w 0x4c40e1843f09c9 0x5140cf81a508e2 0x231a0a2c4c30d1a 0x12d40a286c9071e) (w 0x14aa0a2c68d0986 0x16220d2c42705a2 0x69446043578b3a 0x2352295c4650456)))) (q (q (q (w 0x20043664549814a 0x12c41f9846d0b13 0x1b5411583d9098e 0x93c03286c5028a) (w 0x1b3436380330d86 0x1532019c8d30756 0x6f430080658ab6 0xa41af414589e2)) (q (w 0x3f4451454d86b6 0xb0401282bc8ab7 0x91c01082c48b9f 0x2ec1b245d190ee) (w 0x6940ea82270d76 0x1b2431686d500c2 0x111c1c0837f0d86 0x88c2a685d106ce))) (q (q (w 0x1afc0f3862c80c3 0x2ee23688870726 0x89c05d85a50da9 0xb1c181804d058a) (w 0x1b3411184650b9e 0x696364846d0da2 0x14ac16880bb0da9 0x1aec0d286c30456)) (q (w 0x1b2423686d10d9a 0x18436284b511b2 0x1b4426384b107e6 0x1194366803308da) (w 0xd9c443882e8177 0x1843f886c90176 0x1b4426384b107e6 0x1b34232803308da)))))) (q (q (q (q (q (w 0x12c41f980611126 0x119423684c70da2 0x234c36380330d9a 0xc82030c3ab0067) (w 0xce019806108ae 0xce01983fd1135 0x221c27c887b0d91 0x12c41fe846d0da2)) (q (w 0xcc46486d50986 0x93c1ad40338446 0x13c33640618a9a 0x173c12840bb8c1a) (w 0xe1444341a5857a 0xc0e239822483cf 0x3dc33640338066 0x14ae07a866c8703))) (q (q (w 0xce019847310c9 0x13a22d2c4270821 0x174621d841f0292 0x107a0e1c1c30965) (w 0x8722e9c43b027a 0xac12645618ac2 0x108a2fac41d083e 0x1e3c21142498492)) (q (w 0x10cc27145f7883a 0x1de626084ee8bfb 0x2a43c7c8d10cd9 0x1a36346800f106a) (w 0xd823c8c27508c1 0xf2c32547a9844e 0x201e07f86be9003 0xa040d248358c1a)))) (q (q (q (w 0x15962b2821c911f 0x1042400c8010449 0x3fc05d48bf8862 0x2a431640bb81ee) (w 0x230e1b3837706be 0x872293c52709e1 0x3dc35f457b8af6 0x164e2ce8592918b)) (q (w 0x6f22cec03309dd 0x1e3436848c7814a 0x131c400478d8d9a 0x232607e86be9003) (w 0xa422cec8010b39 0x200622e845b0076 0x1dba467c33f07e1 0x9141ad48d18456))) (q (q (w 0x2356219849691a7 0x5021ffc12107fd 0x48420141418236 0x6b608f81ac8807) (w 0x5aa0b3c11d02cd 0x4740b4416b823a 0x50e08d814282d3 0x1f120d5c11f0355)) (q (w 0x15442b47c5823e 0x10b6203842c80ab 0x8da25ec40b0979 0x85413e42378426) (w 0x10be203842e84fb 0x12fa218c4070861 0x44c09b44bf8816 0x11ae204846a826f))))) (q (q (q (q (w 0xc5218cc2170631 0x85c18b4315842e 0x56e08a815a862f 0x8d209cc1130271) (w 0x84c11942358426 0xfe608c83f88467 0xfea1fbc11907ed 0xf543e143fb8232)) (q (w 0x20c611d88308f87 0x15ca42bc4f9112d 0x8544534573842a 0x85e10b88b0842b) (w 0x226ac4f709a9 0x1444000450f8a1e 0x141e28380008a23 0x48a000c50b0001))) (q (q (w 0x14c4091450b8a5e 0x48e29a81228a5f 0x872298c55f0439 0x1804278421d8ac6) (w 0x14d62f785a089e3 0x14f22afc5ef0ad1 0x17c4297453d8bde 0x14c62f885308a5f)) (q (w 0x177a2b1c5e70b61 0x179c28345698bce 0x15862f385608a0f 0x22d0c5cb0b65) (w 0x172c09140018b96 0x8762e5821c8247 0x143a2b6c5950ad9 0x16542b2450f8b2a)))) (q (q (q (w 0x14862a985208acb 0x3a288c5530a21 0x4a4007411b8236 0x486090800e8253) (w 0x3a08ec11d001d 0x49c007411f823e 0x154e335800e824f 0x3a2cac6ab001d)) (q (w 0x1acc00745b18d6a 0x172e324800e8b67 0x3a2efc6b9001d 0x182c00745e78d5e) (w 0x1e0038130801f 0x4c2005c00b0261 0x8641fc400d801a 0xfde10c83f68263))) (q (q (w 0x4c21fcc21907f5 0x10141fb4131880a 0xfe620283f887ef 0x1eda1fdc3df0a91) (w 0xdc41345418a82 0x89c15e45498582 0x15d62c885748bdf 0x47a2f8c1c70f89)) (q (w 0x12ca300c00b000e 0x1e6a305c32b010e 0x14742aa46498852 0x1aae10186ba8cd7) (w 0xd3c04b80990cda 0xd3a357c53306ae 0x2282359c4db0ffe 0x11dc0a746b58646)))))))) (q (q (q (q (q (q (q (w 0x1ede19c889a8d73 0xcee259833b096d 0xb0c15e80390525 0x28c04e85108fff) (w 0x89c2fb489781c2 0x229e26185fc9137 0x22d2458c31d11a5 0x21419548d7860a)) (q (w 0x236e01b816891b3 0x1b0a335c66b0421 0x237613a827b0fd2 0x209a2bfc5110afd) (w 0x237e005800d000e 0x1aca470c227055d 0x164c2d646b38132 0x9ec1158411074e))) (q (q (w 0xc12882c28b5b 0x69414988e38072 0x239e049836291cb 0x1aca474c099069d) (w 0x12e425346b383aa 0x15942da48eb87e6 0x23b628885b68b6b 0x10b2477c46d1001)) (q (w 0x161a478c52f0b5e 0xfd41a6844f0b7a 0x23ce186827b0456 0x8d247ac039104d) (w 0xe9a47bc5110ade 0x941b248b7916e 0x23ee212849691f3 0xb4429348fd89ae)))) (q (q (q (w 0x113a480c6d111ff 0x11dc277490388d6 0x15ee2bd8316920b 0x2292483c27b074d) (w 0xaac1f348a584f6 0x16443ea834d074e 0x17ec2fc85330b0a 0x8da484c30d0557)) (q (w 0xb44158876f002a 0x128c21684d6846f 0x240c2fd878907ea 0x14c42b085af0b8a) (w 0x16e413d88a50616 0x66435d442d8bf2 0x1412251c2030d7a 0xac411b8313002a))) (q (q (w 0x9ec45282378ede 0xc4e16885330af2 0x8de1688237074d 0x129a282c0ad06bd) (w 0x15942d183f7074a 0x109c189823704ee 0x1b04365848709a6 0xdcc1b683750d16)) (q (w 0x17e42c885fb03d2 0x14742e685330af2 0xf2c112431385a2 0x242e32585af8792) (w 0x243628280df0cd9 0x1f5418282b107d6 0x9ec29988a50af2 0x18b401986cf121f))))) (q (q (q (q (w 0x23fa488c2d106ee 0x11dc435491386ce 0x109442684d6922b 0x1e241f382c7092e) (w 0x213629985fb0faa 0x10b248bc0fd0c59 0x10b61f382cd0592 0x11a248cc30506b5)) (q (w 0x246e12986c10d96 0x1dbc1d382271231 0xd9c48d8277123b 0x243c36a882f06e6) (w 0x14cc48585930af2 0xddc316836705a2 0x1b5447f882f0626 0xd6c042832c8627))) (q (q (w 0x247e11f891b86c6 0x87c11088010802 0x20bc1b3890b08da 0x1b3c36882a90942) (w 0x8fc21a841c9243 0x1b341fa89029247 0x16e4368890b1246 0x128422584030bf2)) (q (w 0xb242b085c504f6 0xddc3168921121e 0xd9c417837506e6 0xc4c1d186c10d96) (w 0x11b442645618daa 0x213421686ce909b 0x1b2c29987d50ac2 0xc4c36886d50d82)))) (q (q (q (w 0x10b6110891e8627 0x158601380b10281 0xff4426c23f0839 0x121c21284270d9a) (w 0x14c48785170d9e 0x2c41b1491f85a2 0x119448f89109243 0x24461bb862d06ce)) (q (w 0xd6c257c4af09dd 0xff42c48227123f 0xb4448786cf07e6 0x242c10f88010da2) (w 0xe8c154890f0d9e 0xb441bb862d06ce 0x1b4c41786d11222 0xc5a488c6d50626))) (q (q (w 0x87433680d30afa 0x243c18282c90a0a 0xc5e36086cb114a 0x18b418b846d0d9d) (w 0xdd41b6837306ee 0x97c24b457d86ce 0x200448f890f84c6 0xaa41d1890b043e)) (q (w 0x18b418b86cf0da6 0xdd41b6837306ee 0x20bc488857d06ce 0x126218bc6d50626) (w 0xd8a2bec49b04d2 0x23143368911815a 0x23fa48fc59d121e 0x11dc1124925862e)))))) (q (q (q (q (q (w 0x2432494c32f124f 0x103c31682b50716 0x135c49186cd1192 0xb242bd83331252) (w 0xf9c03d83f3059a 0x16e42bc87d5089e 0x14cc45183050f12 0x9ec45285fb0bf2)) (q (w 0x1b2c232846d0d9e 0x1b4a486c3470d82 0x2252494c3130b3a 0x1afc26e891f0406) (w 0x2314212826d0cda 0xf9c16386d5092e 0x14cc45187890faa 0x243436989290bf6))) (q (q (w 0xc4c18b89250da2 0xccc47e48958daa 0xb1c16682c90af6 0x1e243ea83e700f6) (w 0x1b3c45285fb0a66 0x1b2c1a3890d112a 0xc5c18986d50d82 0x13fa2bdc9250da2)) (q (w 0xfe41a88417002e 0xb242b2850d0b46 0x16142d487d507ce 0xc1c18785fb0a66) (w 0x23021fcc22b0556 0x4415a4895924a 0x85c15ac22d06a2 0x1f541f382cd0592)))) (q (q (q (w 0x17ec29985850af2 0x1b2c44a86cf04f6 0x15ec36282ab0d16 0xff43664895862e) (w 0x87c129880107f2 0x1b04365844b0b3a 0x1b4c1d182a90d16 0x143415a84fe87f3)) (q (w 0x1f541f382cd0592 0x17ec29985850af2 0x22541fc86cf04f6 0x1b14155830f060e) (w 0x1a2c36086cb0af6 0x116a155c3170626 0xc7425842b587fa 0x12f426b430f898e))) (q (q (w 0x67c26484b28627 0xacc0088510862f 0xfe618284b08023 0x12a4253807d0629) (w 0x2dc057878e862b 0x15b429b457b8d1a 0x158e2b185c48a6f 0x1b1c2b6c3bd0c95)) (q (w 0x16da155c2ab0d1b 0x248c40145b78a26 0x225623684ee8f1f 0xd6a460c4ed092d) (w 0x1f42bf48fd847e 0x4d425384a9062a 0x1aec208841709a6 0xd7c1ad80b1044e))))) (q (q (q (q (w 0xdb41b3868b0d82 0x1f61bb862d06e6 0x36218ac23f1005 0x3a2000c0010a46) (w 0x2ae05580d98096 0x148e2118263083d 0x200247dc8fb0821 0xff415a890d853e)) (q (w 0x24961258362923f 0x1f2a494c90f06b5 0x24a4495c26704da 0x12bc400492988da) (w 0x155410844af9252 0x2bc05488269253 0xa44004832a925b 0x24c6115834c925f))) (q (q (w 0x24ce110825f1235 0x1f6249ac3050955 0xf1c32549379256 0x24ee28985e49273) (w 0xaae15589390d91 0xede1dd83b70449 0xd8a492c0b71249 0x1464299493d816e)) (q (w 0x16d62da842e8a33 0x128a49fc02b0281 0x24fc20e44a383fe 0x9743cd493f883e) (w 0x8fc1c483629283 0x25161b384e69287 0x24fa4a3c0b3104d 0x107c2e884e90392)))) (q (q (q (w 0xc4404e83528393 0xe241bf8224813b 0x252e21c841c9293 0x17d2426c4391099) (w 0x8924a6c41d04c2 0x18b44a7c39b0726 0xcfc151877492a3 0x254e0a688de8eeb)) (q (w 0x16d2475c8eb09c5 0x7224aac48704ba 0x76427249578866 0xa1445c4959899a) (w 0x257629d813892b7 0x142c0adc53d02b5 0x17ec0f484a68a7b 0xb44008835292bf))) (q (q (w 0x17f410a86d1045a 0x129c25684b900f2 0xc34345840d07ee 0x9dc2b285a30ace) (w 0x237a008c6c10d96 0x5b43c8422d8ba2 0x5341f988df116e 0x13a40e484b9099a)) (q (w 0x11b421985fd0932 0xda40084277861a 0x7a448483a706d6 0x17ec2bc83570b26) (w 0x1a34155830d0a66 0x46364844b0da6 0x1b141d1842d1215 0x13a2008c68d0022))))))) (q (q (q (q (q (q (w 0x53427441db83b6 0xfde236843f0932 0x168e0f0802f0199 0x1e46236890d08b5) (w 0x237c35f81e1122d 0x109427184e9099a 0x24262328475090e 0x2002486c9170d7d)) (q (w 0xfac484864b0796 0x1e4436882d10b2e 0x173415483a30802 0x1b24008868d0a3a) (w 0x88c3f740118556 0x24e400847ef8442 0xc3412a82368023 0x1b443b788a511fe))) (q (q (w 0x1a2c360840d0866 0x15e4364827b0556 0x4436785330b26 0x229211bc6d30d1a) (w 0x89c11586c51232 0x8dc36683f50822 0x1b3c36985fb0b52 0x8de212868d0022)) (q (w 0x16d2116c4790459 0xb443b7848704ae 0x1b2c232822d0da2 0x8b620684d10d82) (w 0x125c20e82c711c1 0x8b448e85b58da2 0x1b142168225052a 0x15e42c9830d0616)))) (q (q (q (w 0x147429988a50b9a 0x9ec20186d30746 0x1b2434680110d9e 0x8dc27184cd0996) (w 0x7d435e422d8556 0x12e4254819703e2 0x16e422a815909c6 0xfd42fd85f903d2)) (q (w 0xaac11b822d0d9a 0x44367827b0da6 0x246c362422d8d1a 0x8b211bc2270456) (w 0x72415584390fe2 0x72615580110806 0x120c45f856308d5 0x1044227825b0536))) (q (q (w 0x15e42d485b9055e 0x8dc29985fb0bf2 0x1fbc0e486cd07ea 0x44367827b045a) (w 0xe8c15584d10d96 0x13ba008c6d30d1a 0x10cc48041c988e6 0x8b6155801106ce)) (q (w 0x1f2a11bc9130021 0x4411b86d10eea 0x11ec2da4237845a 0x174c11388df0ede) (w 0xaac4a48959083a 0x14cc2bc822d0022 0x44154894c8537 0x11ee11b8403045a))))) (q (q (q (q (w 0xabc36882c70939 0x24fc11381470ede 0x11ec14d841d083e 0x8dc20185330af2) (w 0x8dc3674147845a 0x1b24346814704f6 0x8b646483e8828f 0x1b241b3838d0c5a)) (q (w 0x24c211bc51d0b2e 0x8b4364429b861a 0xe34316851d0b2e 0x14cc1ab829b0d8a) (w 0x1a341b381470d9a 0x51e00882ab0da6 0x1b14316830d0d5d 0xd9c0a383850732))) (q (q (w 0xaac369868d0022 0x51e46283e88023 0x121a23dc47509dd 0x2414112456390a6) (w 0x8922dac3ff061e 0x241436846af8546 0x13041b386c911fe 0x25223f7c0110556)) (q (w 0x23244a848538772 0xd9c36487ef1146 0x7fc33647ef8556 0x17fe2ff834c91c3) (w 0x240646f81df1219 0x254a470c0f711c1 0x243624b849d08e2 0x14742b1c5cd0ac5)))) (q (q (q (w 0x138c21286c905a2 0xaac00887ef0982 0x245e23c84ee9227 0xfe445249199202) (w 0x1b4421986cf07fe 0x1fbc26084e31226 0x200c36382ab0022 0x244c368843d112a)) (q (w 0x443f784c109c6 0x182c25840118556 0x182e1fe884c8557 0x17ba008c9390021) (w 0xd341d385ef84ea 0x10723f7c5810b1e 0xb1c2f74913848a 0x164c1f3834d074e))) (q (q (w 0x1474299859706ae 0xc3448ec0110d86 0x8dc4a8c6c51263 0x8de1b386d30d92) (w 0x228a4a9c39b1005 0x254c31683671192 0x8de36482370d8e 0x15cc2b7821b0469)) (q (w 0x86e00c80730a22 0x163c1a7834d074e 0x15ce1f385970b02 0x1afa4a9c16f02cd) (w 0x258e16089618176 0x89c36683f50821 0x259e15e87e912cb 0xc14469896506b5)))))) (q (q (q (q (q (w 0x251e4a3866c92cb 0x60e0c1852f0a7d 0x14fe12387a306c5 0x8943d1c4cb110d) (w 0x100422d847308da 0x25a615e87e90472 0x192c11c83c90449 0xa041d3830506b6)) (q (w 0xe9a325c96904ea 0x25964b3827512ca 0x1afc07b89411145 0xc2c14a84a30cda) (w 0x8e425384a9044a 0x132c366891b07ea 0x109427189130972 0x192c367840312ca))) (q (q (w 0x1b0c34586c10d96 0x14cc2c983a30022 0x1b4c2fd81e90b52 0x1e8e11087a28c97) (w 0xdea4a0c4cb09dd 0x8cc197855f0b16 0x6c11382551236 0x246a1bdc4130822)) (q (w 0x234c122855f8672 0x89415b88b88b17 0x246245cc9331236 0x132c3d184e7113e) (w 0x22e62c584011172 0x10ec1b185610845 0xdea2b0c2451226 0x128c336437b868e)))) (q (q (q (w 0x12e435f84a901ee 0xfd41bd842509c6 0x1b3c20185610d9a 0x18b426886d31172) (w 0xf9c1f586c31192 0x17ec2cb85a903d2 0xe8c32582c70a3a 0xdee36482370022)) (q (w 0x128e0268049104d 0x117c01080550f05 0xc7c1d38275058a 0x117e1ad8363060a) (w 0x9f22b0c46d1281 0x23aa13ec50d0ae2 0x2424243845b084a 0x192e200845a8ae3))) (q (q (w 0x15c4368827708da 0x9f414c829707d6 0xc3436086cb0896 0x1aaa13bc2750da6) (w 0x1cc33684ff014e 0x89c01f8353112e 0x1b0415e82c112c6 0x1ce00886c30d16)) (q (w 0x13fc21282310821 0x12b425c807909c6 0x129a118c3f5094e 0x132c1124571897e) (w 0xb842fe82e70d57 0x15c422689550da2 0x1cc16382310d9a 0x14342b3821d0bc2))))) (q (q (q (q (w 0x1b2c13b86cf04f2 0x44361868b0d82 0x165c1b4836b09a2 0xd5c404851d0b9a) (w 0x24c42fd81e90b52 0x14cc2c983a704ea 0x2402039c6d3061a 0xdbc116423188f6)) (q (w 0xd3410d834e845b 0x9de26684ee8437 0x1b241bd80730d89 0x8ec4014073846e) (w 0x9e61b788e8846f 0x14421bdc4391005 0x15bc25686bb0336 0xd8c11983050162))) (q (q (w 0x89c12a801b06b6 0x1a2c36084110826 0x15ec45142558d8a 0x15c627684e28adf) (w 0xb0a039c0730d19 0x9143f4853f11ea 0x225e070866c8f07 0x24c01080e1128d)) (q (w 0x163c1d3830506ca 0xfa42cf85970f5e 0xfc3c5862d1192 0xb0c13a8281051a) (w 0x4436182450fd2 0x6411a48b986ce 0x254200cc34f069a 0x1b4c36483671172)))) (q (q (q (w 0x1e0c0428362846b 0x24c23c1c8d3048a 0x1e0c474c6c5105e 0x1b0c03986c9046a) (w 0x225a11ac6d30022 0x225e01f809301ce 0x1b14417830d0ae5 0x8d416387750b16)) (q (w 0x1b0c34586c1081a 0x112c03986c90022 0x258a11ac6d30d8e 0x18b43c585738502) (w 0x228c16386c51192 0x1b0c1b383e71262 0x1b4c29987d50022 0xd7c18f83028b17))) (q (q (w 0x8e401b8897104e 0xb0422d846312c6 0x44361853f057a 0xd7c461856e863f) (w 0xa341d38827060a 0x1b0c29f831f04ea 0x14cc2c988090022 0x15be2bd8362863f)) (q (w 0x119422d82b7051a 0xc7c16383eb090e 0x14cc3ea80110d86 0x162c47480530a2e) (w 0x8d43668401084e 0x1cc36a86c90da2 0x22e211ac6c70da6 0x157c469431f8eea))))))))) (q (q (q (q (q (q (q (q (w 0x443618245063e 0x24ac0a7431f8d8e 0x246a2afc77508da 0xb022c5c2210472) (w 0x11b40a748b9806e 0x116c15b845e9187 0xfac2cb858f08da 0xb843068225100e)) (q (w 0x162c46182c705de 0x1b0c18f84010abe 0x190a15bc6c70022 0x51c26e866d0406) (w 0x1f2c2cb85e9084a 0x103432541478fde 0x163c1d3821b04ea 0xb1c1f385970b02))) (q (q (w 0x20bc186846d028e 0x1b1c11a82b70d8a 0x1b54364868b0d82 0x1b0c22586d300e6) (w 0x18b20a3c56d0022 0xd9c1bb8363125a 0x8d614f82928437 0x9143f482c30072)) (q (w 0xade00886c3028e 0x244c15b82691215 0x4436181470806 0xc6c05a88b4856f) (w 0x8c11288270282 0xb0c136827f0516 0x52c12287830fd2 0xc6c19f88d2816b)))) (q (q (q (w 0x9a42fb82e1044a 0x244c21182b7016a 0x51c2018073048a 0x1b1a05ac0110d86) (w 0x258416142b79262 0x1b0c4518237063f 0x1b4c36282b70022 0x8dc1638526846f)) (q (w 0x1cc36480b5105e 0x6c2b58232816b 0xb5c25d84130a62 0x16243c6842705b6) (w 0x4436086cb0da2 0x8de2fd85a90d9a 0xe9c2bd830506c9 0xaf416182750072))) (q (q (w 0xb040278834856f 0x113c46282750cda 0x117e11c814f08ca 0x228c1f38237056e) (w 0x165c1fa80110d86 0x16e429985930a3a 0xd1c36a86cd0bf2 0x1b4421389648a4f)) (q (w 0x14cc2c980110d86 0x1b4c36685fb0b52 0x113a2afc3670d8e 0x134c23284a7074a) (w 0x162c2af8965029e 0x1b0c363852706ce 0x14cc2c983f50022 0x16e42fd81e90b52))))) (q (q (q (q (w 0x1b4c36a86cd0bf2 0xa2c3c5856e829f 0x232431682bd04fe 0xf9c11b845f0a4f) (w 0xfd400886c31146 0x17e42dc851d0b2e 0x8de1a386d50d9a 0xc1425384d304a9)) (q (w 0xd9c1bb807d0c5a 0x440a783a3046e 0x17ec0f485a907ea 0xd1c36986d50d9a) (w 0x1834282852a80fb 0x1b4425382ef060a 0x18b412a842709a6 0xf9c1f5836706ee))) (q (q (w 0x1b0c1a3807d058e 0x14742cb83f50022 0x1b342fd81e90b52 0x1e6a03ec6d30daa) (w 0x1e3416d82d70976 0x1a2c36086cb0da2 0xf9c163831e829f 0x113c14b855c846f)) (q (w 0x1094214849708ca 0x10441848311002e 0x89c20b834d06a2 0xf9c163814f046e) (w 0x1f4362882f1146 0x1b0c34586c10d96 0x14742cb83f50022 0x17ec2d4853306ae)))) (q (q (q (w 0x1b5436685f90b72 0x51c05a86d30d9e 0xf32039c0730d92 0xb5c3cd407d8442) (w 0x6c29b8232816b 0x53e25281bc828f 0xb0211bc0a501c1 0x8e42ce425584ea)) (q (w 0xc2611d859c852f 0xc4610183810d7d 0x18b2011c0230281 0xe064648783071a) (w 0xcc11282810569 0x10a61fe860b061e 0x8c6273889f0461 0xe6c1c985730449))) (q (q (w 0x2324163862d0462 0x1b0c3ca83e907ce 0xe9a118c4c10022 0xb0c46e889711ae) (w 0x165c2c7859f0f5e 0x225c3d34393848a 0x91446988b506fe 0x225c3df890a88bf)) (q (w 0xe4c1d38275058a 0x165c2c7859f0f5e 0x117c18288bd048a 0x8921c9c59f0f5e) (w 0xb8c174838d1162 0x23241c0860d0c5a 0x1b241c982e3900e 0xc9c25180688727)))))) (q (q (q (q (q (w 0x138c44384b104e2 0xe04306838d07fe 0x232416382dd0c5a 0x1e541f483e701d6) (w 0x130436880110d86 0x1b2403986d50462 0x117e47086be8703 0x138c295c29f10d5)) (q (w 0xb0c160823b0832 0x12c406a866d009e 0xb1c260891d060a 0x1b441f382dd0c1a) (w 0x44361845f0d7a 0x117e346879507d2 0x1b0c16182270bfd 0x21c25185378022))) (q (q (w 0xffc25884b3060a 0xb1c16e860d08be 0xe04362879507ce 0x1b0c36a84c10462) (w 0x1b4403986c90022 0xf9c16382b68463 0xf9a15bc5970b26 0x19b21c0c527058e)) (q (w 0x89c02783510146 0x14cc15b88a288bf 0x1b0c12286c90a3a 0xe041f442b78022) (w 0x91415b86c70f2a 0xade00886c30d92 0xc14110889b0699 0x17aa1c0c4b10556)))) (q (q (q (w 0x12e426b84250612 0x16642c087890702 0x1b1400886c30b2e 0xe061fe83a309a2) (w 0xf9c1638309063d 0x44361838107d2 0xb0422f82168613 0x120c2278275057a)) (q (w 0x14d42f081310626 0xb6c306850d043a 0xf9c16382dd05ae 0x165c2f483570b72) (w 0x147429985f9060e 0x1b2c18486cf123a 0x1b44250868b0d82 0x1b1400886c3081a))) (q (q (w 0x17ac13482bc8263 0x85e144859d0476 0x1b2415b81310d19 0x1372098c0730462) (w 0xc4428e85e90c86 0x1b34213879507d2 0x1b2411881310da2 0xb1c17183ea8263)) (q (w 0xa34160421d8f06 0x14fc30684a3104e 0xd6a118c2c705ba 0xce41554297852e) (w 0xff421482171156 0x69c10342178982 0x13402784b50f72 0xe9c30683050946))))) (q (q (q (q (w 0x14cc2b1859305ba 0x1b1c00886c30a3a 0xb0c13a8289051a 0x221c1318269057a) (w 0x1b2400886c3042e 0x130427184250da2 0x1b54098836700e6 0x1b0c1c9821c842f)) (q (w 0x4c41b386c90022 0x85c36780730daa 0x147405a8562843b 0x109434586c10d96) (w 0xd9c1b4836b09c6 0x1b44364821d0d8a 0x1b5403984c10262 0xea41d386c6843b))) (q (q (w 0x183425182bf04ea 0x14cc2b1859305ba 0x1b4400886c30a3a 0x12cc04383050982) (w 0xffc13182690962 0x109410b821d110e 0x1b2436a84c109c6 0x85e098836700e6)) (q (w 0x14742cb88c507d5 0xd8c16380ad0cda 0xddc31682450f06 0x1b0c1b384d1105e) (w 0xa6413e421d8022 0x17342c98487074e 0x1e1213ec51d0a66 0x8c413e42b78502)))) (q (q (q (w 0xc1419183270d8e 0x1b04365844b052e 0x8c621380110d86 0x9f61ad82391215) (w 0x1624209801b0465 0x9f418283a7089a 0x121c23385310ad6 0x1b3421386c10d96)) (q (w 0x164c28e85cd0da2 0x1b0c2fd85a90a66 0x4d402242338022 0x19b435d841501c2) (w 0x141404980b1044e 0x95213ec35f06b6 0xc1419383a70946 0x18342b3852104fa))) (q (q (w 0xb1c1f282dd05ae 0xdb436086cb0466 0x1b3411886cf084e 0x2024368837506e6) (w 0x17ec2d485330b26 0x134441783770c5a 0x87400886c306ce 0x8c6436876a843b)) (q (w 0x20bc118821d0d8d 0x4c41b3821709a2 0x1cc36480110d86 0x85e14082bc8263) (w 0x152210ec2e11081 0x89423082e10a7e 0xa5c193831d0066 0x8c6173886e8067))))))) (q (q (q (q (q (q (w 0x223a119c32706bd 0x13144864255843e 0xca13ec4e309d2 0x9f4413843d051a) (w 0x87414b83270a7e 0x2522019c297063a 0x24ac435427d920a 0xb8e3c3859e852f)) (q (w 0x73c464822d0d7e 0xe6c272817f0c5a 0x1272116c43d105a 0x24144354307829a) (w 0x9f4362822d0982 0x2464451422d8982 0x8b426084e7113e 0x17f401985b484fb))) (q (q (w 0xce26084e3087a 0x18b40ef891711bd 0x9f401986c506de 0x130411684e7113e) (w 0x4c403986c90daa 0xc7a019c0110d86 0xc8c3ff422d84c2 0x225c1b18871052e)) (q (w 0x86c1f4859f0f5e 0x8e416182bd0072 0x1b0c48582e7043e 0x20bc451421b8022) (w 0x15f210dc21b09a2 0xb9c18f427d88da 0x13241fc85368613 0x63435f88df0176)))) (q (q (q (w 0x1f2c3e0847907fe 0x8f448786c5105e 0x20c4184823904c6 0x201c316860d0062) (w 0xb9c10d88c9045a 0xcc268890b0442 0x1b2400886c30262 0xa7c432401180e6)) (q (w 0x1ce2b285e28067 0x234a05dc3370659 0x4c61228363010a 0x86e20e826d0bed) (w 0x8b621d81e109d1 0x842184c23b1295 0x15541f684dd090a 0x17ec28e87d50f12))) (q (q (w 0x8f416143118a66 0xc7e186834e847b 0xd321b7c78b1221 0xa2c4134381861a) (w 0x8e4193835a8727 0xe9c407835287cb 0xc8c11c835a87f3 0x98449587fe882b)) (q (w 0x24e40084429843e 0x11363d084dc8023 0x13ba22fc4cd09cd 0x1f2c236848389be) (w 0x13bc1a182248947 0x13f435f44df8546 0x1dd427145058d92 0x149e1ca87f08a43))))) (q (q (q (q (w 0x24e4282453587e2 0x15c424b40118022 0x125a29bc43d0a0b 0x13ba2a4c225054e) (w 0x21408d455d836a 0xe1c1b1455f804e 0xd9415d83aa8ac7 0x75c37542bb864a)) (q (w 0x15be1fe84628adb 0x91c1b183370f4d 0x344288457390ee 0xf141e082248af7) (w 0x5440aa84e88b13 0x2c3484035806a 0x12c20a8c007001a 0xff41a0c341066e))) (q (q (w 0x167602b82c48b1f 0x167e36b80d50dbd 0x1ff21d7c33f075d 0x4ec20f45b5812e) (w 0x182e02e82c28bff 0xa4a306c33711b1 0x1cc1894643853a 0xc4e27e853280e7)) (q (w 0x8920a1c14b0285 0x8ec112464b84da 0x202c1c6863a8d17 0xc6c1d5468d83a2) (w 0x1e7447d4691844a 0x91c02682c28d7b 0x1b361de86448d97 0x175425346cf8f66)))) (q (q (q (w 0x129c2a281be8bab 0x138c27484b9039e 0x1b463ba87e88a8b 0x1b561ad855f06c5) (w 0xf543c1c3bd0cb5 0xd8a367c7b30d9e 0x20c08f40bb8176 0xeac19c86ae823f)) (q (w 0x1e160d881aa8d5f 0xb0a3c3c4b70962 0x1e9416146438c86 0x1e5643983648f1b) (w 0x12da3d0c323096d 0x6c619184b10362 0xc8c0d881ab096d 0x1e96450886a8363))) (q (q (w 0x5023d9c2050d9d 0x1f0620e84230296 0x18e23f7c7b30d8d 0x1a3437047fd81fa) (w 0x201e07486ce8d1b 0x1ecc3f783cf0d91 0x1f02407c7830fdf 0x254c22d482f847e)) (q (w 0x9b4210483188c6 0xf4c42487ee906b 0x21c43d24841901e 0x914211486b86be) (w 0x15602a86ce90df 0x2102073c0e70d9d 0xaec42a405580aa 0x203c1e887ef00aa)))))) (q (q (q (q (q (w 0x201c02ac0e71082 0xf443d986c481cf 0x97c35742bb901e 0xa2c357c2c50582) (w 0x212405b8827100f 0x1ecc36780e70576 0x15440783d30fde 0x3a4059885481cf)) (q (w 0x1fbc367805501ce 0x1f02073c80f07a2 0xa9c1e647ef848a 0x664255480f89de) (w 0xb040ca82c48957 0x1b3c07180e6832b 0x1b3e192886a81cf 0xe4a413c1990375))) (q (q (w 0x1b1c4358195064a 0x39c36483cf0ae6 0x1e3445a40e78f66 0xb020cac2450bda) (w 0x101441d43938506 0x218411242198432 0x9b41318362879f 0x15407388408d8f)) (q (w 0xd7c11f87a480ab 0x15415d40e786ca 0xaee219841e80ab 0x152364c2c71165) (w 0x8ec3f8478d8fe2 0x1ece1e386588f4b 0x151a420c26304a1 0x12a242ac893040a)))) (q (q (q (w 0x10f424b486187ea 0x117423a860090e3 0x227c3e281af03e6 0x2524155487389ce) (w 0x12cc0f984630752 0x139243bc4c10962 0x21cc43b87c50c96 0x130425984b1010e)) (q (w 0x6bc23d86008c97 0x192a439c4e7113e 0x21c0e488730682 0x192e26084b30962) (w 0xa8622e82a108c5 0x184a439c2d50919 0x21de385867301ea 0x16c2447c4f91195))) (q (q (w 0x1a522d8c00b000e 0x224e006800b000e 0x34003800b0aa5 0x133e1a184ce912f) (w 0x1c005800d0d31 0x6bc0e281e49137 0xce419541c58292 0x57423a845c83cb)) (q (w 0xb4c16e87289157 0x1d1c1bb86389163 0x22f641c849c9167 0x36a461c46d0931) (w 0xfd437248c58366 0x11f6153847c9193 0x13ba465c08d01b5 0x153405e447d88fa))))) (q (q (q (q (w 0xbe411248d786be 0x53424c42f385e6 0x237616883ea91b3 0x1262470c4270911) (w 0x16bc32248e98866 0x23d60f484ac91d7 0x23ae24e843d11d5 0x156a247c48f0a41)) (q (w 0xb8c1f4455b89fa 0x18a433984fd01fa 0x13941b3894f039e 0x13341f1805509c6) (w 0x1fc41ca84e285c7 0x5fc24882e30cfa 0x9dc153848f11d6 0x13b446c42e3899a))) (q (q (w 0x123e21f889f09d2 0x1dd446cc43f060d 0x23ac46084e491d7 0x225c21f848f0eea) (w 0x132c44f42e385c6 0x230613d867a891f 0x1042475c2fb0449 0x1412745d58baa)) (q (w 0x192a47dc32d1236 0x17aa0e1c3fd0386 0x19f2480c26d04c2 0x7543b78629070e) (w 0x19bc02987930aee 0xa1c1ec8553034e 0x256c15a867b04ea 0xd9c34484f308e6)))) (q (q (q (w 0xff425b84b10972 0xa0423982b48edf 0x242621d841e920b 0x241411283fd0f6d) (w 0x20fc26c47b78476 0x14743b785e90196 0x89c1d183d90522 0x12c425c87b70cee)) (q (w 0xe8e34484f307fa 0x1a141d180e70cf5 0x10dc0a98155049a 0x4ec20f8523084a) (w 0x1edc1fe889702ce 0x39c48f41558076 0x57449f8263049a 0x20c33781550256))) (q (q (w 0x21c0d181a700fe 0x11643db83fd000a 0x1edc22c891e80ff 0x556190822481cf) (w 0x154c12180e7050a 0x7cc01d83fd00fe 0x934002832a80ff 0x92c193855281cf)) (q (w 0x89414280e6834f 0x2004194855281cf 0x69c073821f0486 0xec03f84b70676) (w 0x1fe3db83fd08b2 0x39e194828f0aa5 0x13b425841a7925e 0x8fc12181a703e7)))))))) (q (q (q (q (q (q (q (w 0xa8422e87b70442 0x5540d3c3fd00fe 0x5561fe807f0542 0xa44001830f0499) (w 0xa840d3822502aa 0x1fe3db83fd00fe 0xad418183fd061d 0xb2c039415580fe)) (q (w 0x145c2f48487059e 0xdc41a685870b02 0xc1419e80cb0c52 0x112425884f302a6) (w 0x163c23684c70d0a 0x7c0148303065e 0x19e42fa824d084a 0x19d433d83d902aa))) (q (q (w 0x89c1fe84a10cfe 0x119434487b70cee 0xc0a00fc07f056a 0xff403f82b50642) (w 0x594336401f803e 0x1ce1fe807f08c6 0x1aca0a9c32903e5 0x204065862906e2)) (q (w 0x6a425b83050abe 0x4f409d866f1062 0x1a1444b84f30292 0xad40b7846d0992) (w 0xaac25c83fd08c6 0x1fe4039855302a6 0x90c13285230cf2 0x7c1108261047e)))) (q (q (q (w 0xff4344807f056a 0x1f1c406401f8f6e 0x67c2e9889708ea 0xff4260864b0966) (w 0x225a00fc01f00e7 0x5940b087c1062e 0xff4211814b0006 0x59a03fc01f0bd6)) (q (w 0x21c0d08553027e 0x4bc26484b10966 0x1fc00f83fd0846 0x225c0ae866c80ff) (w 0xff4211814b00fe 0x181a03fc01f0bd6 0x121c0bf82d500d6 0xf6428e85cd0912))) (q (q (w 0x2114146867b0cee 0x19b409f855301ce 0x9a413884c90962 0x1a14224889709e6) (w 0x1cc23684750d12 0x17ac211814b084a 0x11742328463003e 0x225a039c3fd00fe)) (q (w 0x52c0d1808188ea 0x117400f85eb0846 0x1ce03983fd00fe 0x1cc25984c90101) (w 0x108c0a5807f08ba 0x7e1fe801f0bd6 0xb02039c1cd06c5 0x144160407f8512))))) (q (q (q (q (w 0x744335408185da 0x18c2065c0fd09fa 0x1122073c70306e2 0xddc314413d84d2) (w 0xd6c131806082a7 0x87c1c887d882ab 0x20c0e5878482c3 0xd0418e835f0962)) (q (w 0x7c34341658676 0x181c07f867c803f 0x111c1f8419f8f6a 0x68e04680ce8343) (w 0x1b7c0d3c3bd0c99 0xeba0d4c6d701aa 0xd1c42a41cb8706 0x7ce1aa860c839b))) (q (q (w 0x18020cfc19f10ed 0xb9c4384243801a 0x9361eb831e8497 0xa6a132c2671265) (w 0xf7c04e427187b2 0xa161338428813b 0xc4a11bc3df046d 0x46410c428f87aa)) (q (w 0xa6e27c88dc8433 0xfe215ac4f911fd 0x101c324430387ae 0xc5e1ef85b48627) (w 0x16b218fc8190a81 0xf4413c432187ba 0xcf61eb838084f3 0xa6a1a6c3890b15)))) (q (q (q (w 0xf4c15a429b87a6 0xe061ec88a4856b 0x1121d1c3dd11e5 0x23e2022c5070a3e) (w 0x62445e43af8042 0xf561fa841287a3 0x50a1efc2890d5d 0x1952015c02b0836)) (q (w 0xd8a0a1c60505a6 0x148c22443f9849e 0xec0b3441b883e 0x10ba214c45d08b6) (w 0x15c2a9442f8b6e 0x9ec22a444980b6 0x141e297853a898f 0x133c48b4137826e))) (q (q (w 0x147e1e284468a2f 0x1c005800d0241 0x46e006811a8a77 0x13a22a0c42709b1) (w 0x4da2c0c26904ce 0xc3419041378036 0x163e0cc81bc8643 0x179a2d6c3b100a9)) (q (w 0x16d6006800b000e 0x16de00680070239 0x3400580070d39 0x180606a86588ba7) (w 0x24fa190c3f50641 0x1304272460d8866 0x13be27084ee8c93 0x19b605280950c6d)))))) (q (q (q (q (q (w 0x172a34ec4f50a31 0x1ace005800d000e 0x2c00680070d4d 0x1e1606a86448edf) (w 0xf661ec83db0ced 0x19b431780970db9 0x3b4078861a812f 0x3400385948cdb)) (q (w 0x342d846dd8016 0x1a1e06a86868b63 0x21aa3dac2ef0939 0x99c3b547b78646) (w 0x2940df47c184be 0x77c0ec80bc8f8f 0x20723fcc0090006 0x35439d480d899a))) (q (q (w 0x12ae18684aa9033 0x1d7241fc4b91289 0xacc158822b04f6 0x6460a681908ebb) (w 0x215627d84f70ed1 0x174a335c1d30cd5 0xaca435c1df03c2 0x41c3e848778456)) (q (w 0x1f461ba88cc820f 0x4e209fc13f0491 0xdcc3cd4139802e 0x1e6e06a872e8493) (w 0xb0a452c05100fd 0x16f422848cd807e 0xa2e145855e91bb 0x24222afc43309c9)))) (q (q (q (w 0xa0423048f38276 0xf0417948f988de 0xf141c883f111ff 0x1cc430b86570723) (w 0x18dc07580f701e6 0x604439461781de 0x12dc19d832a8c6f 0xcee05084fe8657)) (q (w 0x16ba439c4371185 0x1e6a482c4790afa 0x22c06d479b877a 0x242e04580be9213) (w 0x12fa486c1ef0289 0x4343f644bf8666 0x246625c89349223 0x195a48ec43d1179))) (q (q (w 0x81433c86f30f36 0x1e6e23a87788caf 0x10c2422c8450d5d 0x95e209841704ae) (w 0x126c41682a70449 0x24b606884fe8863 0x26c19d492f8a16 0x24c61ba83e68677)) (q (w 0x2234499c87b07e1 0x21ea49ac3c1078a 0x137a49cc3f1078a 0x12b22bec49b0afa) (w 0x192a25fc4a9097e 0x195c362493f87fa 0x1b1645485f28caf 0x7e20d5c0870355))))) (q (q (q (q (w 0x1a7c39981230aa2 0x1546236849a83f3 0x10c2454c0970cf1 0x5c42304431867e) (w 0xbd4475494582da 0x23ae1fa84ac85eb 0x14e4324826d0b5d 0x17ce17d85f2928f)) (q (w 0x136426e83350979 0xa6614c846a9297 0x254621a82fb0939 0x19324a9c5f30b5d) (w 0x10411b495583a6 0x54421f86e892c3 0x6021800082a3 0x1106112844109d1))) (q (q (w 0x22c430a82d10c45 0x22c621d84208c2b 0x139419f826d0739 0x63424e439d89ce) (w 0x18ba4b1c2ef087e 0x18ca2b6c5010ada 0x18a2280c50110b6 0x18be1a380970132)) (q (w 0x139a2dbc00b0b6d 0xaaa42dc4cd03be 0x89c19e49658982 0x1cc427e870692cf) (w 0x25a6300864e8e63 0x7da4b5c0d50ce5 0x1bda4b6c6f90d26 0x101c26b48199032)))) (q (q (q (w 0x10cc274496f8816 0x1cbc05286de92e3 0x192c23a853a8e5f 0x1a7c0fb49738ef2) (w 0x35434a41f78e66 0x1cce1cd85ae8d3f 0x1d1a4bac4cb09cd 0x10dc24e497781aa)) (q (w 0x25ee050892e92f3 0x25b2046c08d0191 0x3fc30240c981aa 0xb36166893092fb) (w 0x24c60ef84c509cd 0x13f40e9836d09b9 0x2606115841692ff 0x1544236826909bd))) (q (q (w 0x255433349839186 0x1b6c0e9872c92ab 0x78421d84e4930b 0x66418684ac930f) (w 0x262e01880689313 0x1f12312c18b0c49 0x21e25884b3010e 0x1bb2287c0d70a1d)) (q (w 0x1de420047c581aa 0x259e1b38966931b 0x16da4c7c47711a9 0x35433b499182da) (w 0xcae121832a9327 0x193c300c6010c89 0x265e4bb8702932b 0x11f24ccc54f0ded))))))) (q (q (q (q (q (q (w 0x1c4a23ec12f0992 0x18ca4cdc64101fa 0x18c24cec0f701e2 0x3f4314499f81aa) (w 0x35431449a181ee 0x3429d832a9347 0x18d41bb872c8657 0x269e1688662934b)) (q (w 0x26a637f80d50e85 0x1c7a4d5c3770e05 0x1c224d6c6f101aa 0x76422f47c58f8a) (w 0x26ae4d58630935f 0xfac4d282d10efd 0x18a23bfc3e307d2 0x180a4d2c0f501f6))) (q (q (w 0x3c64d2860701e2 0x166a418c2891061 0x4bc28b49a58486 0x10a623684288a2f) (w 0xd8a4d8c2d10f2d 0x264c38f49b38436 0x9144d949938de2 0x10b414587e89367)) (q (w 0x86c2fb813d11a6 0x4f620d82451226 0x46a10dc24506c5 0x12c208dc00b000e) (w 0x7ce260853903e6 0x1812145c4270899 0xad432a441b8a12 0x17422445098cc6)))) (q (q (q (w 0x17de0db862e8893 0x18da1eec3dd10ed 0xf4c3e8462f89f6 0x1f4627988e08c6f) (w 0x10ba166c4f50599 0x45429e442f880e 0x21de110891c8a7b 0x1d721c8c10b0721)) (q (w 0x13d431b43d787ae 0xb361e982cc8c6f 0xf721e9c4f70cd5 0x11c2e5466b85a6) (w 0xebc01280ba8b97 0x1d762bb83dc8177 0xe7e1f888cf073d 0x1bda073c0e70de5))) (q (q (w 0x239a379c6f306da 0x5d416048cf844e 0x52c09e417588c2 0x4f6489886f1366) (w 0x1c0a470c8fd0449 0xb441ee46f38de6 0x26744d0867287bb 0x3ee07d861291cf)) (q (w 0x23f64d589a31165 0x16ba48ec3bd0ca1 0x3ec31949a38062 0x22c08580c481f7) (w 0xdb41af8656818b 0xef433149ab86ce 0x23f605888fc9367 0x19124dac93b1295))))) (q (q (q (q (w 0x19da4dbc65101ee 0x1a024dcc70501ee 0x154a4ddc70f01ee 0x424dec69901ee) (w 0x24ec25f49bf8402 0x27061de86669277 0xcb4110833707f1 0x45c08c84ac87f3)) (q (w 0x22e601d88b8822f 0x23f2475c30d11d5 0xfe43ca48fd8172 0x1e5635c822487f3) (w 0x212a214c5170851 0xaf24e1c121023a 0x23f432b49c5843a 0xdde1b683771356))) (q (q (w 0x23f607f80fd0c05 0x1c7a4bec97d0ca1 0xf661ec867b07c2 0x1a8a05dc0050175) (w 0xaf21edc55307b6 0xe416143e1911a 0xc741ac83e09357 0x22341ac89ab00aa)) (q (w 0x217a1f0c055063a 0xb7e16f888d063a 0x1fc42c5c3830b15 0xd6c1f083da90bf) (w 0xf8614689c287b7 0x2242127c263049d 0x48443749c3820a 0x4c612281310daa)))) (q (q (q (w 0x22a218dc31b1119 0x740a046d58bee 0x1084139882b02ee 0x15200ec435093a) (w 0x16b41ec854710be 0x218c29f83da8283 0x1e341c1823907ca 0xf642a3814100aa)) (q (w 0xf6402a87e50b5a 0x30c29c41418b5a 0xf6608286628187 0xf6e30280f90c4d) (w 0x502119c0b30465 0x1e341c183f11386 0xb0a2a3c7f500aa 0xe0c11c83f101ca))) (q (q (w 0x1e3402a81410a8e 0x151c0ff86568a8f 0xd720a0c1cd0282 0x16b40a041cd8482) (w 0x227c44284b28283 0x10cc4a6454789ce 0xd0c46981e68f1b 0x22421a1c3850672)) (q (w 0x1f942d68055078e 0x1b6202ac14100aa 0x841b141418a02 0x3cc3024501804a) (w 0x19dc1c086828b5b 0x19b433e47f58cf6 0x1c82078c0f10c76 0x3dc388466d9372)))))) (q (q (q (q (q (w 0x3dc38448638e9a 0x186407f87089123 0x188607f86209153 0x1a0a448c8910cf5) (w 0x3bc313486390c6 0x1ff63fe87089373 0x270e38880fd0c7d 0x186a310c6210e99)) (q (w 0x23f647e863b01f2 0x206a4e3c8910e75 0xa8c35c481b8546 0x76e21f81da8d73) (w 0x17c23fac0d50fe9 0x106425849c98106 0x1a0a4e5c35b09c6 0xb443a14907920e))) (q (q (w 0xd8c11f87f0939b 0x19824e7c3f101c6 0x2e43c349d18702 0x1962119c23306be) (w 0x275618289d393a2 0x19544e783ff0466 0xefc41c83c703d6 0x27564ea88e0939f)) (q (w 0x1d0c30c84270c5d 0x17343a387090e7e 0xc1402a851d13a2 0x19544ea83ff0466) (w 0x42119c1eb0212 0x274c32a49d5840a 0xfc412f835b060a 0x97c1b742338466)))) (q (q (q (w 0x273c1194107820e 0xf1c3f883bf0786 0x1084039801c8467 0x1802039c435047e) (w 0xfc2119c233078e 0x274e17c89cf8222 0x275e38284f70e59 0x276632884f70ccd)) (q (w 0x276e3a384f70e11 0x1c4a4ecc3c713b1 0x1ec240bc81710aa 0x276411942418482) (w 0x1cec45988a28467 0x156c31a485580aa 0x270e4e1874c8ab7 0x21524eac05513a9))) (q (q (w 0x26dc32d48558ffa 0x27764ea8600936f 0x12da039c0730b5d 0x1e1e1af87870106) (w 0xc143c383770f01 0xb1c03983ff0fea 0x7ac29685191146 0x27744ea8233103a)) (q (w 0x354483437780aa 0xd7c05887868f03 0xffc3fa8907860a 0x239c2d782fb00e6) (w 0x277440e81eb0a5a 0xddc4ea8233033e 0xc4e189894a86ef 0x74c06680b10dbd))))) (q (q (q (q (w 0x42c0188313039e 0x1cc30c85e30e7e 0xb1c16482d30aca 0x14642f488b306e6) (w 0x1c64250851d1146 0x94c3a386a10e7a 0x2244039c0550b5e 0xddc38f87090e76)) (q (w 0x27744ea8233103a 0x2c41ff87868627 0x1fd4182835f11c2 0x14cc3ea852d0efe) (w 0x1e021bbc05503d6 0xf2c1bb456580aa 0x16442fc43778792 0x207447083050aca))) (q (q (w 0x159602a83c90796 0x14b43fa890711cd 0x19b42b283ff03d6 0x2754119881d06ee) (w 0x1a721bbc31313ba 0x1cec3a1889105a2 0xc4c1bb871f0e8e 0x8ce02a823313aa)) (q (w 0xc4e04580a9018d 0x8141128203105d 0xff449282a7061e 0x11b42574377923e) (w 0x178e4ea87848acb 0x9f43a7877d1369 0x1a943a4821102fe 0x80c405477d8ea6)))) (q (q (w 0x14742ac85e90efa 0x8cc250837709e2 0xf24112870b103a 0x14b402a83cb078e) (w 0xf322acc5e3078e 0x247c1fe82a7061e 0x1df63d9873a8bc7 0x1e5433145598ab2)) (q (w 0x14cc3ea86550536 0x18419c83cd0546 0x1e0602a83e3103a 0x1e0403ec21f00f9) (w 0x15641f182330bc6 0xf03 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222853085791537283609869303823),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1425502),(12,6937391252185562137352696987500616),(14,72846304000435343800713398),(15,1058472916629209118),(17,819750800968704143),(21,128106460790951),(25,14161633480),(26,1121515067826962569),(34,23576488605835282576695302),(41,28455207006),(42,95),(48,8486475169637500305608),(50,3547447),(51,6494024117452704669832),(57,22655985247239044259071465293817012233731960217632),(62,123159933690012),(63,1058466322915647630),(64,1013423729169260689),(67,9003105606937009922230),(70,65288783476248604570755222),(75,963870386016215063),(78,12618090908207934595091),(85,720663361822531719),(90,279804675603033005059975168034),(93,8929206034601757237383),(97,9187573042174869315735),(98,55616380669045303061651592),(100,12482994207),(101,3579091724402445123609),(108,720663361621205127),(115,9150548933144977547322),(120,1008893188151312417),(125,684626314707599393),(131,8302003219252859101337),(139,203417369329699),(141,98967590600871),(142,94018043199622),(143,98416425255046),(144,124804368777350),(145,26911473698),(146,92918531571846),(147,95117554827398),(148,99515601338502),(152,8523368657784717525126),(155,450398999024033826),(156,161635054706711),(158,74962330121229603585056975),(159,1040455772629491847),(160,1116992773347082297),(161,927827294809759825),(162,4722789852024635015190),(163,30226318681666765529079842),(167,93696068076206599713513494),(168,75264229273503114548084790),(169,5829855740962542395422),(170,8597218685024632193230),(173,26105823275),(176,1085491218744606873),(178,1094498968695120058),(179,837765199746654346),(180,1053937981860438154),(181,1053944578930204810),(186,71335294263840300300902575),(193,504458137135497232),(200,1080965627274182828),(201,131953275027600),(202,1040449725315334286),(206,4206308040657774854162),(207,123155906691105),(208,1013428127618662560),(209,65288783476248604570755208),(210,8486466158589753508040),(211,14698332214),(212,102266795638815),(213,950361788171845811),(214,1089971177462849682),(216,73450582456316567458594962),(225,9187577560622870356153),(226,136351858450599),(228,16376488141),(229,123709756743895),(230,7969961829224621981831),(237,1121528812863414441),(242,119861130453138),(243,75264635363109005894017224),(244,3449203),(249,9187573047676252913815),(251,14362001466),(252,14362001472),(266,2028466290842674116885172300431366),(267,1058460275534569670),(268,6643924998),(269,1040450275608486038),(270,132505379938511),(278,1121523315305160857),(280,1085485721589465289),(281,614091710363148335048851832891),(282,128657491845258),(283,10551929453568162258958),(286,936862535436583047),(288,968386083560824967),(289,98968060395688),(292,299611716231621604707718938658),(293,1121528814205788361),(294,12618090910408166268950),(295,1049465170840576134),(298,8671005660219488985293),(299,108816532174566936611143718),(306,1089990971021205705),(312,103367400792108542938767439),(315,16712040629),(316,12618009843415447429145),(318,132506923376816),(322,1085487371528036553),(325,38690090848697360352739384),(327,235301998436383),(331,132506923507916),(332,200118633341003),(333,1585329197751590944),(336,129207784546474),(341,9003105606939157643476),(346,62128917250127),(347,1058459725644046478),(349,1121528813870399654),(358,1585333595798102089),(367,8966131047950527881366),(369,1121528809910419486),(377,123709286916241),(378,132505379938449),(385,3357699279667662995478),(387,1085495067505270953),(388,1121523315976560841),(391,133605831139541),(392,2596448044912654372142095438118944),(393,65289927079803932852248712),(394,127008291610823),(395,26599578080260235488075790),(396,12470512453668838203410),(397,8302021239699354034383),(399,614090803299830711702534963232),(400,34760565385583354819829839),(405,8966099522201434030248),(413,14351864157160289329175),(414,12618090910408166268998),(416,133605831155925),(417,75264487721594174664466632),(422,9187568539678377894089),(427,3514711),(439,968386083359547545),(443,601709892007974838599253868703),(445,136904835915995),(448,576519582283087951),(456,123705595469969),(457,936862535705018507),(462,9187577550176100221080),(463,74961702814824861019668632),(465,284758853980834210783664201807),(470,15101288648),(471,118211594018951),(475,14698479773),(487,7969961830324536705174),(488,8892375602350840471697),(489,4464535439940503601184),(490,13208386729564038815782),(491,827014676888993628745944915982),(492,1080987616432873584),(493,702645114417717281),(494,100949475365906288218857486),(495,129207314800782),(496,8892389103253513715846),(498,8966090515553747280019),(507,1121528814138753193),(508,599232500292500697545736077446),(509,4722762847470307696671),(511,15705358563),(512,16242229475),(513,16242262243),(522,8966104026902922125513),(525,1080949682140356689),(532,74962330125735402235445422),(534,8929264583050610270409),(535,540489686490611746),(536,132505715474608),(544,9187451442788792991913),(547,123709622509772),(548,932341339932188702),(550,4722911475605470642232),(559,136903694680245),(564,32947139744648418761965634),(565,200118633341004),(573,16376488109),(574,133606770819253),(577,136905037258969),(583,136903694917801),(593,1121528814138761424),(597,111829918476942290041921591),(599,4929222292121585775192378330153161),(606,204517015437396),(607,13726043988680449474610),(611,13355924648408021327914),(615,136355885498548),(618,8356652372349728772538716756770848),(623,15839404232),(631,136905037258937),(632,28992077918),(639,1751936541212688390),(640,118761685377159),(641,1769950939722170374),(642,1121528813937426640),(643,19797934114),(644,1080977170736357464),(645,26039058466),(646,14315123807345938333762),(647,14942272563558670942214),(648,1842008533760098310),(649,27448344610),(650,3449143),(651,136355684163757),(652,576514084926259232),(653,4722789838828884639758),(654,27717009502),(655,123709622509725),(656,136905574121681),(657,127008761258150),(658,3383583),(659,16711950553),(661,14564286664),(662,1008893184392781883),(663,26374602786),(664,14499591248083033849922),(665,28723642462),(666,136904298856608),(667,1121528812863619273),(668,136905506881720),(669,124806650757288),(670,6711361579),(671,972895730972352647),(672,113643749955257346237980728),(673,3088695),(674,5050894460773731803735194545209366),(675,75264635376617605148623000),(676,1085495067773894856),(677,2810167),(678,118761685926023),(679,1008926173902405691),(680,132506923434160),(681,711649014735487006),(684,5030639286459134090776827866341408),(685,62265287957252657008721985),(686,15839207605),(687,1121530463808970936),(688,136905372819669),(689,1013428126947156118),(690,601711705544278212582332530889),(691,15052993570294320398402),(692,3252597),(694,1116992773347090489),(695,1094503917571096746),(696,136905104359640),(697,968387729405624455),(698,2842959),(699,3481935),(700,3514703),(701,15089733922307694649350),(702,16175169712),(703,1526756559844163590),(704,136903225057464),(706,3449175),(708,15101132957),(709,8929237561452778873033),(711,11437499272096421175318),(712,3416411),(713,3514715),(714,1035908187906162790),(717,136905506963634),(718,932356186829086859),(719,981886985562406943),(720,3285353),(721,75263602025646816876478609),(722,13208413754460270772294),(724,3449191),(725,9187577559523492823249),(726,702640711069343775),(727,1638557),(728,1089970077414260850),(729,1080944184179867760),(730,1053941280395296874),(731,98967590625448),(732,3416427),(734,3481963),(741,5866767257255587995782),(743,114363102478471),(744,1121523315976634537),(745,927840490828922958),(746,35063091988392191936053318),(747,136351858475181),(751,1116972981198831736),(753,601709892008001861296529719452),(755,1053922586415644778),(757,1094503917638443206),(758,1040449725315760270),(759,114363101438023),(760,837771247530205330),(761,1085497268072161425),(762,8560329705974331457736),(763,711652309847171095),(764,27918336094),(765,28186771550),(766,1121530463808970968),(767,1044962122311000233),(768,119857371906107),(773,936862535235526815),(774,75264524642109965081100456),(778,1080977169931051089),(779,963817603619627039),(784,8634085111984552419361),(786,9150670525388523765776),(791,13577312602188029632529),(795,12987052816778052313120),(801,70730204160228680669446282),(804,136905507012792),(805,1121529913650462902),(811,14362820694),(821,100949106403997718168084494),(822,1008919576832491553),(835,1089957978893410363),(837,1040448076048335047),(838,67707852753721205614714937),(840,986406529585987784),(842,837749804301860922),(844,80273610948672),(846,544988887534665760),(847,6862846396840844943391),(849,981864992377716826),(851,1008886590141939808),(853,136905641001160),(855,120410416431246),(857,98967590600860),(858,133605361377485),(860,1117025214175748296),(862,128457260727661745998151750),(866,1085497268072161446),(867,128107534688406),(868,132502963167313),(869,968388282986668167),(870,14698135582),(871,120410952876179),(872,1040450825364299978),(874,7896026205551489114135),(878,1035926881885814886),(889,9150593984536695742522),(919,8043744286519219970071),(920,123159664664662),(921,136903761567897),(924,1117010363989803073),(942,15680196381248863199246),(949,1094495120471548102),(950,200118431989836),(951,1008905284121591904),(952,196819561537603),(953,196819561537571),(954,1777873),(955,113813011112078),(956,16712098028),(957,1035947773545725983),(958,14630518874),(959,7140022271288023457899419850752032),(960,5030639286459134090776831892873248),(961,15034179680),(962,86871888322619),(963,73450582442805770187129014),(964,3449209),(965,119311441690777),(966,75264524642109967430238414),(967,1085494518957695191),(968,1085496717980942542),(969,4722911482202540408888),(970,9150670554528199868616),(971,4722803383716452892704),(972,8855148803293056737310),(973,136905507037357),(974,3481959),(975,1080983769819889776),(976,1094498968963571890),(977,1121528264047395029),(978,127008694198471),(979,977397681265098894),(980,972895731106103367),(981,116562259992721),(982,954876934080757899),(983,3547423),(984,968386083359498375),(986,1085495067438088337),(987,133605361377430),(988,1094477525801844870),(989,1013423728900579470),(990,11437526296992653131814),(991,118211527385238),(992,1094495120404390089),(993,10551974489564368805902),(994,119859250200607),(995,11437373169657520111647),(996,6443188288),(997,132506923630800),(998,1121523864993988761),(999,136905506832562),(1000,13577348635934797389872),(1001,1121530463808848073),(1002,3514721),(1003,9187577554574884929689),(1004,1085491219751575712),(1005,123155906568222),(1006,123155503915032),(1007,15033663617),(1008,123157785616442),(1009,123159933100122),(1010,15101206735),(1011,123709555335328),(1012,1040449725382910154),(1013,15101231304),(1014,123708950970521),(1015,69823804979453883109982342),(1016,1843400),(1017,8302016705859263610958),(1019,1013426478418354376),(1020,9187311814154826997899),(1021,2810143),(1022,981868288160776225),(1023,8634058125577939419334),(1024,8707921672962785788108),(1025,1794248),(1026,9150593984536427307062),(1027,120410415939723),(1028,3514655),(1029,1117015865104793657),(1030,134705208270977),(1031,1099001469012181148),(1032,136905372803297),(1033,1121528813467664568),(1034,136905507012824),(1035,16644964481),(1036,1008926175781453855),(1037,16174915760),(1038,16644833409),(1039,62871780463815627174445190),(1040,112711351517323),(1041,8486484121853924925523),(1042,13208413754460270542886),(1043,11437499272096421175334),(1044,8633787858466026315806),(1045,132505111175335),(1046,132505715417264),(1048,71032730817082911062605962),(1049,833263249520951440),(1050,1040450824424702118),(1051,113812742193233),(1052,132506252378321),(1053,450396248902615046),(1054,3416435),(1055,136901546647641),(1056,1049465171377447046),(1057,1058466322848465038),(1058,8670987648569691422859),(1059,96718788480624496352821280),(1060,14698528846),(1061,132506923581610),(1062,1121523315976626377),(1063,13873014463318507454520),(1064,711635265403674654),(1065,136903896277207),(1066,74961665939320320952115290),(1067,106389641527148872540094481),(1068,129207314825423),(1069,136903694655641),(1070,1040445877025054862),(1071,1089994819513278671),(1072,13651113095330943262770),(1073,1053965468711075873),(1074,14161641672),(1075,133605361377482),(1076,968390482010407111),(1077,9187406391946964574286),(1078,120410953343175),(1079,1040455773166624934),(1080,1121528814205796553),(1081,1085496718316142761),(1082,524318),(1083,1121528813467541680),(1084,118211594518678),(1085,136904298930380),(1086,119311240364231),(1087,123709488226503),(1088,1053968764360220736),(1089,833265998702715032),(1090,833265998635532440),(1091,9187577558973267247304),(1092,118761685950662),(1093,136904768684245),(1094,123709286916303),(1095,13577312604388730871887),(1096,981871586695659553),(1097,837768498281513018),(1098,16376537323),(1099,810742502202261534),(1100,1094495120471548054),(1101,98967590600768),(1102,1058466322915647686),(1103,136905573990569),(1104,14698561741),(1105,576514084926324768),(1106,8670956117324985655441),(1107,9187573055923462799573),(1108,981863890114265121),(1109,129207784300717),(1110,916185041101089603360561643579),(1111,1121528813870252208),(1112,1121523314097201318),(1114,1040449725517127830),(1115,35063091961365645899743306),(1116,114363102224523),(1117,129207784562893),(1118,1085495068646342832),(1119,7302553858654636807934968194465862),(1120,8043492043707663343646),(1121,132506923630768),(1122,101716973584541),(1123,11437373169657520209951),(1124,8486321992267675230262),(1125,99516541018265),(1126,114363102445583),(1127,118761684787223),(1128,100949475365906288218857546),(1129,1040450275608510671),(1130,1121528814205984976),(1131,65289927304997658451706002),(1132,1121528812326559913),(1133,1053937981860438159),(1134,1914089222441812010),(1135,98967724851368),(1137,69521130771167260804972683),(1138,579425459663930110651060027592),(1139,86871619936289),(1140,1121528814205984944),(1141,111829881547431942942285874),(1142,1625835751646314502),(1143,8892389113699881304268),(1144,4132543606553617956898),(1145,1121523315976298665),(1146,1896078671618916402),(1147,252563344724350999822212415494),(1148,1085496716705767594),(1149,4908912642396202648349303235002568),(1150,1008889889078911009),(1151,123709085163665),(1152,1094503917571219657),(1153,110025605532102609328504906),(1154,132502963724445),(1156,87971467567251),(1157,529893348768813499840763961478),(1158,4722789853673969606678),(1159,132506990485703),(1160,123708950945945),(1161,1044962122311327951),(1162,132507057725640),(1163,16376537261),(1164,1666466566462398514),(1165,8929206035155875692742),(1166,1794112),(1167,8966180598543021719758),(1168,972895730301067417),(1169,1085494518957662409),(1171,132507057684680),(1172,15200693613226860347424),(1173,132506923507913),(1174,14351864159359312584710),(1175,3689646084755191750662),(1176,1121529912375025817),(1177,1121520016233693344),(1178,1121520016166224029),(1179,1085496717913694368),(1180,1121520016233332893),(1181,111830066050899828258783266),(1182,972895730300870791),(1183,1121529913650503862),(1184,16712040661),(1185,1121523315238314134),(1186,129206173704365),(1187,136905506619549),(1188,136903762043084),(1189,113652751997893262736949304),(1190,8560329705974532849870),(1191,136903761952921),(1192,1085494517279621265),(1193,1085497268071800977),(1194,1116992773615525945),(1195,9187564043226314375342),(1196,136904768413877),(1197,129207784661197),(1198,215511124467718),(1199,4722888963654916227154),(1200,86441406191729420733243409),(1201,1121528812259319953),(1202,9187573047676253159636),(1203,12618550336945597931607),(1204,119859250954271),(1205,86867526025275),(1206,1523770),(1207,1693423836756484184),(1208,1121528813870317752),(1209,9187573052621639286952),(1210,136903694917816),(1211,1117012562408857631),(1212,1085494517749383337),(1213,30225580726326075895046167),(1214,85771571437601),(1215,113643491624268673533354039),(1216,13208332681419566997542),(1217,16175161520),(1218,9150512902143969075257),(1219,1121530463137374361),(1220,111829881506892948957519927),(1221,7674750846159474008206),(1222,136905037234403),(1223,1121528813870252237),(1224,98967926169768),(1225,981897980947972174),(1226,119859250970780),(1227,1117012566838542367),(1228,1008926175781961824),(1229,1080947480969617441),(1230,83569393541151),(1231,837753099681783832),(1232,711652310518341665),(1233,86321931624585),(1234,9187573047673702678696),(1235,1080949678986109007),(1236,1080983769819512863),(1237,936862535571259531),(1238,981897980947316767),(1239,136903694672053),(1240,38689795628729638756933664),(1241,16107921520),(1243,123155906789409),(1244,702645109115854879),(1245,1035914782559707169),(1246,5829828728713110102049),(1247,1499230),(1248,16644792440),(1249,1053965468308422689),(1250,1085484072322023622),(1251,1008926173902356513),(1252,102266997989527),(1253,75264635376620353927962834),(1254,8855418993431705952335),(1255,1013428677374058641),(1256,8633778858412791709775),(1257,1013428676904296593),(1258,159),(1259,136353267327054),(1260,16644841601),(1261,136354072633434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400970,get4 s2400970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3342eb819100dd 0xc410182050323 0x1dfc30a8101015a 0x14cc16387d50aca) (w 0xf2c1f1881d0a32 0x156411985af00aa 0xb4434241018f02 0x159406a85d78cee)) (q (w 0x27322b2c0550a32 0x1c2402a851900e6 0x20742d785650e3e 0x1e0408083cb07c6) (w 0xf32039c2330ab2 0x1fc403086b90672 0x40449b807c8203 0x17aa080c46d123e))) (q (q (w 0xfc43f8826904be 0x1fc432d45598bc6 0x41c1ed86508c2b 0xfc411082f3043e) (w 0x185403e878501d6 0x2754296410780e6 0x41e0838615878e 0x207440b83c70201)) (q (w 0x41e083877c8eff 0x109c1b98469111d 0x198c32f82cd056a 0x1954333865d0ca6) (w 0x15428e85970b9a 0x18419c83cd052a 0x112c080855900fa 0x8cc03980eb0efe)))) (q (q (q (w 0x892080c10707c6 0xf241e5846d095e 0x90c01881a2859b 0x239c2f5814b038a) (w 0x11d427684b3033e 0xff41bb823f0846 0x52e1f180eb123e 0x1234232820f109d)) (q (w 0x109c2e685e9111e 0x1a2434285d70a3a 0x26ec1f1866d01ee 0x1dfc4ea896b00aa) (w 0xb342d7814b01d6 0x8cc03981070202 0x80c3df81908297 0x22440568031040a))) (q (q (w 0x16bc0a587fd1152 0x8cc0838101059a 0x151a039c07301d6 0x14d406184b3038e) (w 0x10e413486c707fe 0x130427185390fe2 0x272c19c880e8187 0x40603980c30982)) (q (w 0x4041ff830f101d 0x30e03980c30982 0x55425983270be1 0x16bc21c86c707fe) (w 0x138c29c81eb0186 0x70a061c0730982 0x38c30041018982 0x1fc413486c70a6a))))) (q (q (q (q (w 0x130440784c109c6 0x13f438941078672 0x3ec385414b89f2 0x23140f140fb91fa) (w 0x38e1b780b901c6 0x1b7a0c8c14b0ac9 0x6440088201121a 0x24c0e7854f0296)) (q (w 0x7744b9419180aa 0x6442a788e703be 0x10f413186c701c6 0x41c1e383cb0b5e) (w 0x14e4061810102aa 0x1cc26084e3113e 0x30e1c187f080e7 0x132426b86250485))) (q (q (w 0x106425884b70972 0x1e5424b8425086e 0x1dd419f83670862 0x2744169830506ca) (w 0x1f542f483e70caa 0x20741b385330a3a 0x2b432d83cd054e 0x30c19f807d0742)) (q (w 0x228c4db805500e6 0x30c32d881d06ce 0x1ae2071c05500e6 0x196203ec07d0bc6) (w 0x30c1e6807d01c6 0x185403ec073067e 0x275447388a281c7 0x20741e583670f16)))) (q (q (q (w 0x1cc0718055078e 0x1e2c42a40e380fa 0x207407181018e76 0x1cc03e83c70796) (w 0x1cc061865a80fb 0x1cc03e83670a12 0x65c0a286e081c7 0x21e425a80930172)) (q (w 0xe043c983050972 0x1543a687210a5a 0x2e63a9863b03ae 0x2e4480828b0e95) (w 0x16bc3c5863b03ae 0xd9c3a9870b0e9e 0xf1c03e881700e6 0x2e602a80e30796))) (q (q (w 0x266c15a855b0e09 0x15440b83671146 0x1f403980b90f16 0xf2c08080e30796) (w 0x1f440b80e3078e 0xcfc407407d80e6 0x1f42608073070a 0x1cc03e83890b5e)) (q (w 0x19444dc864480e7 0x2e618287a880fb 0x22c2071c38707e1 0xcfc03041018276) (w 0x1cc4b641078672 0x64602a85fa8277 0x68e02a81fd0021 0x4241f8413b8276)))))) (q (q (q (q (q (w 0x7f4361410985f2 0x1d4c07b86888387 0x1b8407b866e838b 0x75e4608682838f) (w 0x1de20eec53b1349 0x16b43224233854e 0x18408388fa84d3 0x15407042cd8276)) (q (w 0xbe602a83ec81c3 0xe9a187c05507d1 0x1541f5436580aa 0xd4602a835086df) (w 0xd3a1a9c05506a5 0x15426a434f80aa 0xac602a82b086ef 0xaba159c0550565))) (q (q (w 0x15428d42af80aa 0xe2602a88a28707 0x5121d0c05510ad 0x15428e414580aa) (w 0xf9e02a8792874f 0x17e21f4c05509e1 0x15429943eb80aa 0x14e02a805287db)) (q (w 0x42211c055116d 0x15400c401180aa 0x11a602a87968033 0x32a257c05512bd) (w 0x15428c40cb80aa 0xf4e02a83d2896f 0xa2a264c0550d39 0x154226428b80aa)))) (q (q (q (w 0x135602a89be889b 0xc4226bc0551361 0xf1c332405580aa 0x13c61ab83508623) (w 0x25e04b86d50cdd 0x13a4262814d0655 0x21c421e817109c6 0x251424d432b90ee)) (q (w 0x220c24f447188e2 0x14663fd83528a13 0x20e43f8887b0655 0xcae1df83c30762) (w 0xcac1c2881109c5 0x146e188832b8982 0x1cd228ec00911ad 0xa4a1ebc27b07ae))) (q (q (w 0xb0c16082510a3a 0x147613a836484a3 0x1fa2296c04101c1 0x8405d453384fe) (w 0x153e0be80108177 0x78a2acc8cf0565 0xbc44c741e3836a 0x156e02482c285e3)) (q (w 0x159616b859706dd 0x11122d6c2c906dd 0xc9445a44458d8e 0x17ae21e849c8bc7) (w 0x22ba2f8c4cb0bf9 0x33a0b8c8d502e2 0x1dd403745f98eea 0x12403445fb818e))))) (q (q (q (q (w 0x185632182c48c03 0x160e2c1859106c9 0x19422c8c2fb1005 0x15742734625878e) (w 0x1a7617186888c87 0x1dba148c29f0521 0x4235cc89b09fa 0x203435c86d5830a)) (q (w 0x204c27484e7087e 0x8e41f087fe8e6b 0x1fc42c583e50462 0xbac29f83b10786) (w 0xcac42f43e1903a 0x203435c432b8762 0x10f42c5c47909c6 0x13bc24b477d8496))) (q (q (w 0x5343be822508ee 0xf8439a821d0656 0x126c21e89268e6b 0xf8410e8735093a) (w 0x16cc27d86988e6b 0x14fc16182bd0072 0x16ce1ad8363010a 0x52c3a784fb0e15)) (q (w 0x1df444685b28efb 0x16ce39a877d10fe 0x88440b83430ef9 0x1cd62d787de8687) (w 0x8841a183e10656 0x120c24b432b8b66 0x1df44a4821d08ee 0xd0e195838506fe)))) (q (q (q (w 0xcac1a180c31039 0xcae4ec881c8187 0xd0e24a888b0439 0x22e40b581fd02d1) (w 0x5cc0c9416982da 0x5a619581690686 0x1cd20b6c7e50ef9 0x5b40c9c2eb05ce)) (q (w 0x1d2c27e870e82db 0x10f414981a485d7 0x126c24e88b908ee 0x13ec38a4343915e) (w 0x138c19543e18ece 0x1c1c18687c88907 0x1cdc1868742892b 0x52e0a5849509f6))) (q (q (w 0x22fc1a9801711d9 0x176c3ce8357082e 0x1d7c1fa84a70bb2 0x1ac438d87590ec6) (w 0x120446e44178e6e 0xfd425385d50bb2 0x105c27d87110e1e 0xf8424184b90296)) (q (w 0x4741298071102a 0x89c2e781a51082 0x134445c87ff0526 0xd0c3be83c302b2) (w 0x30c195816902da 0x52e27d866280e3 0x1c40acc7a50ffd 0x5b41a1877d0786))))))) (q (q (q (q (q (q (w 0x1c619580c302d2 0x5a60f081df0b6d 0x52e0a586250ef9 0x952149c77d078e) (w 0x92c10e822511aa 0x11b4061832b1282 0x1c42038c0710526 0x23921a1c74d09fa)) (q (w 0x22bc24e8477087a 0x13ba1f0c5510936 0x125a20bc3e10922 0x236406184170b16) (w 0x15c2240c32b0326 0x1fc4241c24b087a 0x13a2240c32b0902 0x212c11a44958922))) (q (q (w 0x23540d2840111c6 0x120429c84950496 0xcac061819307c2 0x200a038c29300e2) (w 0xec43be41938906 0x25c070424b8326 0x1c52240c19f0fb6 0x1c2241c75109fa)) (q (w 0x1df2038c32b0496 0x1c42125c817072a 0x13921cac76509ee 0x4224ac2011066) (w 0x17043d7848100ba 0xc2417583f5089e 0xfc23284030906 0x1e9c44e834304ea)))) (q (q (q (w 0xe6c06182610442 0xec440e84ed092a 0x20b4133849708f2 0x176038826d0496) (w 0x192425a88d91109 0xea4276849500ba 0x9b424b8479105a 0x20741cd824b04ce)) (q (w 0x271414280710762 0x1c411082610496 0x99e40e87f100bb 0x99c0d2891511a9) (w 0x1dd4061807100ba 0x1fdc3be41a580e2 0xc5c072867284cf 0xaf41608227007e))) (q (q (w 0x30c27d87070c66 0x14d4075839906ce 0x205c038838f04ce 0x3960d2877d00ba) (w 0xfc18b83d90d09 0x3ac15e82c1044e 0x14d407287370c82 0x1df41c7839904ce)) (q (w 0xd9c06181a5102e 0x1c4295805d00e2 0x2034321405d80ba 0x5b424d818b0d72) (w 0x207402e877d12c6 0x236c0fa820680e3 0x6bc0358051009e 0x216c01a849103b2))))) (q (q (q (q (w 0x1ae43ff84e309ce 0x11e423b846d09da 0x258c0b6819300e2 0xd640e805d0efa) (w 0x10c4035c1890021 0x1df402e816d006a 0x243c03182c2806b 0xf4400840638936)) (q (w 0x11b43ff8263077e 0xa143ec80630786 0x5b401a87f10762 0x1ce4383405d80ba) (w 0xf1c02e814a80c7 0x13f43904035806a 0x161a02ec0350e0a 0xe8c13884650d7a))) (q (q (w 0x12fa038c3f50456 0x11ac2e2856903e2 0x169c2dc883d098e 0x11fc40e84d10822) (w 0x30e1fa805d0efa 0x396235850f0b8d 0x169c2dc84c7022a 0x52c3b980e48297)) (q (w 0x11fc0618213045e 0x30e1fa805d0efa 0x3963a484fd0e19 0x14442b3830b06c9) (w 0x104400d822901ae 0x164c3b887730826 0x113c2dd85bf0b52 0x11dc24b84250186)))) (q (q (q (w 0x1c43988949052a 0x20743be836707ea 0x6e02e827b01ca 0x13041a080730555) (w 0xd43f1801b0906 0xef43ef401b903a 0xffc17583430036 0x6e3be881d0946)) (q (w 0x6e00d81a30fc1 0x98421081770021 0x235423b833f044a 0x207400d8433115e) (w 0x1d8200dc7750efa 0x6c38784f710f6 0x1ce2b6814080e3 0x894223826d1299))) (q (q (w 0x9c418685828187 0x18c1d889db04f6 0x6c1b3844700e2 0x18e1ca803513ae) (w 0xa5c03184030185 0xc4419f80350786 0xf0c00d887b0036 0x146c4ec40638036)) (q (w 0x18e00d80630942 0xd438284fb0e51 0x92c1c787ea80e3 0x6e00d8063102e) (w 0x1fc2031c1990381 0x15d41b240c38212 0x35e115830d055e 0x138a072c4ed0a11)))))) (q (q (q (q (q (w 0x1f643f8410982aa 0x20e427080e48283 0x132c266801b1026 0x20342ae84ea81cb) (w 0x6c271414b8036 0x125c48784de82db 0x10f4432418b9236 0x23ba0d2c81d0526)) (q (w 0x7c601a845b053e 0x125a109c8110ae1 0xf44302422f9072 0xf1c1df87f1087a) (w 0x10400882930656 0x1fc423c88708497 0xa4c1f7824b0d3a 0x50419584d113aa))) (q (q (w 0x184a125c2930036 0x120a131c61b09fa 0xffc13d84b101ae 0xce417585610686) (w 0xb1c17a84cb0be2 0xa4c3f1832b0036 0x12c4190848281af 0xd0c1ff82250672)) (q (w 0xbac212843d09da 0x127440d849b0aa2 0x1f8c19580d7115e 0x4413182930312) (w 0x275412587db0082 0x55423b81a481af 0xd4457849d0936 0x69619582930036)))) (q (q (q (w 0xbec17a85f1020d 0x441318189034a 0xd43ed87310082 0xcac4ea82930036) (w 0x13b411740d781ae 0xefc3f8843d09c6 0xa4c00d80d7034b 0xbd42f540d78656)) (q (w 0x6241da822f9006 0x10400882630497 0xa4c06b83b10fb6 0x89206bc32b13aa) (w 0xa4c1dc83b50a6e 0x1ae2131c32b0036 0x124c0c381850296 0x12620a5c32b0526))) (q (q (w 0x99e1958293087a 0x13b4133814b0021 0x89421e826309c6 0x6c1d883b9076a) (w 0x1c2a0a5c32b0526 0x1f6c3ee88e701de 0x334013890a84c7 0xbc3e68157019e)) (q (w 0x10fc0ed818d03c2 0x17441fb8402819f 0xc1a0abc43f102a 0x205416684e904ca) (w 0x1f8a132c157087e 0x15dc15883d701ca 0x25c16380e10a52 0x13b40a681e1093e))))) (q (q (q (q (w 0x35c1fb889f09d2 0x4ac17181db087e 0x52c132815713aa 0xd400d82930656) (w 0x26dc0678262812f 0x2754149801b033e 0x50404b80eb0656 0xa4c00d809701d6)) (q (w 0x33e0b6832a812f 0xa4c067843d0e69 0xc3439840cf8656 0xfcc13a84231236) (w 0x230c0f8890f128a 0x12e40a587e30036 0x133435c84ed0996 0x33c2608483012e))) (q (q (w 0xa4c1958735087a 0xc340c5873081af 0x255c17583f50846 0x132c25c801b03fa) (w 0x1cd421e848309da 0x33c26084030526 0x3543f0827b0656 0x27543ed80d70686)) (q (w 0x125a067c14b0fc6 0xcac067843d05ee 0x33a06bc29308f2 0x33a06bc0d70fe2) (w 0x6c149832b0426 0xf1c13b86b281cb 0x33c04b80d701ca 0x6c0d240978656)))) (q (q (q (w 0x1c401a89d700ba 0x614361401b812e 0x55c2e9847911d2 0x89201ac5fd099a) (w 0x235429d84770612 0x133401a821d02e2 0xd62fe85f102ae 0x113a02ec3a71251)) (q (w 0x16a42dc84110bde 0x16c41fa819107d6 0x90c2da86dd0b36 0x119423c846d0a76) (w 0x141421f84250036 0x25e3f3876e80e3 0x84430580f305c5 0x104425481b9044e))) (q (q (w 0x15542d481e90826 0x8040a883a70322 0x109400d84e70972 0x166c2d883f51136) (w 0x1c2f388df0486 0x342db853b1096 0x33e23f843f0016 0x17407580ff012d)) (q (w 0x62400780cf039e 0x1c44d86dd11be 0x10fc00d800d0016 0x1c424d817f0a0a) (w 0x1c36a849a800f 0xa7c2e7400780e2 0x94401f838280e3 0x275400d82e300fa)))))))) (q (q (q (q (q (q (q (w 0xce41f088790126 0x76409781930b5e 0x89424884cd09ce 0x216c236843d08ee) (w 0x14fc2ae8505000e 0x13342738803082e 0x1e282843d000e 0x1a04bc30d06a5)) (q (w 0x11e426f4007806a 0x16ba067c6b305ce 0x33e00380cf05ce 0x1c067848f0439) (w 0x13342d58276819f 0x137a003c007019e 0x241432a40cf88da 0x26bc2e986c3030a))) (q (q (w 0x64206bc00703b6 0x1c72072c4a903d2 0x89c049834b06c2 0x10940e78411028a) (w 0x6442d484e309ce 0x12a425684b9060a 0x6440f487250332 0x1c01a80d70db6)) (q (w 0x70c37840ff8036 0x3fe003872b01fe 0x13042a3891710d5 0x35e00380d70a72) (w 0x35c39583f501fd 0x1c392844b07fe 0x212414840d7806a 0x11b4425845b0076)))) (q (q (q (w 0x263400380d70e4e 0x1c06b872708da 0x97c20e4035806a 0x261438240d78bea) (w 0x4ae1ab835281ff 0x50608a811908a9 0x19e20a5c2ef0935 0x7e430b865703fe)) (q (w 0x5860b0858882a3 0x5b632b81eb03ed 0x138a048c3450121 0x78c274418b8832) (w 0x16f4029419389c6 0x6e64a78538834b 0xb04161827f0d15 0xb741b741c38f56))) (q (q (w 0x1fc41cb89d283b7 0x6fc03a819c83c3 0x1d61f480650376 0x18ba0dfc2d105f1) (w 0x10d445e41e3884a 0x5820f5c7f1077e 0xf1c326410d821a 0xda41b5856682c3)) (q (w 0x8ac27883ec83e3 0xb0c130852a83ef 0x6c1f541f98582 0x6960d284548427) (w 0xcf41a8872f0cf5 0x1c0c0e986ec8487 0x6c02e867284a3 0x9964ce870a84c7))))) (q (q (q (q (w 0x2641a8854b0b1d 0xa5c01a426786e2 0x5bc22c816a84db 0x16ba0b5c17d1172) (w 0x1a1a0b7c1330a46 0x19941de874513aa 0x10c49742718e02 0xb0c015816a84ef)) (q (w 0x1443da814b0582 0xae17782010312 0x52e00d897b0705 0x52a0b5c1731305) (w 0xa24422414b84ee 0xa4e1e082fe84ef 0x13a214ac2890eed 0xa5e27284cb10fa))) (q (q (w 0x8da155c7ab10b9 0x392157c0a50a32 0x23ac38e40e587ea 0x1c7c39587270e4a) (w 0x19f407782648563 0x25a132c8e70c76 0x21843a040978456 0xb0600d83ec857b)) (q (w 0xe3c4ba42e789e2 0x43c176893885d7 0x764262855e85df 0xb1414e82c283b3) (w 0xbde06a8740853b 0x1c2217dc0510585 0x1c3c383871511d6 0x39438a42ff8e22)))) (q (q (q (w 0x39600d87110e1e 0x16c123827f0589 0xc1e1b6830e84ff 0x207a185c2211005) (w 0xef44db43118ab6 0x9a61348650862f 0x76a190c4c10961 0x13e40df41db89f2)) (q (w 0x90610f8240837f 0x41a195c4f90ac9 0x101c47841078442 0x99e0ea8266867b) (w 0xc42155c2210555 0xd1c12143118006 0xa4e11082928487 0xa2a02ac4fd00a9))) (q (q (w 0x13e426b428b89e6 0xa4e11182928683 0x16ba1a1c8510cdd 0x1b2a1a2c13b0eee) (w 0x272425a434b8f56 0x18e404a86de86a7 0xdc60ea83e686c3 0xe3e07a82d3096d)) (q (w 0x1a220e2c1c50e2d 0x94436b43958686 0x1c4c0e9876884a3 0x150434443978dd2) (w 0x97c180439b8d02 0x126424e847705ea 0x1a140c086068603 0x3121e0c6730747)))))) (q (q (q (q (q (w 0x1e2c18940c58152 0xf5e01f87c287a3 0x1522044c0a90111 0x196a1ecc33f0eea) (w 0xb4438243e192fa 0x26ac11843eb8e26 0x24e21f6c239043a 0xbf414943ef91fe)) (q (w 0xa4e1e281a105e6 0xa4c1e282ed0341 0x1b9c42387648527 0x6cc06342fd8e22) (w 0x10e43f840cd819a 0xf16260889e8367 0xfde31c81d10e11 0x105e38480f30c31))) (q (q (w 0x21ca20cc3c503b9 0x16f42274423830e 0x1c24388827b00a6 0xe409840538036) (w 0x4c629f87e90586 0xa9647482a5115d 0x1942043c08709cd 0x10c6313865b01fa)) (q (w 0x10d637e83f50df5 0x11a222ac8c90dcd 0x1d74294445986da 0x11ae29682d30082) (w 0xc3a1f4c01b07d1 0x16c008430f8036 0x994149807c88ef 0x24743e2448181d6)))) (q (q (q (w 0x14e443d839c8907 0x1a120dcc4c10372 0xe76389862301e6 0x1f2a247c28d0b39) (w 0x105c33d40cf819e 0x19ec4758682882f 0xa8c03844918d02 0x124e1ab834e80e3)) (q (w 0x1c2c30983a10e25 0xa3445c8460892b 0x26dc0f0807c892f 0x1241c9449984d2) (w 0x89c01f82ae8727 0x11e02380e8855f 0x10cc15289491029 0x46c29d82ba893f))) (q (q (w 0x8c01385728947 0x892011c86f0fde 0xe141f84027853a 0xd7c1a984e6853b) (w 0x59a1a9c31d0986 0x11bc238849b02ea 0x59e17088f90502 0x8841bf831d00c1)) (q (w 0x11e081804680c3 0xd6a013c245004d 0x164c1b241038316 0x62e087829282eb) (w 0x2d2138c1fd04e1 0x9dc41840b585b6 0x17600d805c84ef 0x2422140c57f0631))))) (q (q (q (q (w 0x9c436942db8216 0xb441a482b284e3 0x10cc06b42b38682 0x96c19e431982e2) (w 0x113412c824884b7 0x6c0f781448493 0xcf610086be84b3 0x4c2110c22107d9)) (q (w 0x6cc40a4131848a 0x4ec3e083ac8693 0x1042ac852c875b 0x3ac05b80d887db) (w 0x2684102862c81b3 0x8cc13844718c76 0x25241a982248467 0xaae15585ae894f))) (q (q (w 0x9c2258c64b04e1 0x10436d44b58f42 0x13d417c40418c1e 0x5661d881588987) (w 0x1982262c30d06c9 0x2940b644d7878e 0x13863e7827089bf 0x98a272c94908bd)) (q (w 0x562131c6730746 0x11c431941598786 0x181c07786028747 0x3e4079862888e3) (w 0x169437d40f988e2 0x54c34444718dfe 0xc8e191827082a7 0x9c2259c4b304e1)))) (q (q (q (w 0x1ee413843fd87fa 0x100e250840289d7 0x6b2108c01b0421 0x128419641ad8942) (w 0xbe600d82f8865b 0x136a260c4c104e1 0x6c26e44db8036 0x136600d84d889bb)) (q (w 0x9c218ec31d04e1 0xc9c13843298652 0x122e00d848a864f 0x1222243c01b090d) (w 0x6c1b744898036 0x123600d848c86df 0x9c21c1c01b0705 0x128420044ed90ce))) (q (q (w 0xe2600d83888803 0xfea0a2c01b0289 0x128448d43fb8036 0x13c6453827089df) (w 0xf9a1d3c01b074d 0x6c0c843e78036 0xe0600d83808323 0x10b2279c77904e1)) (q (w 0x1dac138442d8942 0xf961f2827089eb 0xd3220ac41504e1 0x6c4138434d8942) (w 0x11a600d84688363 0x12ba267c4a1099d 0x166c13844af8036 0x12de00d84b689ef))))))) (q (q (q (q (q (q (w 0x9c227cc4a10a2d 0x1924138416582ca 0x13f63e0827089f7 0x9c2282c7b704e1) (w 0x251c13845098a72 0x145e49f82708a1f 0x9c228cc01b1295 0x6c4b745298ade)) (q (w 0x4f6250813c8a57 0x11320f9c1f304e1 0x1284214444d8036 0x2ee25080ba8853) (w 0xfe216fc2df04e1 0x4ec13843f98942 0x14d63c382708277 0x16b229bc79b04e1))) (q (q (w 0x259413845398036 0xc8619082708a83 0x1d22a3c81504e1 0x6c0fb40758036) (w 0x69600d81a483ef 0x9c2183c01b060d 0x128417f41d983b2 0xac625082b085ff)) (q (w 0x9c2072c4a101c9 0x7741384345868a 0x106620c827083bb 0xdc21cdc01b0735) (w 0xf1413843718036 0xbf600d82fc878b 0xe3a0dcc1b904e1 0xd4c138438f8036)))) (q (q (q (w 0x128644c827086a7 0x9c224fc49f04e1 0x1841384087810e 0x152635a827080c3) (w 0x1162124c01b0491 0xd24138401b8036 0xeb61d682708693 0x9c222cc4a704e1)) (q (w 0x24c4138447d88fa 0x129e1fa84c684e3 0x1a1433e87990915 0xf5621383d4898f) (w 0x3922a5c03f106d 0x512072c6d90332 0xd0437445598332 0x9342c281908abb))) (q (q (w 0x15861b38388849b 0x1b622b2c2050d75 0x19341e38565038e 0x15262a48446838f) (w 0x15f22b2c36d0711 0x19c223cc4790daa 0xdba2b4c7c7104e 0xdba2abc5570faa)) (q (w 0x4e40dd456f8b2e 0x3542244139837a 0x3a0ddc6a30d2a 0x1ba07ac6a701ea) (w 0x99417a803100d6 0xf2c11280eb033e 0xa2a035c9b70792 0x98441a406f86da))))) (q (q (q (q (w 0x15d610181c68ae3 0x15de1e389d504c9 0x85431a457f8ca2 0x101c25d83650c56) (w 0x164c04f80a70132 0xb04126844d07ce 0x94c034804f061a 0xfc41b384d1073e)) (q (w 0x24cc2b6866704de 0x10c403e80eb07e2 0x15d40db815107b6 0xf6c218807d05e6) (w 0x1fc432c80c3088e 0xec41e1857f07b6 0x15dc03e8431077e 0x30e4ea8268809f))) (q (q (w 0x26dc06181e1009d 0x8561d883168187 0x6c425a80830a09 0x130449587d28107) (w 0x71c1c441b19006 0x5860b086e106ce 0x71c36d855d0dc1 0x9be0f4819084a7)) (q (w 0x128a179c20b0b1d 0x6144b885fd036a 0x55c0c94185830e 0x74c1b6805482af) (w 0x6d605a84b68327 0x1241b2c9bd0d4d 0x1e6425b439f833e 0xf6e2248010877f)))) (q (q (q (w 0x2712223c08503c9 0xafa110c2210f5a 0x99225ac0490f56 0x4ac160455d87e2) (w 0x15b607b87128257 0x15d6385801b0e2d 0x8401483a90589 0x111c26a8085017e)) (q (w 0x212c0ee84428053 0x4a4112803104e6 0x4740928121024e 0x4c42ad8217017a) (w 0x135404287ab0696 0xa418e835906aa 0x1a8c0fe869e817f 0x44042844900ae))) (q (q (w 0x42092c029015e 0x7d434a412780ae 0x47408f86a301aa 0x494162828d0aa6) (w 0xa41ac8085015e 0x14fc16384b6823f 0xd5405f80f11332 0x2f400881fd0052)) (q (w 0x2fe04284d5023e 0xd6408fc33909dd 0xa405f812586aa 0x4a62478010817f) (w 0x4a408e812108c5 0x2fc42182890042 0x2fe0148359010a 0x154c35389bd01c1)))))) (q (q (q (q (q (w 0x214049803f0042 0xd641608809058a 0x167400841298052 0xea401483590252) (w 0x1a241a1839a8253 0xe9c2f483ff09ee 0x7cc1ca41318d0a 0x7760cb81bd039e)) (q (w 0x1941ff80930262 0x2fc094866f07d2 0x774259413189aa 0x4c425c866f0126) (w 0x13541f4806507fe 0x19c2098c0bf0252 0x20a425681990346 0x6440f483050262))) (q (q (w 0x2fc26a866f0d02 0x87429f85528263 0x4c408f831d0442 0xa41ac8355010a) (w 0x5d4160411f8252 0x19ec18285ed04ea 0x47c094808507b6 0x74c12c411f8052)) (q (w 0x6440cc88f48263 0x179c2ca869507ea 0xa4094812482eb 0x42c4c58032824b) (w 0x7763d58049096a 0xb0c163836f1031 0xe9c1c18597007e 0x47c09480930346)))) (q (q (q (w 0x8920f9c02906b2 0x12425a82831316 0x77414183cc8093 0xc74094819f096a) (w 0x2f40148359024a 0x7cc04284d50006 0x1263d580488007 0x3c607a80af01e1)) (q (w 0x3c41c1803f0c29 0x4a41ac80850126 0xa4001811f017e 0xd6411a82be81e3) (w 0x1eac05f80030252 0xa4092831d01e2 0xc010839e8007 0x1a62001c1f3010a))) (q (q (w 0x1124007838301e6 0x24c01f802100a2 0xc6c161400f810a 0xd6400780bf8c2a) (w 0x273a007c0030052 0x8405e805f05da 0x1354042800f017e 0xc014835906aa)) (q (w 0x17c0fe8694801f 0x1a8c0d0811101aa 0xa41ac889d042e 0x842a984d5017a) (w 0x17e0428003001e 0x48402f82b908c5 0x3c0428021023a 0x861728032801f))))) (q (q (q (q (w 0xd6400782c3058a 0x2232007c0030052 0x3c1ac83110672 0xb0a019c0290006) (w 0xcc02b859d0042 0xa41ac8003001e 0x3e1ad800393aa 0x1f32010c32d0275)) (q (w 0xeec0104029887e 0x1ec14040338446 0x8ac0fb812b0662 0x6e202bc3830086) (w 0xc14270405f8772 0x5141ab8197069e 0x86a03dc0990582 0x2524042c8d30006))) (q (q (w 0x8440bf8982817b 0x35433a40bf83a6 0xc8c42c40f18dde 0x44629e81a481eb) (w 0x15ca08fc3850109 0xef4329405b80b6 0x49619488588243 0x1c640fe820501e1)) (q (w 0x212078c6c10242 0xdf43d341218da2 0x172094c245010a 0x12b20cbc18101e6) (w 0x19ca05cc4110172 0x3e4319861301da 0x3c410681b481db 0x9141fd816c81f3)))) (q (q (q (w 0x3c419d41b5844e 0x34c00a88f683bb 0x9341c1812b06d6 0x1aa20f9c0f1061a) (w 0x84608981191302 0x85e042838d0279 0x86e17382ad08d1 0x8861ef82af1139)) (q (w 0x12da111c0a910f1 0x14440f882358592 0x3c41c180430436 0x9361e181a08437) (w 0x222139c27b1205 0x3c42884089864e 0xa0e078850c8503 0x14c2146c0f10acd))) (q (q (w 0x3c427f42af81e2 0xafe07885028573 0x20ea162c0f10af5 0x3c449642c981e2) (w 0x6078800085cf 0x52a188c0f1125d 0x3c40f8414b81e2 0x116078804483e3)) (q (w 0x92205ac0f10169 0x3c402b424981e2 0xae0fe802a80af 0x201a010c02103c9) (w 0x14942b740f1824e 0x49e1108237058e 0xa0a0f2c2ad06a1 0x144c14641fd8572))))))))) (q (q (q (q (q (q (q (q (w 0x59a146c2290443 0x59e170846f092e 0x51416084a50925 0x2660ea809906e2) (w 0x53e0e9814f09b5 0x25c115809d0001 0x77410286848003 0x25e35887590a16)) (q (w 0x3bc3a783910c81 0x1a14331839d01ee 0xf1422241d58e26 0x62438942058a8e) (w 0x7611d801c855b 0x19c2170c56d0d09 0xbca18dc6ed01ee 0x130a179c1910a2a))) (q (q (w 0xc761b685250b2e 0x165c0df825d085d 0x6360c68978837f 0xf4a0dfc1bf0919) (w 0xdcc141425d8306 0xd4a0eec1dd0712 0xc5427a428386fe 0xcb61c6885a8653)) (q (w 0x1e2a198c3a70b99 0xf82153c4a1054e 0x1ec41d785630066 0x14025802500b2) (w 0x2dc07580e9016e 0x940e5893c80b3 0x2ec02c804b01f6 0x9605b80eb01d2)))) (q (q (q (w 0x9405b82df0759 0x12e06c805901f6 0x940d080710275 0x12c02c80d901f6) (w 0x1524250404b81d6 0x9406c80fb0096 0x1a2012c0b700b2 0x12e075802d0a02)) (q (w 0x3ac02583f1033d 0x94075855d004a 0x1664dd874a8097 0x140268033075d) (w 0x1e2c075802d00d2 0x12c1c3819f136e 0xc6c37b404d804a 0x99428f807c80e3))) (q (q (w 0x12e012804b009a 0x67c026c58904d1 0x2de025826b004a 0x9405b802d0901) (w 0x1f447f80ec805b 0x73205bc04b004a 0x22341d985890042 0x31c0258005011e)) (q (w 0x3ac05b8387015e 0x3340638091005a 0x3ac05b80af070e 0x892048c02d000a) (w 0x14120854d0066 0x2bc063808f0f56 0x26dc132802d01d6 0x12c0128091033e))))) (q (q (q (q (w 0x143ba804a800b 0x961d98316800b 0x9403e81e104d1 0xb605986ce804b) (w 0xf8405685cb01d1 0xb400283bd0862 0xb610a83b101d6 0xfc2019c3670109)) (q (w 0x275424c404b81d6 0x1f4075829280fb 0x1f41e3826880fb 0xc4a048c9d500fb) (w 0xb843a740ad9346 0x26dc12f85ae815f 0xd6a059c9d50122 0xb405987750042))) (q (q (w 0x8605987751112 0x1dd401080a906c5 0x275404882650166 0xba42d789b68043) (w 0x2ce01089d5033e 0x2cc17682e50099 0x67a010c9d50042 0x13607580ed01c6)) (q (w 0x42025c0210095 0x5cc03640b380a2 0x1b6026805101d6 0x894193839306c9) (w 0x218c1fa81650a6a 0x5fc244846508ba 0xfcc100806d02fa 0x109c41285a50266)))) (q (q (q (w 0xb0c113802b03aa 0xe9c2e6800500a2 0x8402681910b52 0x27540258059038a) (w 0x275426a82068057 0x2de193835e80db 0xd92015c02b00d9 0x87c018860107a2)) (q (w 0x3ac02589b70056 0x2754010804d000a 0x4402881f88057 0x27540158021009a) (w 0x844ea804d0902 0x13612682648057 0x1b601089d501d6 0x66425484bb0441))) (q (q (w 0x89c1148921038e 0x1dcc1fa84670b4a 0x10240c885a9084e 0xa1c05683648177) (w 0x14075845b1002 0x113a056c19f136e 0x2ee1fa827b0176 0xcd41bc82af0b19)) (q (w 0xb2c167828b09b2 0x121c3a4870b041e 0x2b4232888f0fa2 0xd1c21380bb10c6) (w 0x7144e384010182 0x16e41d385e90b9a 0x19b402c8213107a 0xac036809100e2)))))) (q (q (q (q (q (w 0x2754057802d13aa 0xe2c2d740ad8122 0x26dc03580ad015f 0x1b603689d50122) (w 0x1b4015802d0275 0x3ac4d186008057 0x1b60cf89b704ca 0x1b41b280a9016d)) (q (w 0x9941c680050276 0x16ba036c0eb053a 0x3ac14e89b7069a 0x15640e3409180da) (w 0x13a404980b1039e 0x13bc1e8824f07f2 0xb34083821f0062 0x26dc002806d0122))) (q (q (w 0xa74132838d033e 0xa74038802d01d6 0xac4ea80eb0042 0x4ec21685ae8057) (w 0x214025802d136e 0x26da015c9d50056 0x27540158387015e 0x3ac4ea8021009a)) (q (w 0xae1e384988043 0xc427e803900d1 0x228411183b706ca 0x14075832309da) (w 0xb60cf89b704ca 0xd94275808b0111 0x26dc1328021000a 0xf41cf813a8063)))) (q (q (q (w 0xc4004802d000a 0x23c3d5813a807b 0x19c034814d0bf2 0x57c01b800b005e) (w 0xc40cf88cb005a 0x3ac0108265136e 0x23c43480488017 0xe406d88210276)) (q (w 0xb4018800b007a 0x67c4db826501d6 0x7ec0d681f48017 0x24241b2815f005b) (w 0x8400280eb025e 0xc600589b704ca 0x3ac01088cb0059 0x9944db80090016))) (q (q (w 0x240b180108013 0x5342fd40098042 0x232c006802f018a 0x241b280a90116) (w 0x26dc132800501d6 0x7fc03e8031033e 0xd0432040058042 0x1f341b3868d0c6a)) (q (w 0x260e7800509d2 0x270c38880ab0c41 0x2e1f1886301d6 0x80c373820b04b1) (w 0x11c04981ff0dfa 0x218c38886210cc2 0xb6c00585e707c6 0x1c444e186210cc2))))) (q (q (q (q (w 0xa040f8400b87c6 0x8602182c4801b 0xb623486c90899 0x1094242849d0ec5) (w 0xbe163817f09b2 0x3e412482d90305 0xbf425b802f09a6 0x1d5c35683730e22)) (q (w 0xe9c2f48555036e 0x96437b402f89a2 0xdec2a340318dc2 0xe60808010806f) (w 0xf635080570e7d 0xb041c1835703c9 0x53c1a7404788d2 0x1263c485150b0a))) (q (q (w 0x12e0fb83890e41 0x12c39280470e95 0x1c4c15688ae8097 0x15e15f895c809b) (w 0xc3437a40678382 0x62430340698332 0xb1c2eb82d3115e 0x664033406d8cee)) (q (w 0x232033c3e900ca 0x150c413407d83be 0x271a044c42509ba 0x294031408b81aa) (w 0x1b944b0861e80c7 0x183c020866a811b 0x11ac30e821a8083 0x8440468041014a)))) (q (q (q (w 0x34440485790b52 0x1b82020c2c10322 0x1c8437b808d8296 0x1a12047c6a50e92) (w 0x19cc344839500aa 0x2a60ed80448123 0x122c10680df0ce5 0x2062055c45b08ca)) (q (w 0x45c2cf80a503e6 0x5b41868213107a 0x2be4028252815b 0x14b2045c08b00e1) (w 0x4e2058c2d3063a 0x14ac3ad40b78a0e 0x133c096818e8177 0x13e44c1889512a6))) (q (q (w 0x10c0fe40c188da 0x774016838306e6 0x1c0c02e863702fe 0x14e437c869304a2) (w 0x1f1406a80d30b3e 0x80416087d51032 0x31e0a586de818b 0x314350873d0dea)) (q (w 0x4406e808b0402 0xf4c0bf81ea8117 0x1c0c37682010dae 0xac06a808b0022) (w 0xd82062c08b01ba 0x74c12c8659021a 0x1d1c00882010dbe 0x22c06286f50e12))))))) (q (q (q (q (q (q (w 0x784308408b935a 0xcc32b40c58c62 0x5dc36285ae8067 0x30623689830182) (w 0x16bc10e82850039 0x22c26a89690792 0xd9c0998088803b 0x226042886f1226)) (q (w 0x1cec045c2d1096d 0x74064871f0e86 0x3361e389688193 0xb741bb40c98192) (w 0x21437940d98302 0x744d440db86ce 0x94402a86f681bf 0x3a606d80e38e06))) (q (q (w 0x3a2019c03300a9 0x135406480df01aa 0x64c0e9803281db 0x1d1c3a1873b0dbe) (w 0x1354064801d01da 0xc3405283028067 0x4a413a82270cae 0xbb402880810586)) (q (w 0x94400881970c22 0x135401980df0dae 0x1d0a040c0d50192 0x1fcc31c40df832e) (w 0x89c32c8267021e 0x14409487bb0cae 0x74c00880df0c32 0x20437a87470dbe)))) (q (q (q (w 0x32415484d50066 0x3dc40c4033803a 0x35406240818066 0xcc07980ef0102) (w 0x105c0f0863881bf 0x3bc06e80df01db 0xce3e280810066 0x1bfa040c2d1037d)) (q (w 0x67446340df81d2 0x14409480d30cae 0x65c00880650c22 0x94437f80e907d2) (w 0x7437c86930dae 0x35426a80c90066 0x186402881948067 0x65c00880930e5e))) (q (q (w 0x1d0c36f81d304b2 0x135401986f50e8e 0x763e2801d0192 0x3cc06e80c500e1) (w 0xce06a801d01de 0x37401980ed138d 0x763e2801d01de 0xce23685f31005)) (q (w 0x19340a18557017d 0x13543c189c1077a 0xd9c1f640c9803a 0xb0423487af0af2) (w 0xcc06440e987d2 0x13243814033803a 0x1bfc37886f705a2 0x202076c0330193))))) (q (q (q (q (w 0x26cc00e40818b9a 0x7442480330116 0x1c8426a808c8067 0x3b401986a50e92) (w 0xfc18281268067 0xedc14a83ab011b 0x1d4c09086570cce 0x122076c2890dd6)) (q (w 0x16640d38049814a 0x48432b836d060e 0x135407687830512 0x472076c01d0066) (w 0x14a413b813f024a 0xa2407880ed07fa 0x72019c01d0066 0x195a019c033123a))) (q (q (w 0xec401940ed8aca 0x2940984033803a 0x3ee1d8801c81df 0x19e068804300cd) (w 0xcc06e83170039 0x202c05285588203 0x3740128100821b 0x199a012c033003a)) (q (w 0xe9c2cb865b060e 0x100c3c780338cae 0x1932080c01d004a 0xe0c08b865500ce) (w 0xd8c1ad8093060a 0xd9c18a819103d2 0xcc2cb865b061e 0x135408080c9074e)))) (q (q (q (w 0x741de801d081a 0xce00e80dd062e 0xc42033c2d301d1 0x223a074c2590142) (w 0x1c4a080c4070812 0x178c2ef410f8536 0x8c0e0813f0126 0x244c43784370266)) (q (w 0xc42011c6eb01e2 0x195c03182370026 0x66440485150046 0x135437582c10322) (w 0x743ad86b70e06 0x1132011c0250806 0x36c128846904b6 0x36e20686930dee))) (q (q (w 0x2140b081d30111 0x48620180ed023b 0x195c090810d0dc1 0x8c26a80db023a) (w 0xcc012840308fe 0x70c19780b48047 0xe9c2f4836d0176 0x36430780b30036)) (q (w 0xdb4024868f0dd2 0x231a00dc3a70322 0x6c370880b0332 0x145426a80df1382) (w 0x8c09e86570322 0xcc0128403003a 0x6e00e80dd062e 0x11a43c582c70a65)))))) (q (q (q (q (q (w 0x214044836700e6 0xb1c0da88cc8047 0x195c2ba836d046e 0x741f487af0046) (w 0x1bb401980250806 0x6c36c870b0e2e 0x37418b801b067a 0x270400e401b803a)) (q (w 0xce1de864e8047 0x200a024c0930a09 0x5fc308807392a2 0x1b5c37883d300ce) (w 0x1ce0c480728113 0x195c05280b10c22 0x8c37886d70112 0x189a044c01d09aa))) (q (q (w 0x2541de857d054e 0xf4c12c817f0126 0x382058c1a703a6 0x2c407640b58142) (w 0x6c01184d50112 0x135406e8207003a 0xca2044c01d0f06 0xb4418f80e306ce)) (q (w 0x6c00e86f10dfe 0x962058c08909aa 0x1260d381d30092 0x12432b80ef015d) (w 0x8c00d801d0162 0xb2200dc08909aa 0x6c04740498136 0x202c12c401b89aa)))) (q (q (q (w 0x1c407b81c7014a 0x135400d800502a2 0x1e0c00e401b81ba 0x2be2b080848113) (w 0x2bc058c3070cad 0x8c057c3a70b2e 0x7418b80890036 0x8e19e801b81ba)) (q (w 0xe0a039c073040d 0x1cc08740218042 0x1c1406e80670c26 0x11a044c3a70b2e) (w 0x22432b836d014a 0x67a023c7050db2 0x374011804700e6 0x6c38b870b003a))) (q (q (w 0x1cc15a871280e7 0x11c002815106da 0x1c2c38b801d0e0a 0x1c5a011c01b0046) (w 0x8c00d870b015e 0x6c10a801c8037 0x11200dc0fb01ba 0x13542cf401d80f2)) (q (w 0x8c26a81a68047 0x1d1c1c7825c808b 0x206406a86a10e7a 0x122023c96d135a) (w 0x25543de8259026a 0x199c32f86470cba 0x6640c88515036e 0x114023896d077a))))) (q (q (q (q (w 0x212a022c47f0036 0x6c200842902d6 0x1261188690808f 0xaf41fa84d30171) (w 0xd9c01780d50e7e 0x24c052802d0cae 0x9642d481e902fe 0x74c0cc819107a6)) (q (w 0x8c023801b12ee 0x1b9a016c81912da 0xc14456407389aa 0x13540b0845506ba) (w 0xb0c01f80e10126 0x2024185821d10da 0x3b40c881e90582 0x124058407380e6))) (q (q (w 0x165c1dc807304ea 0x8642274073874e 0x195c232804904ea 0x5c2be802f0136) (w 0x5fc1c48259118e 0x6641e981d30f7a 0x84c28a85b900e6 0x27041dc801b0322)) (q (w 0x114023896d005a 0x1ba2016c02d0f06 0x142a022c6db0536 0x11e06a82e70e7a) (w 0x1ef412c8113002e 0x13542cf819903a6 0x25b40c88515132e 0x12601680c8802f)))) (q (q (q (w 0x121c30882c71149 0x11941d385cd01b2 0x12413b828908b6 0x100437f86fb084e) (w 0x6c01680171382 0x4404b82588093 0x1354039c6e9072e 0x1aa40a586e480f3)) (q (w 0x3e2044c7250eaa 0x3fc1e9805506e6 0x1dcc14d87230db6 0x441008089084e) (w 0xb400b89c100f2 0x6442d483a70b2e 0xf7a024c01b0092 0x106a03cc61f00a2))) (q (q (w 0xb1c03f8051077a 0x36403c8427090e 0xa2422d84651366 0xe9c2e6804904ee) (w 0xb400b89c10802 0x1e0c00b40498036 0x28402340498092 0x1da414d872c80a3)) (q (w 0x169203cc3a70b2e 0x1b8c22a83d5026e 0x16a421387730dce 0xfd405c40978322) (w 0x195c0498367005e 0x64c0de802f80aa 0x109c04b819903a6 0x32403c80730112)))))))) (q (q (q (q (q (q (q (w 0x7a42d4851509aa 0x6c01680490322 0x64c1ba814680ab 0x1b5c071847107aa) (w 0x1bf437f86fb086a 0x16a437c86930e06 0x74c05b40738322 0x1d5435486e50332)) (q (w 0x132203cc1910a2a 0xbec0084089858e 0x11542d282270112 0x1e41d380d90c1e) (w 0x22600d81910b52 0x74c0c9802f04b1 0x26cc21380890332 0x135403989c100f2))) (q (q (w 0x7a42d480550552 0x6c01680490322 0x5e00b8783002e 0x7b422882990349) (w 0x144c2e485e5097e 0xb61fa819103d2 0x144c2f281ef097d 0xbe1fa819103d2)) (q (w 0x120c00b83b10199 0x74c0288258802f 0x1d1c01180d50d42 0xffa011c96d01aa) (w 0x3b40d38083017e 0x1261d3855509aa 0x962028c3b10f05 0x1240284055814a)))) (q (q (q (w 0x8c4e080170036 0xd9c20a86548093 0x200c33183890536 0x2c41d38597077a) (w 0x8c4e083a70b2e 0x8c0288049002e 0x144c2f28518802f 0x89436383008093)) (q (w 0xe241b3881b06c6 0x1ce1f183d302fe 0xf3a02dc05b0021 0x5c3e240838f16) (w 0x22400b891c8113 0x8c07b8050802f 0x24743e28017802e 0x16040674017802e))) (q (q (w 0x230c0bf805d039e 0x5c21980238f96 0x25242f882248113 0x25c151898e812f) (w 0x20ca04dc017109a 0x1e344578971030a 0x28621980d70632 0x22bc4158177031d)) (q (w 0x26c05040af82e2 0x26e00b80890806 0x128c0c489590c19 0x10cc0b888af031a) (w 0x35c1bf85f08163 0x2c621980b105ea 0x5c04484030136 0x2bc2b883d88113))))) (q (q (q (q (w 0x148404dc4330a8e 0x22400b84330982 0x128c0ec8206815f 0x5c4457818d0312) (w 0x2bc00b808901ba 0xbd419f84f08177 0x5c04480af0176 0x26a416889928113)) (q (w 0x22640c808901ba 0x354350873d0295 0xcc408040af8b3e 0x23c04484b68177) (w 0x31c38f408989aa 0x2d2063c6a10e7a 0x56c2e140b58086 0x6942dc853904e6))) (q (q (w 0xe9c13d82130b2e 0x32637884350dfa 0x1274237843d08b1 0x1e42066c2f50936) (w 0xa6c37f40cf8802 0x35e1d385970de2 0x35c06a80af0e3d 0x135404480cf015f)) (q (w 0x3360c480cc819f 0x1bc403080670c22 0x34c006804a81b3 0x2d406c8657014a) (w 0xb042cb88090a72 0x1bd437886d7074e 0x1862006c6f90d26 0x18406680d500ce)))) (q (q (q (w 0xf6397803c80c3 0x264c030865701aa 0x22406e8207001a 0x2bc067801709aa) (w 0x32437a400d89aa 0x31c06a806188fe 0x135404480af00c2 0x7c41a8400d801a)) (q (w 0x4ec32b822b014a 0x34c29c80b50502 0xb042cb880906ae 0x1bec37886d7074e) (w 0x18606a86f90d26 0x1c7c09d803d0cad 0x1354044800d00c2 0x2134401400d9032))) (q (q (w 0x100c05880a0807b 0xd2030c4330046 0x214c01b40a190a6 0x2c6083822e815f) (w 0xe0a063c1f10711 0x32616085790566 0x28c1628759018d 0x28e11a83830192)) (q (w 0x22c3ac8235018d 0x27405180430502 0x10e16083570456 0xc8c26088530211) (w 0x5dc15280968117 0x8c20182bb1246 0x5c06e8433040e 0x1542011c01700c2)))))) (q (q (q (q (q (w 0xa444940618b22 0x17431881cf065a 0x5fc05840298196 0x19c23c86110052) (w 0x52a014c6f10dae 0x19c307861d0c12 0xa4008824b0142 0x29400082368053)) (q (w 0x1a4c37d86f10dae 0x616083571012 0x1b94371802d0dcd 0x6442d4821109a2) (w 0x86c20284be80cf 0x29401080d10bca 0x860c881e90332 0x1040c4806100ce))) (q (q (w 0x16a423f84d10422 0x158401a40418322 0xd40208010806b 0x16e401486570002) (w 0x3426a80230426 0xc142a24023802e 0x10841ad80930266 0xa621c823f1286)) (q (w 0x11201ac02301ad 0x40a020c3a70b2e 0x12b425c830510a6 0x66401e83f30952) (w 0xd4020819103d2 0x5c006802309aa 0x44c0098056808b 0x8dc06b806301a2)))) (q (q (q (w 0x64440485150082 0x103402286570582 0x52a022c02309aa 0x2ec0a540618eb2) (w 0x1094004406180c2 0x1aa4413841303a2 0x16a428a81130232 0x18442440678322)) (q (w 0x8c020803500ce 0x5c02284d5001a 0x1b6c3478042806b 0x8442440418dca) (w 0x402080630226 0x64428a80350cae 0x3400b84d1008a 0xda000c02309aa))) (q (q (w 0x4006838906ce 0x44c02b4021802e 0x8e0cc81c101a2 0xd61c1854b08d1) (w 0x267c1b04037836a 0x25432b8085071a 0xdfc0134041814a 0x1041c14027810a)) (q (w 0x1161de80c28087 0x1d32030c0990c61 0xb5c25b400b8016 0xf7c046885880cf) (w 0x2563c18818811b 0x8e43c5800f0105 0xa6c342400f844a 0x19f416087d50107))))) (q (q (q (q (w 0x20c33b40978cee 0x2661a680268107 0x1a0425c88290951 0x7a41a68085110e) (w 0x6ac190409d8322 0x24c05c40a189ee 0x19441481990b1e 0x6440f485a907d2)) (q (w 0x39c03087028147 0x2c60ae801080c3 0x4205cc1870021 0x5ec00840bb82f2) (w 0x31e47980108187 0x42064c8ab0021 0x9fc00840cb8bfe 0x33e0dd8010819b))) (q (q (w 0x42036c06d0021 0x108c008404d809a 0x34600281508023 0x139a06ac47d0141) (w 0xff206bc4390d56 0x88206cc3f31312 0x3441b9837500ce 0x19fc334806f0516)) (q (w 0x1a040db83950d0a 0x19e00b867d0d12 0xe9c2aa806b017d 0x5c339868900ce) (w 0x17a4024406793aa 0x62024c1d3074e 0x17842b584bd0666 0x191200cc1230a5e)))) (q (q (q (w 0x5c033806f878e 0xfac25b406793aa 0x139c48c8154817f 0x120c33940db89d2) (w 0x14dc138841881bb 0xa5405d846281bf 0x1e8c112834d0512 0x2ee20088bb1292)) (q (w 0x8dc46381350039 0x19c437d86ff032e 0x44c1f480650f5e 0x225c0b48440803b) (w 0x2cc03e854f0792 0x17dc1e0810b129e 0x163c46386450126 0x15a4099801d0332))) (q (q (w 0xfa4032805d02fe 0x5405440e18552 0x1bd4069830d0256 0x8dc052803f07be) (w 0x1a4c33886f70dfe 0xfa43d783a70b2e 0x11a00ac16d0552 0xfc089801307be)) (q (w 0x11e0b6823700c6 0x2cc207807f0485 0xbe42638489058e 0x17240f884bf0eda) (w 0xcac09185130bc2 0x19f434086850412 0x66402386690cfe 0x2ec0b680e1002a))))))) (q (q (q (q (w 0x6dc20080c91176 0x20f406e84d10896 0xe9c2e685970426 0xd5c1f480650f5e) (w 0x33a00ac0670582 0x8141f287f908ee 0x11642878419068a 0x203c23a84571292)) (q (w 0x3d426084f30466 0x1d203fc4b10506 0x7634986f9003a 0x1a141c4836901f1) (w 0x154334867f0cfa 0x206200ec05d003a 0xfc11383df006a 0x1ebc11b80a507f6))) (q (q (w 0xb1c12a403587d2 0x19f431482f9129e 0x7442848367006a 0x1fc0b6801d039e) (w 0x3740db82a9002a 0x5603383a70b2e 0xd633880010ded 0x23a03ac0830cf9)) (q (w 0x6dc03a807f8002 0x541d3859701ba 0x20e045813a80eb 0x7401889a7096d) (w 0xd9c28481cf077a 0x6dc00680a50096 0x1d4041816d012e 0x5606e8067002a)))) (q (q (q (w 0x225a00ec0f70129 0xbca018c07d0b46 0xadc4a780310126 0xc606480eb0166) (w 0x23441ee82750155 0x19f401886770bae 0x34406e8401003a 0x26dc0388265033e)) (q (w 0xb042bc83a70b9a 0x19c00a805903aa 0x7439980de803b 0x19c00a8265136e) (w 0x761048080802b 0x1c1200ac9d50029 0x101425440318536 0x1ec1d1404b8816))) (q (q (w 0x13ec1b3894f039e 0xfb203ac0d10a8e 0x2754338407b85aa 0x4c089831080fb) (w 0xaa040c23700c6 0xec44ca408393aa 0x5600a89d5078e 0x3a2045c38501b5)) (q (w 0x6640c881e90096 0x62c03d8612811f 0x7440cb407b870a 0xbbc48886110c62) (w 0x3cc1f78610812b 0x2a607586710c9e 0x55c0eb1269 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,554659404142267279265082114079),(1,14161666199),(2,1761313),(3,1121528812863610958),(4,41377089721582268952375402156777742360),(5,128657893703713),(6,67707889606679153330094111),(7,968390482010407065),(8,132506923622569),(10,1080993118621745207),(11,16644522015),(12,56826870144009941067289408719450341410),(13,136354945515551),(14,68457675951880885720917222853917818912),(15,1058472916629209118),(16,571996005596640387466881400863),(17,767557584737651224679643529222),(18,1117021915707818015),(19,9187518998432672448654),(20,616563963000163946005651013687),(21,15100788769),(22,7342529416892083051269772156559394),(23,36272017821517620126900258),(24,12987435631543679713312),(25,14698364986),(26,554659404142460943944663908384),(27,571990863640075441368765554710),(28,136904701427881),(30,1121523315976659159),(32,5050891985501510740063264681746455),(33,41376907145228375982598264272934133774),(34,120407127384097),(35,51513386187708638085711877275352563743),(36,36574212369420679503077410),(37,203417369485362),(38,9187518994580220280896),(39,10201489441),(40,1794144),(41,8634058070595042140224),(42,391845606932799519),(43,459388604750381062),(44,1035951070201561121),(45,118211392749703),(46,35737886392352),(47,1121516718101299314),(48,614082943879771404801883455543),(49,93695994163116321102151711),(50,3547447),(51,1117021915640709175),(52,65893319875754501448589363),(53,132506184826913),(54,75264155594601111105445918),(55,15100788766),(56,1008908581716049953),(57,40047354616034217651647937308151701536),(58,75264192569179341725294625),(60,69519949787682791498457147),(61,454664767158100227242024734193473365999647),(62,12482723870),(63,554659404142569030335720587295),(64,6288255113594796123521827746349087),(65,1843233),(66,127008090284239),(67,75264635300050911911919730),(68,571996006039452366156725485599),(69,7505108117012218807298911514812466),(70,581898014790141573661959913503),(71,4243016880121228574751),(72,614090801750051959004069101598),(74,41376785423529725277522478588339085343),(75,8855446074957416890398),(76,75264155648675650097758323),(77,9187564043225105825906),(78,338961119039751911487254819691024911581214),(80,9187496464489939107954),(81,318540188954993883128265057253411095240734),(84,75263934143600231895744545),(85,1121520016166199329),(86,304929226564942226107159912208006857883679),(87,1121523315506864242),(88,15772000427),(89,13892722831),(90,10551893424771143294983),(91,93695514606315550542282786),(92,16174686377),(94,1121523315238363340),(95,1080977166776664096),(96,9150670557278253588595),(97,1368207),(98,1013412174632255504),(99,136904701657257),(100,15772434605),(101,127558852821161),(102,986406529787338887),(104,704545),(106,75264487762132616812609650),(107,9187528014428624224440),(108,916146661986501892092209881143),(110,12483543104),(114,70730646769448624687939643),(120,14698537099),(124,34155844189823363801554978),(129,75264635322574959376261330),(132,75264635318065312367788238),(136,481940142287306810),(139,203417369329699),(141,98967590600871),(143,1121523315909517519),(145,26911473698),(160,199018785882147),(162,30790016974870),(165,30226060341671992343396383),(169,9150296712870456139806),(171,75264524646616315769307288),(172,1053969321498902735),(179,1085496716705767610),(182,1753174),(183,127008760897575),(186,4746653355892999837050313785360439),(200,420),(209,187),(212,102266795638815),(216,1121528814138777714),(217,136904835916001),(220,1121513968651141234),(226,1117015863494377505),(228,16376488141),(235,8634058098081557733406),(237,1585329197751205905),(240,15100747921),(241,13577853039091116417041),(243,75264635363109005894017224),(244,3449203),(249,19109721485375612037220243545558081558),(265,416),(267,72544072590571531473723507),(278,1121523315305160857),(281,16711786610),(283,10551929453568162258958),(286,936862535436583047),(299,108816532174566936611143718),(300,32439351566358),(305,8855148803290304872478),(306,123155906756641),(310,1121528814138654798),(311,371),(316,12618009843415447429145),(318,132506923376816),(326,31133529582237247668281378),(327,235301998436383),(328,119860593516682),(330,1058466322848489614),(331,1121523864255914168),(336,129207784546474),(341,1040445323913339022),(344,7505070978810781986970028349177906),(346,62128917250127),(348,213857293451270),(352,428),(356,54977863237638),(369,1121528809910419486),(373,136904298897592),(376,1121528813870391501),(379,1053962166686146591),(383,916146359718113035512694964274),(388,1121523315976560841),(400,136904365981810),(406,136903627546777),(416,508960090113040416),(417,819742001720664094),(420,1121523315909525618),(422,9187460451637516640371),(427,3514711),(445,136904835915995),(448,58829979664463),(452,6510280736),(458,1116992773749678110),(464,12987016787981636993041),(465,123155503128600),(467,413),(479,8855148803293056335902),(491,10552181678238582693913),(492,132506722181320),(499,66528238829624),(500,432),(507,981868287690743863),(511,15705358563),(512,15436898419),(513,15705333875),(534,8523377665534265466995),(538,8634112156672665083962),(559,136903694680245),(564,53332220182560),(571,13892706439),(572,1974445),(573,16376488109),(577,12482773023),(584,7505070978810781734718419558088734),(586,106394327572128235233214496),(588,10604478497),(591,9187564043225575850098),(593,9187564043223227007144),(595,109412029908202684592807978),(597,111829918476942290041921591),(599,63779392733266),(603,6510215200),(607,13726043988680449474610),(608,16712114290),(610,1558308699096408138),(612,66526963695648),(618,183),(619,15705317482),(623,117651435413527),(626,1121514518406955189),(635,136904365719666),(637,136904768422002),(644,136903694680178),(647,136901546975346),(651,1121525515335155826),(653,136905372737650),(654,190229135450194),(656,136905574121681),(657,127008761258150),(659,16711950553),(662,10551893412126692392977),(669,124806650757288),(670,6711361579),(672,9187496482084272898162),(675,136904768684146),(687,1121530463808970936),(688,14563418144),(692,767579045237236939775961128998),(700,3514703),(702,16175169712),(704,136903225057464),(711,11437499272096421175318),(713,3514715),(720,3285353),(722,13208413754460270772294),(724,3449191),(727,1638557),(732,3416427),(744,1121523315976634537),(747,8855364983771751915550),(766,1121530463808970968),(822,1008919576832491553),(838,67707852753721205614714937),(846,1085462078800461854),(855,120410416431246),(870,14698135582),(951,1008905284121591904),(957,1035947773545725983),(968,1085496717980942542),(975,1080983769819889776),(983,3547423),(994,119859250200607),(997,132506923630800),(1003,9187577554574884929689),(1014,123708950970521),(1016,1843400),(1025,1794248),(1028,3514655),(1033,1121528813467664568),(1036,1008926175781453855),(1037,16174915760),(1041,8486484121853924925523),(1043,11437499272096421175334),(1055,136901546647641),(1056,1049465171377447046),(1061,132506923581610),(1062,1121523315976626377),(1069,136903694655641),(1073,1053965468711075873),(1076,968390482010407111),(1082,524318),(1083,1121528813467541680),(1085,136904298930380),(1088,1053968764360220736),(1094,123709286916303),(1098,16376537323),(1099,810742502202261534),(1101,98967590600768),(1117,129207784562893),(1123,11437373169657520209951),(1141,111829881547431942942285874),(1160,123708950945945),(1178,1121520016166224029),(1181,111830066050899828258783266),(1188,136903762043084),(1190,8560329705974532849870),(1191,136903761952921),(1197,129207784661197),(1203,12618550336945597931607),(1204,119859250954271),(1206,1523770),(1208,1121528813870317752),(1215,113643491624268673533354039),(1219,1121530463137374361),(1220,111829881506892948957519927),(1224,98967926169768),(1241,16107921520),(1243,123155906789409),(1251,1008926173902356513),(1258,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400970 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1bb205dc1051269 0x2ac24c40a98152 0x19c0b3826c8157 0x2252067c2a9002a) (w 0x9f405c8991099a 0x19c200884b1006 0x542008791002a 0x6c400a40b9819e)) (q (w 0x1f12069c0b900ce 0x11e4171800d801a 0x544ea80cf01a6 0x544ea806b00ce) (w 0x19c05c851a819f 0x24200ac0cf002a 0x19e344867d06da 0x2754048c0910cf9))) (q (q (w 0x19a05cc08506ce 0x54012816d13aa 0x940db80b9036e 0x175c26440b9802a) (w 0x5401286890cfa 0x1ba05cc0b913aa 0x2e44ea8015004a 0x209c08980b68173)) (q (w 0x7a402583e900ca 0x15a205bc1990322 0x194053809f00ae 0x15e0cc83e9028a) (w 0xd0c05c80d1081a 0x19a433881b70d12 0x34204fc015004a 0x19a40db834300ae)))) (q (q (q (w 0x275404f40a78ce2 0x940608644813f 0x27e4ea809f002a 0x5401289d5003d) (w 0x23403f401f813e 0x253c42d4025836e 0x5b401280dc80ff 0x445d80bc811b)) (q (w 0x25b204fc015003e 0x2e600a840d016e 0x9444b807f0c51 0x31c01e895b02da) (w 0x9600f80150192 0x19405680470de9 0x2241f488090552 0x5420681b7051e))) (q (q (w 0x19da023c09f007b 0x1fc1b388bb0682 0x1a1444b862908be 0x73c0e88025008e) (w 0x5406380c90172 0x200a012c0dd003e 0x5400f89490052 0x9404683f30772)) (q (w 0x11e20680b68053 0x18a44a7837b09d1 0x19c402381cf03a2 0x7c00a83b90052) (w 0xfc04c402981ba 0x540db80890086 0xce40814043803e 0x252421682250996))))) (q (q (q (q (w 0xa4021803c808f 0x35c274403d81ba 0x74405b4043929e 0x236206832d0c52) (w 0x91405b81d10011 0x10340db843b0072 0x11c14f84608013 0x2429d84750162)) (q (w 0x72403f4009811a 0x259c116408d899a 0x147423040398072 0xe429d84750162) (w 0x164c13c8629011a 0x36418685db06ae 0x19c433d800902da 0x3740128029007a))) (q (q (w 0x1082004c01f002a 0x10e411d82950186 0x540a587211006 0x1d2435286f7003e) (w 0x19f440c80090cfa 0x133429040098012 0x11e400887cb0946 0x5400f80090866)) (q (w 0x10ec4a685d08013 0x10740a482968023 0x22012c43b083e 0x2754022400993aa) (w 0x226c07b88968053 0x31c0648265011a 0x2400a801f13aa 0xf603f804e8073)))) (q (q (q (w 0x13e271894f009d 0x12e425481990065 0xee44018439009e 0xe40c881e907e6) (w 0xce00f80150012 0x5432780d90cb1 0xf2c01e404f81a2 0x1bb406c870880ff)) (q (w 0x1a4257408d802a 0x1a60c881e90952 0x12e44c3847b0a75 0x23407e83a300d2) (w 0x7a4019804f00fe 0x7c01c83f30322 0xce00480d1002a 0xf401cc0c90edd))) (q (q (w 0xa42027c95b004a 0xa8445d845b0076 0x9201dc03d08e6 0xec01c80111176) (w 0x1400a801f009e 0x22008c0330012 0x9bc06c40298052 0x1bdc00880290e76)) (q (w 0x2406880150066 0x46c29187f08013 0x13340d984e28023 0xf0c43d80250022) (w 0xec400440118192 0x138c25c8068804b 0x11c0b687f10872 0x2400883f310f6)))))) (q (q (q (q (q (w 0xf0c0128015003e 0xd437640098012 0x964ea80708023 0x25c411681df0945) (w 0x2ec3274029929e 0x145c00f40338152 0x2600481b7002a 0x5b41b384270145)) (q (w 0xe5403380910d0a 0x5c34486810ce2 0xd6a00ac009036e 0x91c06680031292) (w 0x21a41ad400380b6 0x200a00fc949076a 0x5d200fc01f043e 0x7c0048305064a))) (q (q (w 0xe07880150006 0xfc35782750221 0x10d437e8671046e 0x241f487af0df2) (w 0x98a00fc00302da 0xba42c081cf118e 0x8f201ac3e900ca 0x210414b403988ee)) (q (w 0x231c01f81cf0586 0xe4366816d046e 0xee41da8225006a 0x541f480650f5e) (w 0x7c0cc800302da 0x120c00080508007 0x52c390401f812e 0xe001801e806b)))) (q (q (q (w 0x66402584d1005d 0x1dec00fc19103d2 0x1a8201cc00905ee 0xe408b8141074a) (w 0x16e40c881e905ee 0x27201cc0090426 0x19f4248816d0ac2 0x66400180150072)) (q (w 0x240c881e912da 0x540068096802b 0x1144e340038006 0x941fa8989001b) (w 0xc068886300b2 0xe004819103d2 0xb2200ac0790ec1 0x163c089813500ee))) (q (q (w 0x12c1f48065104e 0xe60c881e90332 0xec4001c9d50005 0x18f4488865e8077) (w 0x5b201ec0b703a2 0xd340f3403f8102 0x12a447584b902da 0x5c04a8968808b)) (q (w 0xec03e86ff0dda 0x14f425340478006 0x84c2dc80470de2 0x1bd437e86fb0df2) (w 0x5a023c0090076 0x1c243888881008a 0x6440f4870f0ce6 0x2426b404f8012))))) (q (q (q (q (w 0x1ba02cc00300a3 0x1a8400f405b802e 0x1641fa805b008a 0x7a44ea804f007a) (w 0x66401d80030322 0xe14084401f808e 0x1c5c14685a4807b 0x119c1828333007a)) (q (w 0x14c17f84ad0972 0x1c14388888101ca 0x6dc34b870f0e26 0x7a40cc804b0b52) (w 0x74c01c40458322 0x12c09185e1097e 0x6440f483f5095a 0x129c34d404f8332))) (q (q (w 0x5402781150d42 0x5610985b9036e 0x73c1fb84250fad 0x23ac11580390822) (w 0x12e401e816d0562 0xfd425684a9060a 0x6640c881e90b52 0x5b441183808073)) (q (w 0x1c9439f81cf0116 0x14400a8039016e 0x1140cc819103d2 0xc01d8047003e) (w 0x1fb403040038012 0x34400280eb0066 0xc00d8874802b 0xd9c0598494803f)))) (q (q (q (w 0x8a019c085004e 0x18c05282370026 0x8e0b688750027 0x165c20683090066) (w 0xfa403287af074e 0xe9c2cb870b0062 0x47c01140318e26 0xfa403287af081a)) (q (w 0x21d403d86508067 0xb042bc83e90f5e 0x1c4c01880330e0a 0x1034201801f0046) (w 0x1943d786ed0006 0x18a00fc00907d2 0x100c33989b702de 0x275406883e900ca))) (q (q (w 0x24376801f0106 0x6c03e401f8006 0xf5c31840238006 0x19c40088217004e) (w 0xfa43d780030806 0x21344ea86f70012 0x8c00180090806 0x7cc40186f48063)) (q (w 0x4405282a90612 0x103400484030ce2 0x5b437b86930006 0x46011803113aa) (w 0xc6201884d0fe1 0x4401180030012 0x100c18487f08067 0x231c0cd82c88073))))))) (q (q (q (q (q (q (w 0x2d429680c503a2 0xc05280390de2 0x1a4c1f480650f5e 0x1f40b680090df2) (w 0x7c01180110066 0x6c4ea83948023 0x8e20680b7036e 0x190405983a10c05)) (q (w 0x85c01383670d1a 0x222013c84d010a 0x7434240339006 0xcc33486770cfa) (w 0x165c0db884d004e 0x2dc0e881d3074e 0x8c0048403081a 0x76001801f0022))) (q (q (w 0x19ec255883f0711 0x5b40c881e90772 0x4c33e86290086 0x1943d7801d02da) (w 0x2dc0e881cf07d2 0x7c0088023081a 0x56200ec9d50006 0x78c3034027911a)) (q (w 0x19dc1cc81e109d2 0x5b400986850c52 0xe9c2e680270062 0x241f480650f5e) (w 0x8c00e82eb03a2 0x7c00880b7039e 0x464ea8003081a 0x1bc437a827b0989)))) (q (q (q (w 0x1bf401280150762 0x24160859301a2 0xe543348056802b 0xc20681b70036) (w 0x56008801501a2 0x26dc00a83090b5d 0x2400880030806 0x6c0538688802b)) (q (w 0xc20680150156 0xc341c040038022 0x344005866d001a 0xac00180090022) (w 0x352001c9d50022 0x2e0018009036e 0x16bc1e5843900e9 0x19fc2138048801b))) (q (q (w 0x19cc34086890cd2 0x46001801713aa 0x5c00ac9d50d09 0x172008c0110037) (w 0x19a433f837301f2 0x19f404883950d12 0x27540db80170ce6 0x2cc155401b8036)) (q (w 0x10341548018803b 0xf9c21582c106ae 0x6415a866c8033 0x19a433f897f06da) (w 0x19cc33e81c5072a 0xe9c2f480d1036e 0x6c001801113aa 0x4600b8015002e))))) (q (q (q (q (w 0x5638581db0c25 0x5405f801d0ca1 0xffc38583a70b2e 0x5600880090016) (w 0x9640b680af0081 0x25b400181b700aa 0x66004800b07fe 0xc00c81cf0a1d)) (q (w 0xe3426f80368037 0x744284862706ce 0xffc0018019039e 0x8400d80090016) (w 0x44004800b07fe 0x6c32d4015802a 0x1d2401a80150022 0x564b680150d4a))) (q (q (w 0x664ea801d0c89 0xefc00c806d096d 0x275400a867d13aa 0x44004800b07fe) (w 0x544ea879e802b 0x26da00ac0151366 0xc4ea8015001a 0x24008800b07fe)) (q (w 0x4600b8874801b 0x3400b89d500dd 0xffc2938348802b 0xc00480150016) (w 0x7b40a24003801a 0x1cc0eb809308a6 0xf240078677077a 0x206c322816d08ca)))) (q (q (q (w 0xdb40a9817f0afa 0x84c1c4805d0b72 0x19f41ca86830d12 0x5c00481b70ce2) (w 0x2e4ea80030022 0xc00589d500d5 0x6e2005c9d500b6 0x2840d7823309ca)) (q (w 0x134449d400d89ee 0x2444086970096 0x2c0c881e90332 0xae42ee84be801f) (w 0x209c2c7813500ee 0x1a5c1f4806509a2 0x6440f48199095a 0x3c4b640118016))) (q (q (w 0x209c089808e801f 0xfa00ac3e900ca 0x40a58007071a 0x1ebc356874d0c7e) (w 0x66402583e900ca 0x540e8819103d2 0x13444b684790d3a 0x5e00480030016)) (q (w 0x7a40cc804b005d 0xaa400340198322 0x4c0b68001071a 0x1943d7874b0c7a) (w 0x1a7400a81d107d2 0x2c268896d08f2 0x95a000c00f0006 0x12fc08985e10b42)))))) (q (q (q (q (w 0x5c00083f50032 0x7a42d484d108fe 0x66400580030322 0x344ea800f12da) (w 0x2c00481b707fe 0x209c0e7855e8003 0x107c2518133099a 0x10cc23c8403018e)) (q (w 0xb1c026809a800f 0xd9c23f870b08d2 0x127a006c4330a8e 0x15402e816d02fe) (w 0x27540e7869d001a 0x4219800709f6 0x19426884790012 0x2c001896d07d2))) (q (q (w 0x1e4ea82e28003 0x13342fe826107b1 0x100c20e80cb0946 0x2c21984790012) (w 0x2204008400d8006 0x3e4b680090e1e 0x5fc33088770b5d 0x3c05b805d005a)) (q (w 0x1344001847f0012 0x12c10985b90002 0x44c0c881e90332 0x2c1f48065104e) (w 0x220449d400f92da 0x6440f4804b0d2e 0x4e1c288128023 0xfa403287af0101)))) (q (q (q (w 0x6440f481990096 0x11e4009816d000e 0x3c0e780010006 0xc28d800b12da) (w 0x55a007c0010016 0x10cc178887b0052 0x11e40db8001001e 0x94000c00b0006)) (q (w 0x6644638006801f 0x3441f48065001e 0xc00584790002 0x1c1058010800f) (w 0x2c268800f0332 0x404180010012 0x6bc02f8540800f 0x13dc0508087066e))) (q (w 0xffc00384c10642 0x140058009036e 0x1e00680058002 0x1d2004c21f07b1) (w 0x1c2a3800910f6 0x2c00080050866 0x6a433740018006 0x68c4ea84d50002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h6 h13 h20 h22 h23 h26 h30 h55 h59 h61 h62 h95 h96 h97 h110 h114 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400970 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u127 (R u95 Z1597 95) 127),(R (R Z2538 u97 97) u114 114),Z3886⟩,⟨(R u65 Z441 65),Z1881,Z2870,Z3975⟩,⟨Z804,Z2059,Z3318,Z4062⟩,⟨Z1202,Z2253,Z3716,Z1202⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨Z529,(R u98 Z1937 98),Z2912,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,Z3390,Z4105⟩,⟨Z1268,Z2275,Z3765,Z1268⟩⟩,⟨⟨Z309,Z1781,Z2693,Z3936⟩,⟨Z565,(R (R Z2008 u111 111) u119 119),(R u126 Z2992 126),(R Z4020 u23 23)⟩,⟨Z964,(R u98 Z2157 98),Z3559,Z4128⟩,⟨(R (R Z1367 u31 31) u59 59),(R u110 Z2368 110),Z3809,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z386,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),(R Z3956 u14 14)⟩,⟨(R Z749 u31 31),Z2040,Z3112,Z4041⟩,⟨Z1059,(R Z2220 u123 123),Z3635,Z4156⟩,⟨Z1440,(R u63 Z2402 63),Z3847,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u30 Z1617 30),(R u34 (R u18 Z2560 18) 34),Z3898⟩,⟨(R Z455 u77 77),Z1892,(R Z2881 u55 55),Z3979⟩,⟨Z812,Z2067,Z3322,(R Z4069 u96 96)⟩,⟨Z1218,Z2257,Z3722,Z1218⟩⟩,⟨⟨(R u65 Z129 65),Z1752,Z2655,Z3919⟩,⟨Z542,Z1958,(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨(R u82 Z903 82),Z2109,Z3464,Z4110⟩,⟨Z1280,(R u110 Z2307 110),Z3787,Z1280⟩⟩,⟨⟨Z330,Z1791,(R Z2699 u114 114),(R Z3942 u14 14)⟩,⟨Z614,Z2013,(R u126 Z2998 126),(R Z4025 u23 23)⟩,⟨(R u82 Z998 82),Z2179,Z3577,Z4133⟩,⟨(R u95 Z1372 95),(R u126 (R u110 Z2374 110) 126),Z3817,(R u95 Z1372 95)⟩⟩,⟨⟨(R Z401 u70 70),(R u98 Z1837 98),(R (R Z2778 u22 22) u62 62),Z3961⟩,⟨(R (R Z772 u77 77) u111 111),Z2044,(R (R Z3122 u123 123) u128 128),Z4046⟩,⟨Z1072,Z2224,Z3642,Z4163⟩,⟨(R Z1445 u96 96),(R Z2458 u46 46),Z3858,(R Z1445 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1631 u31 31),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R Z510 u66 66),(R Z1900 u97 97),Z2898,Z3984⟩,⟨Z821,Z2080,Z3327,(R Z4074 u96 96)⟩,⟨(R Z1230 u96 96),Z2262,Z3735,(R Z1230 u96 96)⟩⟩,⟨⟨Z185,Z1766,(R Z2673 u20 20),Z3924⟩,⟨Z548,(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125),Z4009⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2119 34),Z3489,Z4115⟩,⟨(R u82 Z1323 82),(R u126 (R u110 Z2358 110) 126),Z3795,(R u82 Z1323 82)⟩⟩,⟨⟨Z336,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),(R (R Z3946 u14 14) u96 96)⟩,⟨(R u13 Z630 13),Z2019,Z3071,(R Z4030 u23 23)⟩,⟨(R u82 Z1010 82),(R Z2195 u59 59),Z3602,Z4138⟩,⟨Z1400,(R u63 Z2388 63),Z3829,Z1400⟩⟩,⟨⟨Z406,(R u98 Z1841 98),Z2783,Z3965⟩,⟨Z784,Z2051,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4053⟩,⟨(R u82 Z1115 82),Z2233,Z3661,(R u82 Z1115 82)⟩,⟨(R u13 Z1464 13),(R (R Z2486 u111 111) u128 128),Z3868,(R u13 Z1464 13)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1669 1) 34),Z2623,Z3908⟩,⟨Z522,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),(R Z3988 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2089,Z3337,Z4083⟩,⟨Z1248,Z2268,Z3760,Z1248⟩⟩,⟨⟨(R u65 Z233 65),Z1777,Z2681,Z3930⟩,⟨Z557,Z1988,Z2965,Z4014⟩,⟨(R (R Z940 u20 20) u23 23),(R u110 (R u98 Z2148 98) 110),Z3496,Z4122⟩,⟨Z1343,(R u126 (R u110 Z2363 110) 126),Z3803,Z1343⟩⟩,⟨⟨Z344,(R u34 Z1810 34),Z2736,(R Z3951 u14 14)⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z2026,(R Z3093 u59 59),(R Z4035 u96 96)⟩,⟨Z1023,Z2211,Z3619,Z4145⟩,⟨Z1424,(R u63 Z2396 63),Z3839,Z1424⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z1860,(R u126 Z2794 126),Z3970⟩,⟨Z794,Z2055,(R u63 Z3272 63),Z4057⟩,⟨(R u95 Z1169 95),Z2245,Z3686,(R u95 Z1169 95)⟩,⟨(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2512,Z3882,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u95 Z1598 95) 127),(R (R Z2539 u97 97) u114 114),Z3895⟩,⟨(R u65 Z446 65),Z1882,Z2871,Z3976⟩,⟨Z805,Z2063,Z3319,Z4063⟩,⟨(R (R (R Z1205 u20 20) u22 22) u23 23),Z2254,Z3718,(R (R (R Z1205 u20 20) u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3914⟩,⟨Z530,(R u110 (R u98 Z1942 98) 110),Z2920,Z3998⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2102,Z3446,Z4106⟩,⟨Z1271,Z2276,Z3773,Z1271⟩⟩,⟨⟨Z318,Z1782,(R Z2695 u114 114),Z3938⟩,⟨Z597,(R (R Z2009 u111 111) u119 119),Z2994,(R Z4022 u23 23)⟩,⟨Z967,(R u110 (R u98 Z2160 98) 110),Z3572,Z4129⟩,⟨(R u95 Z1368 95),(R u126 (R u110 Z2369 110) 126),Z3810,(R u95 Z1368 95)⟩⟩,⟨⟨Z387,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),(R Z3957 u14 14)⟩,⟨(R u95 Z756 95),Z2041,(R (R Z3118 u123 123) u128 128),Z4042⟩,⟨Z1063,(R (R Z2221 u111 111) u123 123),Z3637,Z4158⟩,⟨(R Z1441 u96 96),Z2435,Z3848,(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u30 Z1618 30),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨Z486,Z1893,(R Z2883 u55 55),(R Z3981 u23 23)⟩,⟨Z814,Z2070,Z3323,(R Z4070 u96 96)⟩,⟨Z1224,Z2258,Z3725,Z1224⟩⟩,⟨⟨(R u65 Z130 65),Z1763,Z2664,Z3920⟩,⟨Z543,Z1959,(R (R Z2935 u59 59) u61 61),Z4006⟩,⟨(R u82 Z906 82),(R Z2112 u97 97),Z3465,Z4111⟩,⟨Z1282,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3789,Z1282⟩⟩,⟨⟨Z331,Z1792,Z2700,(R (R Z3943 u14 14) u23 23)⟩,⟨Z615,Z2014,(R u126 Z3003 126),(R Z4026 u23 23)⟩,⟨(R u82 Z1000 82),Z2185,Z3578,Z4135⟩,⟨(R u95 Z1379 95),(R u126 (R u110 Z2375 110) 126),Z3823,(R u95 Z1379 95)⟩⟩,⟨⟨(R Z402 u70 70),(R u98 Z1838 98),(R (R Z2779 u22 22) u62 62),Z3962⟩,⟨Z777,Z2045,(R Z3123 u128 128),Z4048⟩,⟨Z1074,Z2228,Z3644,Z1074⟩,⟨Z1447,(R Z2459 u46 46),Z3860,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z512,(R Z1903 u97 97),Z2901,Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3328,(R Z4075 u96 96)⟩,⟨(R Z1232 u96 96),Z2265,Z3739,(R Z1232 u96 96)⟩⟩,⟨⟨(R Z189 u66 66),Z1768,Z2678,(R Z3925 u96 96)⟩,⟨Z551,(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125),Z4010⟩,⟨Z917,(R u34 Z2125 34),Z3491,Z4116⟩,⟨(R u82 Z1328 82),(R u110 Z2359 110),Z3797,(R u82 Z1328 82)⟩⟩,⟨⟨Z340,Z1799,(R (R Z2724 u55 55) u61 61),(R Z3947 u14 14)⟩,⟨(R u13 Z631 13),Z2020,Z3085,(R Z4031 u23 23)⟩,⟨(R u82 Z1011 82),(R Z2196 u59 59),Z3613,Z4139⟩,⟨Z1401,(R u63 Z2390 63),Z3830,Z1401⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z1850,(R u126 Z2787 126),(R Z3966 u96 96)⟩,⟨Z785,Z2052,(R u63 Z3269 63),Z4054⟩,⟨(R u95 Z1157 95),Z2235,Z3670,(R u95 Z1157 95)⟩,⟨(R u95 Z1484 95),Z2488,Z3875,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1719 34),Z2630,Z3909⟩,⟨Z524,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3993⟩,⟨(R u82 (R u65 Z859 65) 82),Z2091,Z3339,Z4095⟩,⟨Z1251,Z2269,Z3762,Z1251⟩⟩,⟨⟨(R u65 Z239 65),Z1778,Z2682,Z3931⟩,⟨Z558,Z1997,Z2968,(R Z4017 u23 23)⟩,⟨Z950,(R u98 Z2151 98),Z3500,Z4124⟩,⟨(R (R Z1363 u31 31) u59 59),(R u110 Z2364 110),Z3805,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z345,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),(R Z3952 u14 14)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z2028,(R Z3094 u59 59),Z4038⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R Z2217 u111 111) u123 123),Z3620,Z4149⟩,⟨Z1429,(R u63 Z2398 63),Z3840,Z1429⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z1866,(R u126 Z2799 126),Z3971⟩,⟨Z795,Z2056,(R u63 Z3273 63),Z4059⟩,⟨(R u95 Z1172 95),Z2247,Z3697,(R u95 Z1172 95)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z2513,Z3883,(R u127 (R u95 Z1592 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2551 18) 34),(R Z3896 u14 14)⟩,⟨(R u65 Z447 65),Z1886,Z2878,Z3977⟩,⟨Z807,Z2064,Z3320,(R Z4067 u96 96)⟩,⟨Z1212,Z2255,Z3719,Z1212⟩⟩,⟨⟨(R u65 Z127 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3916⟩,⟨Z531,(R u98 Z1943 98),Z2922,Z3999⟩,⟨(R u82 Z901 82),Z2103,Z3460,Z4108⟩,⟨Z1274,(R u13 Z2294 13),Z3784,Z1274⟩⟩,⟨⟨(R (R Z323 u5 5) u23 23),Z1789,(R Z2696 u114 114),(R Z3940 u14 14)⟩,⟨Z612,(R (R Z2010 u111 111) u119 119),Z2995,(R Z4023 u23 23)⟩,⟨Z969,(R u110 (R u98 Z2161 98) 110),Z3574,Z4130⟩,⟨Z1369,(R u110 Z2370 110),Z3813,Z1369⟩⟩,⟨⟨Z388,(R u98 Z1829 98),Z2753,(R Z3958 u14 14)⟩,⟨(R u95 Z758 95),Z2042,(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨Z1065,(R (R Z2222 u111 111) u123 123),Z3639,Z4160⟩,⟨(R Z1442 u96 96),Z2453,Z3849,(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 Z1620 30),Z2594,(R Z3900 u23 23)⟩,⟨Z497,Z1894,(R Z2884 u55 55),(R Z3982 u23 23)⟩,⟨Z816,Z2076,Z3324,(R Z4071 u96 96)⟩,⟨Z1227,Z2259,Z3726,Z1227⟩⟩,⟨⟨Z172,Z1764,(R Z2670 u20 20),(R Z3922 u23 23)⟩,⟨Z545,Z1965,(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨(R u82 Z907 82),(R Z2115 u97 97),Z3467,Z4112⟩,⟨Z1285,(R u110 Z2356 110),Z3791,Z1285⟩⟩,⟨⟨Z333,(R Z1794 u97 97),Z2706,(R Z3944 u14 14)⟩,⟨Z616,Z2016,(R u126 Z3004 126),(R Z4028 u23 23)⟩,⟨(R u82 Z1007 82),(R Z2191 u59 59),Z3579,Z4136⟩,⟨(R u95 Z1384 95),(R u110 Z2377 110),Z3826,(R u95 Z1384 95)⟩⟩,⟨⟨(R Z403 u70 70),(R u98 Z1839 98),(R u126 Z2781 126),(R Z3963 u23 23)⟩,⟨Z782,Z2046,(R u126 (R u110 Z3220 110) 126),(R Z4050 u96 96)⟩,⟨(R u82 Z1103 82),Z2229,Z3649,(R u82 Z1103 82)⟩,⟨(R u30 Z1452 30),Z2460,Z3861,(R u30 Z1452 30)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z518,Z1905,Z2904,Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),Z2086,Z3333,(R Z4076 u96 96)⟩,⟨(R Z1233 u96 96),Z2266,Z3756,(R Z1233 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1769,Z2679,Z3928⟩,⟨Z554,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨Z937,(R u34 Z2131 34),Z3493,Z4119⟩,⟨(R u82 Z1329 82),(R u126 (R u110 Z2361 110) 126),Z3799,(R u82 Z1329 82)⟩⟩,⟨⟨Z341,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3949 u14 14)⟩,⟨(R u13 Z634 13),Z2021,Z3091,(R Z4032 u23 23)⟩,⟨(R u82 Z1012 82),Z2200,Z3614,Z4141⟩,⟨Z1404,(R u63 Z2392 63),Z3835,Z1404⟩⟩,⟨⟨(R u1 Z420 1),Z1852,(R u126 Z2788 126),Z3967⟩,⟨Z786,Z2053,(R u63 Z3270 63),Z4055⟩,⟨Z1158,Z2240,Z3682,Z1158⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2499,Z3880,(R (R (R Z1498 u77 77) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3910⟩,⟨Z525,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3994⟩,⟨(R u82 (R u65 Z862 65) 82),Z2093,Z3341,Z4103⟩,⟨(R Z1260 u26 26),Z2271,Z3763,(R Z1260 u26 26)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1779,Z2690,Z3934⟩,⟨Z559,(R (R Z2005 u111 111) u119 119),(R (R Z2990 u26 26) u62 62),(R Z4018 u23 23)⟩,⟨Z952,(R u98 Z2152 98),Z3517,Z4125⟩,⟨(R (R Z1364 u31 31) u59 59),(R u126 (R u110 Z2365 110) 126),Z3806,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z346,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),(R Z3953 u14 14)⟩,⟨Z724,Z2031,(R Z3096 u59 59),Z4039⟩,⟨Z1053,(R Z2218 u111 111),Z3632,Z4153⟩,⟨Z1430,(R u63 Z2399 63),Z3842,Z1430⟩⟩,⟨⟨(R u1 Z426 1),(R Z1875 u5 5),(R Z2802 u114 114),Z3972⟩,⟨Z796,Z2057,(R u63 Z3274 63),Z4060⟩,⟨(R Z1178 u119 119),Z2250,Z3703,(R Z1178 u119 119)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z2525,Z3884,(R u127 (R u95 Z1594 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u95 Z1600 95) u96 96),(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨(R u65 Z452 65),Z1888,(R Z2880 u55 55),Z3978⟩,⟨Z810,Z2065,Z3321,(R Z4068 u96 96)⟩,⟨Z1215,Z2256,Z3721,Z1215⟩⟩,⟨⟨(R u65 Z128 65),Z1746,Z2652,(R Z3918 u14 14)⟩,⟨Z532,(R u110 (R u98 Z1948 98) 110),(R (R Z2933 u59 59) u61 61),Z4000⟩,⟨(R u82 Z902 82),Z2106,Z3463,Z4109⟩,⟨Z1277,(R (R Z2297 u46 46) u61 61),Z3786,Z1277⟩⟩,⟨⟨Z328,Z1790,(R Z2697 u114 114),(R Z3941 u14 14)⟩,⟨Z613,Z2011,(R u126 Z2997 126),(R Z4024 u23 23)⟩,⟨(R u82 Z997 82),Z2170,Z3575,Z4131⟩,⟨Z1370,(R u126 (R u110 Z2371 110) 126),Z3816,Z1370⟩⟩,⟨⟨(R Z400 u70 70),(R u98 Z1836 98),Z2756,(R Z3959 u14 14)⟩,⟨(R u95 Z767 95),Z2043,(R (R Z3120 u123 123) u128 128),Z4045⟩,⟨Z1070,Z2223,Z3641,Z4162⟩,⟨(R Z1443 u96 96),(R Z2456 u46 46),Z3854,(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1623,Z2597,Z3901⟩,⟨Z498,Z1898,Z2897,Z3983⟩,⟨Z818,Z2077,Z3325,(R Z4073 u96 96)⟩,⟨(R Z1229 u96 96),Z2261,Z3733,(R Z1229 u96 96)⟩⟩,⟨⟨Z184,Z1765,(R Z2671 u20 20),Z3923⟩,⟨Z547,(R Z1979 u55 55),Z2946,Z4008⟩,⟨(R u82 Z910 82),Z2117,Z3488,Z4114⟩,⟨(R u82 Z1316 82),(R u110 Z2357 110),Z3794,(R u82 Z1316 82)⟩⟩,⟨⟨Z335,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),(R Z3945 u14 14)⟩,⟨Z617,Z2017,(R Z3015 u114 114),(R Z4029 u23 23)⟩,⟨(R u82 Z1009 82),(R Z2193 u59 59),Z3601,Z4137⟩,⟨Z1394,(R u63 Z2385 63),Z3828,Z1394⟩⟩,⟨⟨(R Z405 u70 70),(R u98 Z1840 98),Z2782,Z3964⟩,⟨Z783,Z2047,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4051⟩,⟨(R u82 Z1109 82),Z2230,Z3651,(R u82 Z1109 82)⟩,⟨(R u30 (R u13 Z1453 13) 30),(R u110 Z2476 110),Z3866,(R u30 (R u13 Z1453 13) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨Z519,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2088,Z3335,(R Z4077 u96 96)⟩,⟨Z1235,Z2267,Z3758,Z1235⟩⟩,⟨⟨(R u65 Z232 65),Z1770,Z2680,Z3929⟩,⟨Z556,Z1985,(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨(R (R Z938 u20 20) u23 23),(R u98 Z2145 98),Z3495,Z4120⟩,⟨Z1341,(R u110 Z2362 110),Z3800,Z1341⟩⟩,⟨⟨Z342,(R u34 Z1802 34),Z2732,(R Z3950 u14 14)⟩,⟨(R u13 Z637 13),Z2025,(R Z3092 u59 59),Z4034⟩,⟨Z1021,Z2205,Z3618,Z4143⟩,⟨Z1413,(R u63 Z2394 63),Z3837,Z1413⟩⟩,⟨⟨(R u1 Z421 1),Z1854,(R u126 Z2793 126),Z3969⟩,⟨Z787,Z2054,(R u63 Z3271 63),Z4056⟩,⟨(R u95 Z1160 95),Z2242,Z3684,(R u95 Z1160 95)⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2511,Z3881,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z528,(R u110 (R u98 Z1936 98) 110),(R Z2911 u128 128),Z3995⟩,⟨(R u82 (R u65 Z864 65) 82),Z2094,Z3385,Z4104⟩,⟨Z1265,Z2273,Z3764,Z1265⟩⟩,⟨⟨Z300,Z1780,Z2691,Z3935⟩,⟨Z564,(R Z2006 u111 111),(R (R Z2991 u26 26) u62 62),(R (R Z4019 u23 23) u96 96)⟩,⟨Z962,(R u110 (R u98 Z2154 98) 110),Z3546,Z4127⟩,⟨(R (R Z1366 u31 31) u59 59),(R u126 (R u110 Z2367 110) 126),Z3808,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z347,(R u98 Z1826 98),(R Z2749 u119 119),(R Z3955 u14 14)⟩,⟨(R u13 Z726 13),Z2039,Z3111,Z4040⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),Z3633,Z4154⟩,⟨Z1436,(R u63 Z2401 63),Z3845,Z1436⟩⟩,⟨⟨(R u65 Z440 65),Z1880,Z2859,Z3973⟩,⟨Z797,Z2058,Z3317,Z4061⟩,⟨Z1182,Z2252,Z3706,Z1182⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z2537 u97 97) u114 114),Z3885,(R u127 (R u95 Z1595 95) 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
