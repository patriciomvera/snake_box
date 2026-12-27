import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2576631 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16443482325) (lf 15369355310) (lf 1138823)) (node (lf 1876149) (lf 1908841) (lf 133056611369066) (lf 1876149)) (node (lf 16443187381) (lf 134156727763122) (lf 16443187381) (lf 16443187381)) (node (lf 118210990497927) (lf 576527830432333886) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 13355901063) (lf 136903762043093) (lf 136351656640566) (lf 13355901063)) (node (lf 15637749927) (lf 15906726115) (lf 15637749927) (lf 15637749927)) (node (lf 101167352037526) (lf 8121147479) (lf 101167352037526) (lf 101167352037526)) (node (lf 15772262603) (lf 15704342544) (lf 15772262603) (lf 15772262603))) (node (node (lf 360314359609671688) (lf 2072797) (lf 15705071722) (lf 360314359609671688)) (node (lf 12684992653) (lf 139104396091597) (lf 12684992653) (lf 12684992653)) (node (lf 1540266) (lf 136905574121688) (lf 1540266) (lf 1540266)) (node (lf 423381800648753166) (lf 16107044888) (lf 423381800648753166) (lf 423381800648753166))) (node (node (lf 963870385950048390) (lf 8929278099347788546210) (lf 131955757547606) (lf 963870385950048390)) (node (lf 62126769446929) (lf 1080992568866095278) (lf 62126769446929) (lf 62126769446929)) (node (lf 1663171) (lf 139104127525053) (lf 1663171) (lf 1663171)) (node (lf 1728595) (lf 12215148598) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1204363) (lf 4353854988144777674774) (lf 133052584837166) (lf 1204363)) (node (lf 100617059377319) (lf 136904835915945) (lf 136355548954736) (lf 100617059377319)) (node (lf 65424767508519) (lf 139104933028083) (lf 65424767508519) (lf 65424767508519)) (node (lf 8486430125394151096454) (lf 8658034801) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 13624270987) (lf 16711885013) (lf 14362001472) (lf 13624270987)) (node (lf 1400875) (lf 130307900137643) (lf 1400875) (lf 1400875)) (node (lf 66524816023607) (lf 7986896951) (lf 66524816023607) (lf 66524816023607)) (node (lf 15772246155) (lf 16912449552) (lf 15772246155) (lf 15772246155))) (node (node (lf 14161436819) (lf 16980353229) (lf 16913031292) (lf 14161436819)) (node (lf 279249568330498062) (lf 9298226494919463764140) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 68723839311901) (lf 136904768684216) (lf 68723839311901) (lf 68723839311901)) (node (lf 113813078204559) (lf 1335324) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 1368227) (lf 2007269) (lf 15436914790) (lf 1368227)) (node (lf 133602945179827) (lf 16174948529) (lf 133602945179827) (lf 133602945179827)) (node (lf 1679561) (lf 139104060407996) (lf 1679561) (lf 1679561)) (node (lf 14295916691) (lf 14362632278) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 1597587) (lf 118211661586583) (lf 13087719478) (lf 1597587)) (node (lf 127005875364007) (lf 136904835670185) (lf 138555109113976) (lf 127005875364007)) (node (lf 4353710854812276670486) (lf 139104664576181) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 14564270279) (lf 229392) (lf 14564270279) (lf 14564270279))) (node (node (lf 1171471) (lf 14765670602) (lf 16107044928) (lf 1171471)) (node (lf 11745452171) (lf 129207851638955) (lf 11745452171) (lf 11745452171)) (node (lf 136901614297257) (lf 2039929) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480331) (lf 12214255640) (lf 15906480331) (lf 15906480331))) (node (node (lf 47832447000599) (lf 1810641) (lf 128656685744206) (lf 47832447000599)) (node (lf 11745452199) (lf 1974479) (lf 11745452199) (lf 11745452199)) (node (lf 4362592311) (lf 8255332459) (lf 4362592311) (lf 4362592311)) (node (lf 1712209) (lf 13825064988) (lf 1712209) (lf 1712209))) (node (node (lf 1384611) (lf 15638257891) (lf 16644874360) (lf 1384611)) (node (lf 133602945163411) (lf 64329148555315) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876173) (lf 1056887) (lf 1876173) (lf 1876173)) (node (lf 16309182611) (lf 16241680498) (lf 16309182611) (lf 16309182611)))) (node (node (node (lf 10134610055) (lf 118211594469526) (lf 126456051843126) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 9150634525732254580904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100617327796375) (lf 9298262528114529304756) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638143177) (lf 13825064976) (lf 15638143177) (lf 15638143177))) (node (node (lf 11745222791) (lf 1720522) (lf 13826023502) (lf 11745222791)) (node (lf 11879686315) (lf 139104396091627) (lf 11879686315) (lf 11879686315)) (node (lf 136351858458792) (lf 136905641238745) (lf 136351858458792) (lf 136351858458792)) (node (lf 1695823) (lf 14362001432) (lf 1695823) (lf 1695823))) (node (node (lf 12282159239) (lf 63229100089443) (lf 138552290541646) (lf 12282159239)) (node (lf 1450033) (lf 1925295) (lf 1450033) (lf 1450033)) (node (lf 576496490592567344) (lf 4722929499901061201980) (lf 576496490592567344) (lf 576496490592567344)) (node (lf 16174948559) (lf 16107044892) (lf 16174948559) (lf 16174948559))) (node (node (lf 1482921) (lf 15504007367) (lf 133056342933606) (lf 1482921)) (node (lf 12685058227) (lf 134706483716307) (lf 12685058227) (lf 12685058227)) (node (lf 56630687948871) (lf 1007679) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443416787) (lf 11677466670) (lf 16443416787) (lf 16443416787))))) (node (node (node (node (lf 1204359) (lf 1761367) (lf 126455514972206) (lf 1204359)) (node (lf 1026919682631073954) (lf 66528037642343) (lf 136355146301546) (lf 1026919682631073954)) (node (lf 12685058197) (lf 133605831098546) (lf 12685058197) (lf 12685058197)) (node (lf 127008023109831) (lf 8658067577) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 13356032135) (lf 14564384969) (lf 138550679928886) (lf 13356032135)) (node (lf 12416589993) (lf 15906726091) (lf 12416589993) (lf 12416589993)) (node (lf 100617260679318) (lf 8121147447) (lf 100617260679318) (lf 100617260679318)) (node (lf 13758980235) (lf 16107044880) (lf 13758980235) (lf 13758980235))) (node (node (lf 14161191059) (lf 16980353237) (lf 16107724912) (lf 14161191059)) (node (lf 15906349229) (lf 139104396091565) (lf 15906349229) (lf 15906349229)) (node (lf 12617924778) (lf 136905574121656) (lf 12617924778) (lf 12617924778)) (node (lf 114912858300615) (lf 16241279000) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 48932092846089) (lf 1876195) (lf 133055269191766) (lf 48932092846089)) (node (lf 97318457409704) (lf 1974385) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728707) (lf 139104597410012) (lf 1728707) (lf 1728707)) (node (lf 14430150867) (lf 1335360) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1335435) (lf 4353854987594686316566) (lf 136351119769646) (lf 1335435)) (node (lf 100616656707719) (lf 136905372803273) (lf 138554572243056) (lf 100616656707719)) (node (lf 4353710855362368127014) (lf 136905641320661) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 8486466154191170060422) (lf 8658034753) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 13624500363) (lf 16711885001) (lf 1876032) (lf 13624500363)) (node (lf 11745468587) (lf 15772442827) (lf 11745468587) (lf 11745468587)) (node (lf 66524279136281) (lf 7986798679) (lf 66524279136281) (lf 66524279136281)) (node (lf 8634004080183119200394) (lf 229400) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 945853788350218387) (lf 6376054863) (lf 117661569302606) (lf 945853788350218387)) (node (lf 279249568330465294) (lf 9298240007367613317292) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 16980091061) (lf 1121530463204868280) (lf 16980091061) (lf 16980091061)) (node (lf 13893197967) (lf 11677319196) (lf 13893197967) (lf 13893197967))) (node (node (lf 1400995) (lf 531481937547378758) (lf 15705350250) (lf 1400995)) (node (lf 16308936883) (lf 132507057856721) (lf 16308936883) (lf 16308936883)) (node (lf 1745097) (lf 1139544861982818492) (lf 1745097) (lf 1745097)) (node (lf 16309215443) (lf 15436374118) (lf 16309215443) (lf 16309215443)))) (node (node (node (lf 873787397950750854) (lf 118761685926086) (lf 113261912113206) (lf 873787397950750854)) (node (lf 127005875298439) (lf 9150666052579048063176) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957927) (lf 139104933028053) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638012103) (lf 11677319184) (lf 15638012103) (lf 15638012103))) (node (node (lf 43433863553039) (lf 14765670602) (lf 16241279040) (lf 43433863553039)) (node (lf 15772016811) (lf 1062978719843958954) (lf 15772016811) (lf 15772016811)) (node (lf 101717040857256) (lf 4722911483303528562776) (lf 101717040857256) (lf 101717040857256)) (node (lf 14832771277) (lf 524312) (lf 14832771277) (lf 14832771277))) (node (node (lf 12282159251) (lf 1777873) (lf 131955220676686) (lf 12282159251)) (node (lf 11745452175) (lf 1974447) (lf 11745452175) (lf 11745452175)) (node (lf 4362592303) (lf 2072701) (lf 4362592303) (lf 4362592303)) (node (lf 62127843434513) (lf 14362001436) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 1417379) (lf 128108608643271) (lf 16913309820) (lf 1417379)) (node (lf 16308920467) (lf 63228563054643) (lf 16308920467) (lf 16308920467)) (node (lf 1876181) (lf 1056863) (lf 1876181) (lf 1876181)) (node (lf 8929188018558074372242) (lf 16644333688) (lf 8929188018558074372242) (lf 8929188018558074372242)))) (node (node (node (lf 11208351879) (lf 1777753) (lf 128655075131446) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 9150666052578913616040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 828762948696850582) (lf 9298276040562678857908) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8560262142083443769480) (lf 14362001424) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 13892706439) (lf 1810525) (lf 14362894422) (lf 13892706439)) (node (lf 12684992683) (lf 132507057873101) (lf 12684992683) (lf 12684992683)) (node (lf 12685041835) (lf 136905641238713) (lf 12685041835) (lf 12685041835)) (node (lf 423382350740144198) (lf 1875992) (lf 423382350740144198) (lf 423382350740144198))) (node (node (lf 14429642887) (lf 133606435250403) (lf 15369683030) (lf 14429642887)) (node (lf 35737416622097) (lf 1892559) (lf 35737416622097) (lf 35737416622097)) (node (lf 576496490592534576) (lf 4722929499900524331068) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 16174948557) (lf 16241279004) (lf 16174948557) (lf 16174948557))) (node (node (lf 1876137) (lf 15504007335) (lf 136354877866086) (lf 1876137)) (node (lf 16443154611) (lf 134706483585203) (lf 16443154611) (lf 16443154611)) (node (lf 118211393167559) (lf 974943) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832836821) (lf 13087653934) (lf 14832836821) (lf 14832836821))))) (node (node (node (node (lf 1335431) (lf 4353854988144777773126) (lf 128654538260526) (lf 1335431)) (node (lf 1368103) (lf 136905372803303) (lf 138554169589866) (lf 1368103)) (node (lf 16443220149) (lf 2007157) (lf 16443220149) (lf 16443220149)) (node (lf 127008023044231) (lf 8658067569) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11275411590) (lf 16711885015) (lf 1597504) (lf 11275411590)) (node (lf 15637881001) (lf 15906726059) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 7986896999) (lf 1515577) (lf 1515577)) (node (lf 15772278987) (lf 16241278992) (lf 15772278987) (lf 15772278987))) (node (node (lf 12013723795) (lf 16980353229) (lf 16241942642) (lf 12013723795)) (node (lf 1433647) (lf 139104127393965) (lf 1433647) (lf 1433647)) (node (lf 1458346) (lf 136905573990584) (lf 1458346) (lf 1458346)) (node (lf 14027448523) (lf 16643981336) (lf 14027448523) (lf 14027448523))) (node (node (lf 1237135) (lf 1908965) (lf 136353804124246) (lf 1237135)) (node (lf 1466419) (lf 16175177937) (lf 1466419) (lf 1466419)) (node (lf 1859779) (lf 139104597409980) (lf 1859779) (lf 1859779)) (node (lf 133605092925651) (lf 1597603) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 1597579) (lf 119311441748119) (lf 138550143057966) (lf 1597579)) (node (lf 127005875314855) (lf 136905372803241) (lf 136355683172466) (lf 127005875314855)) (node (lf 4353710855362368126998) (lf 136905641320629) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 8486466157489704943750) (lf 8657969217) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 909820592747806859) (lf 1117012018962530504) (lf 15435874368) (lf 909820592747806859)) (node (lf 11611234443) (lf 15772442795) (lf 11611234443) (lf 11611234443)) (node (lf 66524816023577) (lf 7986798647) (lf 66524816023577) (lf 66524816023577)) (node (lf 14027432139) (lf 1335320) (lf 14027432139) (lf 14027432139))) (node (node (lf 14228553877) (lf 14832836817) (lf 15369617486) (lf 14228553877)) (node (lf 11879702699) (lf 1974507) (lf 11879702699) (lf 11879702699)) (node (lf 16980091053) (lf 8389615731) (lf 16980091053) (lf 16980091053)) (node (lf 13893165199) (lf 12214255644) (lf 13893165199) (lf 13893165199))) (node (node (lf 1466531) (lf 531481937547149350) (lf 16108003440) (lf 1466531)) (node (lf 12282388627) (lf 1085497268139327664) (lf 12282388627) (lf 12282388627)) (node (lf 1876169) (lf 1139544861982818492) (lf 1876169) (lf 1876169)) (node (lf 14430134419) (lf 15704809578) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 9597689991) (lf 118761685926038) (lf 117659958689846) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 9150666052579048063144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107957911) (lf 139104933028021) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564335817) (lf 12214255632) (lf 14564335817) (lf 14564335817))) (node (node (lf 11745222795) (lf 1802450) (lf 16643981376) (lf 11745222795)) (node (lf 15771984011) (lf 1941613) (lf 15771984011) (lf 15771984011)) (node (lf 136351858475188) (lf 4722911483303528562744) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906513101) (lf 1597464) (lf 15906513101) (lf 15906513101))) (node (node (lf 14429642899) (lf 14765719760) (lf 133054732320846) (lf 14429642899)) (node (lf 11745419407) (lf 1925351) (lf 11745419407) (lf 11745419407)) (node (lf 4228309039) (lf 4722929499901061333084) (lf 4228309039) (lf 4228309039)) (node (lf 14027448525) (lf 1875996) (lf 14027448525) (lf 14027448525))) (node (node (lf 1482915) (lf 15638257863) (lf 128658296356966) (lf 1482915)) (node (lf 8929043885775664726162) (lf 4501537042520553046098) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1026937276964864194) (lf 1056831) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 14564368595) (lf 16912769148) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 13355835527) (lf 66526426882073) (lf 131953610063926) (lf 13355835527)) (node (lf 11879653543) (lf 1925227) (lf 11879653543) (lf 11879653543)) (node (lf 101167352135846) (lf 8121147507) (lf 101167352135846) (lf 101167352135846)) (node (lf 1663051) (lf 1875984) (lf 1663051) (lf 1663051))) (node (node (lf 13892968591) (lf 1810645) (lf 1876163) (lf 13892968591)) (node (lf 15906218155) (lf 139104127639757) (lf 15906218155) (lf 15906218155)) (node (lf 12617924778) (lf 136905641107641) (lf 12617924778) (lf 12617924778)) (node (lf 423382350740144142) (lf 15435874328) (lf 423382350740144142) (lf 423382350740144142))) (node (node (lf 14429905047) (lf 8634112179769926238370) (lf 126458199326806) (lf 14429905047)) (node (lf 62126769446959) (lf 1892527) (lf 62126769446959) (lf 62126769446959)) (node (lf 576496490458316848) (lf 139104664527037) (lf 576496490458316848) (lf 576496490458316848)) (node (lf 16174948553) (lf 16643981340) (lf 16174948553) (lf 16174948553))) (node (node (lf 1482925) (lf 15503777959) (lf 138553901154406) (lf 1482925)) (node (lf 12685090997) (lf 134156727894226) (lf 12685090997) (lf 12685090997)) (node (lf 127007486189767) (lf 974911) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443449557) (lf 113261375242286) (lf 16443449557) (lf 16443449557))))) (node (node (node (node (lf 1597575) (lf 4353854988144777773078) (lf 131953073193006) (lf 1597575)) (node (lf 56628540203047) (lf 136904835915977) (lf 133057014022256) (lf 56628540203047)) (node (lf 1499191) (lf 68727597867123) (lf 1499191) (lf 1499191)) (node (lf 7896134315035445444742) (lf 8658067521) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 11476787339) (lf 136903762043081) (lf 13825065024) (lf 11476787339)) (node (lf 8560118009301034123400) (lf 130307900334251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35737953558553) (lf 7986896983) (lf 35737953558553) (lf 35737953558553)) (node (lf 13893197963) (lf 16643981328) (lf 13893197963) (lf 13893197963))) (node (node (lf 14161207443) (lf 16980353237) (lf 16644595832) (lf 14161207443)) (node (lf 279249568330498086) (lf 8855504637150434525356) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 1548349) (lf 1121530463204868280) (lf 1548349) (lf 1548349)) (node (lf 13893198023) (lf 16912449560) (lf 13893198023) (lf 13893198023))) (node (node (lf 1228942) (lf 1941733) (lf 138552827412566) (lf 1228942)) (node (lf 12282405043) (lf 16175145169) (lf 12282405043) (lf 12282405043)) (node (lf 1745091) (lf 139104597278908) (lf 1745091) (lf 1745091)) (node (lf 16309199059) (lf 13825761358) (lf 16309199059) (lf 16309199059)))) (node (node (node (lf 1335443) (lf 119311441649815) (lf 12214337590) (lf 1335443)) (node (lf 100617059360903) (lf 132506789159081) (lf 138554706460786) (lf 100617059360903)) (node (lf 4353710855362368028694) (lf 139104664576213) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 14027399367) (lf 196624) (lf 14027399367) (lf 14027399367))) (node (node (lf 13691617421) (lf 14832787659) (lf 15704342592) (lf 13691617421)) (node (lf 15772000427) (lf 15772246187) (lf 15772000427) (lf 15772000427)) (node (lf 136901614297269) (lf 7986667575) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738507) (lf 11677319192) (lf 14832738507) (lf 14832738507))) (node (node (lf 1237015) (lf 1810649) (lf 126457662455886) (lf 1237015)) (node (lf 96218744414351) (lf 1974503) (lf 96218744414351) (lf 96218744414351)) (node (lf 138551150149804) (lf 8389615723) (lf 138551150149804) (lf 138551150149804)) (node (lf 936862535504150670) (lf 1597468) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 1859747) (lf 531481387455791142) (lf 16242221170) (lf 1859747)) (node (lf 16308953267) (lf 1990771) (lf 16308953267) (lf 16308953267)) (node (lf 1745101) (lf 1056891) (lf 1745101) (lf 1745101)) (node (lf 133605092909203) (lf 16107462768) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 10134560903) (lf 118761685827734) (lf 15369420854) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 8855486620552901755048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101717107859607) (lf 9150688575524852891828) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638077641) (lf 524304) (lf 15638077641) (lf 15638077641))) (node (node (lf 13892706443) (lf 1802442) (lf 16912449600) (lf 13892706443)) (node (lf 8633859947400709554314) (lf 68727060930667) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136351858475176) (lf 4722911483302723125304) (lf 136351858475176) (lf 136351858475176)) (node (lf 15906611405) (lf 13825064984) (lf 15906611405) (lf 15906611405))) (node (node (lf 118209782145171) (lf 1859683) (lf 136353267253326) (lf 118209782145171)) (node (lf 792729753094504590) (lf 1925327) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 576496490592567352) (lf 4722929499901061333052) (lf 576496490592567352) (lf 576496490592567352)) (node (lf 14027448521) (lf 15435874332) (lf 14027448521) (lf 14027448521))) (node (node (lf 1417385) (lf 128108608413863) (lf 131956831289446) (lf 1417385)) (node (lf 12416622771) (lf 4501537042520553046066) (lf 12416622771) (lf 12416622771)) (node (lf 1630279) (lf 1007711) (lf 1630279) (lf 1630279)) (node (lf 14832804051) (lf 100067235512366) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 11208417415) (lf 14564384981) (lf 133053121708086) (lf 11208417415)) (node (lf 12416524455) (lf 549498535348551754) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135830) (lf 8121147495) (lf 101167352135830) (lf 101167352135830)) (node (lf 13893214411) (lf 15435874320) (lf 13893214411) (lf 13893214411))) (node (node (lf 927837190347636870) (lf 1810637) (lf 15436636262) (lf 927837190347636870)) (node (lf 12685025453) (lf 139104127639725) (lf 12685025453) (lf 12685025453)) (node (lf 1540274) (lf 136904835801273) (lf 1540274) (lf 1540274)) (node (lf 423382350740111374) (lf 15704342552) (lf 423382350740111374) (lf 423382350740111374))) (node (node (lf 118209782145159) (lf 8929260084949279064226) (lf 128657222615126) (lf 118209782145159)) (node (lf 62125695688721) (lf 1695919) (lf 62125695688721) (lf 62125695688721)) (node (lf 1630403) (lf 139104664395965) (lf 1630403) (lf 1630403)) (node (lf 1080978823360118984) (lf 11678277678) (lf 1080978823360118984) (lf 1080978823360118984))) (node (node (lf 1876141) (lf 1044962122311188646) (lf 131957099724906) (lf 1876141)) (node (lf 12416622741) (lf 134156727894194) (lf 12416622741) (lf 12416622741)) (node (lf 127008023060679) (lf 778303) (lf 127008023060679) (lf 127008023060679)) (node (lf 14564368533) (lf 117659421818926) (lf 14564368533) (lf 14564368533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe2249c1eb0425 0xe5a24ac0df01c2 0x125624a839301ba 0x56a24bc31f04d5) (w 0x21c137449981b6 0x1276070815a8937 0x127e141831f0665 0x12860a9815107ed)) (q (w 0x47a251c12d02b5 0xc7c1c044a5813e 0x544094810a894f 0x12ae04380c68953) (w 0x1172256c0dd02b5 0x1192257c31f0642 0x12be257847b0656 0x12c6205832107fd))) (q (q (w 0x12ce190832f0841 0x12cc23283230829 0xc7c19184188967 0x1084196847a896b) (w 0x3cc00944b5896a 0x17403344b780da 0x12ee080831a8973 0x12f60c78195042d)) (q (w 0x9b618f828304d9 0x85a25fc283066d 0x90421b44c184fa 0x10ec1f480128987) (w 0xf8401a8012898b 0x4a263c3f70822 0x4a264c3f50892 0x5d2265c42507c6)))) (q (q (q (w 0x8da266c249048e 0x134612284cf833e 0x134e21382df07f1 0x109c26ac1d502e9) (w 0x58c11844d78856 0x9a41b144d982c2 0xcbc20744db84ce 0xf8400944dd8852)) (q (w 0x4a423243e18822 0x20a26fc429082a 0xf403344e18142 0x139611e817489c7) (w 0x20a273c34d06b1 0x20a1f4c45b07d2 0x8d21fac47307ea 0xc241a244e9808e))) (q (q (w 0x9a418684e089d7 0x138603483450692 0x852276c26905fd 0xdc26544ef83da) (w 0xdc01a83fc89e3 0x1a4036812289e7 0x13de01a806689eb 0x862278c4f1084d)) (q (w 0xfe227cc15f02c6 0xc8c21a44fb82aa 0xc9c21944fd881e 0xc2417f44ff8852) (w 0x140e12082348a03 0x14161c383830869 0x13340ba81db04a9 0xd141a483130516))))) (q (q (q (q (w 0x14261c584648a0f 0x10d2285c3090681 0x62a286c389071a 0x69c118418b82be) (w 0x14461a683808a1f 0x144e1e581490819 0xf7e1ef83fb0025 0x13d627c84f50025)) (q (w 0xf9e21c83e70025 0x1456131826905f9 0x118a04bc069012d 0xd0a28bc32b064a) (w 0x55a28cc26504d2 0x1e409a451b8292 0xdcc24c4135826e 0x3f40a7413786fe))) (q (q (w 0x147e076813e8a3b 0xd52290c0a301c5 0x78c0ba4523856e 0x16c02a80128a4b) (w 0x12fe1b984be8a4f 0x14a607b80fd027d 0x14ae1bf837302b5 0x4fc0a280bb016d)) (q (w 0xbda297c0370a5b 0x3b429742f786ee 0x14c60a481588a5f 0x14ce02c80530025) (w 0xd5a29ac2b706b5 0x13a40334357860a 0x14de095810e89d3 0x55a29cc1270a55)))) (q (q (q (w 0x14f609f853b828e 0x14fe09381290789 0x15061fb812907f1 0x97e037826304bd) (w 0x32a2a1c0e50289 0xc141b14545810e 0x152615c83628a8f 0x151a2a5c1fd062d)) (q (w 0xd8a15ac2f5056a 0xc5a2a3c369020a 0x15361b48363020a 0xbd22a7c1f903e5) (w 0x394085455186ee 0x154e0a381588217 0x15560b081630471 0xf7a2abc1d904a9))) (q (q (w 0x8e22acc03b007a 0xa0419b455b834a 0x14b6035852c8abb 0xdcc24e455f828a) (w 0xf41fc456186fe 0x101c06d83a28ac7 0x159606280dd0747 0x12fa1d1c4950745)) (q (w 0xc1419a44bf86f6 0xb5c213456786ce 0x12922b4c4290496 0x26c04b8049008e) (w 0xf427882db0472 0x8fc0ba81d7039e 0x10ac2128237047a 0x10a4125842707c6)))))) (q (q (q (q (q (w 0x15ae00f8066894b 0x92c21384a50076 0x109c0e684a58852 0xbfa2b6c4290496) (w 0x1e40f983490636 0x25c0238119022e 0x15b416f80670136 0x6440c982410472)) (q (w 0x8fc0ba817d04ba 0x109c0118237047a 0x15a425284290496 0x5f621583e3084a) (w 0x4fa252c12b0869 0xb6c04d4569829e 0x4c033805305be 0x69c1f184250ad6))) (q (q (w 0x10a4125842702fa 0x10a412584270396 0x7fc026417d82fa 0x5d207fc04b01fe) (w 0x15b610f8223033e 0x8540bd821f02e9 0x4c0f6856f8432 0x10ac21281a7033e)) (q (w 0x69c265457187c6 0x15c60be857100ae 0x86410a81910311 0x4c01f81ed0122) (w 0x109402e80670052 0x15c62b8817d07c6 0x15ce111817b042d 0x15c42b5c01b0ad5)))) (q (q (q (w 0x15d60f582388ae3 0x15de11b824f0981 0x8cc2bcc24f0429 0x25c03b814e8af7) (w 0x8dc2bb80e70482 0x9c01a81450282 0x19c2bd81ed0996 0x15ac2b8817d00ba)) (q (w 0x10940eb84d68ae3 0x8fc0ba44d7884e 0x15ee11f82308aef 0x13c22bec1fb02e9) (w 0x5f2278c4270076 0xba2bfc23903c6 0xb74016809900ee 0xbe11f803501a2))) (q (q (w 0xd1c1d985370869 0x28410b8319009e 0x2540bf8079013e 0x5d4111802f0136) (w 0x8dc265823f0482 0x10ac212837f06f6 0x15c4207808507c6 0x8e40f581ed0afe)) (q (w 0x8fc11b402f82fa 0x1094111817501a3 0x85c0be857f0856 0x5f4017801f0046) (w 0xd1e2bc8234805f 0xc1418383410869 0xd2413684348af3 0x64c169809f0862))))) (q (q (q (q (w 0x62404d80990322 0x109413e81c7085a 0xbc2b8808507c6 0x86204dc02302ee) (w 0x26c0be81ed00aa 0x9b621283e30026 0x9f603c80f50289 0x242b883e3012a)) (q (w 0x7ac017826d0056 0x15fe0be809b0426 0x15fc16e827d0131 0x26c111821303d6) (w 0xbc136802b0012 0x9f61f1817d0ae2 0x5d40f1821f0425 0x5f421584250346))) (q (q (w 0xbc136827d0136 0x88c0ba402f8ad6 0x484207409b843e 0x5d20bec1250256) (w 0x95410b81ad031e 0x9f6115817484db 0x9fa0e5c1cb00cd 0xbc1bd83730aba)) (q (w 0x15ae03b81388abb 0xc141838363086d 0x157421682590aa2 0x10d4217826102fa) (w 0x10cc0d881a10766 0x8bc10d809b044a 0x86410b81e103d6 0xf8c215842506f6)))) (q (q (q (w 0x109c1258429005e 0x6bc11a45518396 0x7b410a809b0abb 0x10942a8801d0026) (w 0x19c01483e30856 0x72c213824b0852 0x85a2b8c2370aa3 0x10ac212823f0136)) (q (w 0x1514207457f8ae2 0x8e424a80490246 0xb6c168842d0862 0xb7c018856309e2) (w 0x109c11e84d7039e 0x15c42bf84290496 0x158e2a8802f06fe 0xd041a481010631))) (q (q (w 0x12401380128ae3 0x19c09f8141003a 0xf8c21281470472 0x10a412584f08aff) (w 0x16060f581f100ce 0xd622c1c5510471 0x160c2c084330af2 0x5d40c881930afe)) (q (w 0x8ec261823d047e 0x10ac212837706e6 0x154411b85630aa2 0x158e11e85768aa3) (w 0xbda2bfc0330191 0x10ba17bc37b0a86 0xb3c218458184b2 0x10bc12c82b7085a))))))) (q (q (q (q (q (q (w 0xd540a38141016a 0xd561bb837306b2 0x10d41a281250219 0xd54182830705e2) (w 0x1544027837f06f6 0xa44294813285e3 0xc1c2bc8435068a 0xddc17882f5060a)) (q (w 0x7ac219840f06f6 0x5d4261823b03c2 0x10ac11f809b047a 0xf8c212852700ba) (w 0x160417b42f18aa2 0x15e411c802b0352 0x4ca17bc4c30866 0x5041a4814f00ee))) (q (q (w 0xc0c17e80fb0636 0x15d401581a904ba 0x64c0bf842d05ee 0x17429382f10426) (w 0x90411f81750136 0xf8c2158425047a 0x7ac11a42f18aa2 0x84a1aac2f105ef)) (q (w 0x109429341c38386 0xbc411a458187c6 0xddc2bc82f48b07 0xad414f457986f6) (w 0xdec1bb8579086e 0x9fc217842d04b2 0x98412a802f032e 0x6740d181a902ea)))) (q (q (q (w 0xf8c2158425046e 0x7841aa843305e2 0x78c2a8820d0422 0xf8c21285270b06) (w 0x3dc09942b58aa2 0xd14052829685e3 0x6a411c43558682 0xf8c21285270af3)) (q (w 0x44405485428a4f 0x10c40438495018e 0xb6c16f82d1085a 0x13c1bf837b09a6) (w 0x109c0d38533081e 0x10941f185510496 0xd6a269c2b50852 0x8da299c37706e6))) (q (q (w 0x134c11b45438986 0x474056851c8b07 0x1840778145027e 0x13c40e780210026) (w 0xbc1f1804703e6 0x10942a8854306a6 0x109c2c1823d09ae 0x134c15a84290496)) (q (w 0x1352017c4d30472 0x27c04b42b583ae 0x134e09183e3823e 0xeb61da83ad0025) (w 0x135616e82d904b9 0x135e1af81050635 0x5d2038c0710025 0x9a42b8451d83ba))))) (q (q (q (q (w 0x3bc09145518682 0x37e06f80ca8b07 0x161622d824b0899 0x161e1f3824b0989) (w 0xd8a2c4c0ef0289 0x92c21c458b83fa 0x92c22f458d8876 0x92c1cc458f88a2)) (q (w 0x92c1ff45918736 0x92c229459387fa 0xc241b1459588c2 0x164406d85928b2f) (w 0x166601783a305a2 0xb441cc80db07f9 0xa441a043998746 0xd7c082814e8b37))) (q (q (w 0x976131825c8b3b 0x15d42cfc04700c1 0x6440c345a18472 0x168e0f58214830f) (w 0x169612281a1046d 0x55a2d3c20105f9 0xd9a2d4c37906de 0x2941a245ab8482)) (q (w 0x157411c45ad8682 0x16be07783028abb 0x8522d8c31d0701 0xe1c28d45b3844a) (w 0x3ec17d83168a37 0x16de1c581568b6b 0xe02164c1b70591 0xac40a245b9871a)))) (q (q (q (w 0xd3c15b829e8563 0x9f6114827c853f 0x149228ec1db0a39 0x12540ad452582c2) (w 0x16f607782fe8b77 0x8222dfc0b50b11 0x127c20345c182f2 0x171614184968b87)) (q (w 0xd022e3c03700cd 0xa8417e45c985d6 0x172e19583808543 0x8522e1c5c30805) (w 0xff22e6c2130042 0x80415045cf82f2 0x16da150c2a30462 0x8741d745d18a26))) (q (q (w 0x17340c482128ba7 0x175e11283548bab 0x25a2ecc22504a9 0x176e08e811f003e) (w 0x17760db81b10461 0x10041fd82a102ea 0x177e0fc83548543 0xff42f0c1790409)) (q (w 0x6dc0da82548bc7 0x79411281750bcb 0x95410d820483cb 0xffc0f081b7036a) (w 0x177a2f3c2d70b26 0x179a2efc17504fa 0xffc19582d70b9e 0x17862c985e08b9f)))))) (q (q (q (q (q (w 0xa840f285cf0bbd 0x796201840107f6 0x7e40fb85c904a9 0x79415d817504fa) (w 0x79615083fb0802 0x86c0f585e107fd 0x78416b825507fa 0x6dc205831f0542)) (q (w 0x79620181e5036a 0x10040f281e702e9 0x6ea0f2c2a107f6 0x11c08f42a1833a) (w 0x79616a81e48577 0xd022e7c2850681 0xb5c2ea45e183f2 0xfec2ae81748bcf))) (q (q (w 0x6842bd45e98802 0xc0c07d831a8af7 0x5e424b45eb85fa 0xc7c1c48332892f) (w 0x172c1ff45ed8506 0x17be11285d48b97 0xaac1aa81fb0461 0xc2c17e8401059a)) (q (w 0x5e413545f18bd2 0x179e1fd85e684d7 0xebc141821d0665 0xffc18f82cd080e) (w 0x100c2f8840b0bce 0x179e2f481fd060a 0x7ec17e82ab0461 0x125a2f9c5e70bd2)))) (q (q (q (w 0x175420383ff0506 0xfec16b82cd07fa 0x95c2f8840b0806 0x125e2f985e705fa) (w 0xeba2f3c0ef0941 0x17d61fc85f3825a 0x1034187824706c5 0x17c420584970706)) (q (w 0x8c20f2c1e50bd2 0x13341b142478542 0x101c2e9849e8543 0xb540f2430f8806) (w 0x125e0c1821283cb 0x16da24fc3850701 0x170c20545d3825a 0x17a60bb81be8b87))) (q (q (w 0x3422f8c12702b5 0x79c0ba85f78342 0x7960f283fb0802 0x97212fc16504bd) (w 0x1a404a425d80de 0xc5e1348316812b 0x98218cc2690631 0x57c0c6426180de)) (q (w 0x3d603680f4831b 0x7ca05bc06b016d 0x1a404c41f382c6 0x6260af81888133) (w 0xc6a25dc2690975 0x99c163431b84d2 0x6ae0b081aa858f 0xa4a14ac2650529))))) (q (q (q (q (w 0x99414b429384ca 0xa6e132829a852f 0xa62165c2670595 0xdc2ac429984ca) (w 0x153e0b1854e806f 0x13522a5c2690a95 0x57c0c344d580de 0x156613485b4830f)) (q (w 0x5f226bc20109ad 0x13e42b7417d825a 0x141e28c85068adf 0x14ba288c3870a21) (w 0x1a4009452f801e 0x1d603a801280d3 0x4a037c06f0025 0x1b4009406b80d6))) (q (q (w 0x1ce039801280db 0x4a1f5c3eb0025 0xfbc00943f187e2 0xf261e4801287df) (w 0x4a1f9c3f30025 0x14041401387da 0x2e0058082800b 0x20a007c00f0105)) (q (w 0x59412e408387ca 0x986131826087cb 0x15621f6c26309a9 0x9a426b44d583f2) (w 0x1be0b2806e89af 0xfaa041c43d0105 0x11141f843eb887e 0xfbe22183ee87e3)))) (q (q (q (w 0xfca1e4c3cf0791 0x110400943cf888e 0xfce19184a88027 0xc3a254c03d0a5d) (w 0x71412a430f8706 0x79c11e82348a5f 0x15661fd840102ea 0x48a2dac01d0311)) (q (w 0x1403645f98036 0x75417045fb8016 0x11c26945fd83b6 0x2ec05b45ff8006) (w 0x180e004855e8c03 0x18161fb832d0701 0x8da2fec5fd04a9 0x8b412a46078346))) (q (q (w 0x17f611f85fc8c13 0x178e19581d50bc5 0x3bc1fb8051040d 0x67c01b81ce8c17) (w 0x8140bb817907fa 0x164a0bbc5e30656 0x17f410d8177099e 0x7840f581f107fe)) (q (w 0x8fc0f284030aba 0x68c30041778ab2 0x179c11b8145027e 0x16ee2dd83f88bc7) (w 0xc0a2d3c1f70b4d 0x101a2fec2ff03f2 0xb1a14fc405053e 0x562300c3670186)))))))) (q (q (q (q (q (q (q (w 0x101a306c4950a26 0x9c05b460f859e 0x184e24a85308c23 0x141ef461587f2) (w 0x47a30bc00b001e 0xfe230cc0f100a6 0x178e11f81e50bc6 0x8fc30dc1ad046d)) (q (w 0x5bc116461d8ab2 0x187411f82550c3f 0xb3c14f461d8ab2 0x100420685eb04ae) (w 0xda40a385b6853f 0x4b40ce81b1053e 0x18740f583af0462 0x5bc0bb81e507f2))) (q (q (w 0x102c2ac85e3047e 0xa7e04e811c83cb 0x162230ac6150795 0x101a296c0ef0a5a) (w 0xb3c30ac40d0c2a 0x7ac0d682308c3b 0x8da310c23f0bb2 0x18742cb86238362)) (q (w 0x5dc11f85e303ca 0x61410c41e58ab2 0x178e1c683f88ab3 0x7960bb860f03ca) (w 0x139217ac25905e9 0xf7a272c3fb0802 0xd9a307c05900a6 0x71c109461d83f2)))) (q (q (q (w 0xc3a0e3c1e30462 0x8da187c30705b6 0x189616381a5834a 0x10342d583630186) (w 0xffc11a81f9061e 0x102412a81df038e 0xfec200817503ca 0xc1c2f641c789ca)) (q (w 0x189e16d8402861f 0x71c314c1f50469 0x13941fd840102ea 0x78c2ea41c78816) (w 0x91c0f082048c57 0x18ac1ff821d02f2 0x9541fe81d1075e 0x102418e83fb0aae))) (q (q (w 0x18a4167840303ca 0xfec2008175038e 0xe020e3c40b09ca 0x56a123c40506a2) (w 0x78c11a462b824a 0x18be09685608c5b 0xebc1fc8393080e 0x8d40f185930aae)) (q (w 0x10040ba81c70c52 0x71e20584e507f6 0x146a318c3070819 0xb9c2f045f58bea) (w 0x77c319c2350bc3 0x8c231ac22904aa 0x155c16d81c50bbe 0x8a427282550c6a))))) (q (q (q (q (w 0xfec2008175038e 0x13963158344838f 0x100c2efc3250701 0x180630083628c6b) (w 0xc4c1b146378626 0x18ee16b82468c73 0x17fa31ec1270ac1 0x41418b45ff8092)) (q (w 0x190600e82188c7f 0x18fe1b1863f06d1 0x162a30bc4010c2d 0xbfa2c5c63f03f6) (w 0x6c40d543118622 0x1562322c0290c87 0xc1c291455980be 0x191e0d482368a47))) (q (q (w 0x19260a2814d016d 0xc6a325c02b0355 0x61410b464d820a 0x194607c80f48c9f) (w 0x19560a286538282 0x50232bc18102e9 0x50232cc5750056 0x124301465b816a)) (q (w 0xfe232ec1f30c07 0x76c0e3460d8c1a 0xf2a32fc25503ba 0xfe4206840b0bea) (w 0x10141a885b08beb 0x10242fa863f057a 0x19860e3816f0816 0xfe424a85f302b5)))) (q (q (q (w 0x6ac11b45f38816 0x8d40f980090cc7 0x17ce2f984068ccb 0x6e431f86650572) (w 0x19840b581690bea 0x88c32f85f28ccf 0x17d412086610cce 0x1986077811c8be7)) (q (w 0x512305c1e10c15 0x8d430582370c96 0xb341ff84b1075e 0x6e432f821b0446) (w 0x182e2f981e502d2 0x51c325c0ef027d 0x12540ad81590a82 0x101c2f9840b07f2))) (q (q (w 0xe8c0ad45418c16 0x17d412085408be7 0x17d60c985708a83 0x182e20482d50c69) (w 0xd8a31ac181042d 0xc42f446678582 0x5022f4c067042e 0x8840ba436186c2)) (q (w 0x17c3274221844e 0x19ae10085708cd3 0x19b60b5828b0ae1 0x252337c2870ae1) (w 0x9fc00f809f022e 0x5341b44095842e 0x52c1b342bf857e 0xb5412f4671862a)))))) (q (q (q (q (q (w 0x5ac0cb857084bf 0x185632f86148ce7 0x19bc20185df0811 0x185411e823f038e) (w 0x95230ac4010a82 0x19be30a82410c36 0x254201832505e9 0x19941a08349060a)) (q (w 0x5ac0cb818f03c2 0x98433781c7046a 0x90412a860b080a 0x10240dc83fb0c2a) (w 0x4942dd40958a82 0x1034120865f080e 0xd242048095069a 0x10142fb81c7032e))) (q (q (w 0x1034120825506a2 0x15042048095069a 0xc9c2fb8246812b 0x25413e822507fe) (w 0x10242a0840107f6 0x91e0768122812b 0xd2217ac1050631 0x182e14485bb8262)) (q (w 0x18560b5816f038d 0x197e0d681af0bb1 0xa5e14b80790631 0x4c41d7805107ed) (w 0x19d60f883028cdf 0x5d233bc0c306cd 0x3bc2ed41b38366 0xc0c08a86048cf3)))) (q (q (q (w 0x79411581eb042a 0x9742e58541012a 0x1014167834f0806 0x101c1458349059a) (w 0x79411583fb0c1a 0x9762068541012a 0x65c302c24104a9 0x79411583090682)) (q (w 0x25612e8541012a 0x9760b5831306a9 0x25a2a0c1f902e9 0x189a306c28d050a) (w 0x19ee04a83fd064a 0x5d231bc63702e9 0x18ea31cc4cd0c72 0x102404a83fd0cf6))) (q (q (w 0x19ee082813e8c77 0xaf60ba82bd0c7d 0x482273c30709cd 0x6bc2be467d812e) (w 0x7bc02b8214835f 0x1a060f782148cff 0x177a341c1e70469 0x72411945df869a)) (q (w 0x177c31341c98432 0x1034204809507fa 0x7a60f482348bbf 0x60c10b8047092d) (w 0x5bc160863e8307 0xc1418485c2892f 0x189e0b782c68b87 0xd9c06184d1058d))))) (q (q (q (q (w 0x170c04a83fd06c6 0x8fc26745c385a2 0x1a16068827c899f 0xa0c19b812d07f1) (w 0x88c20584b1075e 0xb6c201821b0456 0x2541fe82d1080e 0x84a19bc5df03ca)) (q (w 0x172c0bdc1eb02f6 0xd3c2ef81e5066e 0xb5c16d84050806 0xcde04a83fd081a) (w 0x170a15ec4cd0579 0xb5c10d863b05b6 0xad419b824104aa 0xfec04a83fd0c2a))) (q (q (w 0x18a40ba40958802 0xe1c1fc43378582 0x51402481f28963 0xbb405f80b7046a) (w 0xce41fc838d080e 0x6c40d1836906c6 0x8a40f285f7046e 0xfec115827d044a)) (q (w 0x12c420682410802 0xcdc2c545c3812a 0x90420083fb03ca 0x102c1c583f883cb) (w 0x170e04a85c3066f 0x101a2e5c61b04f9 0x172c20581e50712 0x103412085c3032a)))) (q (q (q (w 0x25420083fb0962 0xe14168840683cb 0x12c6258840c8b87 0x79404a82550482) (w 0x12c625880948b97 0x2542efc5e3080d 0x185c337820a8bc7 0xd2c0bc81e101fa)) (q (w 0xb0c1758403046a 0x18e42e785ab07fe 0x76c0ee83130c5a 0x12c412085e30a3a) (w 0x2541b8840107f6 0xcdc2e583fd03ca 0x170c20642eb812a 0x177a19bc2550482))) (q (q (w 0x155a19bc33703b2 0xcdc175434b8482 0xc6204ac09503ca 0x11c03441e583fa) (w 0x16c03341fd803e 0xcde058814085d7 0x1082258c0a90191 0x2cc0a245c3825a)) (q (w 0x177e05a81448b97 0x14d22f1c0e102b1 0x3740ac4535869e 0x50407c81448c77) (w 0x3c00583e08cdf 0xd9a343c005082e 0x7ec2bb468981f2 0x1a2e0fd86288aef))))))) (q (q (q (q (q (q (w 0x4fa343c4170d0d 0xc3417f468d81e6 0x133411a468f81d6 0x1a4e04280ca8d23) (w 0xd52335c66b0681 0x3d214bc571052e 0x7ec11a469581f6 0x19a34bc17503f7)) (q (w 0x49c0ab469980aa 0x1a7607c814e8d37 0x4640a2469f817e 0x1a8e022806c8d43) (w 0x8e411b81f70365 0x9be12c826e8367 0x854352c1910311 0x1aa60f686a78432))) (q (q (w 0xbaa355c1eb0605 0x2c432a42eb8072 0x1a5e2ae86968d5b 0x55a357c0910241) (w 0x1ac61bf83730a7e 0xeb2165c1b70595 0x5d2359c3b900aa 0x52429a46b582fe)) (q (w 0xd5e1ab83448d6f 0xd9235cc0dd0be1 0x85a35dc0f501f6 0x4ca35ec1990326) (w 0x1afe1a285ad01fa 0x1a92360c35f05e9 0x1a9610c8215003a 0x1a5a0bec17d0b6d)))) (q (q (q (w 0x13e410c821502fe 0x1b1619c83628d87 0x133411b81b10c7e 0x98413f86bd02ea) (w 0x193c00e801b09f2 0x1b403581448c9f 0x1b2602380668d8f 0x1b2e02c80530989)) (q (w 0x8da324c649027d 0x1b3611c81f303ee 0x1b3e000800900c1 0x48408e80590d45) (w 0x1b4e0fb81f28da3 0x1a4236ac1490b6d 0x15540b582430c3a 0x14de02885368c3b))) (q (q (w 0x62a162c2c506d1 0xdfc28d418b8322 0x128a36cc1270daf 0xd2236dc37f06e6) (w 0xc242de46dd8c56 0x8bc09d82b28dbf 0x8da370c36306ca 0x1b8415182a506c2)) (q (w 0xa9618482ff05fa 0x103a1b0c179037d 0x442250c4a109f6 0x554196808700a2) (w 0x105c23483bb08b6 0x11a42fb827c88d3 0x39411582d902ee 0xbf40f582ff02c6))))) (q (q (q (q (w 0xe34245417785aa 0x13ee0f582fc88d3 0x114c23b81790381 0x1b8e11782548dc3) (w 0x1b8c15980c30281 0xb3416a8355032e 0x3dc13285fb015e 0x5dc1a285ad0682)) (q (w 0xbfc17e804902c6 0x2c00283f082ef 0xb7404c46e388de 0x80418b409981ae) (w 0x132a372c36906ca 0x10ac002800b001e 0xbfc2fe84ba8dcf 0xd401c84ca8977))) (q (q (w 0x1bae08981448dd3 0x1bb621681790851 0x502377c0fd0279 0xf40d546f1829a) (w 0xd8a379c2390aba 0xe403346778cee 0x1bde06981448deb 0x3dc37746f98092)) (q (w 0x28c04f80d68ddf 0x1bf611281388df7 0x1a963528091007d 0x1a9a37fc3ed05fd) (w 0x16aa380c2dd05be 0x1bec04c470381fa 0x1bec37781328e0b 0x3fe07f82148ddf)))) (q (q (q (w 0x1c1e11c855d0355 0x5441cb47098092 0x1bcc34c470b872a 0x1554175806b03da) (w 0x13d2379c0b30162 0x23c091470d80ba 0x1ba40a884c68e1f 0x1bba263c0c50072)) (q (w 0x1bba388c0350972 0x13d2377c6f3098e 0x1c44377805d05d6 0x1a9412346ef8de6) (w 0x89409a46a58006 0x1bcc38882150d4a 0x1bbc02a8067007a 0x1c4602481448d4b))) (q (q (w 0x1a9637986ef0d4a 0x1bbe37381530c2d 0x1bae35286eb0941 0xb5411b86450a99) (w 0x1ec0a7824105b6 0x1542322c13900ee 0x1bbc10b814d04ea 0x160c3228131044a)) (q (w 0x1916250812301ee 0x15440e681930b69 0x8943778217029a 0x48c07b85830262) (w 0x6c404d41cd8942 0x8dc2a6826d0b6b 0x1dc03d814f0482 0x13e432281cd0272)))))) (q (q (q (q (q (w 0x128409180f70b06 0x128402e806703c6 0xa411c41cd8d4a 0x73410c801d09ea) (w 0x128402e824700ce 0x73637581410d4a 0x1916013801d09e9 0x1bae02e82190972)) (q (w 0x17437580ed01fd 0x1a9425081cd03da 0x2dc2fb809a81ff 0x3dc37e807700f6) (w 0x13d410b801b0246 0x13e403380270c8a 0x1a9425081cd00ba 0x7403340ff81fe))) (q (q (w 0x9fc17041cd80b6 0xea418383a48c8b 0x1bae01d84b88d4b 0x1c4e16682cf07c9) (w 0x1c5620a815507fd 0x15d238bc30906c9 0x6dc16347198052 0x1c6e0238706836f)) (q (w 0x1c7621681510831 0x1c7e37381510d0d 0x6de1b281b706cd 0xa6617682cf0531) (w 0x1c8618a814b06c9 0xa6a391c51d04a9 0xa6e19f80a50332 0xcfe1c282b706ad)))) (q (q (q (w 0x77a1abc0690da1 0x1312392c16b02de 0x68c119472789ea 0x64c2ea4729847e) (w 0x64c1a4472b8426 0x33c0a2472d8426 0x14c07680670e5f 0x1cce0bc826e8e63)) (q (w 0x4fc0a080b10d45 0x10540a884288e6b 0x1ce611185768e6f 0xfb2130c16504c1) (w 0x58c0fe43ed82ca 0x1b0610086c083fb 0x1b2a164c2670591 0x5840d746cb80ba))) (q (q (w 0x17ee00785fa835f 0x14d2273c38309cd 0x131c2504535870a 0x1c3e02f870e898f) (w 0x1cb2336c16d0cd9 0x14542f5472d844e 0x9760b9825c8bd7 0x1ae20d9c5550365)) (q (w 0x5cc30e46b982a2 0x16c61c185b08c3b 0x32239dc38706b1 0x5442f8473d82a6) (w 0x1a5e2aa86968e7f 0x9b23a0c1530959 0xe0c1c0426d89f2 0x193e00c864e8e87))))) (q (q (q (q (w 0x1ab22fdc0830bf5 0xe3435c46ad8012 0x16c61a685b08d73 0x1d0224fc34f093d) (w 0x2f41634741871a 0x17f418d82fe8e8b 0x190600c86408e8f 0x11f23a4c1490e75)) (q (w 0x47a3a5c45902f2 0x3c4091474d81f2 0x14c035474f80a6 0xdfc1be85c08ea3) (w 0x1d4e02980668b83 0x5bc0fb81df04a9 0x9ec17f475582d6 0x1b4404780688eaf))) (q (q (w 0x1d6e08283428eb3 0x14005800f079d 0x1b2c27c475d88e2 0x119a3afc007098a) (w 0x47a3b0c463060e 0x3bc25d476381fe 0x1d9612083688977 0x19822e0c21d0b81)) (q (w 0x11ca3b3c679013a 0x1da6238846f060e 0x14005800f00dd 0x39c2fd476b84c6) (w 0x1dbe00780688edb 0x11523b8c1f90631 0x9523b9c3a503a6 0xf923bac19f04fa)))) (q (q (q (w 0x80414b477785ba 0x1de60f585cc852f 0xaca3bdc1490a69 0x3bc09e425f84be) (w 0x198400f811e827b 0x1db408f42b381de 0x15f23bec01f0116 0x85410c84f90322)) (q (w 0x1b9431383168323 0xfb427d4219836e 0x6c00c81208afb 0x65c0ca83488c4f) (w 0x1dfe01482368dcb 0xc6607780e70631 0x4723c0c057023d 0x2343b647838122))) (q (q (w 0x4823c2c11f0242 0x7941a4478780be 0x52c09f41e58686 0x19ee33d85bc8f13) (w 0x178a3c5c02b0ae9 0x184c1d9478d8292 0xdcc16882df0782 0x9041e383ab06fe)) (q (w 0x1e3e03281ce8c27 0x1e361bf83730f19 0xc1c3c8c7490765 0xeca3c9c377078a) (w 0x1e4c33683c10f1a 0xeac0f583c3071e 0x9041e3823d02ea 0xed41dd823f0136))))))))) (q (q (q (q (q (q (q (q (w 0x184c1db824b0772 0xc143c847938476 0x52435847918682 0x1741d887910766) (w 0x1e4c10982150326 0xeac0ba809b078e 0x8f411f82410772 0xddc30983b70496)) (q (w 0x184e11d83b50776 0x1ac6101805b0d65 0x1ace02980590759 0x4a3c8c6030601) (w 0x11ac007800b000a 0x3c002806a8f27 0x2c00283e68f2b 0x104a3cbc44d001e))) (q (q (w 0xd0a227c44f010e 0xcc22a47998612 0x1e7619684788f37 0x11ea371c00f0dc5) (w 0x8d23cfc421010e 0x1e860f5855d0322 0x1e8e0c981990925 0x1e960c781950925)) (q (w 0x11403681a70e55 0x1de4249830104e6 0x5d40d782010b4e 0x15543d085750f46) (w 0x1e8e0f582350aba 0x14da3d3c0eb0621 0x9941a04537810e 0x125421847a984d2)))) (q (q (q (w 0xe2c24444958aca 0x59c2f54489871a 0xc020b3c16502c6 0xab405b456581de) (w 0x1f42b542ad87da 0x1eae0f882348ad7 0x9f23d6c2d308c1 0xc241b347af8582)) (q (w 0x1ece16c845e8f63 0x118a1f9c08707e5 0x3a418847b5863a 0x3e407e811c81d3) (w 0xc46078867481f3 0x123233ac0330e79 0x53a3dbc321064e 0x4fc0a287b98176))) (q (q (w 0xd3c1a684808f77 0x126e0bc849a8903 0x108a3dec3050e75 0x80418c47bf869e) (w 0xcbc19584188403 0x1f0e09385a88f83 0x1f161ca8127071d 0x170e29f85c30761)) (q (w 0x129629f84a50765 0x14fe1d98153075d 0x1e56041800b0f29 0x1b8a3e3c1290959) (w 0x36c33a46e388de 0xac15486428ceb 0x109c01983968c87 0x11ae1a8846a8f93))))) (q (q (q (q (w 0x1f2e1ef81530995 0x1f361ec81490915 0x482362c2c10d89 0x56c04287cf824a) (w 0xa141a447d18196 0x1cf6054873c850b 0x1f323e9c08d0cc1 0x1e22256c157095a)) (q (w 0xd123eac00b0eda 0xe2c3e347d78626 0x1edc3da84648f8f 0x122c1a7847e8f6b) (w 0x126e197849a8f6f 0xade22882b708a5 0x1a1e34381290eb9 0x1f0422e832d0829))) (q (q (w 0x1400783c88f83 0xc9c23c47d98016 0x56228bc51708ba 0x3c1f747db82a6) (w 0x1e62007c00b000a 0x2e43ca4799851a 0xca419284188173 0x10643ce841e8833)) (q (w 0x118c1a8845e8f3b 0x1f7e1a884848fbb 0x1c23f0c10505fd 0xef23f1c1610352) (w 0x3a3f2c3b1065a 0xadc1ad400f88da 0x1d841ac435b88b2 0x14021acc46708ca)))) (q (q (q (w 0x1f7c24747e78bf6 0xc7c23c44818902 0xc9424647df863a 0x9fa3efc7df08f6) (w 0xc9423b47e98536 0x1dba3f6c4870fd7 0x160058083000a 0xc5c005c1f90469)) (q (w 0x8c04b408386ce 0x191c36985788047 0x1dbe1a683f48da7 0xd5a3ecc3d50fb1) (w 0x11823f7c161034e 0xb823f8c4770656 0x24c36847f3818a 0x14543d047f586ae))) (q (q (w 0xa401f47f783d6 0xe9c01984568ff3 0x1e6e3cd83a48ff7 0x12523b1c05d0ec5) (w 0x9943d14495818a 0x1d7e006875e8f47 0x4fa1b0c24b06c1 0x39c33d47fd808a)) (q (w 0x12660a984988cf7 0x1d32339c16d0ce5 0x7d43aa474d81fa 0x1e4607987908eab) (w 0x1f1a3ffc1550a89 0xcac135415582aa 0x1d7e008875e84d7 0x1b320cac1950ce5)))))) (q (q (q (q (q (w 0x1643a846738052 0x7dc0b786628ea3 0xfc2331c70703e6 0x4c1f784c90a46) (w 0x243394523879e 0x20060b182fc8f8f 0x3e2401c1d306c1 0xcc40148058eae)) (q (w 0x202612084da900f 0x19a405c0ed00d9 0xc1c1e3480d8ea2 0x20461a6848a901f) (w 0xcca409c34d0921 0x74c020833500c6 0x18e01a84b88083 0x1d8c07f80ed0eb2))) (q (q (w 0x1752199c2030ebe 0xcd60f5857b0136 0x176a3acc1eb0461 0x3b43c0429f853e) (w 0x13be02b84ee8f03 0xeb440ac12d0e81 0x8da40bc4cb07de 0x1cc408d4819834e)) (q (w 0x1d1a08dc0ed00a6 0x3bc2df83e50cf6 0x3bc1f185828e63 0x6a40d382e09037) (w 0x3b402b84d2903b 0x46c27b83ee903f 0x10c40a984069043 0xfac18784c8880f)))) (q (q (q (w 0x12ec1ab430f87e2 0x59e398816700de 0xf8e07683e3048d 0x16f425dc35f046d) (w 0x4fc0a283e50056 0x5343ea48238b7e 0x2c40a248258282 0x208e0778822904f)) (q (w 0x1f5641280ad0fa9 0x1aa39ec73d0289 0x20960a0813f01da 0x512235c46b08dd) (w 0x1554363482981da 0x10bc1a884328d8f 0x20b62c487de9057 0x12e2417c05309c5))) (q (q (w 0x24366483189e2 0x209441ac02b1067 0x209241bc5550282 0x243694337866e) (w 0x20e603686488da7 0x1a2215dc0490575 0x138c0d5468981f6 0x1bb4213483b89ee)) (q (w 0x7c426b85648ddb 0x20f60778167027e 0x192241fc05d0429 0x210607782cd1046) (w 0xf0a363c0ed0d8d 0x11d2421c3bf06a2 0x1eaa422c47906a2 0x12a0b3c167107a))))) (q (q (q (q (w 0x12e23d5c0ed0c06 0x20f641b8141004e 0x1e820b3c84102cd 0xdcc298484180ae) (w 0x1642298c0dd06fe 0xbc09285930932 0x19c31380390076 0x9f2423c37300b2)) (q (w 0x1dd411b4849833e 0x14be29782368eeb 0x212e00180010cc5 0x6040ba865f01a1) (w 0x85410b87a903c6 0x1c423805f044a 0x6063aa81f281a3 0x12622c9c4990b25))) (q (q (w 0xec033484d825a 0x85c0f18656909f 0x1736003809b0b9a 0x12e232bc6eb108d) (w 0x195c17086eb8072 0x6c41764851908e 0x4e411b80a50356 0x1484294824f04a6)) (q (w 0x73431382170ad6 0x214416882d300ce 0x211c02f80d10002 0xb3c14d812081a3) (w 0x6140f5826104fe 0x34404985590cd2 0x1f42068c84700be 0x10041ce844d0066)))) (q (q (q (w 0xe8c32b837f06e6 0x211c02f86eb005e 0xa6e1d1852a839b 0x3440e685f70b99) (w 0x344166884700be 0xdcc09285f281a3 0xc6a0e6c02f06fe 0x8dc120824f09c2)) (q (w 0x1fbc2ed807900ee 0x14c06881cd023a 0x3bc1f282ff0bfa 0x34440d41cd85be) (w 0xf9a0e6c1cd05be 0xc6e06886cb0496 0xc4418d882705c1 0x138607781cd07ca))) (q (q (w 0x161a290c1cd05c1 0x734270852109ee 0x73606883e50622 0x16fc18d44e185ae) (w 0xb64269431b80a6 0x161a078c0d101e2 0x138418d80f10b7e 0x143a078c0d1039a)) (q (w 0x13e42b7806d047e 0xc4428a80d100ba 0x1a9a0e6c1eb0606 0x7ac06881cd00ba) (w 0x15ec04d883e839b 0x14540e6816507ca 0x952078c0f103d6 0x3b432441cd899a))))))) (q (q (q (q (q (q (w 0x13862a786008637 0x17fa0e1c1c30461 0x30c041423185be 0x78c31f82c700fa) (w 0x66a041c241046a 0xa5614a84f9804a 0x1712287c2250f51 0x57c109452184b2)) (q (w 0x152c2d5415f82c6 0x9042c5807d0186 0x9042c586250a97 0x9042974559899e) (w 0x8da2acc0f10ab2 0x9f429741c5838a 0x136c26c84cf0ab2 0x1b6c1db44cf8482))) (q (q (w 0x188c15182c68a5f 0x90411b858b0a96 0xa8c332454b81e2 0x9540d687250c7e) (w 0x90426782370a96 0x92c22b42a381e2 0xa427a454b88ca 0x1a9c033823703da)) (q (w 0xaec383455980ba 0x68c1b18587067a 0x136413e85f70362 0x344120823709b6) (w 0x161c01f87528adf 0x19940d482d90b8b 0x15bc12a825d035a 0x133c2ac82370546)))) (q (q (q (w 0x97607880d10482 0x1d4038813906ad 0x8d2267c0d10547 0x206426c84cf0462) (w 0xddc1b985228463 0x14c2548066899f 0x69c36644a985ae 0x34425484cf0a47)) (q (w 0x8ec078825d05ae 0x93c0e442318462 0x19c39385ff09de 0x80c02e85c709c6) (w 0x8d20e4c0d10462 0x72407882318302 0x5a40d686088953 0x92c2978456899f))) (q (q (w 0xa0c3b080408a5f 0x1174232844b0772 0xbc2c880e10a5e 0xdcc02980670062) (w 0x165412e80f106f6 0x53c41b437b8392 0x94414a807900ee 0x63412e80f1049e)) (q (w 0x12a411e823f02ea 0x3441bd8587001a 0x19f214ac1c90b0a 0x20f434e80770ad6) (w 0x7b4151806309a6 0x80c02e875f0d4e 0x3c406881c9052a 0x14c43ec41c984ba))))) (q (q (q (q (w 0x1d4038802f07be 0xfbc26c82df00e6 0x206412e80d10992 0x4c3bd802e852b) (w 0x13241f783c905ae 0x34414a85230476 0xf8a14ac25d01e2 0x34414a8053105e)) (q (w 0x171c2778726852b 0xa54101805d044a 0x14ca14ac1c901a2 0x11641e882b70292) (w 0xf4c3c68466856f 0x8ec0d482b70496 0x165411a86cd005e 0xade2c385910302))) (q (q (w 0x19c01f80d5048d 0x34415b800900a6 0x35614a825d01e2 0x85c0f185f50311) (w 0x17411286a70f52 0x9740e4829501aa 0x1f6a06ac0f101a2 0xb4406a40f1828e)) (q (w 0x7d40b386648393 0xb4c16680d1046a 0x187a0b3c1c901aa 0x17120b3c16702d2) (w 0x59c13e825d8c0e 0x344169824f09b2 0x59e0e4858501aa 0x34418887310b0d)))) (q (q (q (w 0x59c38982550482 0x20da14ac1c901aa 0xdcc14a82b78aa6 0x166401780d106fe) (w 0x9214ac0d505a6 0x96145819b0b76 0xc4600680110b0d 0x8f40ba80250529)) (q (w 0x3540b38255047e 0x7241888585031a 0x79c15b402581a2 0xdcc1698599046a) (w 0x147411e802f06fe 0x3441888585004a 0x1aa2012c1c901aa 0x64c0c4416780ae))) (q (q (w 0x85c06182ed0327 0x904127869d0d3e 0xd40a084d30ab2 0x59c25c8727004e) (w 0x34402e820301aa 0x15620b3c1c9004a 0x62402e8217049a 0x724012816703ba)) (q (w 0xb6c012c0d101aa 0x59e0b0884881ab 0x6ac01585890301 0x8dc3aa8603099e) (w 0x9416e82d5046a 0x34416e825c8393 0x72413e824d804a 0x344188858504aa)))))) (q (q (q (q (q (w 0x1674402425d81aa 0x162409f80ad029e 0xb5416e80ef0a5a 0xd64125835a852b) (w 0x90411d837706e6 0xb5414a8837028e 0x354120802501a2 0xa542b842b784ba)) (q (w 0x5d415b822b050e 0x974120823f047a 0x3541888585004a 0x97601282cf01a2) (w 0x8da15bc1ed0469 0x12e4188c2dd0ff2 0x34401280d504ba 0x20403d813881ab))) (q (q (w 0x5fc26081750242 0x8fc11e824f042e 0x9402e875f01aa 0x19aa06ac25d0406) (w 0x5d40bf82870926 0x57c120823f047a 0x35411287a90bb2 0xe4206ac25d004a)) (q (w 0xb3c01241398a36 0x26c0da858a84bb 0x1dfc39341b5844a 0x12e4129825109de) (w 0x80c02e80d501a2 0x1c9416a866486b3 0x9412e8237035a 0x354128835901aa)))) (q (q (q (w 0x19a1acc02505b6 0xbe4188827f022e 0x65c0c786e50682 0x724126823503be) (w 0x9406882f704a6 0x9441ac825d01aa 0x9601282db01aa 0x147431f85e50105)) (q (w 0x3460b0856c8107 0x5d206ac1a71065 0x8941118471088e 0xf3429883f6822f) (w 0x726012841d0846 0x145404d817b02e9 0x8bc0e7417b83d6 0x8be07283f2839f))) (q (q (w 0x102a126c29706a9 0x12940ad425d8ba2 0xec40a4817c852f 0xdfc2118421079a) (w 0x11f20bec02f004a 0xe4217cc3d70daa 0xdfc09b83a90daa 0x4dc1d34359805e)) (q (w 0x129412e802f06b2 0x19c01f801b02fa 0x1574106802f06fe 0x26c24b82d30c0e) (w 0xa6416980e284bb 0x97403d807f04ce 0xc3c1e740e389b2 0x16da12ec1a307de))))) (q (q (q (q (w 0x99e017837f0f9a 0xc4400d829702f9 0xdcc17083a300ce 0x99a0bec02f06fe) (w 0xe412e4267897e 0x1574033823703da 0x5f610d817d05ba 0x153212ec20d0d2d)) (q (w 0x26c12e817d0c46 0x15820bec4d9043e 0x1fc236839d0d0e 0x38c0be808100f6) (w 0x1a5a071c02f004a 0x38e07181eb0a2a 0xbc1bf826705f1 0x15ea0bec21b05aa))) (q (q (w 0x136c15e809b03d6 0xb340be425d843e 0x5f42fb811682fb 0x170c26c821f04ba) (w 0x38e01280e3005e 0x38a095c12b0dad 0x15841c840e3849e 0x38c12a417d87b2)) (q (w 0x5243b4873a84cf 0x11cc1ea84fb052f 0x8f40ba826304d2 0xddc133823b047e) (w 0x99e071815f005e 0x99c12084db0399 0xf52071c0e302be 0x18220e6c473052e)))) (q (q (q (w 0x38c2c2858d0ac6 0xa5e125845884cf 0x158c12a862904cd 0x38e07185850b1a) (w 0x1d603680750e8d 0x108c09485610751 0x170c28d4267804a 0xbc14cc02506fe)) (q (w 0x124414c83dc85f3 0xe74317802e861f 0x15434043118776 0x1d6037807486b3) (w 0x1a941d487490721 0xd6403a435b86ee 0x158c0bd81cc80eb 0xbc11d823f047a))) (q (q (w 0x15541bb860504aa 0x15dc11b417b81c6 0x5ec071855501a2 0xc44168846c82f7) (w 0x5ee071817b08e2 0x111c1fd82d1102d 0x1c006801105be 0x1b641ea40e381c6)) (q (w 0x38c2b1841708e6 0x95401786130c0a 0x1b3c03340e3804a 0x93c314822c839b) (w 0x1022071c0e302f6 0x16420bdc1370c62 0x9401785c30ac2 0xa5e14b84668623)))))))) (q (q (q (q (q (q (q (w 0xf421bdc5610b29 0xfa1cec3d30496 0x16821e4c0490b96 0x17ac0bf83e50556) (w 0x7ac3bc84930322 0x5b40b58169004a 0x4dc289416d8446 0xd6c1bb817b0e76)) (q (w 0x5f20bdc02f05a6 0x170c0bd817d8532 0x10320bdc02f004a 0x4de01782d3026e) (w 0x5ec09b849d0915 0x170c1ad837f06e6 0x5b4017823b004a 0x38c111860504aa))) (q (q (w 0x38c1118605061e 0xb4c2c940e3805e 0xdea09bc02f06e6 0x4dc012802f0b86) (w 0xbc2e180e30b22 0x1a8c03340e3804a 0x5b62e1815a826f 0xe641bf8373004a)) (q (w 0xbc07182df0372 0x5ee0a4869a81c7 0x5fe249815f0d69 0xa5c2ca86b70b1d) (w 0xb3c16a817f073a 0x1962187c02f06e6 0x4cc03b8071029e 0x1cac3968341061a)))) (q (q (q (w 0x1de41ac815f0bde 0x1ea4187802503d6 0x8ec127823f047a 0xddc3de834080e3) (w 0x178c2ca430f805e 0x5d40a4830f0516 0x16341ce8591052e 0x8fc11e87a900e2)) (q (w 0xdfc1b9823b049e 0x92c2094071805e 0xee211fc025082a 0x146a125c3b70496) (w 0x8fc125830f824e 0xa5c1ce802f06fe 0x1c607180710bb2 0xbfa1adc52b005d))) (q (q (w 0xbc61a285ad05e2 0xf3420e8149067d 0xd6c09281270836 0xcfe017802506ee) (w 0xe6419f85390845 0x94127861305a2 0xb7c16b81b9005e 0x146219fc07101c6)) (q (w 0xd6e040807b0266 0xcfc1bdc4d90ee9 0x94071835b00e2 0x92c0a3869a80e3) (w 0x9042ec87b1047e 0x38c017837f06e6 0xb5c1f2433f80e2 0x9412782f105b6))))) (q (q (q (q (w 0xcfc03880e30612 0x941ad833f06f6 0xbd435f407181c6 0x16c39a82e085e3) (w 0x158c33682870d7a 0xbc41ad866b02be 0x941278241047a 0xa5c0bd823e85e3)) (q (w 0xdcc178817b873a 0x904309802f06fe 0xe543c6841c85e3 0xa6c0938423079a) (w 0x57c2b1866d05b2 0x9041ad8613005e 0x5ec1788025049e 0x184c017837f06e6))) (q (q (w 0x5ee03880e30482 0x8d40f980490a79 0x8fc1258229024e 0xdcc0bd85d904aa) (w 0x1c401780e306fe 0xe642f881c880e3 0xdfc1b982d105be 0x184c03881b9005e)) (q (w 0x59c11b417b8482 0x954038802506b6 0x1d22038c0e302f6 0x1afc3d840e386ee) (w 0x17241b6417b8612 0x9428e83130d7e 0x5241d541c980e2 0xdcc2b08159024e)))) (q (q (q (w 0x147214dc0e106fe 0x1c412884d90c5a 0xbc414c83d885e3 0xbc414c83d485e3) (w 0x14742b1862c8533 0x1124239848b03ba 0x84a14cc0710532 0xa6401742f1831e)) (q (w 0x942e1817c8533 0x5f6017829905c6 0xa640be82670921 0x6d4041417d805e) (w 0x136c11a81eb03c6 0x1c40be824109b2 0x75c2aa85628107 0x78c0e1417d80e2))) (q (q (w 0x7542aa81750136 0x5f60be807103ae 0x9042b187a50329 0x8940af87a900e2) (w 0x197c16781de8387 0x57c03885ef0466 0x8940e187a902fa 0xf6418783c08467)) (q (w 0x941bf848b083a 0x57c30d817484cf 0x1c40ca823303c6 0x70c17b82250f52) (w 0x1bec32242338106 0x1b9418a8133013e 0xac0ef8601032e 0x84411b865f0356)))))) (q (q (q (q (q (w 0xbdc130802500ca 0x1c411982350392 0x8943d4817d02be 0x8da14cc0830386) (w 0x1c9414c82f584da 0x5f40e182330392 0x20c11287a902be 0x110c0ba408380e2)) (q (w 0x944038417d88da 0x72601480668387 0x212c366858700c2 0x1a0c041802503d2) (w 0x16142c6851d0386 0x1652119c08300e2 0x8ce04182330622 0x71214cc29b071d))) (q (q (w 0x71603882330386 0x7260d586cf0391 0x941288237035a 0x99a041c08300e2) (w 0x20c038802f03b2 0xdfc14d81388467 0x8cc0178299024e 0xe543c683cc8273)) (q (w 0x8cc01780250272 0xea431e83c68273 0xbc11981390846 0x75c31b4139804a) (w 0x136c03881d503b2 0x20c12084d9038a 0xc1407140838272 0x1c40cb8341005e)))) (q (q (q (w 0x26c3bc807481c7 0x7ac0d081a90a2a 0x1d604184d90eb2 0xbc2a5812b047d) (w 0x70c03a8297073a 0x1d60e180750496 0x9942c281170681 0xcc4134817102e6)) (q (w 0x1e940f585d48257 0x2d4035413980e2 0x20c0128651028a 0x12f4157805b0282) (w 0x5d4041855500e2 0x78c04185f70aaa 0x3d42b4417183da 0x940b8808100fe))) (q (q (w 0x5c611b823503da 0x5c414b82f90739 0xe7203ac0750386 0x4ac11d856301c6) (w 0x51417d817681c7 0x8d411b82af0556 0x9f409c829701c6 0x4ac01285550bee)) (q (w 0x38e041807505aa 0xe7209cc1950a49 0x8fc1258297061e 0x8dc11a802f0272) (w 0x4ac07181c30bee 0x20c038837f00ea 0x38e02d884e80eb 0x1d603a82d70105))))) (q (q (q (q (w 0x136403887a50669 0x1d4041824109b6 0x1654317854a8257 0x90401282cd02f6) (w 0x164403882530496 0x20c03a82d50256 0x14e41f0412b805e 0x16c11b81a90d62)) (q (w 0x20c120802f004a 0x9b40d9402580ea 0x1c439281b5097a 0x1d412084db09b2) (w 0x8d41d181ed004a 0x90401782cd05b2 0x9609580750106 0x20c2a785490301))) (q (q (w 0x13a2017c0750482 0x8d401780030792 0x1d412080830c8e 0x20c16b812b004a) (w 0x103a017c381004b 0x6410b4071894a 0x85c0c48075803a 0x1a8a041c05d0972)) (q (w 0xa342dd412b80b6 0x5c63d483548273 0x5de1c283870861 0x5ee1a0827305f9) (w 0x60623b832d0839 0x115a0c4c0330ffd 0x10c20cac4270716 0x18d20d0c50d0912)))) (q (q (q (w 0x88c26641b380be 0x12441c58436836b 0x54c31d41c38a0a 0xe7c0438394838b) (w 0x3ac05585fa83ab 0x157a119c141027e 0x11a421b423f896e 0x2c4035417782ee)) (q (w 0x9963b587e68497 0x822102c0250409 0x941054209804a 0x81e01282068417) (w 0x6fa0dec0250379 0x940dd41bf804a 0x70601281c08377 0x16c2133c0250a21))) (q (q (w 0x943a14273804a 0xa6601285e8852f 0x1b8204ac0250129 0x9424f429b804a) (w 0xbe601285b8855f 0x10ca012c025094d 0xc3e120848f070e 0xd141b380fd0dc5)) (q (w 0xb0c0ba83130b5a 0xc46222846f0582 0x8942ec866d0ac5 0xcc6222846f08c6) (w 0xc46189831106c5 0x8a419fc65d0469 0xb3417482550bb2 0xbb2174c30f05a6))))))) (q (q (q (q (q (q (w 0xd5628e87230f5e 0xc460b582290621 0x1c8c1aa86c504f9 0x123c18782e90622) (w 0x11bc2228433070e 0x5960b2880085d3 0x165c18482c102ea 0x15ec1f2430f89b6)) (q (w 0x145417e827d059e 0xe1c214431182ca 0xe1c1e3435588ce 0xe1c216436d8766) (w 0xdc4102437388fa 0x1d2c1c386ec86ef 0xb3c168835506ee 0x89410d831103c2))) (q (q (w 0x10aa188c22b061e 0x10921bbc473070e 0x8221bdc449070e 0xe061b8837f80a2) (w 0xdc410281e10bb9 0xe043b3840e870b 0x1bb41c282ed0733 0x1eea1c2c355070e)) (q (w 0x1d2c1c084230632 0x14741aa821b070a 0xdec13e836d04d2 0x89416782d105a6) (w 0xc34134822b061e 0xc3e188833d0672 0xc3c3d484d90e45 0x11641c38426861f)))) (q (q (q (w 0xc660f0820a8623 0xce6187822904a9 0xc2c19c82e70681 0xc3e174830f0452) (w 0xbb219cc3870909 0xb2603b80a30592 0x1640c6c18d09f1 0x540cd433d80ba)) (q (w 0x6321b6c067003a 0x4cc19e836d0fee 0xb4416682cf0592 0xa2c1a08349061a) (w 0xddc2b1822b03ba 0x63618782e906f6 0x952174c30f0482 0x13643d487230c66))) (q (q (w 0xcf61b88208861f 0xe021b6c19d0379 0x4043b8438182f2 0x712080c5cf050a) (w 0xb7404a4285828e 0x1e741be86b9070b 0xe1e1e18433020e 0x121c08382cf0f39)) (q (w 0x9042ec4387870e 0x18e21cec2cf0a2e 0xe740edc1dd03b6 0x141c09786e30586) (w 0x89409c844508de 0xe1c20f82cf0a2e 0x14740f185ee873b 0x19b4222846f03b2))))) (q (q (q (q (w 0xb3c28b8225073a 0x11e4195839d0662 0x13341264331859e 0x20a126c44508de) (w 0x12f42eb81f9056a 0x854198844508de 0x8941c3841f00ba 0xa6422a439d8a2e)) (q (w 0x176412685730ee6 0x145c112805d073a 0xe1c20f8331090e 0x9dc3e7815a849b) (w 0x10cc1d280e10dba 0xdc4112805d042e 0x107c198848706fa 0x18aa13bc24d070e))) (q (q (w 0xa66070837d06e2 0x214204879b0195 0x38414c81210d5e 0xe941c3841f06fa) (w 0x93419884870866 0xe760a483da8533 0xa24305818704fd 0x1cf43ea8119030f)) (q (w 0xe7424782d504c2 0xdc4237879b038a 0x14c1f88277049a 0xcc424380e100b2) (w 0xe1c20f8299074a 0x10cc126837d070a 0x121a126c24d05b6 0x10cc3ef80e1059e)))) (q (q (q (w 0xf0a070c3a5049a 0x12341be80e10946 0x3861b8824d0866 0x1502126c4990811) (w 0x9de1a483450516 0x121a13fc05d0241 0x1a8406b428985a6 0x38401742998162)) (q (w 0xe1e1c4802e8663 0x71217cc15305f1 0x200c218439d8292 0x132c2df86d2873f) (w 0xf2602e805300b2 0x8221e8c5f909a5 0x9043dd4209843a 0xf5e076866287a7))) (q (q (w 0x1a20dfc1d3037d 0x48408f808f01da 0x2cc16f871a87b3 0x12840228009028a) (w 0x8b42f240b380a6 0xf7616f866287b7 0x82a1f9c2df0941 0x80c1be82dd0dda)) (q (w 0x1c1c0f084a1009e 0xb6410186cf07e6 0x208c0a743f38942 0x80c41944478c96) (w 0x74c0de44498996 0x132c101867288d3 0xfcc02c85890166 0x1624059844888df)))))) (q (q (q (q (q (w 0x952224c3f300b2 0x7d41b1847385ca 0x8d4332854f0eaa 0x53c0d381a30482) (w 0xf2405984cb0406 0x51407385890282 0x112403b83f300b2 0x90427082348893)) (q (w 0x1f24234447d829e 0xb3c2188427072e 0x1f5434f80d707f2 0x304016819d0232) (w 0x51421584490eda 0x164265846f0282 0x702234c0b307e6 0x109c23486ed0f92))) (q (q (w 0x1a7c06b83f90406 0xb40ce81190faa 0x10ac224876d0182 0x132c2378141028a) (w 0x35405983f300b2 0x16426582030b12 0x111a016c3f30166 0x20ca060c3e50cf6)) (q (w 0xac101844985de 0x16405984cb005a 0x90414a446987e6 0x11a421980c1046e) (w 0x132c016802b015a 0x2cc1f980590792 0x1d3405d86ee805b 0x16243258091011a)))) (q (q (q (w 0xb5433140b38b06 0x13c433981b9052b 0x14a4373808d048e 0x2cc101842b0f0a) (w 0xa521e4c02d00ce 0xa5600080030076 0x514076867300d9 0xa54036c8370176)) (q (w 0x80c21280b30792 0xe7a059c02d00ce 0x198c14ac397059a 0x4001803b09e2) (w 0xc4101842500da 0x2cc216802d00ce 0xb341208230873f 0xe7c0a280e7029e))) (q (q (w 0xb4033803b0cc6 0x8c610180030002 0x6c118813b0245 0x8d2118c02d00ce) (w 0xf2612085ab0a9e 0xc411b819d0381 0x1020e0c02d00ce 0x10c424a8435060e)) (q (w 0x66c140828f0522 0x70412782510ac6 0x1db41d983c9086e 0xe5c1fc8231027e) (w 0x7400a84f10dda 0x10ac001803b0072 0x80c1be8375084a 0x2cc01680670062))))) (q (q (q (w 0x132a00ac39f0866 0x4c408f401d8ce6 0x6c441d87aa8083 0x7a4021863f0552) (w 0x53c1208237046a 0x5143a686e70082 0x5441b801d01da 0xb40338203073e)) (q (w 0x162406783d0802b 0x2cc00a80ef0b06 0x128200ac02d00ce 0xb403380150dee) (w 0x10616c8706803b 0xd4263801d0092 0x5425084e300ce 0x27c3734015805a))) (q (q (w 0x192c08f80bb01fa 0x7607785830b12 0x130434e80770045 0x8dc1278241042e) (w 0x189c01f8029107a 0x12e4090801d0372 0x1743b187811062 0x5421480ff0666)) (w 0x3b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073959),(5,16443474133),(7,1080962878159519856),(9,1053922586415644778),(10,5838995519),(14,12281446463),(18,576527830633734206),(23,70376932425790),(27,113809252540462),(32,115462546776202),(49,118209782341771),(52,873790146729820294),(53,873792345753075846),(54,73147908166947557392638086),(55,124804368777350),(56,136351656181817),(57,873793445264703622),(58,118761685377159),(65,8486475169637231820983),(74,11677450286),(75,1035923583082487942),(76,55012618834602977764950150),(77,1026940026482163906),(91,1053937981860438154),(92,1026919682966642856),(96,8966171588591766306955),(104,1026940026482188491),(106,133055269953675),(111,4169243409676329164814),(112,16241320050),(113,14430101639),(116,1139544311555612853),(120,851250702679670831),(122,1089971177462849682),(124,103916131229862),(127,14429921343),(128,76171514204273961841918163),(133,6604465837232668205094),(139,977399330868134008),(141,101167352111251),(149,968380584526274698),(154,16644513974),(155,873796743531151494),(156,1121528812863414441),(158,133603280740522),(170,544997681681326127),(175,14497276099),(178,16376553667),(179,1121521666105139403),(182,9150404786065225793584),(184,9187577558973267247304),(187,16913399937),(189,75264635376620353927921863),(190,1080980472493310064),(191,73450766964290252902662348),(192,1080990366620901488),(193,1040450275608486035),(195,5050891987919620723782104919621766),(196,3800385093794521276433),(197,1035947225669755014),(198,1135044011469316210),(200,8412710711340798935190),(201,1049465170840576134),(202,136353267327054),(208,16644964481),(210,15772385487),(213,1053955576194228362),(215,1026942225639629000),(217,972895730502393991),(218,9335079443522672844994),(219,9335151511563211866284),(221,43985767317574),(222,43985767317518),(223,508950193299922958),(225,16913465473),(226,576522879072960559),(227,112163609231406),(228,8634040110079716974774),(229,13893197974),(230,117659959148683),(231,8154411254464099434638),(234,1035927973007777808),(237,76473745654671270527770818),(242,9298280542513306992820),(249,1089988771796639890),(253,14564368594),(254,116009685147786),(256,1135041811104325811),(258,531473140380483654),(259,531473140380483606),(260,4464643538427194843158),(261,531472590289027094),(268,626472622208523650349258932396),(272,9187505488733838868674),(279,6604479370572142665775),(281,1094500066394497192),(287,8966171568799952748678),(291,100616455241875),(293,873794546454118534),(294,73146432130146144822427665),(302,626472621950179151980741066946),(303,1090000867967975594),(304,16242262243),(306,76473745663674068514472104),(307,563014832325402686),(309,468430992672743503),(310,68916889258322026401718422),(311,4353949574183386660902),(313,68727597850686),(315,616566985757439349450776002744),(318,1121521666105114818),(319,118209849516198),(322,851250705901035567),(324,133052651946096),(329,1117024664621465800),(330,8670433633239166353422),(331,563017031751745598),(332,6752301060729515131019),(333,72544035606954758604668942),(335,8486331036855090684078),(336,9335151509363786055874),(337,9150458859502760444038),(338,1139547611231772898),(342,124806113878154),(343,563014832191529022),(344,129207851638962),(345,133603012305031),(346,1026937277300465858),(347,14765711507),(349,116010826260627),(350,626472622208501129054197973186),(351,139103993299117),(354,1139531665762648237),(355,1080994218401956012),(356,623994626214584623076549796009),(357,1135039063399309484),(372,136905371951218),(373,14429839495),(376,972895731106586825),(378,8412706208291262988438),(379,16309256407),(380,549504033309073455),(391,136905372696792),(392,138552290582606),(395,1117027414004367540),(396,950324398400258070),(397,9335106444226829901962),(408,1089941486756053054),(409,118209782341695),(410,601709891971126385897748627650),(411,873801694085243014),(412,1135035757615726657),(414,581012736281460758),(415,8929278094948869767342),(419,14430126230),(421,139104395919567),(426,138552827453526),(427,7158165463545855164550),(428,133605160050835),(429,16711983286),(432,463918595744325646),(438,111605799575566),(441,138553901195366),(443,16913309825),(445,16913031297),(447,4353827965996116664345),(448,38991658108215576318369817),(450,15502655534),(451,549505682912452670),(460,330792679684432653256593295072257114636313),(462,4722929494949835956253),(465,131953072807985),(470,80273610948632),(484,1139543760994533522),(487,1116972981198831736),(489,14832533682),(491,73148646126795143377215626),(492,7158165463547801419914),(493,9150652531333597339848),(494,8929278091647717097610),(495,783706608773414958),(496,819735405792378934),(497,8486326528305781694598),(498,15705358563),(499,927821796849270862),(500,963869287847886934),(501,1035908187906162790),(502,1859759),(503,1080944184179867760),(504,1089951383434608754),(506,1135006073687965820),(515,131953073193023),(524,126456051982451),(547,8966153548354532245643),(548,117661301301363),(551,8486430115490425069607),(565,133056612311163),(569,132507057750232),(574,4908937406032617797884780712657042),(576,138554707361915),(585,133605160050886),(586,16106528815),(587,9335169527061703000269),(588,576496490189807633),(589,3800470679781707800623),(592,12215238719),(594,16643465271),(597,3800308532600855978026),(598,76171181649373509183799343),(599,136354878636151),(600,770149624362426382),(601,136353804632183),(602,136354878374007),(603,1094481374092542086),(604,14429905038),(605,139104664240317),(606,118211527385238),(609,14832074816),(610,963850593868234838),(611,100065357193279),(613,80273610948672),(614,1139536064882999490),(616,16980238541),(618,136355885244595),(619,136355885326525),(620,1802435),(621,16980418780),(622,117659958960192),(623,1117010367546572857),(624,5132048865247069985325532231336082),(625,13892968598),(626,75264635254966529005436976),(627,563016481593065532),(629,1139547611231617208),(630,133606032556210),(631,118761685704851),(632,80273946034240),(633,78624410157102),(634,7932924192900087103622),(635,11745280139),(637,134156727894231),(638,136351656632384),(639,133055269232704),(640,1139547611231699122),(641,2072786),(643,9335174030109896622264),(644,1117010363989803073),(645,1139547611231748312),(647,16711983319),(652,16711983288),(654,1085492868750647490),(655,12617965715),(656,4464630041924447559750),(659,1058464124026150976),(660,1515701),(666,563012083009683516),(667,299617156619161784526542594073),(669,851250702679785528),(671,11677458456),(673,13557006400),(674,3800308532600855977998),(675,139104060407989),(678,76473708765686722736128212),(679,1103514963975757970),(680,9298280542513307254996),(681,851250702679785520),(682,195),(683,132505916866767),(684,8486493184035741163654),(685,15772303567),(686,1720525),(687,128654807253130),(689,125359158264002),(690,134156727763127),(691,626464157735033522699033706552),(693,16644513965),(698,16309215434),(700,15772303499),(702,134156727804079),(703,2914864813214439653393),(704,118207634554944),(705,133602945056918),(708,16308953258),(709,9335169527061367455961),(715,1139547611231781084),(717,1121530462131003561),(718,134705007009964),(719,963886330949066886),(720,1094485772340486278),(721,133605160050838),(722,16980467917),(723,133605831188693),(724,67624327675960),(725,16980541628),(726,136905573990569),(727,133605831098551),(729,136903627784342),(730,8744783630964809621698),(731,544971293200973880),(733,1121523865061089449),(734,134156727894199),(735,133606434857099),(736,36573806464478319221088278),(737,136351656190009),(739,13892763787),(741,15772041391),(745,544971293200973849),(746,69521204589670402503540930),(748,136903963369680),(749,8486331036855090659496),(751,15772041355),(752,9187564034979104710865),(755,1094473127419191359),(757,9298276039463033012434),(758,544999334170386520),(763,1925325),(766,133605831123122),(768,9335151511563212128460),(769,128657021845651),(771,14765629579),(774,9187564044322335940742),(775,824254399454986286),(776,1053937981860438159),(778,14295613486),(779,810743601982406702),(780,133603012305043),(781,14765662413),(782,16980287676),(784,136905506873549),(785,15906603213),(787,101167351849095),(795,5132066196407620016681475903127746),(799,9335169527061367455956),(800,118211594018951),(801,130305953980587),(802,594281949577737164738304262310),(803,15772385419),(804,1139539360531988618),(805,16308994231),(806,1135043461982617789),(807,5132048863433570611468493053354119),(808,1089975025887764626),(809,1089971177395667090),(810,133053122166930),(813,15772123275),(814,8929278091650200658094),(816,133603012305062),(817,8929278091649797472394),(818,73148646153821141134328012),(819,1139544862318362829),(820,1040450275608289415),(821,76171514204269013838307544),(822,9298280542513911234761),(823,1482922),(824,139104932823221),(825,1089988767366897803),(826,355820107844632593),(827,139104597278893),(828,8966153548904489402536),(829,133605830877365),(831,1094493471136735379),(834,1121521666105098434),(836,139102986346675),(837,1777877),(838,16308994195),(839,136905506963637),(840,1139536064144801986),(841,752135225852944398),(842,1103514961828012178),(844,14429610126),(845,4722659250934311739417),(846,138551150141612),(847,138551150141617),(848,100616723816599),(849,873796744135131270),(853,133605831139506),(854,133053122207883),(856,118207634554904),(857,100615448510488),(860,508942495712141337),(861,76473487377709849090875538),(862,128107534688406),(863,1121530462130905270),(864,134706416558269),(865,1040456872678277270),(867,100617327558790),(868,14161174670),(869,100615448510550),(870,133055269912722),(871,117659959222411),(872,873799495061913738),(873,133056679297163),(879,1139547611231699127),(881,1089970077414260850),(882,136903225057464),(883,98967590600768),(884,96217066496064),(886,1035945575864393792),(887,810743601982406719),(888,16979959978),(889,14429839531),(890,11745280135),(892,116010221985935),(893,833262149740863630),(894,977399329055998120),(895,1099011912761753775),(896,968389380350853254),(897,139104596992181),(898,55919534564749182701256838),(899,128656954998922),(900,1053955574516048010),(901,12214329360),(902,968374534997622918),(903,968374537145409671),(904,14161363091),(905,1974499),(906,963870387493060671),(907,1139547611231781052),(908,133605092352139),(910,126456051843135),(911,819754099772031039),(912,139104932954293),(913,8892357585203820658882),(914,131955691233486),(915,6752183951195412414550),(916,14094540939),(919,97868280291471),(921,35667554911710304667295782),(922,873801693548175494),(923,117659958689855),(924,1026942225639727298),(925,4612235521359776063548),(927,576496490122706969),(928,62126769504303),(930,1080994218401956011),(931,9298276039463032750258),(933,9298194954321929101383),(934,103916131229846),(935,133602945056915),(936,873798944500670602),(938,131955691249870),(939,1099011915244781735),(940,133605428486346),(941,1121523863249158325),(942,1116991675178483832),(943,13087727702),(945,118209782366271),(946,16980476092),(947,8966153548904489427118),(949,124806650757288),(950,1026921332368310440),(951,9297969755651815989363),(952,1135041812513841332),(953,1089984367172657233),(955,15705333935),(956,133605160050823),(957,4612194984015327404061),(958,8412544060559849742471),(959,14765121675),(960,118209849516179),(961,1040432681274720431),(962,8523422683936205406358),(963,968375087236694151),(964,16980025522),(965,133605092581515),(967,936862535504150679),(968,1099011915446075539),(969,1053941280395296874),(970,1026919682631098536),(971,927840490828922958),(972,9335174031211085889705),(973,1089984367172116495),(975,9150620988537844391975),(976,133605965357206),(977,16309362903),(979,139104530219189),(980,16711983320),(982,117659489140822),(984,1139547611231649980),(985,117659489091670),(986,136355683942519),(987,1135039063197180016),(988,138551150149803),(989,16912908466),(991,1135007169910759478),(992,126458199982199),(993,553978492321456153),(994,100059920670736),(995,133055269429387),(996,113253993013263),(997,783706608773414975),(1000,453131393819343980140637315086),(1001,1094501715393568937),(1002,1139536062332600459),(1003,1139547609419653304),(1005,576496490458251311),(1006,1089999767046414422),(1008,1094498966950027442),(1009,1058457524204880006),(1010,126456051982360),(1012,72544072590572630381633702),(1013,1080990362393010288),(1014,1090003066655006832),(1016,1080990368768385136),(1017,1080992568866095151),(1018,8523269561548874596490),(1019,16309215382),(1021,1117005965338992655),(1022,12617703571),(1023,463901001410535438),(1027,4169428079254035619857),(1028,2072805),(1029,873798945037435014),(1030,873798944500596874),(1031,1134973634403524632),(1032,1135039055748030576),(1033,1135043453794582643),(1034,544997681681260569),(1037,8966153548354129412230),(1038,1080990368030638219),(1039,8486470648443270488198),(1040,72542338402951824741023856),(1042,873801694084939910),(1043,11946811531),(1044,12282314899),(1045,133056611442752),(1046,1117019163707392119),(1049,133055269912715),(1050,133055269658763),(1051,1089988770185797766),(1052,76473192040645786390839430),(1054,1089974476198731910),(1056,1094500068206502035),(1057,133056611442712),(1058,1089999768120156262),(1062,4722911454161839267857),(1063,13892763783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576631,get4 s2576631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf404d834909ad 0x7ac1f681a3046a 0x13dc35685a10f46 0x8e37981410002) (w 0x19c1a38049098d 0x109421580230256 0x1284379814501fe 0x5600a8429003a)) (q (w 0x1a7434f80770131 0x8e1688176803b 0xddc0e1837b0d09 0x10e169833e805b) (w 0x6bc114818d05de 0x5dc1bb802d0456 0x9f42fb81c3044a 0xb61bb81c306f6))) (q (q (w 0x10ba04cc6c903e5 0x19ac18740b38672 0x63401682ef06ee 0x9aa095c1c302ee) (w 0x2cc12c812b0502 0xc4416782cd06e6 0x5dc0c683550046 0x178412a40238386)) (q (w 0xb3c2ea85630e46 0x634177866d05a2 0xdec0e1802d0046 0x682011c17706ee) (w 0x1b9a016c0230696 0x155c059c00f071a 0x16b41a2867701fa 0x8c189824306ce)))) (q (q (q (w 0x95426c82b48257 0x8c3d4812b0482 0x8ac0d0402d805a 0x1d741c586e68257) (w 0x90426d827c82ef 0x5840cf82d10342 0x8da016c023005a 0xb4011818d8482)) (q (w 0xf3c1c584ca805b 0x10ac21281748337 0xeca0cfc17d071a 0x11820d7c3c1071a) (w 0x10a20e0c429071a 0x20d405b41c38a12 0x8c601881bc83d3 0xe2c23d843f04f9))) (q (q (w 0x440cd4243885a 0x6f20cdc007001a 0x144207424f8f92 0x14421042518766) (w 0x966128838b078a 0x1992038c5c300e1 0x8c04d826b8482 0x5da140c19b005a)) (q (w 0xa3e040807b00fe 0x103a148c249092d 0xa02154c4210716 0x8c1478291059a) (w 0x9ac01142818d16 0xa04112868b005a 0x8c12480428523 0x1a2c14082250522))))) (q (q (q (q (w 0x36c1d34043859a 0x1a2c3d1822c8503 0x66402182ef05d2 0x11ec1c5842c8333) (w 0xa442a282a88523 0xb4c04a802d0f92 0xb3c17680d906ea 0xbbc17482530332)) (q (w 0x28c04e827f0086 0xba41b480bf02ee 0x8c021854705de 0x9fe129819905da) (w 0x9fc0e186ed0731 0xb3c10d802d0766 0x2fc0bb80a305a6 0x151c17782e906d2))) (q (q (w 0x66417680230086 0x1e7c065427f84a6 0x9fc1c587fb0ece 0x2fc04a81770146) (w 0xbb416782d301b2 0xdd42a383690332 0xba41298023005a 0x90a065c04305de)) (q (w 0x65410d8381059e 0x26c0e182a9005a 0xbbc174819b051e 0xbbc17483c50086) (w 0x7842d741998086 0x1c4c1488179040a 0x86c1b88199059e 0x26c0e1802d032a)))) (q (q (q (w 0xa3c01180cb0582 0x10c17782e90336 0xb4376833c8333 0x22c40d42058716) (w 0x8c07481770b06 0x1c4c102804f04b2 0xb0c10d8199059e 0x32c160809b0386)) (q (w 0xba40cd828f0046 0x904169804305de 0xe3423b40438046 0x92411b408b885a) (w 0x8a4095819f0046 0xcfa065c0430342 0x31406581b10b2e 0x8c124829d044a))) (q (q (w 0x684114812b033e 0x1be404c40cb8086 0x8d40d8859703e6 0xdd40658095046e) (w 0x8a40cf8249044a 0x8c021812b0342 0x109c1c684528197 0x17dc23f40e9805a)) (q (w 0x684114819f071a 0x5de02180cb0256 0x32c0bb85f7085d 0x6840958229033e) (w 0xac37d40438086 0xc5402e81ab0266 0xd0410b82d90dd2 0x10c01681ed0dca)))))) (q (q (q (q (q (w 0x63c0cb81ad0046 0x32c11880988197 0x142c0ce872503a2 0xb40d681df032e) (w 0x8d40d0804304aa 0x25204cc0230482 0xdd40ce8099049e 0x90412a81d1005a)) (q (w 0x90411b80430046 0xcc0de40998046 0xd9c0a680b28197 0x4ae0d080230ce2) (w 0xbd20bbc3150e05 0xe34021846d00ba 0x6840bb81330132 0xafc33241998046))) (q (q (w 0xc240cc8237035a 0xb40bb80b30cee 0x10c12a80230342 0x1b9430d81de8167) (w 0x9540d0802d0166 0x1c1432240b38086 0x28c04f82610056 0x65c37287e307de)) (q (w 0x154032805b031e 0x6b4136817d00ba 0x16b4184802d046e 0x95423681a10046) (w 0x2cc04c838d0086 0xb64043809482ef 0xb54028808b021e 0x1b942dd8125083a)))) (q (q (q (w 0x6b40be8665032e 0x6bc0bb81c1046e 0xdc405985ad0612 0xe340d0802d06ea) (w 0x8c02182550132 0xc4c2d6812a80a3 0x684021802300a2 0x8a028c0230482)) (q (w 0x904187408b8a06 0x26602880230086 0x1c8c0fc82e506c5 0x66c120808b04aa) (w 0x10c0288099051e 0x76c12a40518046 0x10c011844d0872 0x144074802d032a))) (q (q (w 0x144074825505ca 0x8e01182410086 0x128404a402d805e 0x146195802e8087) (w 0x1d6a045c14d0589 0x424063409981fa 0x2ce1be837102b6 0x3a605b86110399)) (q (w 0x10540a080a90165 0xdf41b885528167 0x92413e84e48213 0x116c21d87b10612) (w 0xe1408480b2821f 0x502059c7c106fa 0x2cc21441098152 0x118406e84288167))))) (q (q (q (q (w 0x2cc1be8095059e 0x2ce3e082dd0f82 0xba095c1f100d5 0x714214415b869e) (w 0x51c16e83ff0046 0xabc087846682ef 0x10a406e82d508be 0x2cc38a83ff0046)) (q (w 0x1c52087c2dd02ee 0x1d041c2417785ba 0x43c26f842902ee 0x8c39f83b8821f) (w 0xffc20a842901ba 0x105409383b882ef 0x12407a417d8852 0x6563ee802e831f))) (q (q (w 0x55c0a382410acd 0xbc1a784670852 0x654087845d0506 0x2cc0118737053a) (w 0x65e3118600821f 0x119412083090b2e 0xd3c23382e3021e 0x8c39b8195005e)) (q (w 0x1ecc0be829d0166 0x5de3d6810f82ee 0x6520bec1290b6d 0x2cc0878461059a) (w 0x65601181770e2a 0x1184092879909bd 0x4fa0ccc195021e 0x2cc20a810b8216)))) (q (q (q (w 0xfa40cc853b0e6e 0x1c4c22e87a7010e 0x10540bb83ff059e 0x8c0ca810f08c2) (w 0x42a0bbc4290e6e 0x137c167845d010e 0xb0c169871707fe 0x2cc20a8177029a)) (q (w 0x1cdc0ca810f08c2 0x117c38a815a8217 0x8c05982cd05a6 0x43c230810b08ce) (w 0x1c4c3f0813e8167 0x6d42c5410b81d6 0x6ac0d8863e821f 0x904383823703c6))) (q (q (w 0x656111825c82ef 0x66635e87a10aa1 0x66e0478443066d 0x66c0a5814d001d) (w 0x3f4410419f8112 0x3e0478089001e 0x1fb424382670915 0xccc03680668343)) (q (w 0x2ec21885890342 0x2440478443001e 0xfba007c19b033e 0x48c27b80ed0dea) (w 0x209c1f7400f801e 0x1b6007805300b2 0x11f2047c00f022a 0x66e05f88330346))))))) (q (q (q (q (q (q (w 0x174368803501ae 0x20a4047844305b2 0x3bc007811901ce 0x1d42036c14100da) (w 0x1b400784430162 0x15c02f83ee801f 0x10cc0aa848c80af 0x2d4329406d883e)) (q (w 0x5343dd408f8bbe 0x62606d818882ab 0x3820cfc21d06fd 0x180c38341a1864a) (w 0x68401741ad8012 0x7cc0fa83448343 0xd341e141af8ee2 0x16436341b5878e))) (q (q (w 0x3b40d781fa8383 0x3bc08a80e700ba 0x7360a980148387 0x70c006872902e9) (w 0x17414580ed035e 0x39c28c81e50382 0x9520e1c0ef022a 0x70c1a2820105ce)) (q (w 0x45407380ef03ca 0x5042ce82348387 0x74409d883683a3 0x1dc14683430a9e) (w 0x146402e81c30faa 0x408a80ed01de 0xbe4204413b8382 0x8d20e1c4870866)))) (q (q (q (w 0x7940d782870ac6 0x146440e81870faa 0x46408a80e701da 0x98409d800d0002) (w 0x17406a88330da6 0x11f20c3c1c101de 0x68c0c38299017e 0x1b4c41b86731066)) (q (w 0x39c07680ef00ba 0x4ee09d81c10002 0xe420c3c2290fad 0x4c43e941af8292) (w 0x27c29487948383 0x76e0a8801483a3 0x3b401b84b90791 0x35430741df827e))) (q (q (w 0xdc03384b903f7 0x7ec033420181da 0x7ec16b861083f7 0x5341008763028a) (w 0x157a0efc3fd03be 0x1e2416b82db088e 0x192c2c480bb01de 0x3520efc1df07fa)) (q (w 0x183c02e81fb85de 0xb6c060420187ee 0x162432585bf0176 0xfdc30782010812) (w 0x3b43a687ba8183 0x19c01d8037104a 0xfdc1fd80c10b8e 0x76c1fb83fd03be))))) (q (q (q (q (w 0xb7c2094037839a 0xd22060c03703b6 0xb7c01b41df84fa 0x48c39780368403) (w 0x19c01c83e701da 0x81606080370402 0x31410284f300cd 0x3e40cd4205806e)) (q (w 0xb6406b82d3066e 0x2c42c483330872 0x16402983e709e6 0xdc06280c1040a) (w 0xf9c05886a10402 0x804102805900a6 0x62a01bc0370182 0x2f43b240c1841e))) (q (q (w 0x66e09d81208317 0xbb419d818b0e8d 0xbfc09e80bd0172 0x2e607780770bb6) (w 0x2fc176833b0e8d 0x176c05c80c3029a 0x2e607782ff00ee 0x2943a3835d05d9)) (q (w 0x28e17f80a30262 0x284176835d029d 0x1e5c0518661053e 0xb3c08580b9027e) (w 0x17f428e82ff05a6 0x10e422680ef0e26 0x2ec3fe40a385a2 0x1dac27640b99052)))) (q (q (q (w 0x162405d81d1017b 0x27e07e809f01de 0x1ac03781630b5d 0x2e415685ae827b) (w 0x62e0048829008e 0x47c091809f0c95 0x62e0c5809f81de 0x556077807d02a9)) (q (w 0x59437f8757012d 0x3e603c810501f2 0xedc0e0881508ad 0x25422984270f2e) (w 0x55401b82dd05b6 0x27c02c80f90146 0x111c09e40a381de 0x16407c80a30b12))) (q (q (w 0x27c0aa818b01de 0x4ec42740a38c96 0x16ec3ea872681f3 0x5d411086bd0366) (w 0x6c41b441558406 0x5520b2c245046e 0x16aa0aac0ed0276 0x187409f80e7062e)) (q (w 0xf5a0c5c64b0902 0x55441b800101f2 0x155430e81650316 0x192c09f848108d6) (w 0x1344005860081f3 0x7e4332400b8902 0x3d20aac497046a 0xac32481658d12)))))) (q (q (q (q (q (w 0x8dc30186550317 0x180c0c541b3846a 0x19520c5c235046e 0x7060d681ab0056) (w 0xb4c24082410365 0xe9406d87d08367 0xdbc02e84b90062 0x1a2c239420186f2)) (q (w 0x904135815506c6 0x80433188330346 0xb440d68379012a 0x12040d9882b05a6) (w 0x12e4313855882ab 0xd0c36082350cba 0xa3409c81310d16 0x52c0a686e302aa))) (q (q (w 0xb4c24081b301f2 0xb1a09cc2d1059e 0xb820aac7450de2 0xec01c86630c9e) (w 0xc000805900ce 0x2dc03e80f48347 0x6ce00180010c92 0x19540d986f307b9)) (q (w 0x11ac240816b0346 0x68e00180010272 0x1a442a7853b06d5 0x4a4001837906de) (w 0x11ac0d184cd1056 0x55424684450902 0x68c26681390c6e 0x107c222848108d6)))) (q (q (q (w 0x5bc0f982348253 0x68c26680030252 0x4a6222848108d6 0x6ce00181b30ca9) (w 0x1bcc32a42018902 0x4a610081290006 0x5bc26686230c7d 0x22c3714201888a)) (q (w 0xf6407382010262 0x1334000805f0e1e 0x1114240846b0346 0xc00086630252) (w 0x78c270408b85be 0xc09c8175046a 0x120423581a3099a 0x482045c08b088a))) (q (q (w 0x19a404981850fd2 0x984331805f05c2 0x4a400180010272 0x1204268805f8116) (w 0x5d4005805e8117 0x12040d184cd0116 0x2e09c844508d6 0xac30084d50289)) (q (w 0x90411a82370c0e 0xdbc14280f880bf 0x166a045c139090e 0x3d4371813f0d82) (w 0x13340aa82210e42 0x2b40f4818b048a 0x4a622280090caa 0x11430181cb0471))))) (q (q (q (q (w 0x4a41f88649035a 0x4e4062800b08d6 0x22c03684810116 0x1162198139090e) (w 0x48409d84d50c01 0x181c11b80290df6 0x5140448241046a 0x120435680b10faa)) (q (w 0x11404a813908d6 0x34c364406d86f2 0xde40228095028a 0x1b41f882350092) (w 0x904240400b8016 0x66c08e400b8016 0x1b6004831a808b 0x8d430382210a9d))) (q (q (w 0xd0c360806d06ae 0x2243be80a10692 0x11042358131008a 0x2c1a8814d0f26) (w 0x210a036c4810296 0x78c348408b8ba6 0xde404540a182d6 0x1b4241882b028e)) (q (w 0x1f0a036c00b06a2 0x1b420d882b028e 0xd441df800b06a2 0x164033406d8016) (w 0x1b409f408b8072 0x3e603680f88253 0x198c0d986f30281 0x424080f900da)))) (q (q (q (w 0x55435d41398006 0x4e41688155827e 0x91403680f90006 0x1ff403341398902) (w 0xd4403680d50026 0x55206ac1390016 0x91416881910c06 0xb443fe8154830b)) (q (w 0x3e406a82df030a 0x1204235824500da 0xe8406f847e81ab 0x354018837905a2) (w 0xd4407c841b010e 0x25416d88450016 0x35606a803d06f2 0x1ab409f87090025))) (q (q (w 0x4e406a81ad01bf 0x2c1a8806d01f2 0xb3c117884482ab 0x1f42408695036e) (w 0x2540aa812901ea 0x1b409c80d501be 0xd4407c841b06f2 0x88413b41858016)) (q (w 0x20cc11c81850906 0x1f407b81b70382 0x4c09480f50d2a 0x4e406a80df02aa) (w 0x11042358481048a 0x3e4036800b06a2 0x4fc024816481ab 0x1b424080d5046a)))))))) (q (q (q (q (q (q (q (w 0x2c1a8842f01f2 0x20a405c80b68017 0x16bc1f2806f0122 0x1e52036c00b03fa) (w 0x9ec17f867b04d2 0x192c05d8661011a 0x19ec3dc406f8016 0x2c325806f07ca)) (q (w 0x1bc1f282ff0976 0x47c036864b0056 0x162400582b30cc2 0x1624005406d8016) (w 0x2e605e879480df 0x14c09e802b0319 0x2f6005806f00b2 0x2f400587b90c95))) (q (q (w 0x2c037864b01fa 0x1b6005809f00da 0x45a037c21b040d 0xc2417e40bd843e) (w 0x37e001881e81ab 0xf8a07bc38d0389 0xe341ce40f98006 0x2860b980a0822f)) (q (w 0x19aa094c15f0ba9 0x170401b41398f52 0x29605282c882ab 0x12b2047c009011d) (w 0x57c2b1416582a6 0x54e0a987d082bf 0x5620b9c2270331 0x8406041598046)))) (q (q (q (w 0x961c480248183 0x106a0c2c2250329 0x1e2c2af418b8f7e 0x6460a2800b0de6) (w 0x6561e3869b086d 0x3a43bb868f0f75 0x51409f80bb0016 0x10ba0c8c06d0322)) (q (w 0x12940ca834f02ae 0x51c0c5837906de 0x6460c8806d027e 0x656241834f0921) (w 0xa4a0ccc6ff0015 0x3340d580a702d2 0xb74169823705be 0x534134835f0f2a))) (q (q (w 0x1b409a81990162 0x64409f81450f12 0x19c00b801f000e 0x1c1568500800f) (w 0x64409f814d0016 0x80c03081450162 0x8d2003c06700da 0x11c180801786be)) (q (w 0x4fc0058067000e 0x4ac38340078322 0x1c01e80390aaa 0x1e0a280b10016) (w 0x4fc0a2814d01d1 0x80c0c8806d000e 0x5340a5876a800f 0x64400b813e803f))))) (q (q (q (q (w 0x1c05981eb0602 0x1ca00bc06d0016 0x186308802700ea 0x90408785b5046d) (w 0x1ce349804480db 0x165a053c30b02f5 0xb2066c7b10186 0xb6400540e9802a)) (q (w 0x4ae159881a821f 0x133209ac1790a41 0xc242d6414b850e 0x646177866c82f7) (w 0x5ec3d480fd04c9 0x95207ec7b109d6 0x109421b84c3030a 0x66605781d0830b))) (q (q (w 0x51c16785350861 0x10dc11b883d0476 0x10ac03b87d5012e 0xa4217805d013e) (w 0x20a4374801b0996 0xd4c261419b8972 0x8dc41e81450d3a 0xa400d805d013e)) (q (w 0x132c0cd81a38972 0x66e25c801b1052 0x5dc036872300bd 0x5343b681310482) (w 0x109421584370142 0x4c41398434829b 0x5cc2b14177802a 0x8dc11d84e7086a)))) (q (q (q (w 0x1d40f184cb0052 0xd4c0bb86fd042a 0x6e40a08147029a 0x48c09084f101ce) (w 0x1094215819b048e 0x17404f84330972 0x1d401484ca829b 0x50406186fd04be)) (q (w 0x39c215876d015e 0x1740bb812082e7 0x5d425e818482ef 0x5dc21b85a50142) (w 0x10cc212842b02e6 0x91c0908123013e 0x97a0b9c4b900ba 0xa40d1865b0186))) (q (q (w 0x17404f84b9004e 0x6640a2417782e6 0x5dc265878101da 0x12e421581730036) (w 0x18437e862682e7 0x3b407380770996 0x9c379855f0c22 0x109425c8173029a)) (q (w 0x6741a7854280c3 0xd3c261877e81cf 0x7c42ad414d885e 0x1e820b9c42709e2) (w 0x10b20bbc42b0b02 0x10a400a802300a2 0xb5414a842c80a3 0x5ce0b984290062)))))) (q (q (q (q (q (w 0x5cc0bbc71902ed 0x6160f5864082e7 0x682066c0cd01f9 0x3bc00b40fd8016) (w 0x66e16b81998016 0xf3a078c0f10281 0x5020d0c05b00aa 0x7ac11a84fb09ae)) (q (w 0x9e405e84928347 0x1e2c0d181eb0aba 0xc8c23887a10342 0x2cc19480e1096a) (w 0x4a205ec107065e 0x29c109412985e2 0xcc2053c22102ea 0x118a0bac00b0046))) (q (q (w 0xb74199847906c2 0x1dcc0ba8151083e 0x10cc018803d08aa 0x209c20f875100ce) (w 0x10cc0e181510b96 0xb8c1bc80e1088a 0xd41f8403d828a 0x5541e141a18072)) (q (w 0x13c09d8479091a 0x118c0d0806705ba 0x102420f833301da 0xf421981cd02a2) (w 0x734204403d8512 0x156c005403d807a 0xe94011824c8343 0x66c01741a38866)))) (q (q (q (w 0x3840d18127083e 0x10cc1e18023007a 0x68e011849881c3 0x1ca0d5c4090866) (w 0x107c2468409007a 0x6ac0928127025a 0x102406d80e10f36 0xb6421983c3074a)) (q (w 0x246048824680e7 0xf6039803d02e9 0x1ce15e880f0bd9 0x1d62070c2d7076d) (w 0xed41dd84cd01a2 0xa5a068c3b70446 0xdc06883c7069e 0xf141de831f077e))) (q (q (w 0xdc1c340d1844a 0xf0411283c5063e 0xef4068800b05a2 0x3841db82db076e) (w 0xed4111833481a3 0x38606881b90776 0xed41dd80730079 0x88c10d80e1078a)) (q (w 0x1ce11283bd043e 0xb5403982cd0781 0x38616e853e80e7 0x5d61c4832302b5) (w 0x17c35887a100d9 0xeec1da8073059e 0x8342c141ab844a 0x192c32685650eae))))) (q (q (q (q (w 0xec4139803d01de 0xf040d583c702ea 0x8941e2821f059e 0x3860708073077e) (w 0x89403681eb0d21 0xabc1df41758446 0x8941e2831f00e6 0x5d20d5c0e1077a)) (q (w 0xf1c0bac3bb076a 0xeca0d5c3c10356 0xccc1d841b382a2 0x6e40d582e10366) (w 0x346070807301a2 0xef418f853f005d 0xf1c1c183bf069e 0x3840d5c2d3078a))) (q (q (w 0x8940ba807301a2 0x34616681aa80e7 0x176439181e30251 0x34403983b50776) (w 0x4cc16680a481c3 0x77c18685a300ba 0xa2c33681dd0682 0xeec070815f02d2)) (q (w 0xb440688073076a 0x28439140a5859e 0x1cc1da83bb0482 0xccc29f40a1814a) (w 0xeb2052c1b30762 0xeb2048c0910cd2 0xec402e84f70116 0x34433f80fc81a3)))) (q (q (q (w 0xef401180a505b2 0xec402e84f70122 0x7ac281409180e6 0x1cd43568145003a) (w 0x427b80350162 0xf1c12082b681a3 0xeb41ac803d04ce 0x1f94068807305d6)) (q (w 0xecc048810705ba 0x37a048c3b5014a 0x1d4393803f0306 0x1ffc1de40d18406) (w 0x374001803f0306 0x2841e083b3075e 0x19c06883b10062 0x37e03980910d62))) (q (q (w 0x19c06f80750759 0xf2039c6b100e6 0x15d432a40df8aea 0xecc01180f081c3) (w 0x3c601383b301ba 0x32a070c00901c1 0x6740d383b703a6 0x32e05083c101c2)) (q (w 0xef2070c0a50afd 0x3841db82db0956 0x12e41d880cb0152 0x374039838f01e2) (w 0x2841e08091075e 0x142a039c3b3014a 0x5fa048c0cd0296 0xa9401e40a1847a))))))) (q (q (q (q (q (q (w 0x32e355803c814b 0x376163816907b5 0x4fc10c80fb036d 0x3c6181803c81c3) (w 0x3c207dc24109b1 0x3f60f0825705e6 0x12d2094c4b50059 0x16a20a5c2dd105a)) (q (w 0x10d40a8802f00e2 0x5040a380230842 0x19420a8c14b0b12 0x50400181510116) (w 0x8c0a5802e82bf 0x10840ed8151021e 0xbe0af83cf01da 0x35c05f805f029d))) (q (q (w 0xd427b82d30232 0xb6433781410d5a 0xbe0a28151005e 0xc00b84b70015) (w 0x1f1c331405f8012 0xefc1a783c6817f 0x11641a78450821f 0x1d2c1a784748297)) (q (w 0x113a0a5c14b02f2 0xf20a8c1d50066 0x3ac01e415f83d6 0x5d612d803c81d7) (w 0x5720c1c4b70079 0xbbc07a415d8046 0x6ae184803c81eb 0x7ca0d9c1e70079)))) (q (q (q (w 0x7c401e41b785de 0x70e0f7803c8383 0xf20e2c2fb0079 0x3cc01e40ef81de) (w 0x55e011815681e7 0x153a0e5c2ef09fd 0xbbc2a841d585de 0x77e2d7803c83bb)) (q (w 0xf20f3c5eb0079 0x16fc01e41eb8bce 0x7c62c1803c83df 0xf20f9c2ef0a99) (w 0x186401e42018c42 0x83e2d3803c840b 0xf2109c4930079 0x1b7c01e42198cf2))) (q (q (w 0x88e347803c843f 0x4e2114c2ef0d59 0xbbc360413985de 0x8c6346803c845f) (w 0xf2121c7790079 0xacc01e424589f6 0x9362de803c8493 0xf2127c6610079)) (q (w 0x19ec01e42538aca 0x9663c8803c84af 0xf212dc2ef04bd 0xbbc3da425d89d6) (w 0x98601187da84bf 0xf2132c7570079 0xbbc3e342678fee 0x9b6420803c84d7))))) (q (q (q (q (w 0x5b2139c2ef1079 0x192c01e416d8046 0x8ce119803c84ef 0xf20bfc17f0079) (w 0xbbc369423f847e 0x406177810084f7 0x7a213fc5890079 0xbbc33141e985de)) (q (w 0x54e01181528507 0xf206ac0d50079 0xbbc047410b8216 0x56e011815a811f) (w 0x792051c0a30079 0x2e401e41e585de 0x4f609e803c8173 0xf2036c2ef00d9))) (q (q (w 0xbbc32a409f813e 0x2e177800a850b 0x5920dac2ef0369 0xbbc36641658046) (w 0xa2617b803c850f 0xf20bdc17b0079 0x8c426412b8256 0x5ce0b9803c8047)) (q (w 0xf2053c0a70079 0xbbc0c740cd819a 0x68617781a0831f 0xf20bbc1770079) (w 0x61401e428b8e9e 0x286050803c830b 0xf2048c0910079 0xbbc070403d8afa)))) (q (q (q (w 0x2fe17780be81c3 0xb2147c31d0059 0xca4016429183b6 0xa560af87068527) (w 0x12c0ff81030099 0x1c44380404b842a 0x70c025404d81a6 0x12e02a80f30462)) (q (w 0xca402582dd07d5 0x12e1758291065a 0x132081c70d07c1 0x40c02a806705d6) (w 0xa52025c2eb0096 0x12c16f82d90016 0x741af803c8097 0xd4175815f046a))) (q (q (w 0x5040a280630452 0xb200ec04b0162 0x524207403d864e 0x1841b682868097) (w 0x6c00c803103e2 0x66278839703a6 0x13600a84b10509 0x5cc21780e70379)) (q (w 0xb8c24a8031009a 0xe5c0e986e907f2 0x1374016404d89e2 0xa4c0268015030a) (w 0x6400a840f009a 0x184224827e8033 0x18e16a814c809b 0x3a4194817709b9)))))) (q (q (q (q (q (w 0x9c026840f00c6 0x18e00c84cb0052 0x103c03187ff0859 0xa40138495009a) (w 0x1ba41fc80190996 0x26a00cc03105c6 0x57c2ae84170822 0x12c39d840e809b)) (q (w 0x9041e684230316 0xc140af82350476 0xf842bc83e5048a 0x1574110824302fe) (w 0x32c079815f0822 0x9040f3404b882e 0xa240af820f0096 0xf9415580de8097))) (q (q (w 0x12c026821304f2 0x37412081f28097 0x1004098861505aa 0x185a026c043059e) (w 0x572026c04d0a52 0xb541d180e1028e 0x234022840b025a 0x1e14307853f0faa)) (q (w 0xfe420082cf009a 0x10e16e8043012a 0x512026c18f0e0d 0xb740f481410d3a) (w 0xcda021c2d50086 0x10f4404808b029e 0x20403d871f0dde 0x376016806380fe)))) (q (q (q (w 0x18c287828f08e1 0x9a412288090ede 0x1fc03d808104c6 0x18c0be86e681bf) (w 0x18e040807f00f6 0xfd4031814907a9 0x41c1ad84711012 0x1ec040807f0dce)) (q (w 0xfa419380dc80c7 0x934404876f01be 0x18c20b826304d2 0x18e03f807b0102) (w 0x1ee0dc81fb0145 0x56203fc1cf04a9 0xad403f40818746 0x376031816303c6))) (q (q (w 0x18c0b181b30569 0xb6c0b8812881bf 0xb5c00581b9006e 0x7d40fc81d903ae) (w 0x18c06f8163056a 0x84403280dc81bf 0x1bc03f4065841a 0xb6c01d80210f82)) (q (w 0x13c03280b30b3e 0x28a010c0df03c2 0x6e412a81f7036e 0xee010805d008e) (w 0x18c0d381670545 0xec16d80c10f1e 0x8402c804702c6 0xdc01e81b28077))))) (q (q (q (q (w 0x1b2a01ec19b0372 0xad2032c05d00f6 0x1940318163007a 0x472010c0210076) (w 0x544064403b824a 0x18c266403d818e 0x1be031809a80cb 0x9f203dc0630a39)) (q (w 0x18c150407f80c6 0x30603182208137 0x1c8a063c0630d85 0x18c3c240dd80c6) (w 0x386031879481bf 0x8ca073c06304d9 0x18c0bf40e980c6 0x40e03187d481e7))) (q (q (w 0x742002c0630009 0x18c036410780c6 0x29e03180a680db 0x282048c0630121) (w 0x18c39c40a180c6 0x4a6035828480c7 0x9920a6c00f080d 0x23405680b9020a)) (q (w 0x9dc077824f04fe 0x2e60b182bb0fea 0x5ac0b782dd038d 0x73415d80b9036e) (w 0x8ec3bd83ca8173 0x103413d8235080a 0x5407687f50206 0xfec02180770172)))) (q (q (q (w 0x2b40a2414f839a 0x10c0a7811f0c1e 0x120a7c2dd039a 0x9dc08286a1015a) (w 0x47c3c1808d07be 0x3bc12782050492 0x73405c814f04a6 0x2e6167814c800b)) (q (w 0x1dec05c4005800a 0xf2c11d825b080a 0xa413982370186 0x24c08184b9081a) (w 0x7ac3fa8077015a 0x1e043af80df0242 0x80c02e8763003a 0x1600a81cd000a))) (q (q (w 0x9cc03b82410d39 0x6c1ef80970ab2 0x1e04090812b0972 0x6e402e8763003a) (w 0x24e00281cd006e 0x2b6049826b00cd 0x4642ef826f0809 0xffc0bc837d015a)) (q (w 0x140e684030126 0x19a056c085006e 0x2b430787cb0c4e 0x82429f40ad839a) (w 0x114090840b009e 0xffc0bc837d015a 0x140e684030126 0x167411b40ad806e))))))))) (q (q (q (q (q (q (q (w 0x9fc1f2802b049a 0xf7c13b807703de 0x140e682490432 0x2fc0334077815a) (w 0x3e2056c0370372 0x1de002807700a6 0xf64020c1630081 0x1dc01b81b909ee)) (q (w 0x4c39981de8173 0xdf40fe86cb07d6 0x21402c811b006e 0x46403b85cb07ca) (w 0x1dc41380050172 0x1a8a009c0b90232 0x1dc01b81b90082 0x4c08e80b900b2))) (q (q (w 0x55409a83be8083 0x4b40ae4085806e 0x5404283bd01bf 0xee2042c14701b2) (w 0x1cd40a3808501be 0xb4c01780d9029a 0x2c401a82d901ae 0x1141278041001a)) (q (w 0x24c00280150026 0x2e402c804f00ee 0x4541258144800b 0x22c21d806700a6) (w 0x1407f81cd07fe 0x1b2c12384c4801b 0xffc045800d006a 0x4e00280ff039a)))) (q (q (q (w 0x3401a880b0289 0x7341ff808b0876 0x4a00ac00501fe 0xffc0068015019e) (w 0x3600280ff039a 0x2c4045828b0279 0x560df80368027 0xf3a017c5290009)) (q (w 0x1acc1f5813102aa 0x384033804f00a6 0x4c0698043005e 0x73404580ab0162) (w 0x4e006800501fe 0x45401583d3046d 0x73403385290c1e 0xe4a017c013000a))) (q (q (w 0x53200ac1cd002a 0x5e400ac015059a 0xdc00681cd0806 0x2ec28f80be806b) (w 0x1407f81b9016e 0xbc013860f013e 0xd401b8013039a 0xd6009802f0062)) (q (w 0x10c12380af017d 0x1407f80370372 0xbc013860f013e 0x4e01a8013039a) (w 0x5e403380310029 0xdc00681cd0806 0x140098145022a 0xdc0dc80be801b))))) (q (q (q (q (w 0x9fc033800501fe 0x360068013048e 0x3403382d5017d 0x6e40a280ed022a) (w 0x4c13f80ff006e 0xb64056400d800a 0x3fc0a280ed022a 0x34009827f000a)) (q (w 0x4fc05d8106801b 0x140068113028a 0x8e40278318800b 0x6ec018819d00ce) (w 0x10741be81d306c2 0xb7438e817905a6 0x128400e80b303b6 0x143858037000a))) (q (q (w 0x432006c02d000b 0x15c0634013800a 0x39a00ac46103da 0x9e3f881810fd6) (w 0xca419380150839 0x157a00ac0270012 0xb6c14a400f801e 0x3c20e832f08c2)) (q (w 0x60c0e080f102ea 0x240088003002a 0x56016800f804e 0xc0c182b101e1) (w 0x240e082390022 0xf9416e855e804f 0xc0c1802701e2 0x9e00481c10022)))) (q (q (q (w 0x2042017c0050029 0x9c024802f0a06 0x6943218362806b 0xd40a28241046e) (w 0x9c408801100be 0x9c0d08014806f 0x20402384e2802b 0x14024813f028e)) (q (w 0x5600280150862 0x8d201ac035027d 0x9c0178037045e 0x67414d402f806a) (w 0x1b2411b82d50062 0x8bc0f68461002a 0x4402f802f006e 0x3c0168035004e))) (q (q (w 0x1429b400f800a 0x5600280c88023 0x55a013c00502b1 0x14088402d800a) (w 0xd60028094805f 0x9201bc005055d 0x140b64025800a 0x10e002815a8083)) (q (w 0x32002c0050079 0x15e405087b70302 0xfbc2ae850300c6 0x110c02e805b046a) (w 0x3e133800f02be 0x4201ec321033d 0x3ec0364011863e 0x126193800c808f)))))) (q (q (q (q (q (w 0x69c2e380210471 0x16e005800c80af 0xd2031c1470059 0x12bc006406d85b2) (w 0x2063aa81b680ef 0x32042c04f005d 0xb7401a4093869a 0x28620c805a812b)) (q (w 0x304053816b01e5 0x2ae0558034814f 0x3f2056c25f0019 0x21c24d802f01ca) (w 0x2be190800c805f 0xd205cc7410839 0x12405940bb85a6 0x4e02780128093))) (q (q (w 0x30610381e10a05 0x7141b181b10c01 0x32633a83a8818f 0x64206bc2df0069) (w 0x80405340d9844e 0xbc10540a782be 0x2260448034805f 0xfa01cc0390069)) (q (w 0x31405b403f818a 0x2c60588034816f 0xd2069c0d30069 0x31404b40cf819e) (w 0x37e1148034812f 0x962073c0c50c19 0x31441c40ed818a 0x3ce27b803481e3)))) (q (q (q (w 0x157a074c0e90069 0x31411f40f9818a 0x3f606281ac81f7 0x342045c08b0069) (w 0x7401a40c5818a 0xd60d98234803b 0x132021c043086d 0x136337814501be)) (q (w 0x22609880890089 0x33c070812f0089 0x1da044c0890156 0x2ae00e806d0016) (w 0x66203bc01d00ed 0x1b22067c00d00da 0x22440640d181a6 0x3cc40540898162))) (q (q (w 0x22c04481450276 0xd611e80348113 0x2ec045c19706c5 0x52401340b18482) (w 0x9e20783cd0846 0x2ee03681ab0161 0x13438380d10505 0x13606f801d01ae)) (q (w 0x2c628181c50161 0x62c0a5803d021d 0x1dc00b80b1032a 0x1b406b801d0166) (w 0x1afc074403d8156 0x13c103821b0b5a 0x7840e2803900ce 0x7405987070306))))) (q (q (q (q (w 0x7436780f28073 0x2ec01c87ba809f 0xf9401e804d0446 0x1f0403680d7009e) (w 0x12bc0678039803a 0x25401c8089003a 0x6a405a825a803b 0x50406182ca8073)) (q (w 0xe632380b50072 0xf6098808d0089 0x792026c2c105d9 0x114073809700f2) (w 0x15c40580f8809f 0xfc09b406d803a 0x1f405b4077803a 0x1e607c828501ea))) (q (q (w 0x7401f86990251 0x64218407d811e 0x45c1d5401982a6 0x59409383c70782) (w 0x10dc1a680508113 0x540a3810880a3 0x23c094401581ee 0x23e16d80a0811b)) (q (w 0x2fa04ac0b70281 0x1c34046409781fa 0x1c9a050c2b70c8e 0x17427782cd0072) (w 0x1bc050824100fa 0x1b2201cc5f70406 0x32422c407d807e 0x5140548093086e)))) (q (q (q (w 0xc9c03e850300ee 0x9ec00e808d0166 0xfc03340778072 0x202c0a28751007f) (w 0x7401c827b00ee 0x19d41ca403985ae 0x16c194840f0826 0xe414280a9003a)) (q (w 0x77439285d880b7 0xea203bc2250272 0xb60d1802d035e 0x9e24a8089004d) (w 0x1560048055007d 0xe4005805b0092 0xa40c64049803a 0x12e402a805d09ea))) (q (q (w 0x1dc13a81928053 0x40406c808280ab 0x8942d9821700aa 0x4b4140405580ba) (w 0xa402a802d02a6 0x17425c80610062 0x18c0a1402980e6 0x1ac03484cb0076)) (q (w 0x1fa01dc0491016 0xa3404e807b009a 0x1fcc02281870a0e 0xf600e803d0262) (w 0xf4022c00b0159 0xdc218403d8206 0xde21b81cb085e 0x11841cd80330029))))))) (q (q (q (q (q (q (w 0xdc00683270896 0x14201bc00b092a 0xb3c0278125005a 0x2b201bc01d006e) (w 0xf401b800b0052 0xe402480290076 0x14c01f400b803a 0x74024800b0012)) (q (w 0x2401c808e8013 0x2601c800900da 0x12005c22500e9 0xb5400e82cd092a) (w 0x2400182850152 0x400e807905ae 0x140a002c0090006 0x75428140298102))) (q (q (w 0xa415c824106c6 0xb3424a80188053 0x2c04b80670062 0x164033884f0006) (w 0x3142fb806e8017 0xea200cc067003a 0x204c0da84370046 0x97c014800d069a)) (q (w 0x213c00180010032 0x24002800b00b2 0x1a7404a4003803a 0x1e1c09180470ad6) (w 0x19c00d8001018a 0x2c001804500b2 0x600e8009000a 0x10b41cb88070861)))) (q (q (q (w 0xa9c0a14003884e 0x7c099836501d6 0x2940d5825d02f6 0xedc0938412800b) (w 0x2e35c800e8013 0x40af852704cd 0x99c0728084801f 0x10b419680870196)) (q (w 0x3c00180b28033 0xe00e82cd05aa 0x400e80a70fe5 0xb3c3898018801f) (w 0x3e000801d001e 0x1fc03286230135 0x1fcc0d580910456 0x10c00cc01d0002))) (q (q (w 0x1fc066401b885e 0x40d582410cce 0x10b4376802e803f 0x1374128801b059e) (w 0x109c001800f0166 0x140a007c40f003a 0x10c000801b82be 0x3040214023885e)) (q (w 0x8c0598251043a 0x3c21a84fd0766 0x27a001c003085e 0x407781450ea2) (w 0x407785df001f 0x26413882568047 0x1fcc077813f0f76 0x8c000801d0032))))) (q (q (q (q (w 0xa608587ba8033 0x40778019003e 0x18405784288033 0x8c0cc8019086a) (w 0x62c00640038006 0x1fc00280268033 0xb34001801d0bee 0x125402040058002)) (q (w 0xb34002801d0006 0x6ac120808a800b 0x1400180270002 0x6241de4023803a) (w 0xb400481270f8a 0xc01182cf003e 0x5420e4009803a 0x104c1ca803301b6))) (q (q (w 0x1f0400c4015803a 0x12c00a82cf003e 0x1400180010012 0x3406380068013) (w 0x9040c685030166 0x1e00280010036 0x1c400180bd005a 0x62a00ac01d0012)) (q (w 0x54259800d000e 0x12a003c009000a 0x400380730016 0x722003c01d0006) (w 0x63406e822d02d2 0x401a801b0482 0x240388007005a 0x1600e80050006)))) (q (q (q (w 0x4fc01584d7046d 0x93410f800f028a 0x3bc16682cf07ca 0x982003c001000a) (w 0x3bc09f8147092a 0x14001801d0002 0x3bc00380288007 0xe0018001000a)) (q (w 0x4421a400585ae 0x1e1d9840f085a 0x19a004c2db0005 0x354076802109e2) (w 0x40dc801d0356 0xcb4217804307ca 0x6e4051840f085a 0xc00480050002))) (q (q (w 0x15c42780f08017 0x3b4010800f803a 0xf9400e81ab01aa 0x1ae43db40118002) (w 0x3400ac18b021e 0x15c07d80e30f82 0xb4400e81b90146 0x1400580110002)) (q (w 0x60a005c0030012 0x400b805701c6 0x1c21880b3004a 0x400181b90146) (w 0x24216800b086a 0xc00282d1003a 0x394009800e800f 0x1c4006801700be)))))) (q (q (w 0x28c004800b096a 0x1400080030372 0x1c405c801c801f 0x28c005800f000e) (w 0xb4400080030372 0xb4400a400f8006 0xc0dc80a3003a 0x1400780070002)) (q (w 0x1425a800c800b 0x6e405180090016 0x58c000c0030002 0x60b080008007) (w 0x80030471 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576631 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2160 98),Z4027,(R u65 Z24 65)⟩,⟨(R u82 Z914 82),Z2647,Z4159,(R u82 Z914 82)⟩,⟨(R u82 Z1329 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1781,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1781,Z1781⟩⟩,⟨⟨(R u65 Z129 65),Z2252,Z4048,(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),(R u119 Z2727 119),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3024 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u109 Z1886 109),(R Z3913 u72 72),(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u112 (R u109 Z2358 109) 112),Z4094,(R (R Z378 u16 16) u136 136)⟩,⟨(R u82 Z1119 82),Z2793,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125)⟩,⟨(R (R Z1984 u55 55) u167 167),(R Z3936 u76 76),(R (R Z1984 u55 55) u167 167),(R (R Z1984 u55 55) u167 167)⟩⟩,⟨⟨(R Z562 u76 76),Z2539,Z4120,(R Z562 u76 76)⟩,⟨Z1202,(R u119 Z2855 119),Z1202,Z1202⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3223,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2064,Z3984,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2195 u171 171),Z4031,(R u65 Z28 65)⟩,⟨Z948,Z2682,Z4163,Z948⟩,⟨Z1350,Z2992,Z1350,Z1350⟩,⟨Z1795,(R u63 Z3269 63),Z1795,Z1795⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2261 112),(R Z4068 u96 96),(R u65 Z233 65)⟩,⟨Z1023,Z2736,Z1023,Z1023⟩,⟨Z1401,(R u63 Z3031 63),Z1401,Z1401⟩,⟨(R u109 Z1898 109),(R Z3917 u72 72),(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2369 112),Z4102,(R u65 Z452 65)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2804,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1516,(R (R Z3122 u123 123) u128 128),Z1516,Z1516⟩,⟨Z1997,(R Z3942 u78 78),Z1997,Z1997⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2587 82) 98),Z4142,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1265,(R u119 Z2895 119),Z1265,Z1265⟩,⟨(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u109 Z2097 109),Z3996,(R u109 Z2097 109),(R u109 Z2097 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2211,Z4037,(R u65 Z32 65)⟩,⟨Z961,Z2693,Z4167,Z961⟩,⟨(R Z1367 u155 155),Z2998,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1827 98),(R (R Z3896 u72 72) u78 78),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z300,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4075 u96 96),Z300⟩,⟨(R u93 Z1063 93),Z2745,(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨Z1429,Z3071,Z1429,Z1429⟩,⟨(R u98 Z1937 98),(R Z3923 u76 76),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z522,(R u112 (R u80 Z2476 80) 112),Z4109,Z522⟩,⟨(R u119 Z1168 119),(R u127 (R u119 Z2840 119) 127),(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R u63 Z1560 63),(R u63 Z3135 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2011,(R Z3949 u78 78),Z2011,Z2011⟩⟩,⟨⟨(R u82 Z901 82),(R u119 Z2621 119),Z4150,(R u82 Z901 82)⟩,⟨Z1277,Z2921,Z1277,Z1277⟩,⟨(R u98 Z1740 98),(R u63 Z3233 63),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u109 Z2109 109),Z4012,(R u109 Z2109 109),(R u109 Z2109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2222 u111 111) u123 123),Z4044,(R u65 Z125 65)⟩,⟨Z967,Z2697,Z967,Z967⟩,⟨Z1381,Z3016,Z1381,Z1381⟩,⟨(R u98 Z1839 98),(R Z3906 u72 72),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4080,(R u79 Z343 79)⟩,⟨(R u82 Z1103 82),Z2781,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3111,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z1958,(R Z3929 u76 76),Z1958,Z1958⟩⟩,⟨⟨(R u79 Z555 79),Z2499,Z4113,(R u79 Z555 79)⟩,⟨Z1182,(R u127 (R u119 Z2847 119) 127),Z1182,Z1182⟩,⟨(R (R Z1630 u16 16) u160 160),(R Z3200 u190 190),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩,⟨(R u112 Z2045 112),(R Z3957 u78 78),(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩,⟨⟨(R u82 Z907 82),(R u119 Z2632 119),Z4155,(R u82 Z907 82)⟩,⟨(R u82 Z1319 82),Z2946,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1763,(R u63 Z3240 63),Z1763,Z1763⟩,⟨(R u98 Z2151 98),(R Z4019 u96 96),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2170,Z4028,(R u65 Z25 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2652,Z4160,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1331 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1789,(R u63 Z3265 63),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z130 65),(R u112 Z2254 112),Z4049,(R u65 Z130 65)⟩,⟨(R u82 Z1007 82),(R u119 Z2729 119),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3025 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u109 Z1887 109),(R Z3914 u72 72),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨(R u65 Z441 65),(R u109 Z2361 109),Z4096,(R u65 Z441 65)⟩,⟨(R u82 Z1120 82),Z2794,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u93 (R Z1498 u77 77) 93) u125 125),(R (R Z3119 u123 123) u128 128),(R (R u93 (R Z1498 u77 77) 93) u125 125),(R (R u93 (R Z1498 u77 77) 93) u125 125)⟩,⟨Z1985,(R Z3937 u76 76),Z1985,Z1985⟩⟩,⟨⟨Z585,(R u98 (R u82 Z2577 82) 98),Z4121,Z585⟩,⟨(R (R Z1229 u72 72) u96 96),Z2859,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3224 u125 125) u128 128),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u109 Z2091 109),(R Z3988 u96 96),(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2196 u171 171),Z4032,(R u65 Z29 65)⟩,⟨Z951,Z2690,Z4164,Z951⟩,⟨(R Z1363 u155 155),Z2994,(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1796,(R u63 Z3271 63),Z1796,Z1796⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2266 112),(R Z4072 u96 96),(R u65 Z239 65)⟩,⟨(R u93 Z1051 93),(R u119 Z2738 119),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1404,(R u63 Z3035 63),Z1404,Z1404⟩,⟨Z1901,(R (R Z3918 u76 76) u78 78),Z1901,Z1901⟩⟩,⟨⟨(R Z455 u77 77),(R u63 Z2399 63),Z4103,(R Z455 u77 77)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2805,(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R u93 Z1533 93),(R Z3123 u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u119 Z2000 119),(R Z3943 u78 78),(R u119 Z2000 119),(R u119 Z2000 119)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R (R Z2615 u55 55) u179 179),Z4144,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u93 Z1268 93),Z2897,(R u93 Z1268 93),(R u93 Z1268 93)⟩,⟨(R u98 Z1736 98),(R Z3228 u125 125),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u109 Z2102 109),Z4006,(R u109 Z2102 109),(R u109 Z2102 109)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z2217 u111 111) u123 123),Z4038,(R (R u65 Z34 65) u66 66)⟩,⟨Z963,Z2694,Z963,Z963⟩,⟨Z1369,Z3003,Z1369,Z1369⟩,⟨(R u98 Z1828 98),(R Z3900 u72 72),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z310,(R (R u109 (R Z2324 u77 77) 109) u111 111),(R Z4076 u96 96),Z310⟩,⟨(R u93 Z1064 93),(R Z2751 u125 125),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z3092 u188 188),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u98 Z1942 98),(R (R Z3925 u76 76) u96 96),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u112 (R u80 Z2479 80) 112),Z4110,(R u79 Z550 79)⟩,⟨(R u119 Z1171 119),(R u127 (R u119 Z2841 119) 127),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u63 Z1562 63),Z3177,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2021,(R Z3950 u78 78),Z2021,Z2021⟩⟩,⟨⟨(R u82 Z902 82),Z2623,Z4152,(R u82 Z902 82)⟩,⟨(R u93 Z1280 93),Z2932,(R u93 Z1280 93),(R u93 Z1280 93)⟩,⟨(R u98 Z1742 98),(R u63 Z3235 63),(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨Z2114,Z4014,Z2114,Z2114⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2223,Z4045,(R u65 Z126 65)⟩,⟨Z969,Z2699,Z969,Z969⟩,⟨(R Z1388 u95 95),Z3017,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1850,(R Z3907 u72 72),Z1850,Z1850⟩⟩,⟨⟨(R u79 Z344 79),Z2329,Z4082,(R u79 Z344 79)⟩,⟨(R u82 Z1107 82),Z2782,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u93 Z1478 93),Z3112,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z1979 u55 55) u167 167),(R Z3933 u76 76),(R (R Z1979 u55 55) u167 167),(R (R Z1979 u55 55) u167 167)⟩⟩,⟨⟨(R u79 Z556 79),Z2525,Z4117,(R u79 Z556 79)⟩,⟨Z1190,(R u127 (R u119 Z2849 119) 127),Z1190,Z1190⟩,⟨(R (R Z1631 u16 16) u160 160),(R Z3201 u190 190),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩,⟨(R u112 Z2051 112),(R Z3958 u78 78),(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩,⟨⟨(R u82 Z909 82),(R u119 Z2633 119),Z4156,(R u82 Z909 82)⟩,⟨(R u82 Z1323 82),Z2948,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1777,(R u63 Z3242 63),Z1777,Z1777⟩,⟨(R u98 Z2154 98),Z4021,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2191 u171 171),Z4029,(R u65 Z26 65)⟩,⟨Z917,Z2678,Z4161,Z917⟩,⟨(R u82 Z1332 82),Z2965,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1792,(R u63 Z3266 63),Z1792,Z1792⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u112 Z2255 112),(R Z4066 u96 96),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z1011 82),(R u119 Z2730 119),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,(R u63 Z3029 63),Z1394,Z1394⟩,⟨(R u109 Z1892 109),(R Z3915 u72 72),(R u109 Z1892 109),(R u109 Z1892 109)⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z2363 109),Z4098,(R u65 Z446 65)⟩,⟨Z1129,Z2799,Z1129,Z1129⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u119 Z1987 119),(R Z3938 u76 76),(R u119 Z1987 119),(R u119 Z1987 119)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R u98 (R u82 Z2583 82) 98),Z4122,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1235,(R u119 Z2888 119),Z1235,Z1235⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3225 u125 125) u128 128),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2093,Z3992,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2200,Z4033,(R u65 Z30 65)⟩,⟨Z952,Z2691,Z4165,Z952⟩,⟨(R Z1364 u155 155),Z2995,(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1798,(R u63 Z3273 63),Z1798,Z1798⟩⟩,⟨⟨(R Z244 u77 77),(R Z2273 u76 76),(R Z4073 u96 96),(R Z244 u77 77)⟩,⟨(R u93 Z1057 93),(R u119 Z2739 119),(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨Z1413,(R u63 Z3036 63),Z1413,Z1413⟩,⟨(R u98 Z1932 98),(R Z3921 u76 76),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u112 Z2472 112),Z4107,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u119 Z1159 119),(R u127 (R u119 Z2834 119) 127),(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R u93 Z1535 93),(R u63 Z3125 63),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u119 Z2003 119),(R Z3944 u78 78),(R u119 Z2003 119),(R u119 Z2003 119)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R (R Z2619 u55 55) u179 179),Z4146,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u93 Z1273 93),(R Z2911 u128 128),(R u93 Z1273 93),(R u93 Z1273 93)⟩,⟨(R u98 Z1737 98),(R Z3229 u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩,⟨(R u109 Z2103 109),Z4008,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2219 u111 111) u123 123),Z4039,(R u65 Z115 65)⟩,⟨Z964,Z2695,Z964,Z964⟩,⟨Z1370,Z3004,Z1370,Z1370⟩,⟨(R u98 Z1836 98),(R Z3901 u72 72),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),(R Z4077 u96 96),(R u79 Z340 79)⟩,⟨(R u93 Z1069 93),Z2753,(R u93 Z1069 93),(R u93 Z1069 93)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z3093 u188 188),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u98 Z1943 98),(R Z3927 u76 76),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u79 Z551 79),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4111,(R u79 Z551 79)⟩,⟨(R u119 Z1174 119),(R u127 (R u119 Z2843 119) 127),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u63 Z1571 63),(R Z3198 u190 190),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u112 Z2039 112),(R Z3954 u78 78),(R u112 Z2039 112),(R u112 Z2039 112)⟩⟩,⟨⟨(R u82 Z903 82),(R u119 Z2626 119),Z4153,(R u82 Z903 82)⟩,⟨Z1285,(R Z2933 u185 185),Z1285,Z1285⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3236 63),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨(R u98 Z2145 98),Z4016,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2233,Z4046,(R u65 Z127 65)⟩,⟨(R u82 Z997 82),Z2700,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3019 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1852,(R Z3911 u72 72),Z1852,Z1852⟩⟩,⟨⟨(R u79 Z346 79),(R u112 (R u109 Z2356 109) 112),Z4090,(R u79 Z346 79)⟩,⟨(R u82 Z1109 82),Z2787,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z3113,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,⟨(R (R Z1982 u55 55) u167 167),(R Z3934 u76 76),(R (R Z1982 u55 55) u167 167),(R (R Z1982 u55 55) u167 167)⟩⟩,⟨⟨(R u79 Z557 79),Z2537,Z4118,(R u79 Z557 79)⟩,⟨Z1191,(R u127 (R u119 Z2850 119) 127),Z1191,Z1191⟩,⟨(R (R Z1632 u16 16) u160 160),Z3221,(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩,⟨(R u112 Z2054 112),(R Z3959 u78 78),(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩,⟨⟨(R u82 Z910 82),(R u119 Z2639 119),Z4157,(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1778,(R u63 Z3243 63),Z1778,Z1778⟩,⟨(R u98 Z2157 98),Z4022,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2193 u171 171),Z4030,(R u65 Z27 65)⟩,⟨Z935,Z2681,Z4162,Z935⟩,⟨Z1341,Z2966,Z1341,Z1341⟩,⟨Z1794,(R u63 Z3268 63),Z1794,Z1794⟩⟩,⟨⟨(R u65 Z232 65),Z2257,(R Z4067 u96 96),(R u65 Z232 65)⟩,⟨Z1021,Z2733,Z1021,Z1021⟩,⟨Z1400,(R u63 Z3030 63),Z1400,Z1400⟩,⟨(R u109 Z1893 109),(R Z3916 u72 72),(R u109 Z1893 109),(R u109 Z1893 109)⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2367 112),Z4100,(R u65 Z447 65)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2802,(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1500,(R Z3121 u123 123),Z1500,Z1500⟩,⟨(R u119 Z1996 119),(R Z3939 u76 76),(R u119 Z1996 119),(R u119 Z1996 119)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 (R u82 Z2586 82) 98),Z4123,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u93 Z1262 93),(R u119 Z2891 119),(R u93 Z1262 93),(R u93 Z1262 93)⟩,⟨(R u98 Z1732 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1732 98),(R u98 Z1732 98)⟩,⟨(R u109 Z2096 109),Z3994,(R u109 Z2096 109),(R u109 Z2096 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2205,(R Z4035 u96 96),(R u65 Z31 65)⟩,⟨Z960,Z2692,Z4166,Z960⟩,⟨(R Z1366 u155 155),Z2997,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1826 98),(R (R Z3895 u72 72) u76 76),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u109 Z2307 109),(R Z4074 u96 96),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u93 Z1058 93),(R u119 Z2742 119),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1424,(R u63 Z3037 63),Z1424,Z1424⟩,⟨(R u98 Z1936 98),(R Z3922 u76 76),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z512,(R u112 (R u80 Z2474 80) 112),Z4108,Z512⟩,⟨Z1167,(R u127 (R u119 Z2837 119) 127),Z1167,Z1167⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 Z3126 63),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2006 u111 111),(R Z3948 u78 78),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z2620 u55 55) u179 179),Z4148,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u93 Z1274 93),Z2912,(R u93 Z1274 93),(R u93 Z1274 93)⟩,⟨(R u98 Z1739 98),(R u63 Z3232 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2106,Z4010,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2221 u111 111) u123 123),Z4043,(R u65 Z116 65)⟩,⟨Z966,Z2696,Z966,Z966⟩,⟨Z1375,Z3015,Z1375,Z1375⟩,⟨(R u98 Z1837 98),(R (R Z3903 u72 72) u96 96),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),(R Z4078 u96 96),(R u79 Z341 79)⟩,⟨Z1072,Z2755,Z1072,Z1072⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z3096 u188 188),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u98 Z1948 98),(R Z3928 u76 76),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z554,Z2488,Z4112,Z554⟩,⟨(R Z1176 u95 95),(R u127 (R u119 Z2846 119) 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1629 u16 16) u160 160),(R Z3199 u190 190),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩,⟨(R u112 Z2042 112),(R Z3955 u78 78),(R u112 Z2042 112),(R u112 Z2042 112)⟩⟩,⟨⟨(R u82 Z906 82),Z2630,Z4154,(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),(R Z2934 u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1746,(R u63 Z3239 63),Z1746,Z1746⟩,⟨(R u98 Z2148 98),Z4017,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u112 Z2250 112),Z4047,(R u65 Z128 65)⟩,⟨(R u82 Z998 82),(R (R Z2721 u55 55) u181 181),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3023 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u109 Z1880 109),(R Z3912 u72 72),(R u109 Z1880 109),(R u109 Z1880 109)⟩⟩,⟨⟨(R Z349 u72 72),(R u112 (R u109 Z2357 109) 112),Z4092,(R Z349 u72 72)⟩,⟨(R u82 Z1113 82),Z2788,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),Z3117,(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125)⟩,⟨(R (R Z1983 u55 55) u167 167),(R Z3935 u76 76),(R (R Z1983 u55 55) u167 167),(R (R Z1983 u55 55) u167 167)⟩⟩,⟨⟨Z558,Z2538,Z4119,Z558⟩,⟨Z1192,(R u127 (R u119 Z2852 119) 127),Z1192,Z1192⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3222,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2060 u72 72),Z3982,(R Z2060 u72 72),(R Z2060 u72 72)⟩⟩,⟨⟨(R u82 Z912 82),(R Z2644 u123 123),Z4158,(R u82 Z912 82)⟩,⟨(R u82 Z1328 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1780,(R u63 Z3246 63),Z1780,Z1780⟩,⟨(R u98 Z2158 98),Z4023,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
