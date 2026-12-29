import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16241328242) (lf 548871) (lf 548871)) (lf 106115288719541) (lf 12987084341976316444752) (lf 3252619)) (node (lf 188435) (lf 927851487757353094) (lf 139104396091627) (lf 1278019)) (node (lf 1482925) (lf 44535523155985) (lf 139104597410012) (lf 12214362166)) (node (lf 96218677297294) (lf 103366625961301253300994070) (lf 3293509) (lf 2064451))) (node (node (lf 4764852231) (lf 2588730) (lf 1876195) (lf 83572547584016)) (node (lf 100615582834835) (lf 15638077641) (lf 13577380161132188794928) (lf 12214255651)) (node (lf 100617059360903) (lf 132506252353743) (lf 3326211) (lf 13087752250)) (node (lf 132504104607917) (lf 66526963769369) (lf 3539287) (lf 1876054))) (node (node (lf 900812294652502150) (lf 811075) (lf 15504007335) (lf 128652524994576)) (node (lf 1581213) (lf 8634004080183119200394) (lf 1666395090623021106) (lf 15033720928)) (node (lf 1342104577880973346) (lf 63228026216531) (lf 3309861) (lf 12885606464)) (node (lf 133603213615283) (lf 1810525) (lf 3309923) (lf 15033213024))) (node (node (lf 13892722831) (lf 1026937276964864194) (lf 59930564976683) (lf 119856968712216)) (node (lf 1335331) (lf 44535523139655) (lf 1103514964915290292) (lf 11677491246)) (node (lf 15906218155) (lf 14564368595) (lf 3424567) (lf 14631329882)) (node (lf 11437260579116744491030) (lf 139103053652125) (lf 3342701) (lf 983141)))) (node (node (node (lf 1204359) (lf 106115288703129) (lf 1859683) (lf 3473785)) (node (lf 12013723795) (lf 5436416071) (lf 139104127639725) (lf 14631010394)) (node (lf 1368103) (lf 62127843434513) (lf 210015311609918) (lf 119858981978166)) (node (lf 62125695688721) (lf 12617996332616565440534) (lf 3162443) (lf 123159127523406))) (node (node (lf 9597689991) (lf 4228341815) (lf 1892455) (lf 95667175669776)) (node (lf 12282159239) (lf 1663051) (lf 132506789224625) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 3482023) (lf 123157785346106)) (node (lf 132503030800529) (lf 123159866671256) (lf 3440987) (lf 16241279062))) (node (node (lf 1171471) (lf 1859779) (lf 66528037642343) (lf 16912613392)) (node (lf 1843353) (lf 6241755211) (lf 16309313747) (lf 15704809578)) (node (lf 102815948431499) (lf 120410819158163) (lf 3162411) (lf 15369502784)) (node (lf 6863008549520194945170) (lf 123709890978005) (lf 3424615) (lf 131956428636256))) (node (node (lf 113811198697611) (lf 56630687899719) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 811043) (lf 12322848423038629232654) (lf 16242229430) (lf 119858445107246)) (node (lf 26941189316623) (lf 14832836821) (lf 3244349) (lf 1597541)) (node (lf 12416639143) (lf 6510338135) (lf 3457393) (lf 128658296356966)))) (node (node (node (lf 1335435) (lf 1531963) (lf 133606435250403) (lf 3416479)) (node (lf 99516071190675) (lf 7047094345) (lf 9298226494919463764140) (lf 15436316774)) (node (lf 56628540137479) (lf 62128917192721) (lf 8657969249) (lf 126456051843126)) (node (lf 132503030849709) (lf 66526963769431) (lf 3457359) (lf 128656685744206))) (node (node (lf 11208351879) (lf 1581121) (lf 1612345848116297766) (lf 13087408144)) (node (lf 12416393365) (lf 12175328519691929477186) (lf 132506722107568) (lf 1597603)) (node (lf 11342766217) (lf 8855378520966094717072) (lf 3293449) (lf 128655343566906)) (node (lf 8855301943827363070096) (lf 6241869907) (lf 3375457) (lf 14630559834))) (node (node (lf 1216014781417381894) (lf 1679555) (lf 13282160193960349040712) (lf 95667712540696)) (node (lf 10537345169) (lf 7315628109) (lf 66528306159701) (lf 16241680498)) (node (lf 129204361715851) (lf 1089987672217763986) (lf 3457327) (lf 133053792796736)) (node (lf 12148170901) (lf 121510733455517) (lf 3211625) (lf 15435874405))) (node (node (lf 13892968591) (lf 56630687883271) (lf 129758144512202) (lf 10201530392)) (node (lf 1859747) (lf 113813078204559) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 11142112669538808283150) (lf 9003002018649834406036) (lf 3440961) (lf 15704342595)) (node (lf 12282290327) (lf 6376054863) (lf 3359091) (lf 16913317990)))) (node (node (node (lf 873787397950750854) (lf 12550815914) (lf 827491) (lf 3441023)) (node (lf 47832447000599) (lf 14564270279) (lf 62129722695729) (lf 1278072)) (node (lf 100617059377319) (lf 114912858316945) (lf 3187075) (lf 12214796342)) (node (lf 106114751783057) (lf 66526963769429) (lf 3408215) (lf 16913121358))) (node (node (lf 13356032135) (lf 12953518256) (lf 15638257863) (lf 123154966773776)) (node (lf 1237135) (lf 120410416439435) (lf 64329148424243) (lf 1335382)) (node (lf 15637881001) (lf 1728595) (lf 3178789) (lf 16912957498)) (node (lf 11289668611578869858322) (lf 14765744338) (lf 3490145) (lf 131956025983066))) (node (node (lf 9731956871) (lf 1876169) (lf 132506789159081) (lf 10201096216)) (node (lf 15101075613) (lf 14832771277) (lf 139104664576181) (lf 2064547)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3309875) (lf 13826023502)) (node (lf 31339772698647) (lf 139103322218709) (lf 3441003) (lf 16107044965))) (node (node (lf 10035389090457605750792) (lf 127007486189767) (lf 1941613) (lf 11678220334)) (node (lf 1482915) (lf 114363102445710) (lf 139104597410012) (lf 11677925422)) (node (lf 96218744414351) (lf 48934106488855) (lf 3547567) (lf 16241279043)) (node (lf 66524816023607) (lf 12986944728738600517712) (lf 3178869) (lf 16913350762))))) (node (node (node (node (node (lf 548883) (lf 16913416306) (lf 548883) (lf 548883)) (lf 101717107974297) (lf 15101305049) (lf 3375481)) (node (lf 3422740499) (lf 8486430125394151096454) (lf 132507057873101) (lf 1597596)) (node (lf 1876141) (lf 53331750412361) (lf 1056863) (lf 13087719478)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3342661) (lf 2064579))) (node (node (lf 2617434119) (lf 4362592315) (lf 1908965) (lf 10470162448)) (node (lf 10268893319) (lf 15638143177) (lf 13577380161131920359472) (lf 12215148598)) (node (lf 127005875364007) (lf 123709085573265) (lf 3350935) (lf 113262180548666)) (node (lf 132503030833297) (lf 103972048106303450790821912) (lf 3211609) (lf 15435874390))) (node (node (lf 11476787339) (lf 1630403) (lf 15503777959) (lf 131951059927056)) (node (lf 1843357) (lf 8634058123378647646346) (lf 16443662563) (lf 1335397)) (node (lf 102816082665643) (lf 50033618214931) (lf 3326245) (lf 119859653066816)) (node (lf 102816619585683) (lf 53332555817045) (lf 3342691) (lf 15369764960))) (node (node (lf 113811198713999) (lf 1630279) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 319523) (lf 12322848423588720623686) (lf 1990887) (lf 13087653934)) (node (lf 15906250925) (lf 14832804051) (lf 3506487) (lf 15033172035)) (node (lf 101717107957927) (lf 8265136760400524181660) (lf 3285391) (lf 1876088)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 63229100089443) (lf 3506553)) (node (lf 14161207443) (lf 5973286983) (lf 139104396091597) (lf 15033663584)) (node (lf 30239724199943) (lf 62128917192781) (lf 8658034801) (lf 123157516910646)) (node (lf 62126769446929) (lf 53332287348821) (lf 3359055) (lf 13825253454))) (node (node (lf 11208302727) (lf 4228341807) (lf 57731273252903) (lf 100065222246416)) (node (lf 819738705199775878) (lf 50033081294923) (lf 132506990739664) (lf 12886237248)) (node (lf 8486322021408760414342) (lf 132506252353737) (lf 3514795) (lf 12483076154)) (node (lf 7084346957107568115856) (lf 119311240331416) (lf 3490139) (lf 983126))) (node (node (lf 43431850270727) (lf 696397) (lf 62129454243913) (lf 10470227992)) (node (lf 1581201) (lf 7315497035) (lf 16309182643) (lf 16107044899)) (node (lf 129205167038635) (lf 133605361344659) (lf 3359023) (lf 126456722931776)) (node (lf 8929043885775664726162) (lf 123709890977997) (lf 3457383) (lf 133055940280416))) (node (node (lf 11745222791) (lf 56630687948871) (lf 130307900334283) (lf 128653061865496)) (node (lf 1368227) (lf 114912858300615) (lf 66528306077785) (lf 123156980039726)) (node (lf 11142112670088899674150) (lf 16443449557) (lf 3162431) (lf 1876163)) (node (lf 12416639127) (lf 6510338127) (lf 3482023) (lf 131956831289446)))) (node (node (node (lf 1597579) (lf 3959840811) (lf 8634112179769926238370) (lf 3359103)) (node (lf 954862087519248530) (lf 7047159881) (lf 9298240007367613317292) (lf 15704752234)) (node (lf 10846928735012479320070) (lf 101553901350691461164236816) (lf 8657969217) (lf 128655075131446)) (node (lf 106114751783081) (lf 53332287348761) (lf 3490127) (lf 131955220676686))) (node (node (lf 13355835527) (lf 4362543153) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 7969822186296669536392) (lf 120410416455883) (lf 1085497268139327664) (lf 13825064995)) (node (lf 15637749927) (lf 8855446076609906966672) (lf 3293455) (lf 131953878499386)) (node (lf 1466419) (lf 12765570287955625001034) (lf 3408225) (lf 15369715802))) (node (node (lf 9731956875) (lf 1745091) (lf 13282196222757368004680) (lf 100065759117336)) (node (lf 12953297049) (lf 14027432139) (lf 1675403390463279188) (lf 983075)) (node (lf 129205167022219) (lf 1089990970752647314) (lf 3522863) (lf 12885884992)) (node (lf 16443154611) (lf 139103053766861) (lf 3342697) (lf 15436914790))) (node (node (lf 7600842263877932630150) (lf 98530627489893313900199942) (lf 129758144512170) (lf 16912678936)) (node (lf 19596607522) (lf 114363102478534) (lf 13872528070710125199416) (lf 128654538260526)) (node (lf 97318524510375) (lf 52232775721043) (lf 3473729) (lf 15705071722)) (node (lf 828762948696850582) (lf 1843297) (lf 3391859) (lf 131957099724906)))) (node (node (node (lf 2617319431) (lf 1532082) (lf 860261) (lf 3473791)) (node (lf 47832446984199) (lf 15638012103) (lf 62129454063665) (lf 2064540)) (node (lf 96218610196615) (lf 123709085573321) (lf 3219847) (lf 16912924726)) (node (lf 132504104607919) (lf 53332287332377) (lf 3424599) (lf 14630469718))) (node (node (lf 1188989885655097350) (lf 581699) (lf 15638257831) (lf 9664503824)) (node (lf 1228942) (lf 129206509461643) (lf 1666395641519816786) (lf 14630469667)) (node (lf 15637749897) (lf 50033618231379) (lf 3195173) (lf 12885450816)) (node (lf 102816619602099) (lf 14765744330) (lf 3514795) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 1745101) (lf 1049465172316979368) (lf 13087473688)) (node (lf 15100747921) (lf 15906513101) (lf 139104664330421) (lf 100067235512366)) (node (lf 8633913990596238000266) (lf 6241853525) (lf 3326259) (lf 704579)) (node (lf 11437260579666835947558) (lf 139103322218701) (lf 3457387) (lf 16108003440))) (node (node (lf 14027202705) (lf 113812943986823) (lf 62129722712141) (lf 12215091254)) (node (lf 1417385) (lf 113813011087502) (lf 16980541676) (lf 16912859182)) (node (lf 96768768688294) (lf 52232641470535) (lf 3178821) (lf 16241942642)) (node (lf 66524279136281) (lf 12987084341976450695256) (lf 3277173) (lf 133057014022256))))) (node (node (node (node (node (lf 1161964990027153414) (lf 2064504) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 106115288719529) (lf 15101305041) (lf 3424633)) (node (lf 5570224147) (lf 1035937878814244998) (lf 132507057873069) (lf 13825704014)) (node (lf 1876149) (lf 62128917192783) (lf 1056831) (lf 113261912113206)) (node (lf 35737416622097) (lf 12617969311018801217558) (lf 3162439) (lf 13825130574))) (node (node (lf 4764917767) (lf 4362592311) (lf 1941733) (lf 9663963152)) (node (lf 12282175639) (lf 15638012041) (lf 132507057856689) (lf 12482723875)) (node (lf 127005338427527) (lf 132505178595473) (lf 3416479) (lf 12482953274)) (node (lf 106114751733905) (lf 123709622493337) (lf 3359067) (lf 15704342614))) (node (node (lf 13624270987) (lf 1663171) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 1253521) (lf 8634058124478159274122) (lf 16443662547) (lf 15435874339)) (node (lf 96218878664843) (lf 63227757748243) (lf 3162407) (lf 123158187999296)) (node (lf 133603213631667) (lf 53332555817037) (lf 3359079) (lf 126458870415456))) (node (node (lf 11745222795) (lf 47834058006599) (lf 1630362445917470762) (lf 10201374744)) (node (lf 352291) (lf 12322848423588720623630) (lf 1990839) (lf 113261375242286)) (node (lf 1433647) (lf 16443416787) (lf 3522871) (lf 15033983072)) (node (lf 101717107957911) (lf 9298167940976408625308) (lf 3375473) (lf 2064485)))) (node (node (node (lf 1597575) (lf 864792845495992488) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 14161436819) (lf 7047028807) (lf 139104396091565) (lf 1278053)) (node (lf 56628540203047) (lf 62128917192777) (lf 8658034785) (lf 12214640694)) (node (lf 1369155862660497424) (lf 66526426882133) (lf 3408207) (lf 15369617486))) (node (node (lf 13355786375) (lf 4228309039) (lf 56631493189671) (lf 102264245534736)) (node (lf 1253401) (lf 58829174317131) (lf 132506990739632) (lf 548899)) (node (lf 11879653543) (lf 132505178546321) (lf 3547567) (lf 15369453626)) (node (lf 8855301943827497320616) (lf 123159866572952) (lf 3244381) (lf 2064470))) (node (node (lf 43433863553039) (lf 11953940565911115726914) (lf 66527500755017) (lf 10200834072)) (node (lf 1843345) (lf 6241787981) (lf 1099011914909499570) (lf 16107462768)) (node (lf 102816082649227) (lf 1089990970819895490) (lf 3408175) (lf 128655746220096)) (node (lf 8929061900174174208146) (lf 139103322218715) (lf 3506535) (lf 15033368672))) (node (node (lf 13892706439) (lf 47834057990151) (lf 130307900137643) (lf 131951596797976)) (node (lf 1400995) (lf 114912858300559) (lf 66528305946681) (lf 11677769774)) (node (lf 11142112670088899674126) (lf 16443482325) (lf 3350935) (lf 15435874371)) (node (lf 100617327796375) (lf 6376087639) (lf 3506545) (lf 133056342933606)))) (node (node (node (lf 1335443) (lf 3959840811) (lf 8929260084949279064226) (lf 3383707)) (node (lf 1237015) (lf 5973286921) (lf 1974385) (lf 16107405424)) (node (lf 10847144907794593103878) (lf 123709085573325) (lf 8657838145) (lf 131953610063926)) (node (lf 97318524493969) (lf 66526426882121) (lf 3211601) (lf 133054732320846))) (node (node (lf 11208417415) (lf 11806492703664705568816) (lf 1612345298024710182) (lf 9664380944)) (node (lf 6107389971) (lf 129207314784459) (lf 1990771) (lf 13825761358)) (node (lf 12416589993) (lf 8855446076609906933904) (lf 3375377) (lf 133053390143546)) (node (lf 63225878470707) (lf 121510733439179) (lf 3440993) (lf 126458467762266))) (node (node (lf 96216999387275) (lf 1679561) (lf 132506789404873) (lf 102264782405656)) (node (lf 15100780697) (lf 14832738507) (lf 1675405039932047444) (lf 1335416)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3211569) (lf 16913006656)) (node (lf 1499191) (lf 121510733389981) (lf 3359083) (lf 15704342629))) (node (node (lf 1187857) (lf 98531217785703672605851654) (lf 129758144315562) (lf 1277987)) (node (lf 1384611) (lf 936862535504150670) (lf 13872528070710125068344) (lf 131953073193006)) (node (lf 97318524510351) (lf 48934106587159) (lf 3506497) (lf 16107044931)) (node (lf 1515577) (lf 53332555800657) (lf 3424627) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 1532074) (lf 893029) (lf 3506559)) (node (lf 10256632912558071889926) (lf 13490512009) (lf 13577380161132188991568) (lf 11677319203)) (node (lf 127005338443943) (lf 132505178595529) (lf 3252619) (lf 105565599039546)) (node (lf 132503030849681) (lf 66526963769417) (lf 3473751) (lf 15033172054))) (node (node (lf 756688309946753158) (lf 614467) (lf 128108608413863) (lf 15369109520)) (node (lf 1286297) (lf 129207314768011) (lf 1666395641519816754) (lf 14631067738)) (node (lf 1400875) (lf 63227757764691) (lf 3227941) (lf 13087801408)) (node (lf 100617462112403) (lf 120960977617098) (lf 3539297) (lf 14630715482))) (node (node (lf 113809185431687) (lf 1876173) (lf 1080992018976014504) (lf 113259898847256)) (node (lf 15101075609) (lf 15906611405) (lf 1135041812513980628) (lf 102266258800686)) (node (lf 8633913991695749628042) (lf 7852466261) (lf 3359031) (lf 1597526)) (node (lf 11437260579666835947542) (lf 139103322218653) (lf 3506539) (lf 16241279077))) (node (node (lf 936845489248256136) (lf 127007083520135) (lf 1639370194860933196) (lf 12483526714)) (node (lf 1482921) (lf 1712209) (lf 16980541660) (lf 102266795671606)) (node (lf 96768768688270) (lf 52232641470487) (lf 3195205) (lf 983107)) (node (lf 66524816023577) (lf 12987084341976450695248) (lf 3309941) (lf 16107110512))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 123709823844560) (lf 3449251)) (node (lf 12013707411) (lf 1646665) (lf 139104127639757) (lf 1278038)) (node (lf 1026919682631073954) (lf 53331750412305) (lf 778303) (lf 12214517814)) (node (lf 62126769446959) (lf 12617996333166656798742) (lf 3211591) (lf 119860592590926))) (node (node (lf 4765048839) (lf 4362592303) (lf 2007269) (lf 10939924496)) (node (lf 12282159251) (lf 8560262142083443769480) (lf 132507057660081) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 3449251) (lf 119859250413626)) (node (lf 132504104607913) (lf 123709622395033) (lf 3391835) (lf 16107044950))) (node (node (lf 13624500363) (lf 1728707) (lf 1908841) (lf 9664659472)) (node (lf 1581209) (lf 5436448843) (lf 16443662515) (lf 15436374118)) (node (lf 129204361732267) (lf 133605361361107) (lf 3211559) (lf 12885729344)) (node (lf 133603213598867) (lf 1567303803656110156) (lf 3408231) (lf 128657893703776))) (node (node (lf 13892706443) (lf 56630151028807) (lf 1630362445917274154) (lf 15369175064)) (node (lf 417827) (lf 12322848423588720590862) (lf 1892535) (lf 11677646894)) (node (lf 26941189349391) (lf 14295916693) (lf 3211577) (lf 827459)) (node (lf 12416639155) (lf 6510338139) (lf 3441009) (lf 2064613)))) (node (node (node (lf 1204363) (lf 833265998702641304) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 945853788350218387) (lf 5973352521) (lf 8855504637150434525356) (lf 1876124)) (node (lf 56628003266567) (lf 53331750363153) (lf 8658034753) (lf 15369420854)) (node (lf 106114751783085) (lf 53332287348809) (lf 3440975) (lf 126457662455886))) (node (node (lf 10134610055) (lf 11732417495893935570990) (lf 1612345848116297798) (lf 105562780467216)) (node (lf 12416393367) (lf 58829979639883) (lf 132506990543024) (lf 1597475)) (node (lf 12416524455) (lf 8265082710607389065360) (lf 3383707) (lf 126456320278586)) (node (lf 8855234388183685070992) (lf 1794139) (lf 3318163) (lf 123159932829786))) (node (node (lf 43433863536647) (lf 1646787) (lf 66528037642313) (lf 10939990040)) (node (lf 1843393) (lf 7315529805) (lf 2007157) (lf 16241279011)) (node (lf 129205167055019) (lf 981901281160872082) (lf 3440943) (lf 131954281152576)) (node (lf 12416622771) (lf 139103053766869) (lf 3539303) (lf 16913268832))) (node (node (lf 113811198697607) (lf 56630151012359) (lf 129207851638955) (lf 133051108442136)) (node (lf 1466531) (lf 114912858267791) (lf 66527500640313) (lf 15369355310)) (node (lf 11142112670088899641358) (lf 16443416725) (lf 3375425) (lf 15436636262)) (node (lf 12282388631) (lf 6376087631) (lf 3539313) (lf 15436021862)))) (node (node (node (lf 1597587) (lf 12550815914) (lf 8929278099347788546210) (lf 3408255)) (node (lf 47830433718291) (lf 14027399367) (lf 62129722695761) (lf 16241623154)) (node (lf 10847144912192639614982) (lf 132505178595533) (lf 3162371) (lf 133053121708086)) (node (lf 132503030849705) (lf 66526426882073) (lf 3359063) (lf 13825409102))) (node (node (lf 13355901063) (lf 12953526449) (lf 15638257891) (lf 119856431841296)) (node (lf 14765236372) (lf 129207314800843) (lf 64329148555347) (lf 704547)) (node (lf 15637815465) (lf 8855446076609772716176) (lf 3162391) (lf 12483231802)) (node (lf 63225610002451) (lf 120960977617098) (lf 3473761) (lf 128657491050586))) (node (node (lf 113809185431691) (lf 1745097) (lf 132506789404841) (lf 105563317338136)) (node (lf 12953297041) (lf 15906480331) (lf 139104664576213) (lf 2064419)) (node (lf 8633913991695816810658) (lf 6241820755) (lf 3195187) (lf 13825065027)) (node (lf 31339772796951) (lf 139103053766813) (lf 3391851) (lf 15705350250))) (node (node (lf 44533509398543) (lf 98531217821732469624815622) (lf 129207784521898) (lf 1335452)) (node (lf 1417379) (lf 114363102478478) (lf 13872528070709319761976) (lf 133052584837166)) (node (lf 97318524477583) (lf 52232775720983) (lf 3522881) (lf 16107724912)) (node (lf 35737953558553) (lf 106390194929471084095537232) (lf 3506547) (lf 15704457322)))) (node (node (node (lf 2617368583) (lf 12550815914) (lf 958565) (lf 3539327)) (node (lf 10268893331) (lf 14564335817) (lf 13577380161132188991536) (lf 11678277678)) (node (lf 127004935774343) (lf 114912858284177) (lf 3293443) (lf 12482797626)) (node (lf 106114751766673) (lf 53332287234073) (lf 3490135) (lf 827478))) (node (node (lf 900812294115631238) (lf 680003) (lf 15504007367) (lf 126453501706256)) (node (lf 1286289) (lf 8043708269824413548682) (lf 1666395641519685682) (lf 15033172003)) (node (lf 58827831894059) (lf 63228026200147) (lf 3260709) (lf 113262583201856)) (node (lf 102816485367955) (lf 14698561738) (lf 3162467) (lf 16913219674))) (node (node (lf 11745239183) (lf 1876181) (lf 1925227) (lf 10201251864)) (node (lf 1008911880117485712) (lf 1695823) (lf 1135041812513980596) (lf 105564793733166)) (node (lf 11879686315) (lf 7852499029) (lf 3408183) (lf 14630469699)) (node (lf 11437260579666835849238) (lf 139103053717661) (lf 3244397) (lf 16242221170))) (node (node (lf 1204243) (lf 127007486173319) (lf 1639371844329701452) (lf 12886179904)) (node (lf 1876137) (lf 53331750412365) (lf 16980476124) (lf 105565330604086)) (node (lf 96768768655502) (lf 12617996333166656897094) (lf 3227973) (lf 1597560)) (node (lf 1405189058262908952) (lf 12987084341976450662480) (lf 3342709) (lf 16913399920))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e31c81890dd5 0x1b7a404c41d08f9 0x18ba405c1890316 0x202e4058629030e) (w 0x203618283eb05c5 0x203e11d8241085d 0x204607180e90861 0xbda409c29f04c1)) (q (w 0xa5c17b481585fa 0x202c251481785f6 0x206e30a85c49033 0x1f3240ec6070a9d) (w 0x15ba40fc7c50892 0xe8433648218c2a 0x15da411c7fd0f92 0x181c30245778a5a))) (q (q (w 0x179a2b8c571104b 0x128c413c6050c0e 0x20ae0c582349053 0x1b6a416c6150a95) (w 0x16d2417c227044a 0x181630288318c0e 0x20d627a883387fe 0x142241bc44909e1)) (q (w 0x180a41cc52f0c26 0x1854309483b8c2a 0x20fe28485b1107b 0x206c301484187fe) (w 0x1fac188863e9087 0x16042d78540908b 0x172a423c24d01e6 0x212621a85cb8a52)))) (q (q (q (w 0x142441ec83d0c05 0x20842a5484b906e 0x20ee41d855c9043 0x862426c2b7076d) (w 0x924238484f829e 0xb4c4094851848a 0x18542f2481385f2 0x128c309c61310a7)) (q (w 0xc7c13048558a12 0x150407943198632 0x215e15c83ba8a83 0x14f442cc6010bbd) (w 0x15fa42dc0f308fa 0x11f6126847d10b2 0x14f428e85690441 0x53c0c0422181e6))) (q (q (w 0x14f6086816a8a3b 0x152c0b6813d0439 0x20a441b45698a5e 0x21660e282189053) (w 0x1a5242ec1870469 0x71c10d485f8622 0x218e30e850890c3 0xffa432c26305f1)) (q (w 0x8ac36f48678622 0x21ae038817e90d3 0x21b611182250df9 0x21be1f383e90f35) (w 0x21bc3ce83ed0f5d 0x204e40982fa90e3 0x5b240cc4491031 0x88c36e4873827e))))) (q (q (q (q (w 0x2f43434875844e 0xe8443cc65f10ef 0x128a43dc3ff0722 0x8d41ff84ef89de) (w 0x21f62b785b10bca 0x21fe07781c70031 0x116a440c1f903b5 0x10221ec29b087a)) (q (w 0x214c2e248838056 0xa0c18b82608b8b 0x58427d4283852e 0x1d141e68754910b) (w 0x120425548878e86 0x222e24084709113 0x62446c209020d 0x1c12447c75d0d72))) (q (q (w 0x62448c6db00e2 0x1c0c351889380ca 0x224c37d48958db6 0x16e2449c6d90f06) (w 0x22662ba88978b76 0x164a2c8c5eb0b21 0x149c2b045938b76 0x169630a85a49137)) (q (w 0x1af63b086bd0031 0x22763df83ed0f59 0x227e36c87830031 0x1aae39e86ab0031) (w 0x228636087650031 0x1a9e39086a70031 0x98230cc6190a11 0x2232451c3db07b2)))) (q (q (q (w 0xacc1dd488d8416 0x1e6a453c3d3114b 0x1542454c3ef07e2 0x15cc0b788ab8a52) (w 0x109421384fa915b 0x22840338788915f 0x1e1403380189163 0x22c41f4875d0d72)) (q (w 0xfac1f8879c9167 0x1baa459c8b3116b 0x1d0245bc78900e2 0x1b9a45cc74507d2) (w 0x22dc1f4878500e2 0x22f618a82609177 0x1eca45fc7490e7e 0xeda460c7a107da))) (q (q (w 0x1572461c245048e 0x20ec0ef48c58c2a 0x231e3e6870b09ea 0x23260ef88c50add) (w 0x13e2465c52b0ac5 0x166a466c425084e 0x18542cb48cf8c0e 0x62468c6030b2f)) (q (w 0x186a351c7030d46 0x154628485510bd6 0x14b42a948d382de 0x154e467858e8a5b) (w 0x1c6246ac3d304c1 0x1c2c46bc7070722 0x236e2cb85b091b3 0x1c2c3a281f90f99)))))) (q (q (q (q (q (w 0x159c307853a91bb 0x1c405d456781e6 0x14ac2dc83fc91bf 0x238e038817c91c3) (w 0x41a472c1930df5 0x932473c7a10d72 0x3bc10c48e98af6 0x22bc44648eb81da)) (q (w 0x1b64083488d91d6 0x82c44686d98fce 0x7c40c0420b8412 0x3cc2918542911b) (w 0x150e0a1821c8a47 0x1c92475c08b0771 0x1aaa476c72907d2 0x53c0bd48ef80ce))) (q (q (w 0x23ce03280ba91e3 0x1b7a477c8ef0e7d 0x53c23a48f5845a 0x23e60cd823891ef) (w 0xee247dc41108e5 0x18542c548fd879a 0xb9c480c5b111ff 0x169e30885a69207)) (q (w 0xc843ff49058b32 0x142c28887cc920f 0x1d1428687529213 0x145428787cc9217) (w 0x143438c490b9216 0x172c2ce490d8e16 0x1582487c3870866 0x90c142481d903a)))) (q (q (q (w 0x244e09181809223 0xbe417b8285008e 0x1124219491580d2 0x1f842b381fe922f) (w 0x159e0a6821c83ff 0x246634f86e30031 0x1ad63ac86b50031 0x5f248dc40b0f8d)) (q (w 0x247e034891d829a 0x4a2141c2830961 0xa8422d492181d6 0x5fa491c4af095a) (w 0x1872492c1190326 0x14343fe461d8b76 0x862484c9090f92 0xa8c25849278376))) (q (q (w 0x14a42f44929853e 0x1b9c1c886f89257 0xc7422a82a6925b 0x95c12d8336925f) (w 0x24ce30a85d49263 0xbe2413c82709ed 0x404107493584fe 0x133c463493781f6)) (q (w 0x1f14209810d099a 0x1d94283850309c6 0x24e638587c30d82 0x6cc0da821b0e51) (w 0x24f60c282349277 0x140c0c288ad0469 0xce41df48ad8a0e 0x17c423484bb0552))))) (q (q (q (q (w 0xfa43e7493f8baa 0x250e30385f49283 0x86a30ac6150be1 0x4d40d549458386) (w 0x4fc10e8724928f 0x1c2408687b49293 0x22b608688ac9297 0x8624a6c6150bc9)) (q (w 0x1814200494f8366 0x91412383be92a3 0x255630184f692a7 0x1ea24abc4250921) (w 0x86a4acc7a309c6 0x25043d641cf839e 0x6cc10f87249283 0x5c40ed813d027e))) (q (q (w 0x256e283854b0aba 0x5c440ec81d03b5 0x257628381b5027e 0x145a4afc1b30435) (w 0x1429c89618c1a 0x134427a496381e6 0x1c8c030862c92cb 0x25a61d084f492cf)) (q (w 0x86c0e3806d1161 0x17ca0e3c8b50f12 0xddc0ee496b8c22 0x1494301855f09ea) (w 0x140c2f885f30a5e 0x20ec27a496d8a0e 0x12fc1be837303ba 0xdce283850312da)))) (q (q (q (w 0xdf629785f10979 0x198a2f8c13f02e1 0x1f3446e80c703f6 0x13943d4496d83aa) (w 0x145c002496f8e0e 0xa5c48845178a32 0xbec17b84e70a33 0x3c15c80ab12e3)) (q (w 0x29c00c4973800e 0x25cc05d49758152 0x25de01b82f892e7 0x13da475c8eb0175) (w 0xbda41dc1df1076 0xae428cc2fb0a32 0x25e604f80a31142 0x15324bdc15f02b5))) (q (q (w 0x25cc4ba497d8c22 0x25ec0bf497f814a 0x22410d497b8302 0x3ac07681809303) (w 0x19c24bdc97b1307 0x8e24c2c1f703f2 0x4fc37c4987834e 0x7e436f49898e6e)) (q (w 0xc74130498b8db6 0x263e0868170931b 0x86a4b4c1fb12d1 0x25444b44991811a) (w 0x25405d49518742 0x265608684349327 0x265e07884210829 0xbea40ec1b31039))))))) (q (q (q (q (q (q (w 0xa841974999856e 0x11da4cdc4ad095e 0x5524cec043008a 0xfa43c2499f8436) (w 0x21c415b89a18f12 0x7e411a49a3916a 0xc440c484a2934b 0x13da4d4c503134f)) (q (w 0x120423949ab8892 0x26be26784fa935b 0x15ca2c5c8530b15 0x133c27c45298a52) (w 0x14a629485e890a7 0x128a4d8c4cf09f9 0x120427c4827904e 0x1f341f487aa9367))) (q (q (w 0x1c40968128936b 0x22c04680bb03e6 0xf3c1a882390012 0x139c27283bf0776) (w 0x1cf40fc877e8253 0x26e60da84c0936f 0x105627284e70829 0x6d4250894d0981)) (q (w 0x1c1c3d38189129b 0x26ee28186350f52 0x1f2c3e488071299 0xbf44dd83e90e16) (w 0x1204476843f05e6 0x108420a899708f2 0x11dc23a821f0812 0xce412389410a06)))) (q (q (q (w 0x253643889a3077e 0x14942f9893b0981 0x1f24403816d0a9a 0x26ee283870b0f96) (w 0x10044d484eb0975 0x14942d885e50be6 0x5b42a5854d0a5e 0x1ea43d587a70312)) (q (w 0xc744dd83e90c6a 0x98421f82f305fa 0x10242108415132e 0x91c45385070a06) (w 0xf3c1e083bf0672 0x21c44a089a30776 0x11c4244899e9377 0x2344a6813d1376))) (q (q (w 0x22ec45980150696 0x1b40388061077e 0x268c4a0804900ce 0xeea459c2df10e2) (w 0x10942438261079e 0xbdc14b824308e2 0xf3c46a494d85f6 0x13a426483b711ab)) (q (w 0x3c42108415087e 0xbdc14b8243129a 0x268c4a088b305f6 0x22d44d0443f90e2) (w 0x263a21fc43f0993 0xfa445048b38a0e 0x22124a6c037111e 0x13824c7c10109c2))))) (q (q (q (q (w 0x123c27d499f86d6 0x268e1eb83b89343 0x214a4ddc1d309f9 0x562429c4bb08f2) (w 0xf044d8498f931e 0x26fe1e783b8937b 0xee410e83cf131d 0x176e2f585da931f)) (q (w 0x27060b0816302f9 0x4aa4e1c12d02f9 0x5f40c0812d006a 0x271e23c84fa938b) (w 0x26ba308c6110bad 0x131427c49c988f2 0x273646a83ba9397 0x90c43889410f42))) (q (q (w 0x132417d82f7052e 0xfa43e189cc939f 0xbdc1218297139e 0x1324438894105f6) (w 0x11e42eb8466939f 0x133c2af84f90a4a 0xe5c0fd88c703be 0x2ec04a89790cc6)) (q (w 0x25ec375813f021a 0xaa44a085070a06 0x1f1c43884c90572 0x10fc3e684e50e16) (w 0xfa427187c5139e 0xd405d49d191da 0x23ac00c89d113a7 0x1b0426488710572)))) (q (q (q (w 0x27461f489cf048a 0x27441dc84cb0435 0xd9427e49d190e2 0x275e27e894093ab) (w 0x8e24ecc36506a1 0x6d41b949db840a 0x275c4ec83b893bb 0x273c12288eb13a2)) (q (w 0x25ec37549d190e2 0xe5c46389390212 0x13a44bc84c70cc6 0xae421f85070a06) (w 0x1f342678095076a 0x2ec4bf870b12da 0x274426482450d82 0x231e1f48871139e))) (q (q (w 0x231c27189dd0f95 0x25fc38587cd12da 0x273c12286c10176 0x23b41f484c910e2) (w 0xc744d048c7899e 0x25340e482f90202 0xae4159843f0112 0x25fc4a087c311aa)) (q (w 0xfa436089d10176 0x132443889cf048a 0x104c26641c9918e 0x2704403493989c6) (w 0x13ec23c848f0942 0xc7c29787c90bca 0xbe42ae82fd063a 0x13a40da827903ba)))))) (q (q (q (q (q (w 0x25b40e489390f96 0x141c28188ed118e 0x23541da82b3087e 0x1c2c04a89410f86) (w 0x1b044e880bb12fe 0x132443889cf048a 0xc7417c41c987d2 0x5844a6848f063f)) (q (w 0x10fc10d821d0112 0x235426482b90566 0x250412283e90f86 0x21c44e789d10176) (w 0x13ec4a048078392 0x74c0e54807900e 0x201c10d84c70112 0x1b0405d897f0392))) (q (q (w 0x914264887107d2 0x129c24741c9939e 0x13f426289d8900f 0x1a1c1eb88eb0772) (w 0x273c12288711282 0x102c23441c98392 0x25360608686918f 0x17624bcc47909fd)) (q (w 0x12ec23185f50c0e 0x13fc154833908f2 0x12aa4bfc3bb0772 0x105c22249a188aa) (w 0x1e8c271827908aa 0x1e9c4ad8109021a 0x254430183110a5e 0x124281896903f6)))) (q (q (q (w 0x10fc3d288b51176 0x18431a879d0d72 0xf044da81c90992 0x21c43ae87a111aa) (w 0xbc415349519282 0x8e40d38129007a 0xbf40fa84470f4e 0x100427a84f1106e)) (q (w 0x24fc29785b10c06 0x23b420580df027e 0x1c1c27389450f46 0x23541d4895112de) (w 0x140c1e083cf07ae 0x1e8421f87a51282 0x1b400c88b51176 0x21c43ae80670d72))) (q (q (w 0xe840e484c900c2 0x4a63ce80ad136a 0x123c205892f0f45 0x3f4080897f007a) (w 0x13843d482610752 0x13f4178834b0692 0x4a41dd83b909fe 0x1843d0843f0f4a)) (q (w 0x1ae40368019114e 0x25043ae81c900ce 0x4a605684c910e2 0x115401e81310889) (w 0x42c4b142a7925e 0x10042d8852f12b6 0xea415387a70622 0x275c1e083cf11aa))))) (q (q (q (q (w 0x22ec02489410a06 0x1d6c3cf87a5116a 0x1b400c807f0d6e 0x18d4056887100ce) (w 0x133c0e484c900c2 0x105c3ce83a10252 0x1d7421f87a109c6 0x139c38381fb0d72)) (q (w 0x2732056c7ab0f46 0x1e8c05682f104f2 0x72426487a11282 0x1a1a056c8710eba) (w 0x21c44a083bb07ae 0x5b44be85d6854f 0x2522200c50708d2 0x1e9445a88bb027a))) (q (q (w 0x26a2453c1c9087e 0x1eac29784490bca 0x141c0c4816d0a96 0x22cc40e8938927f) (w 0x25bc1a581fb021a 0x141c3d5840b0f52 0x22d445d88710092 0x643d0843f0f4a)) (q (w 0x132403386b900da 0x4a4267875d0392 0x8e2094c8a7015a 0x26d41d084f703ea) (w 0x22e429784470c06 0x60c0c285d50962 0x1e9c094840108d2 0xaa417688a7127e)))) (q (q (q (w 0x12428180ad054e 0x22ec21f87a50f3a 0x13240308635116a 0x12aa056c8790392) (w 0xdb427f412988f2 0x24e426784f4854f 0x76c0ef81b306ee 0x14bc29386030ac2)) (q (w 0x4fc459854b0a9e 0x25b40e3834b11da 0x141c28184e90f9a 0x10fc3e387c30092) (w 0x1d9403686c10032 0x21c4264806707d2 0x22ec08681d50852 0x71e05683f10392))) (q (q (w 0x171c2eac447085d 0x175c3e485250962 0x100423481830312 0xdec1df82a905da) (w 0x18431c80490672 0x13943e5840b10e2 0x1c2c4a288ed027e 0x19c0368019038e)) (q (w 0x1f1c3b286c10992 0x72445d843f07d2 0x248a1bdc0ad07e2 0x1f2445c8239040a) (w 0x60c0c4818508f2 0x15342ec816d08ca 0x17cc2fa85250a4e 0x1f0c02485070982)))))))) (q (q (q (q (q (q (q (w 0x102c21480610c72 0x23b409f84e50f96 0x640e3870b128a 0x1b04264806700da) (w 0x10fc1f487c70eca 0x2b41f881c91176 0x1234083440186f6 0x22e410282011246)) (q (w 0x6240c281f30f92 0x5c40b681090306 0x1f0c02489410a0e 0x25d421480610c72) (w 0x1c2c4a288ed027e 0x19c0368019038e 0x1f1c3b286c10992 0x72445d843f07d2))) (q (q (w 0x10040d980ad07e2 0x162630685888803 0x17cc23289c90975 0x10042a685250bae) (w 0x23b4205813f06f6 0x1c2c27289450f96 0x10fc3e38941038e 0x1b0400c83f11176)) (q (w 0x19c1f4876500da 0x71e05681c90992 0x130410d81b511d9 0xaa41df8339011a) (w 0x6421f87c708d2 0x19c3b2806d0d82 0x1c2c43881c90992 0x1f1427187cb09ce)))) (q (q (q (w 0x175c05683e9038e 0x2344c7437b8be6 0x1f0c21f89410436 0x138c1f888bb02ca) (w 0x1d9403686c10032 0x21c40e484c900ce 0x2b41f481c70f8a 0x111c13c84448803)) (q (w 0xddc27e84f711aa 0xdcc0ee8109099e 0x100447681b512ba 0x14bc29386030ac2) (w 0x141c281854b0a9e 0xfc445d80491282 0x138c20b87cb0f8e 0x25b43e687c3087e))) (q (q (w 0x72426487650d82 0x1f14273870b10e2 0xdde05683e9038e 0x13dc1c2828d08a1) (w 0x14ac2e886030b3e 0x15742b1851b0a5e 0x26407981dd0a76 0xdcc33184b7072e)) (q (w 0x61445c893b018e 0xdec1bb816d0312 0x22ec02485070a06 0x18e43e086bf07e2) (w 0x1f3427187cb00c2 0x1c2c0e484c912da 0xfa40e387c509ce 0x10044764373815a))))) (q (q (q (q (w 0x22ec21f87c7027e 0x2b41f481c907e2 0x77404c866286ef 0x23b445c81b5018e) (w 0x157c0b68401030a 0xddc1b985250a9a 0x138c38587cb12da 0x18e40e387c509ce)) (q (w 0xfa445d84c900c2 0x72402480ad07e2 0xc8420340ad8a0e 0x1b40388918838f) (w 0x12c422384f68393 0x141c281882a86e7 0x1bd40c2864286ef 0xe161cb84f686f7))) (q (q (w 0x10060b2818706f5 0x26aa1bdc80b06f5 0x4240ef443f8a06 0x146e09e821e8993) (w 0x274a292c1fb0ea5 0x30c33f452780da 0x14be30385c88a57 0x1cfc39e831b117d)) (q (w 0x15361e582608a97 0xbda2a7c36904c1 0x1b4477455d80e2 0xf241dc455f8e7e) (w 0x171e16a83b88ac3 0x116a2e4c1010361 0x175e25584af026e 0x1c722ecc52b0159)))) (q (q (q (w 0x4fc38e45f3843a 0x15361e4854c8beb 0x13d2303c21b0e39 0x102c3a646b9872e) (w 0x214c23146c18e96 0x20ae0a88180903b 0x119a429c2bd077d 0xc6c45e48718bb6)) (q (w 0x229e03882fa90f3 0x62459c32105e5 0x15ea327c65b0c9e 0x15ee126800512c2) (w 0x98207ac0f50031 0xfb43c2432b8656 0x1e32454c8a90f0e 0x223a3d0c7a107e2))) (q (q (w 0x1e6245ac6b507e2 0xdac27c48b987e2 0x1d741f8875886d7 0x18d41f886329177) (w 0x1b941f886e6917b 0x1e9c1f88792917f 0x1e8c1f687b491db 0x1b9c1f686e891df)) (q (w 0x197c1f686609273 0x24fe08686689277 0x17b2209c4210825 0x71410d49418b76) (w 0x25460a9821c9293 0x13f24adc2b705e5 0x13f437d495d879a 0x171e2e383be92c3)))))) (q (q (q (q (q (w 0x20f6284883d09e9 0x185a4bac83f07f5 0x25f628483b30b4e 0x1242155c2ab0af5) (w 0x854260449185ba 0x133c278421588d2 0xa74020497f888e 0x236c1ff402d805a)) (q (w 0xcec2bd4041870e 0xe94130429d8686 0x111c25843a5874e 0x8d427b8183074f) (w 0xc9c195498f83fa 0x12ac0b184908657 0x74c10c49a98962 0xe8441984f6936b))) (q (q (w 0x270c0c048338892 0x272624384709387 0x1bea2dcc9410b71 0x2404171494189ae) (w 0x232c2cf49cd87fe 0x273e06886789197 0x1bd44e8c4810df5 0x20c41fd49d38a16)) (q (w 0xc1424e459b8b36 0x275e18183fe9063 0x24824eec3a107f5 0x18742cf49df825a) (w 0x185c284461d8a12 0x27861b489608c2f 0x9324f1c3c112c1 0x210c27b45838b06)))) (q (q (q (w 0x1bc437a8449085e 0x279e03380ba93cb 0xcda4f4c06705f5 0x96c1f9806113a2) (w 0x1b8c14282f305f6 0x27b6067898a93d7 0x27be1cb80c90ca1 0x182427289ed09ee)) (q (w 0x112424e85e90bd6 0x27ac37588b30dea 0xa1417982fd0df2 0x1bc423c86e30dce) (w 0x12742e2842e93d7 0x167a2e2c449060a 0x134c41b459f8b76 0x17ac30686090bf2))) (q (q (w 0x127420785e90b7e 0x1bd422483050b8a 0x117c376869d0dc2 0x24b44e8835508f2) (w 0x1be4373826b096a 0x17a645184fc8b8b 0x124e23b81610926 0x124c20489ed13c9)) (q (w 0x274412d86e30dde 0x1bac37c826b1282 0x27ac37286e70b8a 0x1bac4f784e50de2) (w 0x1b9437386f90b8a 0x19e2249c6f113d6 0x64043837107be 0x27321b8c6e30d3e))))) (q (q (q (q (w 0xaec372826b060a 0x133437382a906e2 0x278437d84810dea 0x250449c86f10dd6) (w 0x15921b8c49308d6 0x77430f84938af2 0x2640fd85658a12 0x17162f486fa8af3)) (q (w 0x250437186ef06e2 0x24b42e286ea86e3 0x1b8c377894106e2 0xdc44df86fa86e3) (w 0xbdc01982f286e3 0xfda2f5c6e50bd3 0x17aa2fcc49d0b72 0x278c2fc82fd060a))) (q (q (w 0x1bc423c86f50892 0x250437c89d10dd6 0x1bac496893906e2 0x1826065898a8bd7) (w 0x98c2e0840f13ca 0x1742c082f90b5e 0xc441858629049a 0x1a7437082fd061a)) (q (w 0x17637a845f0dda 0x1bd402e84490bf1 0x278c4e886f108f2 0x1bac49685eb057e) (w 0xd5412d84b50dc6 0x250437c84e5000e 0x171202ec93906e2 0x250402e86e30dde)))) (q (q (q (w 0x12721b8c3bf00bb 0x1716182880d0b16 0x11242e285610dd5 0x9ac37c84790dea) (w 0xadc4e886e70dca 0x1bc402e83710552 0x274c37c405d89c6 0x184314405d80ba)) (q (w 0xbcc2f4828486e3 0x158606786de850b 0x1bea2e2c0c30cf1 0x17413085e9890e) (w 0x142202ec6ef0dc6 0xd8c4b045eb8c26 0x1bbc2f4826106ca 0x10ba02ec05d0dc6))) (q (q (w 0x233c1c145e98892 0x15fc12646138b6a 0x1a7e27d86fa8aff 0x93249cc3e10cf1) (w 0x181427845818b02 0x1bec49c84fe92c3 0x17437786e304c2 0xb9448083fc9273)) (q (w 0x240e48183fe937f 0x1a7a2d5c5bb0b55 0x250449c45bb80ba 0xf3c27c45bb8b76) (w 0x11c402382be8d3f 0xf6427c493988e6 0x9ac17144f989ae 0x2746135880c9283))))))) (q (q (q (q (q (q (w 0x19e24e9c44709e1 0x9244cb49e181b2 0x4c60988882932f 0x732209c0f10825) (w 0x3ac09341cd81de 0x137621384dc824f 0x13821a7c247069d 0x3c420b44e1884e)) (q (w 0xa061218280882f 0x5520e5c0ef0395 0x3b40ab415581da 0x56e076815a82af) (w 0xafa0acc0ed02b1 0x91c1a642bf848a 0xd461238350869b 0x4aa1a9c24706a5))) (q (q (w 0x108c21e412b81d6 0x137e21384de887b 0xb0a0aec0ed02b9 0x109424742c3848a) (w 0xb0612282c0891f 0x1172162c2450589 0x108c22d445d8846 0xdee118837a88b7)) (q (w 0x27620e4c0670391 0x109c4cf4883848e 0x10560788414884f 0x114241bc50b106d) (w 0x107c26944518836 0x9de11d827689a7 0x114a158c23d0561 0x107c26a44538836)))) (q (q (q (w 0x39e07381b889ab 0x11fa089c0e30225 0x3940a041b9883a 0x45e07181168283) (w 0x9d208ac0e30229 0x8ec13942758476 0x1036074840c84e7 0x24ba207c0e9081d)) (q (w 0x14344b4447f84f2 0x201e2128806925f 0x219a415c0651055 0x89444048678a22) (w 0x25a64c189c49103 0x7fa4b9c06712e5 0x21bc43d41ff8da6 0x21ee009891490df))) (q (q (w 0x10248ac0e512c5 0x8f4155404187d2 0x260e1f589cc8557 0x17e214ec23f0539) (w 0x90c14145f98a22 0x20ce28688328507 0x1243ec50f10f9 0x1484002451f8a3e)) (q (w 0x148629c80f2800b 0x3ca29cc53b01e5 0x15ac11740f38a7e 0x9362be824c845f) (w 0x142229dc61f0a11 0x18342df45098c36 0x15ae30685848a7f 0x151229bc60d0a6d))))) (q (q (q (q (w 0x18342a445458c1a 0x8be306822e8a93 0x14e22abc60f0aad 0x183c12645398c1e) (w 0x15f6300857e849b 0x14c2079c5e301e5 0x16bc29945318b5e 0x147e2d7851e8a67)) (q (w 0x156a2bfc5af0b01 0x15b4002455b8ada 0x3ae0758018800b 0x6207cc0f90031) (w 0x38400c40f181e2 0x3b6076801881c3 0x62077c0ef0031 0x1b0c00c40f781ee))) (q (q (w 0x160636380188adb 0x622c2c6d10031 0x19dc00c45af8d9a 0x178e36a80188b7f) (w 0x62300c6c90031 0x2c08340198c4e 0x4600881068017 0x41a00ac015020d)) (q (w 0x90420641078d62 0x103e120840e881b 0x103a206c4190819 0x924209440f8832) (w 0x105e21084168c1b 0x105221ec1330879 0x92407844158492 0x38635780e081e3)))) (q (q (q (w 0x41a2b6c7690ad9 0xb6c40341078ed6 0x16063b7858085b7 0x16ba2c2c77b0b09) (w 0x1a0c2df45af8eee 0x178e3bf85e28b7f 0x62300c7730c01 0x143443740198c62)) (q (w 0x186e28588188c1f 0x15fa30fc00710f5 0xbca313c395071a 0xabc4a0467784c6) (w 0x3ec22d84b08d63 0x175c22dc95702c6 0x4400580ee8d87 0x1b2606483aa8d8f))) (q (q (w 0x211a366c48b09fd 0x20e42b7444d889a 0x1b561ed86cc8da3 0xe0a3b5c6c9080d) (w 0xa123b7c4f511a2 0x135c27e48078566 0x21be2a982e89033 0xb0a43dc48b0bad)) (q (w 0x250617c82f3008a 0x12ac258816312ad 0x267e021815892af 0x13da4e2c6d10469) (w 0x111c4e6c2350ae2 0x276625784ab0306 0x4400a800b1231 0x27ae02480ba93c7)))))) (q (q (q (q (q (w 0xe0c4f6c3390771 0x27c61a383b893df 0x9be025826f05cd 0x12ba3b7c0990edd) (w 0x244417c49f388f2 0x24624fac045000e 0xe0a4fbc0a9014e 0x7ec3b749f98132)) (q (w 0x27ee2a9837e8edf 0x27f629c85d108a1 0x118c4ffc5db0b39 0xabc135840b06fe) (w 0xadc1dd4a018682 0x28161b083b89407 0x128a503c04905f5 0x12aa294c2350a52))) (q (q (w 0xf0427e4a09888e 0x283616a84709417 0x118a507c3c109fd 0x1bbc4f14a118372) (w 0x284e040800493c7 0xabc4be4a158b06 0xecc17083f692fb 0x233c2d3889706fe)) (q (w 0x285e30c861710c6 0x13fa13bc02104ed 0x11442784a198902 0x209420584b708a3) (w 0x17442ef8a110c32 0x25f419f824d0afa 0xcfe30b8611055e 0x1bcc157840b08c5)))) (q (q (q (w 0x9822efc4790902 0x13fc1f0c3df07c2 0x286e29185e09423 0x12ac22389af09e1) (w 0x225c41283f705fa 0x287637d88630c32 0x9da1b5c36906d5 0x93417282e30b0e)) (q (w 0xcfa13bc39d07ea 0xcfe1fb830305fe 0x34436f880b10f9 0xe8433c865101a6) (w 0x218c41c889707fe 0x18a250fc6f9060a 0x19441fe8307139e 0x1be443188970742))) (q (q (w 0x1bec2408a1c939f 0x4a62238128943b 0x273c50e833f0de5 0x1b843768863112e) (w 0xcfe50f86f50df2 0x19e24e7c1d30435 0xabc13b4a1d817a 0x1bb424085df0de6)) (q (w 0x1bec1e183c50dc2 0x283c37d42778722 0x185c2c9861104ee 0x1bd419f86f910c6) (w 0x1b845094277943e 0x9b413285830d3a 0x1b9c1a0838306fe 0x1b8437688630b3e))))) (q (q (q (q (w 0x9dc19f83c3078a 0xa6c14b84aa84ef 0x12bc15084ac867f 0x10d401185168bbf) (w 0x23a42e0840f070e 0x225c1fb82ff0afe 0x186443188cf0a5e 0x9ac50b833b0686)) (q (w 0xa1c27186f11427 0x1b84376845f00ba 0x1b9c13b86f70d3a 0x74174405d925a) (w 0xa7450fc26d070e 0x225c1fb830305fe 0x186443188cf0b26 0x1bb402e86f3055e))) (q (q (w 0x24b43738a170d3a 0x284c20886f080bb 0x16ec12a82871272 0x1b8437686e308be) (w 0x1bdc1d782df0d3a 0x23a450f85168823 0x225c1fb830305fe 0x186443188cf0b26)) (q (w 0x17420886f3055e 0x1b9c50b83430676 0x9dc34e86e10dda 0x134c278405d925a) (w 0x1bdc27186f08677 0xdfa13bc2770687 0x9ac30c88cf0762 0x24b402e86e704ee)))) (q (q (q (w 0xf041dc86e880bb 0x1864467837f0672 0xb24171427784d6 0x17413b43b1859a) (w 0xf1a13bc92d0dce 0x1bb41e3c57d0b5a 0x139c36d44118dc2 0x259425f838303ae)) (q (w 0xd0c20884d106ae 0x20944a188cf0de2 0x1be418182ff0c32 0x9dc49686e700ba) (w 0xb0202ec92d1082 0x75c073427785ae 0x9342e8845083af 0xd5e18288408687))) (q (q (w 0x104624182b508e1 0x11f2158c2b105c5 0x112424e845185a2 0xb44164846288fb) (w 0x15f629185d2893b 0x25d22d6c4e71315 0x120427d405d80ba 0x174e46a83b88ba3)) (q (w 0x218a02ec92d00b9 0xf041dc48e191c2 0x284e15e83ba9317 0x86a50bc1d309c1) (w 0x184c1fd4a1f8376 0x288617e84aa8c27 0x17fc404824b0675 0x16d441285230bc2))))))))) (q (q (q (q (q (q (q (q (w 0x92e22483f70bf2 0x17e614f82a31111 0x179c2fe88250675 0xf141e1847d0afe) (w 0x8d2125c4490496 0x9ac1bf48098ade 0x95422a89569447 0x289e16b83ba944b)) (q (w 0x3c514c2c10775 0x1baa515c3b906a2 0x17602e8a2d8b8a 0x222449c8455132d) (w 0x26c441e49398902 0x28c629185fe945f 0xf461ea83d104c1 0xac6158858911d1))) (q (q (w 0xeec19c82a91039 0xa4c42343d58772 0x250c30883d48b13 0xf5620586190c2e) (w 0x13fa241c4830955 0x121c130481d8912 0xad44e4448789fe 0x14842a481409393)) (q (w 0x18644a184ba8283 0xcf41a2857a8a93 0x28ce0af81aa868b 0x28d632880990db5) (w 0x283a51bc32b1111 0xf0450c4a0f88f2 0x288e1a08a229473 0x288a241c32b0905)))) (q (q (q (w 0x68c2594a3b8c3a 0x28fe16c8260947b 0x19da520c48d09f5 0x16941bf83b30552) (w 0xa6414246778b2e 0x5840aa4a4385e6 0x63429c8554948b 0xdb41b2884c831b)) (q (w 0x21361c989f88aab 0x12824fcc991077d 0xf441dd4a478b72 0xdfc01282749493) (w 0x10c17b42758706 0x293615d84771497 0xfea527c59706fd 0x134442346058c0a))) (q (q (w 0x161e126858694a3 0x211a529c25707c5 0xd0433b4a558616 0x23542aa89b28cef) (w 0x1bac49689748aab 0x153e16a854e94af 0x12aa52cc2bb05ed 0xc5c4c64a5b85ae)) (q (w 0x17e41b58260931b 0xb5c22d436b8902 0x296e52d895688b7 0x17f222dc45b0bad) (w 0x16e41ff45fd8afe 0x297e1c883fe94bb 0x295c530c3c11405 0xd0a531c05d0dca))))) (q (q (q (q (w 0x180c1ff84f10522 0xd241dc43438b62 0x299e1a583b894cb 0x29a637d8a0b14ad) (w 0x9d24b0c96107fd 0xdfa535c8e90ad6 0x17da30ec2630c3a 0x9450a4a6d8b3e)) (q (w 0xffc1c1837f061a 0x20e443185b10b3e 0x1b843768a390dea 0xf0c1e286fb0d3a) (w 0x1b9c1a086eb14ae 0x29aa50ac6e90dee 0x16c42cf83ff061a 0x1bb437a883910c6))) (q (q (w 0xd0a537c05d0dc2 0x98c1bf85971362 0x1b8437686cd1282 0x29bc37c84950782) (w 0x295c1e283c30852 0x1bdc3748341142a 0x1b9437586fb0dce 0x3042d6434380ba)) (q (w 0xdfc535828d09ee 0x16c42da8597104a 0x1b8437682fd07fe 0x1741a186f90852) (w 0x295c33c83c3078a 0x1bdc37383410dd6 0x20c2bd428d8dd2 0xdfc260802504d2)))) (q (q (q (w 0x185c2cf896b0706 0xa34378840b10c6 0x1b843768a150de6 0x295c1e183c50d3a) (w 0x1bdc37383410dd6 0xa36375892d0dd2 0xf044f6434394c6 0x28561468a570b5b)) (q (w 0x20e42d8886706e1 0xdc602e86e50dea 0x12c4093c12d024d 0xd241308455088a) (w 0x1b8c1dc81c900da 0xbcc15982f90dde 0x1bac17c84e706e2 0x1b941468a570782))) (q (q (w 0xd0c371841700ba 0x4b650a86e70c3a 0x4b41a1c2fd1081 0x4b6375892d0dd6) (w 0xf0450183d50de5 0x1b9414686fb14ae 0x1bdc09686f100ba 0xa3603082f8825b)) (q (w 0x103c30489e504c6 0xbf4188853f0c52 0x1be4143824b11d2 0x139427185bb0de2) (w 0x1bb422f8a390dea 0x174372869d0dc2 0xf1437d812d096a 0x1bac52b86e90786)))))) (q (q (q (q (q (w 0xdc643d82608497 0xdc44fa825b0585 0x182427b43d5850a 0x115643384490c52) (w 0xdfc1c3809b0539 0x954143894104c6 0xbf422a86f507aa 0x167c44b882507fe)) (q (w 0x1b9c37c88630c32 0x139427186db0de2 0x1bb437786e30496 0x1bec02e86e50d3a) (w 0x295c37483c5025a 0x176375892d0dd6 0x8d2125c25b091d 0x15bc1ff84f70936))) (q (q (w 0x186441c8897104a 0x58410e428790c6 0xf0426283b887ab 0x4b4534805d14ae) (w 0x219c2dc84a280bb 0xd041c1412d8622 0x126e1a0837e88ab 0xe222dcc87f0435)) (q (w 0x1722ddc3b3120a 0x228c243405d8b8a 0xa642fc8940890f 0x156c2c145c584aa) (w 0x143437c455b81ce 0x143c2b046098dd6 0x13ea2b0c6f900ba 0x1584304461d89b2)))) (q (q (q (w 0x164c2ee405d80ba 0x177604683508ac3 0x71a304c8830771 0x291c433469d879a) (w 0x112441446e38622 0x20a6207842e8ddf 0x3aa43dc13d08c9 0x19ea482c0350116)) (q (w 0x285631589e5817e 0x7f438c4a39860e 0x194c1c98706948f 0x70410f4a57813e) (w 0x29a60a7821c94c7 0x1c3c00a80110d45 0x29be183862a94d7 0x49e0188177024d))) (q (q (w 0x29aa0bbc3691409 0x2dc06f43698016 0x29c604f80ba94d7 0x29ce4e1812b0301) (w 0x5ea53ac60f0e15 0x6740bf4a7782b6 0x29ee03882f894f3 0x13a253ec0c30cf5)) (q (w 0x2552209c413099a 0xb4c1614a7f8b2e 0x16e2540ca7b05f6 0xc1c4c14a8380d6) (w 0x2a1605e867a9307 0x21be135886f1445 0xafa543ca3109a5 0x2a2623b847305ae))))) (q (q (q (q (w 0xea61d482570759 0xda219dc5fd0675 0x18c0bf43698e1e 0x61c22489cc875b) (w 0x2736221812a8bfb 0x112427b88430865 0xdc055484383fa 0x2a36099812a9517)) (q (w 0x1b6c448805f14dd 0x2a3e18e82f294df 0x248a548c1d30395 0x5b2549c0fb0322) (w 0x7b410f4a958a5a 0x2326464823483db 0x28fa54bc08901dd 0xa5c1df83bb06c6))) (q (q (w 0x2a660608684947f 0x2a6e07680eb0301 0x2a761218245114d 0x18e254fc1f71191) (w 0x61c0c287c9064a 0x11dc52284709543 0xbec51f82f6948b 0x2a8e0878962947f)) (q (w 0x9ca552c1890c59 0x10c2139c23b0b0e 0x25ac25f4587888e 0x2aa6296816a954f) (w 0x258a555c1b503b5 0x8e2556c2410832 0x2fc3454aaf8342 0xf4e1e986cc9563)))) (q (q (q (w 0x1fea559c0430439 0x22c05d4ab58622 0x2ae61eb83ba956f 0x2aee05480a7111d) (w 0xefc1a883630775 0x1c00780aa957b 0x2b0655d80ba957f 0x123a561c0c10d15)) (q (w 0x2b1611c84fb02c6 0x1f12563c36306a1 0x9ec18f4ac9821a 0x255c14d82f884f7) (w 0x27542e9431f863a 0x254c12b83cf1597 0x2b3618e8910879f 0x2a7a1d3c2fd074d))) (q (q (w 0x2b3e28385030132 0x1a2249ac06d1269 0x2b461f680ad0186 0x24421c2c5030709) (w 0xa644884ad38536 0x8d42b8843e95ab 0x141c28181fd072e 0x15c613582e6887f)) (q (w 0x128a56bc3050c65 0x23d437f4ad98612 0x2b24385482f905e 0x2b263f3826091eb) (w 0x1d42418c5111061 0x161256dc6450332 0x2b763ef80110016 0x2b7e0c9818f0015))))))) (q (q (q (q (q (q (w 0x1cb4008800b0d4d 0x3b4075817a95c3 0x2b8e08380110016 0x2b9607680ef043d) (w 0x2b8a570c01515c1 0xdb42704ae3802a 0x2ba627f8ae789f6 0x2c575c0150d55)) (q (w 0x2bb63a48143029a 0x1d24005801115d5 0x2bbe0f1821695d7 0x2bc6032806b0d55) (w 0x13d2579c0bd0cfd 0xe443a046058c0a 0xc1c15789be95eb 0x1c724dfc5070a0a))) (q (q (w 0x9ac3a0486990d2 0x2be62718af78e96 0x2072544c4151511 0x2bca244c48915ce) (w 0x1942dc4ae7818e 0x1c74417873d00d6 0xd3a57dc6ff0452 0xa9c2704afd86c6)) (q (w 0x6040a3897a854f 0x27ee4fd82e6828f 0x1c8c1c8826b060e 0x1c94397862d0e52) (w 0x1c44a285070e6e 0x2bfe05d804909ce 0xce457f894510e9 0x31406480b1011e)))) (q (q (q (w 0x2c6573822303ce 0x85a0f3c2270cf1 0x9ac5274aff82f2 0x2c062468a92949f) (w 0x1602581c06b0175 0x23fc173826b09ce 0xc1c1c883ff0b62 0x64064888f1142)) (q (w 0x17c0e486b50bc6 0x2ec024806b00ca 0x2b9c11385070a0a 0x89c50e40b18162) (w 0x2a140588b0595ce 0x2be0578ae7044a 0x1e4a058c2a709bd 0xffa153c3070622))) (q (q (w 0x141c282886715ae 0x14140c486e289bf 0xe843254ad78a0e 0xe843304ae78d32) (w 0x21d44344b078f7a 0x2c2619584b090d3 0x141c28283071205 0x2c2e06086229207)) (q (w 0x19f2586c3111065 0x2c3437a4b0f8182 0x194431486f10dd6 0x8a437f4b118df2) (w 0x19ea589c86d0e3a 0x23fc1724b158182 0x2c6624084ac962f 0xb9258dc2af05c5))))) (q (q (q (q (w 0x19400c4b1d855e 0xb0258fc06b00be 0x1c6a590c3bf0b8e 0x2252591c755044a) (w 0x5940358af1044a 0x2bac11389e2912b 0x2c9e116871a964b 0x2ea594c1cb0435)) (q (w 0x8b43844b2b80e6 0x8b43854b2d8dd2 0x30434d4b2f8dd6 0x1c5411686f49663) (w 0x166e2cd84549667 0x184a59ac40b0e21 0x18aa59bc5070a0a 0x123a59cc629045a))) (q (q (w 0x13ec0a78b3b85ba 0x9ac4814b3d89fa 0x2d060ba821c967f 0x104a5a1c14f08ed) (w 0x1114274441389c6 0x13ec59d84fc968b 0x2d1e1d086e29677 0x5fa5a4c12502fd)) (q (w 0xf8a5a5c02f006a 0xf8416c88a311aa 0x6c01d4b4d86da 0x14c42a0401b852a) (w 0xcd200dc0790036 0xcba01dc33304aa 0xc141fe407984b6 0x5fc021815a852b)))) (q (q (q (w 0xcd6224849e8667 0x154c1714531830e 0x20c0eb4b4f86fe 0x93c1958a2483af) (w 0x2d3427f4b5184ae 0x164c1724b4d89f6 0x2d4e1f782af10c6 0x86a5aac32b080d)) (q (w 0xcb41304b578382 0x2d6e09f846496b3 0x14223b7c3970edd 0x1baa424c40b1092) (w 0xe5c32a492d925a 0xe5c3734b5d8e6e 0x1e725afc6510df2 0x1d043d583a1019e))) (q (q (w 0x2d8e067870a96c3 0x194a5b0cb610cbd 0x1d4a5b2c719072e 0xe4c1cb87cd019e) (w 0x198a5b3c22316c2 0x195c3388391019e 0x2d861118b6116ce 0x178a150c2a108b9)) (q (w 0x198a5b3c64f072e 0x1f325b4c391072e 0x2dae5b486710726 0x2db63ce83a10cbd) (w 0x2dbe12b825b0661 0x1cfa5b8c52b0e89 0x2db43d54b73914e 0xe4c3254b7596d6)))))) (q (q (q (q (q (w 0x19bc1c987ca96ef 0x2dee021817a96f3 0x1d145becaf50ea5 0x3245b08223018e) (w 0x2dec0bf4b6196c2 0x115453684c096f7 0x4cc0bf4a6d8682 0x95418f4b7f826e)) (q (w 0x9541618816863f 0x70c57f80ba9703 0x19448e4aff814e 0x2e0e1358040923b) (w 0x2e160758a9d0d69 0x86c10e814d152d 0x69c0d08368970f 0x136e26d826086d3))) (q (q (w 0x27e04f80a30d45 0x105220bc249082d 0x58c16d44158842 0x2416123890485b7) (w 0x2732248c4250921 0x139c46c49cd8072 0x2da65b48b6c9713 0x27a2a7c2450a9d)) (q (w 0x135c34f409f814a 0x295e0538a568d3f 0x1152363c0150d8d 0x40c580445587da) (w 0x225644a882e9603 0x288a358c3ef0d61 0xa7c2e24a2387de 0x17160748aac853f)))) (q (q (q (w 0x122214ac5110529 0x142c29844898202 0x28ee1f78a3a8a63 0x212a1e7c25f079d) (w 0x954403484b8a16 0x24e61278938900f 0x16ea371c5110dc5 0x89454f45bb87da)) (q (w 0x2a8e0718aa2953f 0x210a226c41b0899 0x2b458848438a1e 0x2c461f88b4e955b) (w 0x2d1a4b0c50d12c1 0x89c2fe4b478a1a 0x276628789d88bfb 0xafa4c7c50f131d))) (q (q (w 0x2d3e2388473008e 0x2132363c1070d8d 0xfb424d484d87d2 0xa561f582948937) (w 0x25f2549c1031525 0x95449c497d87de 0x21be1f8886e9273 0x28025b6c0711501)) (q (w 0x144c2fe4a0187e2 0x11f6285847c8bfb 0x9ac183804d05cd 0x24dc11c4b8b87d2) (w 0x285e2638a16926f 0xeea570c72d15c1 0x13ec38d4b8d879a 0x12c13682e6971f))))) (q (q (q (q (w 0x1244c9404b8a0e 0x141448180411723 0x2e5620584309727 0x2c4a5cbc2b7147d) (w 0x2c4e1148211162a 0x8ac5ccc0c10cf1 0x4640328a769737 0x80411c4925924a)) (q (w 0x24945cecae314ef 0x1922492c48d0902 0x1a125cfc799060e 0x56a5d0c623060e) (w 0x11b40238ba382c2 0x2e96038855d02fa 0x1f3a5d3c81b0865 0x2e6c4928ba5173e))) (q (q (w 0x33c25884af0846 0xbf458982110196 0x5ec5bd8ba2924b 0x4c00b86aa9737) (w 0x88c492852a9747 0xa9406281309753 0xc1c317805f00fa 0x2e6c39f8ba90e8a)) (q (w 0x88c25784b1174a 0x844492886905fa 0x2e9613584328263 0x12bc5d4c4810ea9) (w 0x249409882fd1757 0x88c5d541318446 0x4645d48922924b 0x84443484e70e92)))) (q (q (q (w 0x266a5d5c2231626 0xefc1dc846d080a 0x233c51187430822 0x1cfc13582e70b1e) (w 0x5ec024807100be 0x2d842838bab02fe 0x249410888690262 0x1d44273874b082a)) (q (w 0x88c589874109ca 0x1cfc13589fa8823 0xce405d804900e2 0x1d2c3a08411124b) (w 0x88c5b0850709ce 0x29c10888690262 0x141c49244119626 0x29c108886916c2))) (q (q (w 0x2c4c3a084e70e96 0xabc43749258446 0x1cfc590874313f7 0x1d3405d804900e2) (w 0x1d2c3a88741124a 0x4c45b084e709ca 0x29c007821110d2 0x4c611184111626)) (q (w 0x10462ae8acd114d 0x5fc492c1f10175 0x844434813115e2 0x2e9a098cb130446) (w 0x8044f14acd888e 0x2e6409849e3840a 0x108c21284ac974f 0x4c453b8b129757)))))))) (q (q (q (q (q (q (q (w 0x2a4e2738a92975b 0x2ebe3cc826b0fe1 0x7a45cd4bb186fe 0x2b8c11c8a93090a) (w 0x2eac5898211175a 0x4c458989db0262 0x248a098c22b174e 0x18ba0f4c1230232)) (q (w 0x29c05d4a939206 0x2db45c089109737 0x2eb60238518974f 0xffc26f82a70c85) (w 0x243a26fc5070a0a 0x9ac5b9490f8a0e 0x1d2c224890f04c6 0x5f40848123008e))) (q (q (w 0x1d0457886ab02fe 0x2d8404a80a9014e 0x1d4c10888691626 0x2dce09882230e9e) (w 0x139c5894bb38176 0x9ac5c98b70976b 0xc245b0874b0e82 0x84443488df0e7e)) (q (w 0x17c3178bb50446 0x1d3c4348b731766 0x2dce09882230422 0x10ba5c9c0a701d9) (w 0x20dc25bc37f096e 0x163c41288cf0a5e 0x1e74184826b05ce 0x18e445b87cd0f96)))) (q (q (q (w 0x2d841158507103e 0x2cfc3e4458f8092 0x190c3c987a70fd6 0x2ede11c8b729767) (w 0x1eac59fcb3f0c8d 0x16d441289ab0f2e 0x1414067858f09be 0x1245b9813116c2)) (q (w 0x2ecc5b980c10d22 0x7d402f8071019e 0x5fc02484e5176e 0x2dcc0988b1316c2) (w 0x30434a44df976a 0x2ede0988b731767 0x9ac2248a7f070d 0x2e0a53fc5070a0a))) (q (q (w 0x2ee61828b838a0a 0x2eee3f884491009 0x141c3c985710f4d 0x2efe05388de977b) (w 0x15740be804701d6 0xc243c488b7153a 0x137c090822b0c72 0x2dcc06580cf1626)) (q (w 0xc4431148b785fa 0x2dcc06580c1116e 0x2dcc06081310d2a 0x2eb45cd80ea8263) (w 0x4840388a9d02fa 0x22de58984df0246 0x206c48b826b0d0d 0x1a1434583ff0b62))))) (q (q (q (q (w 0x2edc45b86990d22 0x141406780c10262 0x4245b98b610a0e 0x4c658984df0246) (w 0x96c1b18331080d 0x2e645b9433184ae 0x552098c22b0262 0x11cc26fc471008e)) (q (w 0x114e2be8452916f 0x8ac1118b990dbd 0x2dce036827a8afb 0x19fa5dbc1bd03e5) (w 0x2f0e1118bc1817e 0x2f1605380a91535 0x2f1e023888d11bd 0x2f0e1118bc30c5d))) (q (q (w 0x2f1e2ae8071178d 0x2c2a5e4cbc511bd 0x2f0c2be81310332 0x2a745e44b0b8622) (w 0x243c22487529787 0x2543a0874b0212 0x11c46f89130302 0x1cfc53d855d04c6)) (q (w 0x1d14066862f0612 0xbf4589822316c2 0x243e2be80651616 0x2f2631c83090f11) (w 0x2f1c4878199019e 0xbf42be81311626 0x2f0c5e4490f9616 0x66406787c50b1e)))) (q (q (q (w 0x139c585857d0262 0x163e4878b1309ca 0x3f409a81cd03e5 0x2a40a380cd0362) (w 0x51e57886ab0242 0x18bc18488df0e7d 0x1d140a380a7019a 0x844272890f0b1e)) (q (w 0x15f40988b130446 0x25da2c7cb0b092a 0xadc40b490f80de 0xb641f182db066e) (w 0x24c401d84fd09f6 0x24ac5dd84a2902f 0x205c3e783ff0b6e 0x141c282803b00e2))) (q (q (w 0x15f4098818316c2 0x2c4c273858f092a 0x11e427d8bba8077 0x16dc49584a30942) (w 0x2d84283850507fe 0x139c2c781310306 0x19dc3d748179626 0x12da33bc55d056e)) (q (w 0x13c433b878904d6 0x165c40d8825158a 0x17942f383c105ba 0x1f3c25184fd09f6) (w 0x1f343e287cb0f3a 0x141401d8817103e 0x12540c18b610a0e 0x2c4c27284e70b1e)))))) (q (q (q (q (q (w 0xee2be81310332 0x17b444b83ff16e1 0x1d2c3a984490946 0x88c5b085070a0a) (w 0x139c2c781310306 0x5454d42dd9626 0x33c060803a896f 0x1bbc3a9403b85ba)) (q (w 0x88c5b085050e96 0x139c2c781310306 0x141437742dd9626 0x163c098818316c2) (w 0x4400a85808bcf 0x17b60c9818f15be 0xb742f380c10d21 0x2c4c273803b099e))) (q (q (w 0x19de06086988bcf 0xec26782dd0bce 0x51c41987448077 0x8dc3a587530cae) (w 0x4c411182110a0e 0x1394273858f092a 0x7ac47980af03ea 0x51e589803b0afa)) (q (w 0x60c5b08505104d 0x17b211bc58f0262 0xb763e9874b0402 0xb740fa8449046d) (w 0x4c42be84e70076 0x5211bc2231626 0x1f8c3a9818f0402 0xec09a8147046e)))) (q (q (q (w 0x15f40988b130446 0x4400a85e28077 0x14620a3c7e30016 0x28fa11bc0070576) (w 0x11543ce42dd8572 0x179e3e5858f8f5e 0x2c4a2f6c2af08d1 0x2f145db46ef89ca)) (q (w 0x11dc0b981511536 0x4c40cb819115d6 0x1d3c2be8b131746 0x1bbc4cb82230076) (w 0x14e42a34173976a 0x12c40bc1130a73 0x119423c84ab05fa 0x4242238181027a))) (q (q (w 0x172c2ed8435085e 0x141c1c3859d0b22 0x1aa41148b610456 0x1d3c0ce862f0e8e) (w 0x9ac098857d0076 0x2ed43a5840b0e82 0x5cc3a689930446 0x104439f86ef0ea2)) (q (w 0x2ed401d874f0afa 0x7ac05d41738446 0x5ce589817303d7 0x2f14114c0471119) (w 0x15f458981730176 0x2dc20b9c2231746 0x1cfc3a0826b1206 0x2d840b9804900e2))))) (q (q (q (q (w 0x6743178bb50e96 0x4c42be803b0e9e 0x2a405d41738446 0x5cc115c06b0447) (w 0x2eca0b9c57d1626 0x15f40b9819b0076 0x10f417c403b8262 0x24840f9413182fe)) (q (w 0x15f61e684fe82e7 0x13fa377c1a713b5 0xd0425d4827891a 0x2d7c064892c8977) (w 0x12340588a40911b 0x2b160b082189483 0x2c008801501e1 0x6ec3634adf8842))) (q (q (w 0x2bc65b2870695d7 0x290e521824305e5 0x67c585caeb0435 0x6740be419f834a) (w 0x2c4e0e18216834b 0x27725b0c4c70435 0x11524eec5070a0a 0xeac2034b65872e)) (q (w 0x2ba412584e09747 0xc4441a424b9676 0x20d628385050742 0x2ed6125816315d1) (w 0x10c42f48027102d 0x2f1e0dd824a9787 0x7ec1cb80991075 0x2f2e0da81dc9077)))) (q (q (q (w 0x2f36431859305d1 0x2b449d83cd0ce5 0x141c28188c8979f 0x29c054864e9193) (w 0x4c6038813097a3 0x54008800b0c01 0x2c07647d78fae 0x2c35a4bd3802a)) (q (w 0x1e363c680150022 0x2f563c7810d0e09 0x2f5e02e803b0db9 0x1cbc39389fb0e49) (w 0x1bf24fdc7310e6a 0x1c4a5ecc03b045a 0x23825edc6fd027e 0x2c2df4bdd8a1a))) (q (q (w 0x22825efc011002a 0x2f8600880150016 0x2aaa5f1c50d1081 0x56c0be4aab8076) (w 0x1c125f2c0070062 0x6258ec713163a 0x1f0c5f04be78022 0x5400585808f87)) (q (w 0x16fa5f0c7d30022 0x2fa60068013002e 0x14ea56ec01515b9 0x4343f74aa99552) (w 0x107c2a04beb8e32 0x9ac15787e897db 0x1d3a5f7c2e705ca 0x27125f8c4011016))))))) (q (q (q (q (q (q (w 0x17c0d249c583f2 0x46e08d817e97e7 0xff252aca550945 0xe742c1830b08fa) (w 0x209427b85230732 0x218c30c892b112e 0xe645434bf58a12 0x11da543c4f709e6)) (q (w 0xe744eb4bf7857a 0x5b400f811693af 0x8c08a411782d6 0x2fe61cc8846822b) (w 0x2fee2908545022d 0x20da5fec10d0861 0x15144ba811706be 0x160c290852d0732))) (q (q (w 0x45e09f85230a76 0x216a2a2c4491785 0x180c54348378616 0x21ee43d821c950f) (w 0x5f25e1c5db08c9 0xae417b4bff80d2 0x300e06186869803 0x201a602c18b15b1)) (q (w 0xf2c4524807862a 0x301e22b8b18914b 0x5f226ac35909a9 0x30c3ce4c098092) (w 0x2dd441e4c0b8a2a 0x133c3d580c3015a 0x1eb4392803b09fa 0x1c1c05e865f03ee)))) (q (q (q (w 0x1c1e34387411816 0x2b401d8b7512e9 0x1c941ee80bd0f3a 0x1a1c38383c10f5a) (w 0x1e741ee86869817 0x1d043d68c0b0a2a 0x1742383c94d0e0e 0x267451f4c0b899e)) (q (w 0x171608585c4981b 0x135625e84d50981 0x148c29f85ff081a 0x1204257440d8a42) (w 0x9342d183a28a7f 0x57c0b184748747 0xca61948b5882c7 0x197c5ba8343131d))) (q (q (w 0x20e4301856f0f56 0xd0e056879d0a2a 0x2ea2d1c40b0981 0x21dc1a14b5982ea) (w 0x1d041a1c7250076 0x145454348778f4e 0x2fd62248bf4950f 0x2a1c297840b0a89)) (q (w 0x1e8c22488390c32 0x75401d86b70f3e 0x1c943d585150e0e 0x21f441b83348a8b) (w 0x145401d88390bca 0x1c9435b879f106f 0xec5fa4a8788be 0x1e7c3ad82330a2a))))) (q (q (q (q (w 0x1e8c543845f0d6e 0x1e74056872509ce 0x25d2543c7ab0e0e 0x133c4254bf58782) (w 0x11e452a84fb0732 0x112443e8335061a 0x8cc28a88390bca 0x1e7c3ad87a30a8a)) (q (w 0x1e74056803b0d6e 0x1e9427387250f56 0x1eb43a08707150e 0x139c383454590ee) (w 0x265c26f89ac90ef 0x12040b281010c3a 0x1c1a26fc5450f5a 0x29040aa461d89ca))) (q (q (w 0x265c4d68471008e 0x15140b284df0c3a 0x26820aac7ad0902 0x21dc0aa44df865a) (w 0x117c0c3883682ab 0x1514392879f0d6e 0x1e8c3a080ad0f3a 0x21dc0aa87a70f56)) (q (w 0x13dc1ae84d282ab 0x286c0dc435d89e6 0xc2c186811689a7 0xd0c3d3818710fa) (w 0x1e7c3ad88390c06 0x1c1c0ea803b0d6e 0x1eac3ce8515015a 0x6e208bc7a50e4a)))) (q (q (q (w 0xaa417a41b98596 0x1d040aa81168597 0x137c50841178a8a 0x185c308846882ab) (w 0xec41c43438816 0x18760e985008a8b 0x45a41bc45904c1 0x7e433d41179806)) (q (w 0x26960c289a490ef 0x1a6a508c567113d 0x27cc3fe4a1b817a 0x8ec11f838893e7) (w 0x5a40bf805c94ab 0x5a60c180490212 0x2652543c06f1691 0x1bc0c04b4984d6))) (q (q (w 0x1a645d08a5e981f 0xfe152803e94bf 0xa9c31983050c85 0xa9e183863e854b) (w 0x291e4c28a470ca5 0x14964c285250cad 0x1942608c3070c6d 0x2f4a609c657044e)) (q (w 0x9825e9c1070022 0x234a60ac3e10d9a 0x1f7c56e48d3821a 0x191c0fc862a8fbf) (w 0x116622c84b095bb 0x9de023846d04ed 0x18ba23ac2bd08e9 0x2ba260bc73f009a)))))) (q (q (q (q (q (w 0xf8c4664c1987aa 0x1aaa60dc25d04be 0x87a48cc919044e 0x15ba60ec6c717a6) (w 0x61432445698ad2 0x1cac3528220983f 0x107c20d84f09843 0x8645628bd29847)) (q (w 0x2b141ea86c6958b 0x1e7c35b822087ab 0x2c00a8be68d6f 0x2f9e1228a44958b) (w 0x1fda612c3c5108d 0x1b2c11049899312 0x2712613c2110fb2 0x2282614c50f030e))) (q (q (w 0x28c44f4c2b928a 0x30be5c587ee985b 0x13da5d2c10d1749 0x30c628a81f90722) (w 0x1a62619c26b0869 0x7e43cb487790ee 0xe443434c358e0a 0x30e61eb84fe986f)) (q (w 0x1b2c3ec8775108d 0xdce17e83729877 0x2f9e124801317cd 0x211a05ac0b50a3d) (w 0x57c5e94c3d8512 0x31060868b94987f 0x22bc12581a70d8d 0x31164af81da9887)))) (q (q (q (w 0x18b2623c1091555 0x1fda624c72f1716 0x1a62625c737027e 0x4fc3f94c4d8a1a) (w 0x4040d74c4f8e66 0x2a9439941af81fa 0x31461c88698954b 0x314e172804d0c91)) (q (w 0x3156348840b16b5 0x54008800b0d79 0x316613587ea98af 0x316e32e83a10f2d) (w 0x1cda62bc7b318ad 0xe843104c5d8742 0xff462d83070c8e 0x18f45624c5f87f6))) (q (q (w 0x3186224874a958b 0x318e33983a11009 0xffa62ecc5d0ca9 0x219c3ff4c65973e) (w 0x287c36c4c678c92 0x31ae6318c6498d3 0x208a41fc83f18cd 0xfec1fe8c5b060a)) (q (w 0x4fc3fc4c6787e6 0x1a3e3478bde98db 0x1eaa5efc03b0e71 0xcea617c647185e) (w 0xc34166882506be 0x25d430c84491096 0x404520433b97c6 0x31be24088b69483))))) (q (q (q (q (w 0x31c62738a41132e 0x1772639ca411615 0xf5c1dc821b079e 0xb6016807c8bbb) (w 0x31d63ca83070c89 0x31de42083110c91 0x2c5a636cc6d0e71 0x11da58bc5b1060e)) (q (w 0x20e44aa4c7982a6 0x18444bc846492ab 0x25e609f840b0782 0x18b263dc44912a9) (w 0x1cdc3978733161a 0x2fd65fa84fc98fb 0x2b6263fc59f08a9 0x269a2f5c1890bd6))) (q (q (w 0x112442a49a78892 0x32060c4812c90ab 0x214e5098ac710a5 0x188a509cc37107d) (w 0xbe4152485f90be 0x31243914ac785fa 0x32043ff4c378e4a 0x31263ff8bbb0c92)) (q (w 0x312263ecc7d0ca9 0x2ea624c3f316ea 0xdcc4024c8380da 0xdce41c88410c06) (w 0x3216323804d0f2d 0x2f425f8c16517e1 0x38c5f64bd1814a 0x321e063882e97db)))) (q (q (q (w 0x2d42117c03b045d 0xec4394b5184b2 0x15c61f8857090e7 0x301258dc3ef1635) (w 0x3240564c058a26 0x120e12e84829913 0x275a42ec51310b9 0x142c19a43eb87d6)) (q (w 0x201e1288806866b 0x269a49ec2271279 0x2eac49149a78a16 0x275e1ec84fc9247) (w 0xcc2229c41b08a5 0x3940a0433186c2 0x114620e84508283 0x234a4d2c2271349))) (q (q (w 0x8b461448d3845a 0x134e20e84d29853 0xa0a524c9531491 0x144409642839756) (w 0x2fbe1f68bee825b 0x166a4e2c2251389 0xfbc5e643e787ce 0xfa61f48a5e87df)) (q (w 0x120a00dc0e50035 0xec5e5448384a2 0x2176113885c8b37 0x275a1f5c50d07d5) (w 0x143c4d249d789ae 0xfb61f68a6c934b 0x1e5a4e2c50f1389 0xc1c1724a5f985e)))))))))) (q (q (q (q (w 0x2f2e0228abc94db 0x11cc10c84250d8d 0x95c03c4bcd924e 0x2e4e0548b9280f3) (w 0x2ef62508bbd0fd5 0xd441b1825b1451 0x126c3ad4c2f9642 0x16ba645c23b0ef2)) (q (w 0x193c00c85e3168e 0x24ac5de816c968f 0x16c42db852d11fe 0x1b415283ff0b7a) (w 0x7bc05d8049168e 0x139c0a981a708f2 0x70c6218aeb15d2 0x86c09e815f0376))) (q (q (w 0x32c59888af043a 0xfcc0638b750306 0x5845e945b78472 0x217e42f8840968f) (w 0x81410083d515d1 0xf5659888af0b6e 0x175a0d7c1af1769 0xdb41f1825505b2)) (q (w 0x16de08284ff09f6 0x184434b8c550d25 0x11e433e803b0c2e 0x139c1f9868f0b6e) (w 0x2fd22dbc165035e 0x2ef657084e10076 0x30dc278898d1411 0xec47f88250e6e)))) (q (q (w 0xfec4ba85b10b6a 0x13fc27d83c1099e 0x29c5db44f1820a 0x25cc5b986a71242) (w 0x16c401d88ff186e 0x2ede0b283fb12ea 0xd445b980a702e5 0xf041dc89bb1456)) (q (w 0x13c42458261176e 0xf3c4a98bbd020a 0x2abc27381a70b6e 0x32c0608165035e) (w 0x8e41f980c716ea 0xb9c3d51662 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760098310),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,45195780318025012126042923592379932686),(22,62871485216827957081940110),(29,516155),(31,1049431081818857606),(32,38689205292383034577305622),(37,100948516031621766676881415),(46,95663820357678),(60,1008923428546789520),(79,84122774093878),(86,1835103),(87,12416393279),(88,134706416681140),(90,14942272563558670942214),(112,80273610948643),(115,1378133375436873746),(117,873790146729820294),(118,873792345753075846),(119,873796743799586950),(120,124804368777350),(121,26911473698),(122,873791246241448070),(123,873793445264703622),(124,873797843311214726),(131,107214464712872),(137,1324087980348203014),(138,1324114368627269655),(139,12886425686),(141,792729753027199111),(147,100067437764751),(148,132505110683753),(149,1035927981128999046),(150,34155991763781452579602449),(152,1049453076279591087),(160,54979474079787),(163,98967590600824),(170,626470506366937860168909824145),(171,1053944579064430763),(172,1053937981860438154),(173,1053944578930204810),(174,1053944579064422538),(177,129206173704365),(180,423372453121941519),(185,4908922538359549823017977459228719),(187,14698619093),(198,4132521059414798778384),(207,8412584595156257611921),(210,1085463728873414798),(220,200118633341003),(227,1085491220020134095),(228,113809252540462),(229,1089971177462849682),(230,1089973376486105234),(231,12550873269),(235,1378133375638200343),(243,95667981131839),(244,72846488521905530851418279),(245,12416639118),(246,842273747042099351),(255,65974523314200),(261,869297544836251801),(266,916185041101089603360561643579),(272,6711361570),(273,12282085511),(276,7490202348875288789131),(277,12282355847),(279,1751935443647512622),(283,1058472370161959051),(293,9335142504363957059756),(294,14499591248083033849922),(311,100949106390483070995275783),(313,247614002861602096447494873094),(314,6937391252185562137352696987500616),(315,130305953980587),(317,1085481323139809415),(320,113263121064070),(321,72846340956976084891861126),(322,8486439136441897910466),(323,2596448044912654372142095438168120),(326,114363102445713),(330,1585329197751697487),(334,247615514129579597174357114886),(335,9335137988668561154249),(336,131957033410728),(338,1080977169931051089),(339,8486150848334338334799),(341,2028466290842674116885172300431366),(344,3724368744495445259213762556098501381221564482),(351,981897982156300426),(352,1053955576194228362),(353,1053962173263995018),(354,1053962173398212746),(357,936862535235256395),(365,130307833077937),(366,8412701699742423433355),(396,8412670175645416308881),(399,9298244509316563935374),(404,8892357580805304238225),(405,8892357587952331268290),(408,8855450582408893153424),(409,70729023428980979902275750),(410,13577348635934797389872),(413,174244678749431240544524034151255879729214),(415,132506990485703),(417,316947410622438425180424880170),(418,2332724718724998253256492586385414),(422,133055538430163),(423,119860996235410),(424,133055135768722),(425,133055538421906),(427,38689795628729638756933694),(430,113652751997893262736949304),(436,8892199938323725557814),(437,76473450479740094625972418),(440,626470506145563411690359947458),(441,5111763960416615366554608841769016),(443,11806425166163170754577),(445,1080959577744744497),(446,1860050425496748082),(450,113643491624267574021652505),(465,2434136767347830231678982132613144),(466,8412728726838417309849),(467,132502963167313),(468,15034163352),(470,932341891634348177),(472,12322848430735546228806),(483,30226576990133590396829762),(487,16980336853),(488,8412710713539151020189),(489,139104395944141),(490,599221316584826971583291310127),(496,9335079443521531822237),(499,316947410253454002462005059606),(500,106393072887286451007135831),(501,1585333595798102089),(502,34760233285634986286137366),(503,38688983890914605919617038),(512,1080943079768596527),(518,916111901088998416896095567906),(519,194621209395299),(520,8892366585255309992070),(521,73753441168069977045385394),(522,1859767),(523,16242262243),(531,134706416525492),(542,15637995687),(543,299615645461923308781659619353),(550,36573880323514957749043234),(552,4021867640762111950914),(553,540489686490611746),(554,12618090910408166268950),(556,1085481872895901865),(557,623994626214575619725585899720),(558,131957033337000),(570,1062978719373934731),(574,500915750973232424705161973518060919259202),(575,8892371093803075444872),(577,8892389116998885998797),(579,76473229087284363116740802),(580,139104463184045),(583,1080994218401956012),(584,1135037413930541228),(585,3547447),(589,12618090910408166268998),(590,1630361895557636173),(603,4624869764775942602002249773301894),(605,13651113095330339184727),(612,11437733460926311882774),(617,61579966644258),(618,13726043988680449474610),(621,76473598022154291630325941),(622,138554908754132),(623,1085497268072161425),(624,134706416484532),(631,911162559004888571988586995760),(636,1139544312227045589),(644,233105055793214),(651,1751936541212688390),(652,1035941727305842822),(653,12550815787),(654,1058448728514674830),(655,1823994135250616326),(656,26039058466),(657,27448344610),(658,105563317280823),(659,13892903047),(660,316946806048744554688426737712),(661,15101067328),(662,3547439),(663,3449191),(664,111225640025577860217970735),(665,3318031),(667,3186967),(668,19797934114),(669,237503102304318),(670,91277699689437103546294314),(671,1139543212648169648),(672,27112800290),(673,12550791341),(674,227057741840443),(676,38689906390261073732845630),(677,8301989711202151415872),(678,8412728729038447247554),(679,1026942225639629000),(680,166584602312766),(681,2810191),(682,5132046387855612774613661798432962),(683,3219763),(685,2028448957264014187374941544275986),(686,114363102478511),(687,864771402401169472),(688,2974031),(690,38689094494807957900247062),(691,12550791307),(692,11843651902539932491790),(693,3187015),(694,80273610948709),(696,12322888959833724805134),(699,3547457),(700,316949223531480426020239458329),(701,247613398103517356855681761286),(702,139104060448987),(703,14942313105852063088706),(704,1035908187906162790),(705,15052993570294320398402),(706,1089951383434608754),(707,1612416766616289318),(708,31737992514565309171515426),(709,3023183),(711,103371422700243763445039126),(712,3481935),(713,3514703),(715,3383639),(717,11437499272096421175318),(719,3514711),(721,13651108587333000773682),(722,3383643),(723,3416411),(725,3514715),(726,14697603155),(727,1080944184179867760),(732,1094481374629412998),(733,27808651550416138681237526),(735,85771705991302),(738,445886602833879058),(739,14698561741),(740,8855301946026721869968),(741,3481959),(744,139104597450987),(745,9335079442422691332290),(746,1612416766616289350),(747,8892393619499203035336),(748,12885680192),(749,3481963),(750,1139543761330069661),(751,132506990485680),(753,80273610948728),(755,103372086810108639601950742),(756,13208413754460270772294),(757,316946806048807612779791245329),(758,13355924648408021327914),(760,91277847263391892178780174),(761,105564525297722),(762,7084387452663326171179),(764,1139543212648243401),(766,36574175471422335386845231),(768,1053922586415644778),(770,316949224343182218854402818104),(771,105565062168634),(772,1103514964378476690),(774,15705358563),(775,1585386923722809424),(776,3416427),(777,316941969976585270539126980630),(778,3383667),(779,228707009282110),(780,230906032537662),(781,911181903773496907051444265040),(782,1139540462862246067),(783,7674777889749484298379),(787,122408203798455938494070850),(807,684627416971264024),(827,1581176),(839,98967590600860),(846,9335137992516986142927),(847,1139544312226996437),(849,819735405792378934),(851,837749804301860922),(853,864771402066083904),(856,100949254004974105169363023),(858,927821796849270862),(859,704570),(860,113643749955257344492765209),(862,981864992377716826),(864,8634112159971199967296),(865,623994626214575619725585907912),(867,1026919683100868776),(868,123709622485192),(870,139104395952333),(872,176480206962750),(874,139104395993293),(876,138550546104488),(881,34156139337734042256015377),(887,132504104657065),(899,12483739734),(949,1013430876666200264),(951,316949224343168704206558650393),(966,927840490828922958),(976,15369617503),(993,1008905284121591904),(1003,1053941280395296874),(1007,1089970077414260850),(1027,1035951624051876045),(1028,15200693613227263066160),(1029,864786795631353905),(1030,12322934001327489499206),(1031,196819561537603),(1032,196819561537571),(1033,68916778559838786648817806),(1034,113813010628689),(1035,3689592034413173293062),(1036,139104530170069),(1037,3383655),(1038,139103993299117),(1039,1035951067181686880),(1040,2629935),(1041,1080987066072694873),(1042,3449209),(1043,139104395952301),(1044,108211921663782136115421254),(1045,129204361674891),(1046,3383599),(1047,105565331505215),(1048,13577312604388730871887),(1049,299615645461932319830211756057),(1050,299616552525231895232242720785),(1051,72846377841457033391915177),(1052,227057741840446),(1053,316949223900415307494430392345),(1054,38690090862203211029659704),(1055,623994320662247343612918169662),(1056,4722803383716452892734),(1057,299615645461891774238419107865),(1058,8855473062466563088465),(1059,3689727158896883679266),(1060,316947410622438425180156444710),(1061,36574286196931022201487422),(1062,12618009843415447429145),(1063,129205167079599),(1064,15839617219),(1065,1090000317137961099),(1066,316949224232528776009104212016),(1067,120960977592459),(1068,133603213631658),(1069,490950640211165218),(1070,1441214007528063023),(1071,594258372277186309802670358590),(1072,16308986003),(1073,235304079048766),(1074,114363101986887),(1075,12987016787982040104977),(1076,105565599940671),(1077,113811266068646),(1078,102266795728959),(1079,284757342233196325944452268046),(1080,1914089222441615402),(1081,11142315338119512449038),(1082,102266258858047),(1083,100066027642937),(1084,8412728724089973891266),(1085,1630405876693950562),(1086,8356652372349728772538716756885552),(1087,8965991420966902775942),(1088,11437526296992653131814),(1089,134706416476306),(1090,139104596893867),(1091,995401077208334400),(1092,1139543212648366288),(1093,1139543212648317130),(1094,11677671470),(1095,80273610948694),(1096,819733752497750062),(1097,1134987380043857966),(1098,864791193812328511),(1099,3514721),(1100,2892097),(1101,3449143),(1102,16913219679),(1103,138548264124550),(1104,1008886590141939808),(1105,9335079445721964413122),(1106,123709756661965),(1107,113813011087535),(1108,14631419999),(1109,3481903),(1110,255044362479333145473217339406),(1111,2072805),(1112,8264798949191549976654),(1113,1085491219147604166),(1114,927821796849270879),(1115,8707921672960638042284),(1116,138552290304087),(1117,13826023519),(1118,113259362115600),(1119,113261375381550),(1120,15369715807),(1121,14765744323),(1122,3383607),(1123,13355960682153647882282),(1124,28714386544808844065030166),(1125,2810167),(1126,16980418780),(1127,3449175),(1128,3088727),(1129,38689426680315922522431502),(1130,9335079443522806939842),(1131,100062068416566),(1132,123157516853302),(1133,2892119),(1134,1008911881861857337),(1135,13892968598),(1136,4722803383716721328190),(1137,113811266068650),(1138,1135013220849098798),(1139,98967590600790),(1140,14315123807345938333762),(1141,120960977100942),(1142,131955220676703),(1143,126458467762271),(1144,1058448728581857446),(1145,11745280139),(1146,8486511180284925698087),(1147,1062978718233223343),(1148,132504104665263),(1149,1094504467595583658),(1150,139103322202322),(1151,3383631),(1152,2892111),(1153,29319698108434588064948238),(1154,116009685147786),(1155,1135030815182938224),(1156,16107962497),(1157,15033958529),(1158,123157517180982),(1159,936862533691826311),(1160,126457260597382),(1161,1040432130981970062),(1162,450396249506594822),(1163,13208413754460270542886),(1164,7084333430913241235519),(1165,8634085096041432768608),(1166,102816149790859),(1167,932347939015483531),(1168,1035923583082487942),(1169,1085497268004847784),(1170,12282290318),(1171,102816619602090),(1172,132505715417264),(1173,3481969),(1174,123156979982382),(1175,13872496542762679066649),(1176,1080987070167130256),(1177,3383659),(1178,127007553347719),(1179,869294795453210776),(1180,626470808782878213465190285513),(1181,119856968753176),(1182,11806492703664302841873),(1183,8486186851289478258712),(1184,8634058125577939419334),(1185,3449203),(1186,12550856851),(1187,7084382987553988771984),(1188,16308986039),(1189,8486484158686758821927),(1190,1581142),(1191,12550750259),(1192,15772115083),(1193,1794243),(1194,38690090808160015501213752),(1195,9298244509318241714380),(1196,7651246166),(1197,1058466322915647686),(1198,139104597319899),(1199,1531955),(1200,36574286156395327020269648),(1201,450396248902615046),(1202,113643749955256794804297784),(1203,837748151007264784),(1204,8486322025257252348046),(1205,3416435),(1206,123151745228855),(1207,7651115062),(1208,932356185822183558),(1209,120410416021643),(1210,4722803383716721393726),(1211,936862532081139847),(1212,1032518461565330853305585721391),(1213,8633913992245169733770),(1214,38689574245281106435366974),(1215,13873055053439984148568),(1216,12550594707),(1217,38689205292378636128141329),(1218,83567246254135),(1219,132504104665257),(1220,1053944579064004651),(1221,14698561629),(1222,8892357580805304344770),(1223,7626978365443625745080110658600985),(1224,14161502355),(1225,1163287),(1226,13208332681418425950255),(1227,16242229475),(1228,1058466322848465038),(1229,72846488503903778604712080),(1230,129207784038539),(1231,1053937981860438159),(1232,1085497268072218825),(1233,139102919475357),(1234,11806461178466844139537),(1235,111225640025575111036100625),(1236,76171219020335037466517712),(1237,113643749955255696299327544),(1238,1139543212648317098),(1239,16980476021),(1240,16980344949),(1241,1139544862318485724),(1242,134702725243050),(1243,107215269077047),(1244,13651108582383788974135),(1245,139102986346675),(1246,16979501149),(1247,264948488252807814149484716046),(1248,130303873360014),(1249,96218677321870),(1250,544987236320862256),(1251,16980541549),(1252,1139539913509396685),(1253,1139544312227004627),(1254,109413622153383),(1255,16443203765),(1256,100949475365906288218857546),(1257,13873000952519625441368),(1258,139102986608851),(1259,139104530211029),(1260,596758433233301074223645048888),(1261,106115154444457),(1262,12987052816778924646425),(1263,1035925232752582790),(1264,123708011561006),(1265,7121276478999942758446),(1266,12215001142),(1267,13892763787),(1268,113813011087499),(1269,1228815),(1270,14765744211),(1271,103371275130783227987025942),(1272,133605428519125),(1273,936845487570288749),(1274,8486439136441965019275),(1275,824254399454986286),(1276,120410080764051),(1277,4908922549543368046539117016072206),(1278,4132543606553617956898),(1279,2974039),(1280,284758853980834210783664201807),(1281,129207382008015),(1282,120960977674453),(1283,113813011087375),(1284,132506990542953),(1285,16980541533),(1286,1062978719844114637),(1287,16979435613),(1288,1135009922179809414),(1289,5111761478492498133157704335343678),(1290,12214255632),(1291,16443408563),(1292,139104396075228),(1293,2064537),(1294,11678195758),(1295,12550856885),(1296,132506990739537),(1297,103367400792108542938767439),(1298,9298244509318174605513),(1299,130306893635789),(1300,8634067138824441004170),(1301,73148646153823889913397452),(1302,11677728814),(1303,626464155521392693811075334200),(1304,25032425506),(1305,7084346957107501006992),(1306,6715398552734161813527),(1307,626470506330048875623198916802),(1308,819708463931842614),(1309,316947410474810426097557692478),(1310,8892393620597372199057),(1311,8412701699742960730254),(1312,139104463233197),(1313,1035947225267167434),(1314,8670987639222433071242),(1315,100065759207481),(1316,1026941125121343645),(1317,936862535503929483),(1318,1058470171206344843),(1319,124825391327876395779637327),(1320,299616854830487293131156373538),(1321,8265136760399987286172),(1322,1540282755446235158),(1323,680124364347875382),(1324,1058460275534053515),(1325,9298244509318241714379),(1326,13614273640482575417424),(1327,100953792367916138611089455),(1328,129207314800733),(1329,133603213615274),(1330,120960977641619),(1331,133605428519059),(1332,15772115119),(1333,8265132242503218659472),(1334,100948885029553636389298190),(1335,6715258910908740976686),(1336,10268860558),(1337,8486322025257252274310),(1338,106393737249317171698991158),(1339,106115154485424),(1340,1085463728604979342),(1341,114363102445743),(1342,15100985398),(1343,2454451367623817491130021256298518),(1344,70730204160225930346872970),(1345,8965991420966634381450),(1346,12215066678),(1347,1040445325188653191),(1348,71032804599555056316268682),(1349,896316391606640786),(1350,1049465169229701254),(1351,1085481323207401670),(1352,1103514961828012178),(1353,3894579199952133019351631327125518),(1354,15975159617400802197518),(1355,873796744135131270),(1356,13826007118),(1357,7158124910807975280774),(1358,13893132463),(1359,38688024552122086167093270),(1360,67707557569739948162424879),(1361,3800479675433942835218),(1362,8855274904080005603375),(1363,1878064824006098994),(1364,38689094494803559316799526),(1365,11437499272096421175334),(1366,594280740356535428058714669102),(1367,132504104665261),(1368,15033573472),(1369,12550529163),(1370,8929305058264664907793),(1371,14161174670),(1372,139102919409821),(1373,100615448510550),(1374,133055605457042),(1375,100065759912075),(1376,100614844530774),(1377,15033966688),(1378,810742502202146832),(1379,8855328947281171587153),(1380,1135023668021756098),(1381,76472970796835235696279746),(1382,1860114746121437222),(1383,28715198242080483931635737),(1384,14630510679),(1385,128108541304966),(1386,126458401448070),(1387,34156139337730742043402257),(1388,111225898279992691517685777),(1389,8929021365024385925136),(1390,819734301381173264),(1391,124806650757288),(1392,837768498281513018),(1393,8412526042313250930856),(1394,873801141846098054),(1395,85772108308569),(1396,139104463192244),(1397,8412557571359201657000),(1398,58035339234529919429312576),(1399,842274847426166951),(1400,100065759404086),(1401,12886155328),(1402,864757655418904640),(1403,1035933472713662528),(1404,1094480267869478976),(1405,8965982411016452440127),(1406,121510666330258),(1407,842273747377643667),(1408,1139543212312354989),(1409,11745280135),(1410,11678195775),(1411,981868288160776281),(1412,72846340947976033335263408),(1413,1026923531660001448),(1414,299615645461932319828600889361),(1415,12953534522),(1416,26599578134329822517215302),(1417,102816619511955),(1418,12953501750),(1419,106691282672723124969152526),(1420,1139543212648366256),(1421,12322906976431257542726),(1422,6774904225824438227951665614864398),(1423,96217066496016),(1424,1053962723422486666),(1425,138551351492671),(1426,7084360467906450227263),(1427,138550679429167),(1428,1089973926376145042),(1429,7600842267176534622342),(1430,981884786002575423),(1431,1008906383766847551),(1432,2064577),(1433,1080963977804906559),(1434,8486321992267675230262),(1435,29319845722928921511976982),(1436,819750799357239312),(1437,1139544862251368620),(1438,76473561182699992212930731),(1439,2920964119668687952105982143225870),(1440,102816216899727),(1441,1058470170803527855),(1442,8929269091047075922086),(1443,1067478468093370536),(1444,108202661326189092844003375),(1445,96768768532615),(1446,9335115476167445512386),(1447,8707921672962785788108),(1448,9298244509318174744777),(1449,38689574240771459292577806),(1450,72846193360509896266252482),(1451,16308986037),(1452,97318524510358),(1453,13355929156955920621615),(1454,837753099548024890),(1455,95667712892974),(1456,16443662523),(1457,106115086680118),(1458,103367622207080622914215958),(1459,5608467799828595417175),(1460,123155503849561),(1461,123155503587415),(1462,8634058125027579388042),(1463,1080981022584717456),(1464,12885688384),(1465,132505044328583),(1466,15033630809),(1467,702645111263797335),(1468,8929233021562488823895),(1469,96768768655499),(1470,105559626555456),(1471,128104850071694),(1472,8634058125027780444298),(1473,255044967790932805512935759894),(1474,6457112607209724887118),(1475,873801143792361606),(1476,127008626122806),(1477,100949106403997718168330257),(1478,139103322202314),(1479,134156257771574),(1480,188431),(1481,873798944500670602),(1482,13208386729564038815782),(1483,8670996655768946098318),(1484,12953436206),(1485,12282126478),(1486,68915892985501815422681256),(1487,1135020365459497041),(1488,927827294809759825),(1489,8302025741649512562840),(1490,108202698242195238399959087),(1491,579425459663898567307363958918),(1492,1085497818096336960),(1493,16175112368),(1494,8486434613047034208390),(1495,1135033563759697991),(1496,846827157684265896781592322130),(1497,16107708528),(1498,9335142504363957059761),(1500,279805582297415733729370300438),(1501,138553901064297),(1503,113811735830675),(1504,12886089792),(1505,1914089222441812010),(1506,7158160955548516860042),(1507,626470808745980204674035638444),(1508,8265069165717538734161),(1509,1089991516145967243),(1510,71032730672954527907659944),(1511,121506236194840),(1512,100615448510488),(1513,1026919682631098536),(1514,8486430115490425069607),(1515,102266259095598),(1516,102266795712559),(1517,8633913996085943459883),(1518,4464548966684787605566),(1519,16912957503),(1520,1035926881885814886),(1521,4464548966684519170110),(1522,70729023428980979902242951),(1523,129205704016046),(1524,1597596),(1525,1035927977906790439),(1526,27112939559),(1527,827014676888993628745944915982),(1528,1080969473349263407),(1529,132502896590993),(1530,76473560678247350487679038),(1531,1058470171944239243),(1532,299611716231621604707718938658),(1533,6125540270296251815459789973307426),(1534,13208337187768711438383),(1535,932341891634380939),(1536,986402681496125579),(1537,1843286),(1538,13577312602188029632529),(1539,9335137998015349260457),(1540,96768768688143),(1541,139104396075125),(1542,581900735574761486513669161099),(1543,932341341542989959),(1544,8043428987816060264527),(1545,864786796167815192),(1546,76473450448206100000424093),(1547,7600923328665922953231),(1548,1139543759182528685),(1549,1139536614840287388),(1550,1026923531458674856),(1551,1134986275297042479),(1552,1523770),(1553,1693423836756484184),(1554,247617327739705981197699530786),(1555,16107659376),(1556,4464621024277013389359),(1557,8264983618766773469280),(1558,1134991228871524490),(1559,8929278094398576541834),(1560,113643491624268673533354039),(1561,13208332681419566997542),(1562,927841584031473721),(1564,139104060399773),(1565,1080925488857841736),(1566,30226244908203468596461602),(1567,1026919682966642856),(1568,108203104088588605979025455),(1569,626470808524434624356239679660),(1570,11437823532918859292710),(1571,11437733490063571353655),(1572,5111761500857921015994965748858927),(1573,1053944575439527979),(1574,10470039649),(1575,8855491099955487432747),(1576,85768417255511),(1577,827020113882355420849712480303),(1579,981883686357368922),(1580,8855473044873370263623),(1581,927825092632322126),(1582,837753100084912186),(1583,871572052945076654060780372060),(1584,8486367031562886520896),(1585,138548666441817),(1586,871585957584250582256921067608),(1587,871582330806827767166415913052),(1588,1135009922716893352),(1589,871585957584286619852113453150),(1590,1135035761440448555),(1591,76473450479738993033724076),(1592,76473487400253686019449006),(1593,76473487400249837795860648),(1594,8929151952371149709393),(1595,623965305852213228159609012286),(1596,1058470170803527819),(1597,316949224232528776009641082936),(1598,4868347813515131247524137197322296),(1599,15827824379233628250134),(1600,316946806048821131826755395601),(1601,13892763783),(1602,927820696128970767),(1603,100067236323391),(1604,1253471),(1605,1540364119575298115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be39986e30c59 0x6bc278c03b10bd 0x31c420a88b708f2 0x8e40c181730912) (w 0x3041ea8b3102ca 0xfcc0638b750196 0x6be224812c82e7 0x1cbc39b862d0312)) (q (w 0x31c427384f10e66 0x2942278cb3102ca 0x4b441a847b089e 0x18b432a818915ae) (w 0x1cd4352872b0e6e 0xec39887330e3e 0x2904347444f90be 0x7d41028201089e))) (q (q (w 0xf5459884f102e6 0x31c5ba80cb0182 0x1b3426d417387e6 0x41608288d509fa) (w 0x5621eac4491901 0x13940b9444f82be 0x11ee0078bca82e7 0x5cc26dc0cf1585)) (q (w 0x13c64e3833482e7 0x2d1c0b08c4313b5 0x2ba4457821d0436 0x1b8e1e684068b6f) (w 0x190241ac0d90d35 0x62609f8c4f0312 0x1c9245bc40b07d9 0x31fc43149db96ba)))) (q (q (q (w 0x2b5e5dd895494a3 0x11545a3c26b0f69 0xc242b84b5d870e 0x2ef652a875a976f) (w 0x2da65b4881f12a9 0x30de3d283970cd5 0x8140b988e50471 0x239608c88f0840b)) (q (w 0x3ba478cb9311bd 0x63c36c4c438386 0xec33e821b0376 0x315450987ce98ab) (w 0x20fa509c199100a 0x1f3c63487390076 0x66450980d316ea 0x2b5c3ff4199831e))) (q (q (w 0x20945dd84f6907f 0x19243ff88670b6a 0x1a6c06b88050f9e 0x8e40fa820716ea) (w 0x5cc37d82050332 0x6661c887ac81af 0x2f3206bc4e701ad 0x6bc3944205829e)) (q (w 0xec399872f0c5a 0x1c941c88728835f 0x284e1cb866c8e4b 0x2b5e3d183970cd1) (w 0x5ea06bc83501ad 0x2eac571816115de 0x23e40cd82011246 0x1bea100c6fb0dde))))) (q (q (q (q (w 0x35a41ac20711f2 0x1f3a100c1730402 0x7d45ba8bdf06e6 0x8045eb88f90336) (w 0x139c0b980d7106a 0x1a411b40d7819e 0xdce0cc87ce8403 0x20d6218802704e5)) (q (w 0x21ca571cae70d15 0x5042324ae78a5a 0xe5c27b86031266 0x11e40fa82070ca2) (w 0x2ba45da840b0472 0x1bb41088a1f0de6 0x1be437a84490dee 0x4b40cf86288283))) (q (q (w 0x1bd437884490dd6 0x22344f081830df2 0x50424489e30472 0x22bc0b986e70de2) (w 0x31ca0a0c94901ae 0x5044a486ef115e 0x29dc2db414181ae 0x63c0c98b0a833f)) (q (w 0x67c06b8141115e 0x64c472419f81ae 0x265c0cf8489040a 0x2e720a0c0d70282) (w 0x67e377819b1602 0x2f5a0a0c4e50281 0x14820b9c14102e6 0xec117872b0d4a)))) (q (q (q (w 0x2dd4060885e840b 0x33c06580c7040a 0x8c40a0817302ca 0x60c278422f83aa) (w 0x212c2f284cf0472 0x1f243e287cd0a8a 0x2dd406b822f0e52 0x59406780c7040a)) (q (w 0x754118814102e6 0x1f245b487cc845f 0x2dd406081f510be 0x8bc10380cb040a) (w 0x5040b98165019e 0x5ea0a0c1d50462 0xe443e142058666 0x1f22103c8e7028e))) (q (q (w 0x8be3fe87a70722 0x67a199c7250e6d 0x5040b9819b1756 0xf341db40d781ae) (w 0x35e27380d68283 0x2dea0b9c14317a5 0x318c41f419f8232 0x13c605f869a876f)) (q (w 0x193a2dbc1fd0bf9 0x18ba376c6ab03fa 0x89c3a5874f07aa 0x1b7c0fe8aac8ddf) (w 0x1c9660983f30dde 0x1c9405f81e70ea9 0x1742788c4883cf 0x35c1f98b7503ce)))))) (q (q (q (q (q (w 0x13c60fe867283cf 0x209442e8c6109ed 0xffc2de85b50aee 0x7b60f681808f87) (w 0x70c0538aff03e5 0x1d5427883b6907f 0x79c4a28a10876f 0x79e06b83b717be)) (q (w 0x1d0c33081fd18f5 0x1bbc33c43b78f6a 0x2462278c0c5017a 0x23cc44f485f928a) (w 0x13c405780a5107e 0x2ea278c0d703ce 0x89c496488d9566 0x1bd2472c3f316fa))) (q (q (w 0x223a473c74f044e 0x2786052883f11e6 0x2bc278839111ca 0x211a0f3c1e701ae) (w 0x200c42584d10f02 0xc3461186d70fe2 0x20e45f186030616 0x15c02382f689e3)) (q (w 0xd5c17e8799043a 0x227a02bcbe318ee 0x79c02b89e3928a 0x211a02bc1990ffe) (w 0x203c408884b06be 0x2f7c27841998892 0x45a0f3c7ff00ae 0x79c06b84f18722)))) (q (q (q (w 0x62c0d7405780ae 0x139402b41af8c5a 0x1c9406b8bc080af 0x31437741e781ae) (w 0x239406b86df03ce 0x27b437441e781ae 0x2ec04a8b650706 0x277403083c10dce)) (q (w 0xc142cb88970dca 0x13dc41986030c16 0x35c60981fd0e4a 0x89c37884490dee) (w 0x4b431446ef83ce 0x35c37780c51016 0x79c11386f10892 0xe8450e8c128ddf))) (q (q (w 0x35c0f382270dde 0x251435541e79292 0x23ca377c0d70ace 0x2a6a392c013170e) (w 0xc1435a88e5953a 0x16045868833163e 0x1c944a2864f0dda 0x11240c5812c8ddb)) (q (w 0x23cc06285810032 0x1bb405780a5107e 0x2dd405789e0825b 0x4b4376c3f30722) (w 0x4b606b81e70dde 0x4240c0804711e1 0x29ec2ae82631086 0x17c17e83050e46))))) (q (q (q (q (w 0x19540fe8c7d1066 0x79e01d872f0e42 0xfcc0f380c5035d 0xec096871d10d2) (w 0xfcc19941af81ae 0x4b609681af0076 0x16bc0d7c013170d 0x25142d741e7814e)) (q (w 0x1bd40f3c1e711e6 0x4b43a78733044e 0x2c2a096c0d70076 0x92a377c21d0292) (w 0x71407789510292 0x87410d81c30376 0x1bd602b80d70e7a 0x17f464081fd0c41))) (q (q (w 0x7f43e147218892 0x1c863908669108a 0x1a442fe81fd0c95 0x35c390c721017e) (w 0x2dd437a812d00ba 0xf5400c46f587e6 0x2acc10d81c30b02 0x17405280bb018a)) (q (w 0x18d4528863687ab 0x5245e347258c8a 0x139410e821b02a6 0x86c0e180ec8f87) (w 0x4b41ea4833843a 0x1f0c02b43d58dea 0x1bd600b883280af 0xe4402b87c3911e)))) (q (q (q (w 0x18ba02bcc2707aa 0x112464083d59782 0x2dd4390805d0e96 0x4b402e83f301ae) (w 0xce41e086128e43 0x1c82309c3bf0776 0x11242f54721814a 0x17ae3a5855f0c5e)) (q (w 0x1742f5883910f9 0x14c03382a51016 0x17ae00780d70176 0x211a421ca5d0945) (w 0xc2c4078811083a 0x179443e852f0a62 0x11240c388390c32 0x4b439085ea908f))) (q (q (w 0x18bc5be8c808bd7 0xe841ab472180c2 0x1cc39f80c50cae 0x17405380bb0e42) (w 0x1d2c22480d70d56 0x17ae2f5812d01ae 0xe6419d84d11095 0x14c44078847083a)) (q (w 0x21542f2852f061a 0x11240c388390c32 0x211e15b8a448e43 0x19a2390c72100b9) (w 0x211442e81fd01a2 0x20e45f1856f0d22 0x15c39080d709e2 0x15e096805d0bd6))))))) (q (q (q (q (q (q (w 0x45a068c0bd0d29 0x1a522f5c0950706 0x7f449e472187ae 0x2fc05e86430cda) (w 0x20e42b7874f0d2a 0x15c096805d01ae 0xcec53d878e80af 0x2ef41c3845504c6)) (q (w 0x180c2cf82fd1846 0x20e44318be306ae 0xf044f783b69097 0x218c4ba884b0b3e) (w 0x2945ba81af022e 0x35c03280bb012a 0x6be02b812d07e6 0x308c30c852f0331))) (q (q (w 0x2fda0ccc8390c06 0xc340cc43b782a2 0x6665f189750616 0x664185c3910f85) (w 0x212c37a85809097 0x66627881988deb 0xe1c425c09511bd 0x1e3c03182f904c6)) (q (w 0xd5c2cf82fd108a 0x35c08b886317c6 0x35c37a819909e2 0x6660d78057025a) (w 0x1e4a0d7c14f1625 0x98c13582fd14f6 0x1e9c117838717c6 0x218c05d859f012a)))) (q (q (q (w 0x1bd63f583f300ca 0x17c152822f17c5 0x16bc05380bb11be 0x15c09683f30dea) (w 0x28c426a40578332 0x54c40087f70816 0x86c10e81b3038a 0x1f84369861712d6)) (q (w 0x20cc37c87ef044e 0x112c612412d8efe 0x219c25188e106b6 0x20e42f285b10622) (w 0x66405f86468333 0x1df436987bd0333 0x89c0c386990fc2 0x1be406b87530ffa))) (q (q (w 0x11a42168aa8838b 0x1e5c3fb8989101a 0xeec15482b9057a 0x184434c81c507ae) (w 0x89c43186170b26 0x1d4c3fe86f9030e 0x4b43f7880501ae 0x71602b80d70ea6)) (q (w 0x1f843be86d30331 0x1be40c382270d32 0xd0a0ccc0d70ea6 0x1e5c15b87f71312) (w 0xaa440087ab13a2 0x1ef41eb83bb14ce 0x164c34c88050332 0x1d4c37c822710c6))))) (q (q (q (q (w 0x4b40e285e301ae 0x15c3a987ef0ffa 0x2cfa096c56701ae 0x2dd43cb804900be) (w 0x1eac05788df0176 0x6661f9883f014e 0x15c096877f1065 0x191c5ba8866825b)) (q (w 0x16c41f980bf017a 0x1cdc34c803b1072 0x15e02b812d0ffa 0xfb2096c4e51001) (w 0x11c04a81c5929e 0xfb603385190176 0x2bdc18382af1621 0x1d2c20583ed0e7e))) (q (q (w 0x2fc31787410682 0xe4433f89510e9a 0xfb63a887430e82 0x23cc5f980a501bd) (w 0x19c432442d829a 0x167c17e86850936 0xe444318be31476 0x1a443438697044e)) (q (w 0x29433046798cf2 0x1bd6033898f0176 0x1e1c5ae80951119 0x180c2cf82fd0dea) (w 0xe444318be30ade 0x1e6c3dd82271072 0x10b44a486790dd2 0x712216c0d707e6)))) (q (q (q (w 0x1bdc37986e70816 0x126c32f41c58de2 0xbe40fe82630cde 0x15dc46782fd127a) (w 0x14ec30c8be30e4a 0x2545ba81c5044e 0x146405d8047017a 0x71605f83f300ce)) (q (w 0x18a413582af1305 0x24b437986e70dca 0x19e61f982270de2 0x74c270836f016d) (w 0x31941e084fd0436 0xdbe41c85b112ea 0x7b605d804703d9 0x10b40338519038a))) (q (q (w 0x15c06b894907da 0xdbe33c836e838b 0x108c212832f0955 0x644008825904ba) (w 0x19448e89271386 0x2fc0e2836f029a 0xfb421680bd16ea 0xfcc02b80d71292)) (q (w 0xdbe1358794838b 0x138610f81ef0175 0x7140a9c153133a 0x24f20e2c949132e) (w 0x315a33cc2270da2 0x24744e189270322 0x1ba2368c14d00ca 0x18dc0fe86d10cf2)))))) (q (q (q (q (q (w 0x2fc05e81c50cc2 0x15c06b83ed085a 0xa242bd41c59292 0x10b60238a4a87db) (w 0x217a02ac0550349 0xa242ad41a581ae 0xd041bf807f0982 0x200c3f8889f0816)) (q (w 0xf0c1e287f90f5a 0x25d45f18c8b1846 0x250c41288630b3e 0x168a2adc3730c32) (w 0x6cc2c085a38682 0x5c3ae87730ef6 0x18644a188330436 0x20ca0d2c1c5034a))) (q (q (w 0x278c2408471048a 0x7144cb8057034a 0x2ebc0248902834b 0x2efc05d86490f32) (w 0x1eb444f80a7017e 0x2802368c6ed0d36 0x86c50b8581138e 0x2a743b9877b0eb2)) (q (w 0x20cc12980170eba 0x1bb40d281c50da2 0x91407746d1834a 0x6bc0a7821f08ee) (w 0x156e1f9855a8ddb 0x94c10d8a1717e9 0x1bb4368855b1066 0x75410881c5132e)))) (q (q (q (w 0x25240e2830b034a 0x7144a286bc834b 0x113427b41a5834a 0xf0c1e281fd0c06) (w 0xe0c59b86550b2e 0x2ec1a08095014a 0x1cd403281170666 0x1c7438f86a50e5e)) (q (w 0xfcc06b803b10d2 0xaa42af82fa838b 0x4fc1a1873f04c6 0x1d443a68a230936) (w 0x167c007874b0e3a 0x27a2129c1170722 0xd0c1318baf0552 0x200c3fc87f10936))) (q (q (w 0xc2e431859f18da 0x11541c3836f0fd9 0x1a1405e865c86df 0x2f4334455b9446) (w 0x25042ad86d18d22 0x156e24d82630d9a 0x1a5c37ac0bd0cdd 0x20e42b7898f0ab6)) (q (w 0x2f8c17e83c10b3e 0x2094185886304a6 0x45c1c889750c32 0x6940e28bd701ae) (w 0x134c5ad425380ae 0x1fe436b87f10816 0x185c30887391006 0xa72185c975078a))))) (q (q (q (q (w 0xe0c36782710512 0x11543f68455070e 0x156e40e8c6e89a7 0x156c5d747259006) (w 0x265c52687250936 0x167c1e082fd0722 0xe44431897517c6 0x71406b8253022e)) (q (w 0x23ca129c057034a 0xf1461184d3012a 0x25d45f1859f104a 0x45c1c888630c32) (w 0x94c06b81a5038a 0x94e0c28872838b 0x22220e2c4e50389 0xf0417e89b312fe))) (q (q (w 0x18644ba8be3104a 0x67e0cb819e89a7 0x2744c786a90a2d 0x9414488e90a6e) (w 0xbf461184550936 0x263c37a455b9916 0x1ad2392c7510d2e 0x156c131807f1282)) (q (w 0x1c9417e849b1446 0x15bc36682fd03aa 0x12541858603038a 0xf141e183c100ae) (w 0x20e42d883ff07f6 0x2f5c431859f022e 0xc2e06b81a510d2 0x115424d802507d9)))) (q (q (q (w 0x1b142c087ed00fe 0x167c08b8c8b0616 0x308c1ff81c510c6 0xfec1e283c30c06) (w 0x35c43488390b62 0x94c310430b834a 0x13c418542538cd6 0xc2e27281a501ae)) (q (w 0x1b5c3c08c3d0935 0xf0c1e288030fca 0x218c4ba88410b3e 0x290463743ed8722) (w 0x156c1f681168ab7 0x69406b8869132e 0xc2e27280570616 0x2ec391804913f5))) (q (q (w 0xec3538bbf014e 0x263c05e864e87db 0x180c2b786ab0b7e 0xe4442082fd1072) (w 0x2744c7873e8cd7 0x27603f81d5177e 0x95412e82d70bad 0x27216bc94105e6)) (q (w 0x115424d80251476 0x2743628516813b 0x9414488e90a6e 0x308c17e84550936) (w 0x322c335872500fe 0x167c1e183c505fa 0x25d4420856f0c06 0xfb402b883910c6)))))))) (q (q (q (q (q (q (q (w 0x71418581170722 0x21ba012c0d7034a 0x29c05d87230092 0x120423882a9177e) (w 0x2f7c39786a70e6a 0x2761c889970076 0x227c24d8bbf175d 0xe44431859f1006)) (q (w 0xc2c02b8025013a 0x69406b8117038a 0xb545df82be813b 0x11c412280ed1432) (w 0x9404e8481135a 0x265c02b830b038a 0x96c18b8370804b 0x962728024813b))) (q (q (w 0x1eda0e2c61d0399 0x134c30b897512f2 0x1c9c01d87b50f7e 0x2fb2185c3910f76) (w 0x18dc218830f0afe 0x119409e8055089a 0x130425e8479067a 0x1ec43af81b3038a)) (q (w 0x18644a1852f0d76 0x1c9c01d86170c22 0x1e1a02ac7bb0816 0x2124131826b05ae) (w 0x15405281f30212 0x315c3db86610406 0x1efc58084d3131e 0x180c1e082cd05fa)))) (q (q (q (w 0x20e44ba88410ade 0xec3da80d70e86 0x67c1c887bb0e4e 0x45c1858bd70d7a) (w 0x5ea02ac05701ae 0x1e1a08cc1970232 0x95c161826b050a 0x4241a686cd1092)) (q (w 0x80c04881f3011e 0x28408c8015037a 0x263c0ad87b70cc2 0xbf43df8b0109a6) (w 0x21042b786030782 0x1d843a1883912ea 0x1c9c01d87b50f66 0x35c08b83910f76))) (q (q (w 0xc2c5eb8055001e 0x9406b8057022e 0x2af2012c4e5034a 0x23e0238055801e) (w 0x2464a9821d1066 0x7b2050c5671065 0x6960078abd008a 0x920dec00f10a5)) (q (w 0x95c22d41c58122 0x231c3fc41ed84be 0x97e3f8880318da 0xeec19c82a90429) (w 0x250c30883c10772 0x186430b89750816 0x1fc440187390ff2 0x2ec408b430b97be))))) (q (q (q (q (w 0xee41dd8339056e 0x218c4ba859f0782 0x940e2830b17be 0x714278430b81ae) (w 0x13f2185c0d70616 0x1162187c3c11106 0x7cc1b8892113be 0xbf4187808d0692)) (q (w 0x7d42f583c1119a 0xf041dc8a2f0672 0x944a989751082 0x15c18588630b3e) (w 0x13c406b81c510d2 0x1ae2187c1c501ae 0x16d441281fd135e 0x23cc46f82c0862f))) (q (q (w 0xc5c32a80a5067b 0x1cc4205846308f2 0xc5e2d889330552 0xaf42ef8b9316b1) (w 0xfec18b8481135a 0x171c1df85d30782 0x1cb41c889530772 0x1140238180862f)) (q (w 0xcf404581f10d4e 0x1c8a1a6c3bb0d9a 0xfec20885b1149e 0xce439783c1076a) (w 0xfb450c834c87db 0x1c743978735062e 0x45c1c889970076 0x9402b830f0616)))) (q (q (q (w 0xcf218bc1c501ae 0x1b3419c8383012a 0x167c1e083b90776 0xc5c43184d312ea) (w 0xc3c18581170722 0x71406b802500ae 0x71657b873e804b 0x1bb2012c4e50049)) (q (w 0x268c3aa430b876e 0xc5e20585ec861f 0x2540528b7508a9 0x1eac52f80670176) (w 0x1424467859107e6 0x178c3de88010c32 0x1be406b8753044e 0x1a621a6c4e5004a))) (q (q (w 0x941a683b7817e 0x1cdc01d8862869b 0x1f8c22a859f0dde 0x2945ba812d033e) (w 0xd3447987ab012a 0x1ef402b83f30bc6 0x3c419412d804a 0x20142ad8988833f)) (q (w 0x1be4113818502da 0xfb61db8646869b 0x14ec296819f069a 0x1243bf8057132e) (w 0x4b422cc0a70176 0x1be406b8753044e 0x29b2269c4e5004a 0x1fdc43182af0b26)))))) (q (q (q (q (q (w 0x66600786ed0332 0x9bc173828b0555 0x21042c983c314da 0x1cdc01d886311c2) (w 0x1f8436989970332 0xc1c01287ef00fe 0x17c3cb864709ca 0x2ec02484d3177e)) (q (w 0x943de812d014e 0x1a6415c8ab8825b 0x191c1a68805190a 0x14ec29683b70df2) (w 0x4b402b89970122 0x35c3a982270bc6 0x66627280250df2 0xe0c13882690689))) (q (q (w 0x25d42cf82cd070e 0x1cdc01d88631082 0x1df43698801034a 0x2543d587ef0fc2) (w 0xfcc47980a516ea 0x942f1819909ca 0x1dfc0cf412d825a 0x89c22c812c8333)) (q (w 0x9437c80d70ea6 0x15c408b419f89ca 0x1cdc01d88630b26 0x1fbc02480d70332) (w 0x2ec02f8647060e 0x67c5df8797014e 0x2b2096c025025a 0xfc43424199819a)))) (q (q (q (w 0x96c1e48a28833f 0x1c0568b2106a2 0x1b456041a58012 0x9a656880071152) (w 0x33c08b80c3033d 0x26b43cc426f815a 0x15bc416816d027a 0x10fc0fe88ed127a)) (q (w 0xfc43cb878f0cba 0xa2e0c285070a06 0x197c0fe85691279 0x22fc0c2828b0f56) (w 0x12403580c90bb2 0x9bc05d80cf034a 0x22f420a84e509ce 0x2a405685070a06))) (q (q (w 0x10fc32541998332 0x201421f8672834b 0x2a4641819884df 0x484037897a8333) (w 0x60409a81728517 0x24cc12f417382fe 0x6660cc826884bf 0x2392134c3cd0d35)) (q (w 0x22e408b434580e2 0x11240fe8528869b 0x101a1dbc5070a06 0xbca22cc0ad1146) (w 0x2572269c243048a 0x123a213c101084e 0xf3427f84271406 0x692278c0ad114a))))) (q (q (q (q (w 0x2a6a0d2c5d91016 0x25cc0d2807111d6 0x30c0648199022e 0xf3446180cd019e) (w 0x2adc57241a5815a 0xeec1dc82b905da 0x2b41e684071186 0x6944b985808a6f)) (q (w 0x299406481990a6e 0x1394278840710f2 0x2b41e688cd1186 0x21e453285e30b5e) (w 0x13940cc84f1080e 0xf3442b88cd1186 0x10fc32e41a5815a 0x62c08b83f10f1e))) (q (q (w 0x1cc2ec88bd0dda 0x22d447580cf019a 0x289c1d2848f057a 0x230c4cb84ff084e) (w 0x6941dd88ed119a 0x66427280ad079a 0x45c1f8865c887f 0x1cc1bb86ed03fa)) (q (w 0x22d42f788eb0aee 0x28ac23c82bd0942 0x22f45b7818b09fe 0x32406780cd0bb2) (w 0x10fc20382fd05a6 0xeec47689970a06 0x139405683cd034a 0xfc43cb443f8332)))) (q (q (q (w 0x6960d2843f0f56 0x2b41f8c0c30d35 0x2e8a0d2c1a5087f 0x123e056825505a6) (w 0x2b229bc0cf0699 0x6942b4cad11806 0x116c2118a5a834b 0x255c21186c288b7)) (q (w 0x277c4a381f28aff 0xd4404683ab1252 0x29ec05c83b902ee 0x2b5421380cf05f2) (w 0x71c06688c3074a 0xc840cc83cd119a 0x69405684e5100e 0x116c1518a5a82ef))) (q (q (w 0x180a1d2ca43056e 0x7f41c286fb04be 0x227c4a28117100a 0x2b4c5478a7b0552) (w 0x6644d4857f088e 0x2f3c4b984e5100e 0x33c2ec81c70192 0x2b41908177074a)) (q (w 0x244522425f834a 0xe164cb82b70822 0xe144ab842304bd 0xc840cc80c912e6) (w 0x69405684e5100e 0xdac16b417782ee 0x27614f8ad5013a 0x8d42b7893310f5))))))) (q (q (q (q (q (q (w 0x102c58484790306 0xb5c3d28ad3067e 0x116447785070a06 0x7f408b81c707b2) (w 0x1d7404e80cf0bb2 0x24ec05683211182 0x97e56887ab1912 0x122409b814f0355)) (q (w 0x97c29f8a37135a 0x33c06683d9022e 0xc840cc809d038e 0x1ea446081a5015a) (w 0x13944cb8ad10eba 0x2760bb889d02ee 0x5de21184250955 0xdac1dc83611455))) (q (q (w 0xf3446184e50d9a 0x1e8445480ad034a 0x7b4515425f813a 0x1cc0d7834c83db) (w 0x7b415e88b511d6 0x13941dd80cd04be 0x69406781991152 0x123a0f6c0ad013a)) (q (w 0xeec06481ed04b6 0x100c04e80ad1152 0x14dc05641ed815a 0x4c00b88b484bf) (w 0x6bc24884ae853f 0x87c039814302ea 0x22d405381c30176 0xf340cc80cd04be)))) (q (q (q (w 0x2b40d281ed080e 0x87a0d7c09d1152 0x11c27042bd83de 0x3c55e82d79796) (w 0xf34272825f035e 0x22a405681ed080e 0xf3c19541af813a 0x66414f87a1035e)) (q (w 0x27405681a51152 0x299416b88b483db 0x6bc19583c90776 0x13940cc829f0f42) (w 0x27405681a51152 0x27604e81ed04be 0x2720ccc06714b1 0x69638d809d89ce))) (q (q (w 0x13ea0d7c2b900a9 0x30c34a41ed88da 0xf2c1e48ac884bf 0xb5e37180ac853f) (w 0x22a445d854d0ed5 0x101c50280ad0f42 0x1e8445488bb0a9a 0xe5c32e434d815a)) (q (w 0xa7c269834c870b 0x2b4203856905ae 0xd3655f80ba853f 0x3242018a050755) (w 0xa7e2b4829f015a 0x1eb21d2c18b076d 0x67c34343ab9172 0xee4262895c833f))))) (q (q (q (q (w 0x1e121dbc0ad079a 0xc24382865d159e 0xddc2b9892b0942 0x111447681090316) (w 0x13a423c848108d6 0xedc1dd84ff1456 0x22f412b82550a06 0x33c2ec8a47019a)) (q (w 0x2b41e6809d0192 0xeac16b82990546 0x3d216bc569053e 0x12141df81ab0696) (w 0x9e414d833f0506 0xadc4ad81990aba 0x33c0668257049e 0xb5c5b98569015a))) (q (q (w 0x22b43f84199853e 0x1c438d86490df6 0x6645a8831f0092 0x291c06682d7053e) (w 0x27406480cf0bb2 0x6662b480ad079a 0x1fc43ff818b04dd 0x3240cc87ad0c92)) (q (w 0x138c06785d9019a 0x6662b480ad079a 0x6435188ad0b01 0x1b41dc834b0392) (w 0x101c14c88130092 0x93c271819910ae 0x15a414f825904ae 0x176452380cd05ae)))) (q (q (q (w 0x27405680c9019e 0x15a41e6843e8333 0x94c32a426f815a 0x15bc04c882d0ca2) (w 0x1c1c0d282351192 0x24a44c884f106f6 0x42407581270772 0x3342838503088a)) (q (w 0x32406785d9148e 0x105c151809d015a 0x204c033806d0092 0x93c12c82570532) (w 0xa644ad8a7b09d2 0xa7c0cc826f080e 0x27405682d70ad2 0x6666028640824f))) (q (q (w 0x1c143158c050e29 0x2b4061819e834b 0x56c07d89cc833f 0xbf41d2428392f6) (w 0x30c3484299824e 0x18f414c8666853f 0xa8e5c388de8533 0xb5e3ed877704c1)) (q (w 0x2b40938907033d 0x1f6c3bb82d71596 0xc8418a826f0ad2 0x49c056819f0636) (w 0x98414c87d285af 0xdea14cc34709c6 0xa8429481370236 0xbf42838503088e)))))) (q (q (q (q (q (w 0x1f8c1304377824e 0x2d12130c3470532 0x291c1bb8261082e 0x176406480ab120a) (w 0xbac06780bb156e 0x230c1dc83bb05da 0x9bc2b4809d10ae 0xc6c1918321062a)) (q (w 0xb5c09380ad033e 0x49e2408b4e813b 0x15a4130c2b71719 0x2b404e843f033e) (w 0x2b629286fe813b 0xff20cfc19d0c5d 0x274183804d162e 0x1e645cf8c5284df))) (q (q (w 0x15440b84299813a 0x6216bc09d021a 0x143c34c42eb809a 0x159437f43158cfe) (w 0x25d218dc09d015a 0xd1e04e87af160e 0x294a1bbc4810bbd 0x2d342eb43a584aa)) (q (w 0x291c11a43ab8902 0xf2645783e0876f 0xf2e31f810d0c55 0x8740e081430d8d) (w 0x159c2dc43d98436 0x100e5bf845c87c3 0x3b2208c0d3041d 0x43438a4423829a)))) (q (q (q (w 0xe941d544258fd6 0x22bc1d544279836 0x10fe04e86048757 0xffa1bfc09d06fd) (w 0x2741fd43ff813a 0x116604e886687f7 0xff21d9c09d0765 0x2741fc43fd813a)) (q (w 0xfde04e83f687f3 0xe221c3c09d070d 0x2741c14389813a 0xe0604e83808707) (w 0xb9222ec09d10f9 0x27417342e5813a 0xb8e04e82e285cf 0x25d2174c09d05d1))) (q (q (w 0x2742b2446b813a 0x123e04e8578890b 0x20f2248c09d1071 0x27429d44c5813a) (w 0x13c604e861889c3 0x218a281c09d0c2d 0x2742844507813a 0x14de04e876e8a13)) (q (w 0xac21d8c09d0761 0x2742a242b1813a 0x17604e805c8a77 0x210213ac09d04e9) (w 0x2744244545813a 0x152604e85488a9b 0x2c322a8c09d12c1 0x274470455d813a))))) (q (q (q (q (w 0x15a604e8b1c8acb 0x27122b9c09d17ad 0x2745f14579813a 0x16e604e8bdc8aff) (w 0x2aa21a1c09d0685 0x27446945c7813a 0x5a604e81688ba7 0x317a2ecc09d14a9)) (q (w 0x27463545eb813a 0x181604e8c668bdf 0xcea30bc09d1851 0x27463d433b813a) (w 0x187604e8b5c8c33 0x255231ec09d14d9 0x2745de4667813a 0x35e04e80d68cd7))) (q (q (w 0x92343c09d1085 0x27433c4025813a 0xdbe04e836e8cf3 0xd5a02bc09d00ad) (w 0x2741434357813a 0x1b0e04e8854850f 0x28ba309c09d0c25 0x27409646cd813a)) (q (w 0x4b62cf8386813b 0x108612484210655 0x4aa371c10d0e35 0x1e92377c17d0062) (w 0x160a392c2af17de 0x1a5a1cdc39b073e 0x22641ff439f8182 0x1dae06186968e5b)))) (q (q (q (w 0x1dbe17f83c507f9 0x1a5a3d0c51b02e1 0x1cb449e47a9817a 0x141c44b83f68e5b) (w 0x1e521fbc50d0722 0x2a4427e42f385e6 0xffc48082e68f6b 0x143440047bb860a)) (q (w 0x1f8e1838b708fa7 0xc1c58883910ea5 0x9ac157852b0e8a 0x254435543d587aa) (w 0x240a403c0a70152 0x16457b862f16fa 0x1cf40e180ef0abe 0x714549480d8092))) (q (q (w 0x2403680590abe 0x1245be8753004a 0x201c28284e70176 0x20762cb83829027) (w 0x130241cc4550e85 0x205c21a46158c2a 0x21061a083d4907b 0x16c2421c0250ea5)) (q (w 0xec30346158c2a 0x1cfa044c0890c0f 0x98c5b6884995f2 0x13d43018597070e) (w 0x141439e8413099e 0x16ea209c753105e 0x2bb22ddc2af15f2 0x104c3a781c1032e))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c056839714fe 0x225404a89691696 0x2db439f80a30cae 0x20bc04486ab006e) (w 0x138c3a5803b0e3a 0x2542dd83390827 0x2db439f87430e9a 0x20bc04486ab006e)) (q (w 0x233c5b287528b77 0x1d441a083b30b52 0x28c32b80950b76 0xdc5b6873f055e) (w 0x1d0c41780890d56 0x1ed410d45bb8e9a 0xf523dac03b0e3a 0x138c209874b0672))) (q (q (w 0x16ec1e087b50e9a 0x20bc5b6873f0eaa 0x2243a186ab006e 0xf545798abe87ab) (w 0xf4413d8b2087ab 0x86c0e880b7076a 0x1cf43a4800b0362 0x2ca205bc03b0e3a)) (q (w 0x2d2c05b81d181fa 0x159c35588950a86 0x37c417803b0e3a 0x1c742b386ab0146) (w 0xd4205bc82f0076 0x29ec59082c104b6 0x184c5a580b700f6 0x25428287450726)))) (q (q (q (w 0x1aac0518657006e 0xec38e83d50ace 0x6c205bc089105e 0x334487832103a2) (w 0x159c3558b4b0a86 0x30bc417803b0e3a 0x20bc0448567016e 0x2de01d871d07aa)) (q (w 0x74620289f10a95 0x165c4268339061d 0x37c1c983ff0b62 0xbf403d81d10e8a) (w 0x141416f890f1696 0x2dc1ea882f0dfe 0x22435580a30cae 0x18bc0ce874e83a3))) (q (q (w 0x16c41ff8307060a 0xe4c42685971696 0x195c41786ff0a0a 0x65c1ec427b8146) (w 0x1c744178749061f 0x11e44e544138076 0x14142508755110e 0x165c42483888a97)) (q (w 0x1d3c184854b0bca 0x2545a581830826 0x18bc05b83af105e 0xce413d8745019a) (w 0x74439f83d51642 0x420e8c0890d56 0x7040a685431386 0x2dc0e8814d043e))))) (q (q (q (q (w 0x22444a882f0e92 0x20bc534803b0e3a 0x1c7205bc03b0e3a 0x2dc0e8c03b1292) (w 0x210402a874284f7 0x1d3404480a90d56 0xec38e80b7100e 0x169c1d940558ea2)) (q (w 0x139c3a543d58b32 0x2dc13d873f00aa 0x2e405b80a912e2 0x11c01d85f280ab) (w 0x2dc05486ab00aa 0x18244ae40558112 0x1d143aa8089879a 0x1c004821b101a))) (q (q (w 0xec38e80550176 0xec38e809109ce 0x29a459040b789ca 0x19444a8607011a) (w 0x2dc41788df0176 0x1d0c01d871d00aa 0x9ee4c88b20816f 0x183c3a284870ea9)) (q (w 0x1d2417288ff0b62 0x104e05b83af0e7a 0x1d3c3a286c916a9 0x96c2098309060e) (w 0x11415f82c504aa 0x15439e87490176 0xaa416f80b7075e 0x16c43078b70857f)))) (q (q (q (w 0x2dc1d782e511fe 0x105441742c58fc6 0x104e5d488f708e2 0xabc3a683090e9e) (w 0x121e01d871d016e 0x104e01d84130e39 0x139c0d9884f105d 0x12d420489970982)) (q (w 0x17942cb8a228a97 0x202c27384a10e96 0x11c40a78479105e 0x1c7405b850508ee) (w 0x154c51145a78076 0x152c2d345538ae2 0x2dc1a0803b0e3a 0x195c1cb84130e9e))) (q (q (w 0x1d3403a896b0192 0xb1424380b7055e 0x75c25f4413857e 0x147c4b284d10ab2) (w 0x204282803b0556 0x9b42cb882508aa 0x240c2d885b504ca 0x104c3a283910c1e)) (q (w 0xebc39d86a90e8e 0xb1424380b70682 0x2d92040c96b057e 0x3240ebc6570132) (w 0xebc37f860f0e8a 0xb9c0e284e7016e 0x2042d9858d0b32 0xb7c15f82c5090e)))))) (q (q (q (q (q (w 0xafe02a80ba8103 0x2f0431780810092 0xb1602a88de8103 0x1c7405d89450abd) (w 0xb1441780550076 0x20ca040c0810e7e 0x1cf405d806d00ce 0xb1602a803b0e3a)) (q (w 0x1d4a209c1790439 0x2bec05d40818102 0x2043a88055090f 0x206040875109ca) (w 0x21043a6881316e1 0x139c3a582c50e7e 0xec38e81d10ea2 0x233c0eb41d1816e))) (q (q (w 0xecc3a285a90192 0x2041e082af137e 0x18bc05b83410dfe 0x20bc46f873f1782) (w 0x1d32040c05503a2 0xafc024808114d2 0x20bc3a8803b0e3a 0x121a040c75303a2)) (q (w 0x156040805503a2 0x1d02040c07b066d 0x115c1b8405580aa 0x95412d83270906) (w 0x74641b8a36816f 0x13f20cfc19f0dbd 0x2adc1a841d7939e 0xb160b7805c857f)))) (q (q (q (w 0x2e008800b096d 0x56c00380691759 0x1c5d6401182ae 0x5ea034c159133e) (w 0x30c18a41578dde 0x23e0478158862b 0xc9e32b80990dfd 0xdc633880990e31)) (q (w 0x28aa056ca470159 0x139c38a4483879a 0x12de4f5886e890f 0x15c218ac3151215) (w 0x1dca28fc4650ac2 0x101449c454b90a2 0xb922acc3cd1146 0x1244404458d85fa))) (q (q (w 0x16a61a083888b4f 0x2d322d9c0671801 0x1722ddc48110a2 0x226c62245f3905e) (w 0x128c24885e48c0f 0x183e0fe865c8c13 0x1282364cc350e7d 0x24ac27746df8316)) (q (w 0x15e2277c5090b4e 0x167c1c446ef8316 0x1f8e0c385a68f6b 0x140a392c72505c9) (w 0xc942574807954e 0x203615b83be9013 0x1ada409c8710a11 0x12c235bc7070422))))) (q (q (q (q (w 0xcc140470788ae 0xa062ed85088067 0xffa41bc08d0395 0x74c1254841860a) (w 0x214e0a188499676 0x5fc25882ef0889 0x21564da84fa85df 0x5fc22282970065)) (q (w 0xce22b811d0e0e 0x204a14bc5930a0d 0x82447c4813855e 0x6960d286fe8413) (w 0xc5448680d90cf5 0xbec03686a281b3 0x2c45c7485f93f2 0xadc0ac810102c2))) (q (q (w 0x138c0d7885f09c6 0x5c40c48aa490bf 0x17a43a5418982de 0x142c4d5871090c7) (w 0xa5c35848658e32 0x15bc301898e8d63 0x21a6442871a90cf 0x2e3a437c4cf02b6)) (q (w 0x2a5c4878b4b05b6 0x1c0c19e886f0436 0xb5402382c1099e 0xcf44348158867b) (w 0x87219ec047099e 0x12445ec885f90be 0x16c417880711122 0xf0438580d907f6)))) (q (q (q (w 0x217a178c2df1712 0x1c0c10d8a97006e 0xec37e82d50582 0xcf44e9844490bf) (w 0x1c0c5c3821d006a 0x209427184170e32 0x36438583fb0b6a 0x10141e0809f15e2)) (q (w 0xcf616a82c105f2 0x217c19e827f170d 0xb04381803b0dfa 0x1c6a19ec0bb05aa) (w 0x1c0c387827911aa 0x1014235870a90bf 0x27c578885f05f2 0x3641e080bb067a))) (q (q (w 0xbc219ec2d50582 0xb54160833d14fa 0x21b42b38c868583 0x1c2c5c486ff08d6) (w 0x2ec55f80c9018e 0x3641e082c1008a 0x213c01a8a96808b 0x11451f40358a3a)) (q (w 0xa8a160c7030e1e 0x2dfc0d842a38e06 0x105c22242d58952 0x1c3c18742f189c6) (w 0x1c6c27c8878861f 0xc3c38a855d0e16 0x1c442748719015a 0x2c5416d82d505e2))))))) (q (q (q (q (q (q (w 0x237c381870f006a 0x1c403d862b0ca6 0x225c1908a74861f 0xedc30c85750e2a) (w 0xbf438c8af1015a 0x115219ec6ff062a 0x15761c983ff11b6 0xcf601d81830679)) (q (w 0xb5419e84450e21 0x25ec4cc846f162a 0x57c03d830f0dfa 0x2d2c4878c0f05f6) (w 0x237c29380a3006e 0x60216ac00700e2 0xc3e0388a730886 0xbdc18780470505))) (q (q (w 0x2a2a19ec07105f2 0xa0c00789e7150a 0xb541518071061e 0x23ac160812a8507) (w 0x1a8c4bd82c301f6 0xbec169804702b6 0xa8c19e80710506 0x114475412b85aa)) (q (w 0x2afa022c6a30586 0x29cc02289e7150a 0xa0c17d82d30256 0xb541518071067a) (w 0x6c42ae8b62808b 0x25404f807b0ca6 0x138c38b89c311be 0x1c2417e86b701b2)))) (q (q (q (w 0x11cc25389c11332 0x29ec0c08a730882 0xc3c17d82bb11c6 0x1ee16a804500e2) (w 0xec58a83150a89 0x1c2c52b812b8dfa 0xa8c17e88df14fa 0x11403d81510d46)) (q (w 0x10e456941b185aa 0xc4438a871b1112 0x4ac33d80bf0c56 0x1c2c46f86a314ae) (w 0xbe416a81510546 0x11403d80710362 0x65c08d404594fa 0x9ac096850680f7))) (q (q (w 0x4b61a58b208257 0x236c0d8ca3907fd 0x282c1d9428388aa 0x1ae438d82ab099e) (w 0x194c056809712ca 0xd0406c86a10e1a 0x9b458a8a850e32 0x1694412849b04ca)) (q (w 0xa0c2d885b50b2e 0x235c06c81b101b2 0x29f438580450e0a 0xeec1b182be812f) (w 0x15c41548049077e 0x9ac25a88ff05c6 0x9b653e88d88363 0x111c2c184d10aa1))))) (q (q (q (q (w 0x5e41568445000a 0x87c31e826304ca 0xce4046804906fe 0x105c590807f156e) (w 0x12c5348713185e 0x14ec37e85670922 0x12d435087010e1a 0x1c4438c859711fe)) (q (w 0x9b41ff85b10362 0x36404b8709060e 0x1143828a7d0e16 0x1c5a002c6b7142a) (w 0x1f2025c00510c2 0x5340bf86a30056 0x18ac38a8bf3033a 0xbf45378307060a))) (q (q (w 0x1c2c022870502ca 0x1a8a015c04b14fa 0x102025c04b1606 0x23cc025407d81b2) (w 0x2364385807d012a 0x138c388826b14fa 0x25bc02287050e2e 0x2b32015c02b000a)) (q (w 0x5fc25888670212 0x32c0ce86530dfe 0xc143158715018a 0x59417e8a6f060e) (w 0x29f446c87190e16 0x1c5c271871104d6 0x144b780450e0a 0x1601586fd0076)))) (q (q (q (w 0x14022c03b0a89 0x36446c802b0dfa 0xdfa002ca7d0e16 0x1c0f3402b853a) (w 0x1f615784b68097 0x12c0e18b030b5d 0x5345c9404b8436 0x12e10e804b0eee)) (q (w 0x25e24d834107a9 0x1c7206cc28108d1 0x6b20d8c73703f2 0x248a0d6c0f701ea) (w 0x5aa0f3c0fb091a 0x9f4222416b830e 0x18840fd864684cb 0x9f6465859a84db))) (q (q (w 0xa061cb8099070e 0x8f412084630ee1 0xc742aa898c8507 0xa8e15b8c0c853b) (w 0x222213dc00f04f5 0x2ea156c53f026e 0x260405d42c19726 0x5ec0c886c685ab)) (q (w 0x16fa08cc1bb0232 0x1e120ddc7650186 0x1e543c8878f0b46 0x246c3e2430f8f0e) (w 0xf561c98620867b 0x233c23585ad0705 0x9ac2d4443989e2 0xf341ed82c28883)))))) (q (q (q (q (q (w 0x129e41c874087b7 0x1bcc37888b70dd1 0x15225bc6f70dce 0xc5428384d1844e) (w 0xa945e487c88aa3 0x10fe286843e854b 0xb9a2aac4d30eb1 0xa4422945a58612)) (q (w 0x4bc0e78bd28b53 0x18f604c83868b6b 0x2c3c02a46b98726 0x2e1a387c03b044a) (w 0x229c38788df006e 0x2a745c34839953a 0x214c1f283b890bf 0x24c410d83d9057e))) (q (q (w 0x2a04169819b0326 0x243c5a580350302 0x217c0038527006e 0x3040658071153a) (w 0x2d2c5c24035819e 0xafe038817f123e 0x243c12c825d066d 0xafc0cd885f006a)) (q (w 0x1544c080cf0196 0x1c3c03880bb044a 0x2a6402a40359072 0x1545cc8035044a) (w 0x157201ac225045a 0x194402386e9102a 0x2944fb86e70122 0x72405d80950152)))) (q (q (q (w 0x141410e821b0386 0x1b9437b803b0dba 0x8dc1cb84b684b3 0x27dc37380890df2) (w 0x70c0e480bb012a 0x324328821b0366 0x1bac01d86dd09ce 0x1b72044c6e504b2)) (q (w 0x1bec044803b1292 0x35a044c0350db6 0x134458a84d10a0a 0x12044c0350112) (w 0x244a01ac089006a 0x2a745e2820102a2 0x8a428c420180e2 0x2a745e280a909ce))) (q (q (w 0x22401a88df00e2 0x1ac4a286b48453 0xec11487230176 0x2242b380350112) (w 0x96601d82290e46 0xec39187590141 0x22401a82590152 0x91417d40358452)) (q (w 0x30462640898486 0x33c060868b01ae 0x1d442d1874281af 0x8a63a6874b0e82) (w 0xfea12cc0b301bd 0xe441ff42bf8722 0xcde0c38c4e85a7 0x14f21f2c26b122d))))) (q (q (q (q (w 0x144442044b7845a 0x157648180348a7b 0x5aa012c50d0049 0x3c096416b844e) (w 0x5de0bb85d6825b 0x89e4fa84d30509 0xd2142c8af1699 0x144434345d79706)) (q (w 0x1b6e5dc80348d0f 0x2da07fc0ff03a1 0xc5442140b784ba 0x2e083800a83a3) (w 0xa02083c41b13f9 0x1c45d3425d83f6 0x144e28985288503 0xca294c50b0d85))) (q (q (w 0x14541434033832e 0xc6e18a831a850f 0xbda287c50f0d99 0x186228ac32300c2) (w 0x8b416b450b8a16 0x2de12880b685af 0xa8a30cc5110f75 0x14441ab42a38026)) (q (w 0xc6e02a831a86af 0x1332288c1011831 0x1bc08d44cd96c2 0x46e0518b0280df) (w 0x21740c188e300b9 0x7ec21f46c3846a 0xb9c5a3879a887f 0x22bc60e46cd8e4a)))) (q (q (q (w 0x1b9614b8bb68dbb 0xffa387c1850c71 0x26ec363472598c6 0x19cc497871a8d8f) (w 0x1cda3cdc7cf100a 0x13123ddc65503fa 0x62c277481583f6 0x6c60d886fc9073)) (q (w 0x1c543a781f90ff9 0x210e1ab87fc9083 0x1814429c8970a0d 0x217e09f85ec8c0b) (w 0x19743cb8c5b0b6d 0xba22dbc78f0f26 0x16ea2b0c5ed0ac2 0x13f434d486186ee))) (q (q (w 0x1b8e37187f090d3 0xdfa436c44d020d 0xc84216486f84d6 0x46c53886aa90e3) (w 0x1d141c9843890f7 0x25432b87410a56 0x15418a88df10f6 0x1d2439e82dd00e2)) (q (w 0x31643c9474980e2 0x45e4a6811690f7 0x1cfa43ec8af11a9 0x18b2442c74f060a) (w 0xc14399488d817e 0xb2411e82b09123 0x22561c881168563 0x2cea44ec0950909)))))))) (q (q (q (q (q (q (w 0xd0429b48a5939e 0x219657888648a6f 0xc52454c0071501 0x164417448ad819e) (w 0x102c2f448b58a12 0x22bc2da48b784d6 0x219e1cb88668b6b 0x3fa45cc1a70e0d)) (q (w 0x1b7a07fc48109f2 0x61c25046df8612 0x22f64a485109177 0x19fa41ac835085d) (w 0x7ec0fe867b01ae 0x1e5c42187cc917f 0x23065d085449087 0x206245fc8bf0c95))) (q (q (w 0x102c39743df87be 0x2cd438948198e62 0x231e1c885449187 0x60453980391151) (w 0x4fc25b48a980e2 0xdae1e9836a9193 0x242465c59305d1 0xab40d540919292)) (q (w 0x2bdc45a48d38a7e 0x1d341578055062a 0x283409348b58e86 0xc845f841278902) (w 0x4ec01f43238646 0x4ee2dd8888807f 0x320a46bc3070a89 0x35c35588d98152)))) (q (q (q (w 0x233646686c691b7 0x1e7a470c1830b4d 0x10643d887dd0976 0xe441bf44bb883e) (w 0x1fbc16987c48f3f 0x22bc3f342d38f46 0xdee1bd85a68f47 0x7ca167c2cf10b5)) (q (w 0x80e61f8aeb0406 0x25da3d8c59f0705 0x19e431c47e7805e 0x1c00488da90b7) (w 0x73627281cc91cb 0x1d1431784590e9d 0x7360e681f291d7 0x24a145c0070515))) (q (q (w 0x119a049c0b301fa 0x3f42e440b385c2 0x1344277857e8b93 0x16fa277c1870462) (w 0x4a2476c0a70152 0x3244ed412985fa 0x162e2c58ad891df 0x1c2c331883b0f99)) (q (w 0x88c3bd80a091e3 0x88e3a882250e2e 0x1dee01d821b0e69 0x88c03580650b09) (w 0xec39a80d70386 0xe7c3a841c38ef6 0x70e0e18717044a 0x8b426880d70e2d))))) (q (q (q (q (w 0xa120e1c1c30dee 0xe843d54223863a 0xa8e15188468b0b 0xc5437b81c30fc5) (w 0x1cd61cf875103fa 0xe7c18a81c310a5 0xd7c148886c8ef7 0xffc16684c50cce)) (q (w 0x1de4367877b07f6 0x1d440fe83150386 0x19bc39a83a1073e 0xc0c2c142919002) (w 0xe6c23585450786 0xe6e28388970ede 0xc5433c81fd1001 0x1bdc1cf87510c8a))) (q (q (w 0x7f41d0872c873f 0xe7e1cf866e8b07 0xe7c14880cd0f95 0x9ac1c883868523) (w 0x1bde52088d2873f 0x1c5a148c7a90521 0x9dc27f472d9862 0x4740cb82ee84ef)) (q (w 0x7ec0ef42ef88ae 0x18f61cb863c8e6b 0x11aa3bdc8610a7d 0x66c55a47a98782) (w 0x214e148875115b6 0x218617d80471501 0x244428c80471701 0x19bc5bc858490db)))) (q (q (q (w 0x1a5c2a280bd07e6 0x1bd22c2c7d30386 0x169c34b880103fa 0x1fb234bc1c30fa6) (w 0x4241318443122e 0x191403183ad05f2 0xa4418283110f2a 0x940ab43ad85fa)) (q (w 0x1e520abc1790062 0x5f417c813d0166 0x10f43f6843302ae 0x176c14881330876) (w 0x111c25784790a12 0x20041d687fb0962 0x70c3e984f10a5e 0xbca059c58505fa))) (q (q (w 0xaa417e826305c2 0x2564273872c8267 0x4cc21981578fda 0x2cc0bd813d08ce) (w 0x14242ed88250522 0x14fc3fa84af08f2 0xeb43fd84b1088e 0x1f4c278852f1002)) (q (w 0x60c2c282fd0386 0xa3c5fc40b38d2e 0x16c63a41338cce 0x7e438b802511b2) (w 0xb1c0ab84290266 0x5ec0bf813d08ce 0x1fd422380b30212 0x12bc29f84b108f2)))))) (q (q (q (q (q (w 0x1b3c40083ad0ff6 0x209414887dd0ef2 0x14242ed84f10a5e 0x161417e81c30fa6) (w 0x9202dc6970306 0x200a059c1210246 0xe84333405b80b6 0x8e410481f50cde)) (q (w 0xa440e1848d0fbe 0x111c25788010fa6 0x16c3a888530962 0x1fec401858505fa) (w 0x4ce2c28795060a 0x12c4099805f16fd 0x1e5463a83050ff6 0x16c42982fd0522))) (q (q (w 0xeb43fd41338b0a 0x5fc17c843d0962 0x13c4297829100c6 0x214c17e81c30fa6) (w 0x4cc2c2880100b6 0x1fec09884b080c7 0x4cc03186450622 0x161417e805b10a6)) (q (w 0x1294222405b8522 0x16c3b587ca80c7 0x7f41cb850e80b7 0x95424581768263) (w 0x55e2c585a48267 0x16a0e1c2971635 0xf14474420989c6 0x143433842558786)))) (q (q (q (w 0x92c1778032851f 0x73c20b8511041e 0x16d4541817e8523 0x8e42a1821d029a) (w 0xb8606085be852f 0xa5c00b8013001a 0x298c26c8b3c852f 0x66c0c9818f0dba)) (q (w 0x9145a1418f852e 0x29a459d42978492 0x64c36e89cf0336 0x53c105829085df) (w 0xbbc11c80d7043a 0x63c06b84e9031e 0x57c49b418f8a86 0x82e063821d01ae))) (q (q (w 0x1f143e4844911e1 0xa4648487cd11ea 0x35c27e84c709d1 0x24245ba821b0f52) (w 0x33c0c7805d0522 0x1c52148c0d70d6e 0x1c42177c66d0132 0x28d2179c6f1045a)) (q (w 0x23fc17985d71716 0xc1406585b11672 0xd45978b330a7a 0x63c06b86b70522) (w 0x175a148c0cf16ea 0x1574183804d146a 0xbcc065826b1672 0xbce06b8035165e))))) (q (q (q (w 0x2c521d6c0c10c95 0xeb404c843b81ae 0x13a21d6c0d70d6e 0x8e40d386dd16ae) (w 0x10f610580d703ea 0xbf427e83c107f1 0x4e410d84b1098e 0x2d5c36e81a70472)) (q (w 0xfe610580d709d2 0x10f40ef8563112e 0xa44179805d021a 0x35c35b80cf16ea) (w 0x10f626d83ad031e 0x110e249895f03b9 0x1fbc0fd83f90b7a 0x2dd414882f3087a))) (q (q (w 0x63c06b86b7019e 0x261a21ec4db075a 0x2d5c0ef86dd03ea 0xfe42de84e90926) (w 0x43426d83ad0416 0xbcc02e843d0cd2 0x1adc0678b750522 0x102179c18f01ae)) (q (w 0x8721fcc26b060e 0x2d5c1b4877b00d2 0x18ac1fc870509d2 0xbcc48687110196) (w 0x2dd414883ad09b6 0x63c45786b7019e 0x148c0d70416 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,12215246902),(5,8412526041763293757582),(8,8634112168222302503083),(10,1026919682631073939),(12,657604719695413264),(13,45195780318025012126042923592379932686),(18,1035928528602734689),(21,56826525286097205461726660409856114694),(22,62871485216827957081940110),(25,8892371099300566261929),(26,639039),(29,516155),(31,128102769434758),(32,38689205292383034577305622),(34,576514084523606075),(37,1080966727188471920),(42,12885426239),(43,8855473083909187567713),(45,1982578),(46,11677450286),(49,72846525428928118129041574),(52,8634112168221497196715),(55,932341891634372743),(60,1008923428546789520),(61,1085463728806281351),(62,371416772350995155627658633295),(64,8855446076609772716209),(68,13893132430),(71,8929278094396429271211),(72,120409074098310),(73,4381525416582241217224683948228744),(75,34760011924706101771714630),(78,1035928528602792033),(79,84122774093878),(80,873801144329429126),(86,105565331324985),(87,12416393279),(88,134706416681140),(89,824254950284402785),(90,14942272563558670942214),(91,9335137998014946844841),(104,16107380848),(107,1581239),(108,4722848421910810181674),(112,80273610948643),(115,1378133375436873746),(117,873790146729820294),(118,873792345753075846),(119,873796743799586950),(120,124804368777350),(121,26911473698),(122,873791246241448070),(123,873793445264703622),(124,873797843311214726),(127,626471111014333120970506125481),(130,9335137989217176010933),(131,504460889471647778),(137,1324087980348203014),(138,1324114368627269655),(139,1523798),(140,596756014607177867081553363110),(141,11745304711),(147,76473450479738995382894798),(148,132498466873425),(149,38689426653311919024750614),(150,1094503367010009235),(152,76472675203001115533099033),(153,1139543212312625357),(157,9335137998015416795336),(160,1139534415481422026),(163,98967590600824),(169,1058470169796862091),(170,626470506366937860168909824145),(171,316946806048740053836638593038),(172,1053937981860438154),(173,1053944578930204810),(174,1053944579064422538),(177,129206173704365),(180,34088149114895),(181,11142342363015744405542),(185,68915671633582329186009230),(187,1085497268005109960),(196,6125881982250684735367682497757198),(198,4132521059414798778384),(199,139101174456495),(204,911194596387658596399815712833),(207,8892195431967533416464),(210,911196412064140109638250856502),(214,594269858843580798572375916678),(215,133055605497995),(216,864793395250806841),(220,200118633341003),(221,878282200948195424),(222,133056679338123),(225,38689574240771459292643390),(226,1035941176878358592),(227,1085491220020134095),(228,113809252540462),(229,1089971177462849682),(230,56221839838157080735432850),(231,12550873269),(232,8486367065649156202560),(235,139102986395829),(243,1139543212312363181),(244,72846488521905530851418279),(245,12416639118),(246,1139544861915570347),(255,65974523314200),(256,1058459724167897239),(257,37886791143605540932545076570524688534),(258,8633913992795529773222),(259,1008905284121591897),(260,1892466),(261,12953542829),(266,916185041101089603360561643579),(272,6711361570),(273,9335137998563628933314),(275,1035942277397676171),(276,916148777717380262760439873586),(277,12282355847),(279,131956428636249),(283,1058472370161959051),(293,9335142504363957059756),(294,14499591248083033849922),(297,6125867102185684126416274194628622),(298,117269494288334069109948482),(300,4543794599350173905208281385795720),(302,36574249186331140179812377),(303,16107970672),(304,1139539913442287823),(306,8560329705973458714759),(308,123709890977948),(310,684626312023171088),(311,38689205310393034637434897),(313,247614002861602096447494873094),(314,846849518089030855946956030024),(315,1139531665829879979),(317,1053962723153895571),(318,12654984380961251581974),(320,70730646931628243079479430),(321,199027308986435),(322,1139540462124204226),(323,36574175444400737622671416),(325,8634008573885799587975),(326,114363102445713),(327,83571541549080),(328,1139537162515472536),(330,1585329197751697487),(331,129205704024239),(332,100954604024655380287668271),(334,626470506330030856275813327042),(335,15436882022),(336,131957033410728),(337,71032804635591001771557038),(338,1080987069696835665),(339,8486150848334338334799),(341,2028466290842674116885172300431366),(342,1139543212648169641),(344,454634856505789181738788928763192979030086),(350,102816619511959),(351,12987084355170791555159),(352,873798944500596874),(353,1053962173263995018),(354,11142617080943813640206),(357,936862535235256395),(359,490950640211206178),(361,12987543778959712632912),(362,12550561934),(363,4722830383870988599310),(365,130307833077937),(366,8412701699742423433355),(368,106112671105158),(369,1504246261309063238),(370,1504246261309063182),(371,1504246261309030414),(372,1504245711217672206),(373,44131105699797614385815567),(375,8855256894083166822423),(376,1053969871657287846),(389,71032730817071915745009798),(391,916148777717380262761379512370),(394,1572993),(395,109412029908202684592807978),(396,8412670175645416308881),(397,7084369463003828338710),(399,9298244509316563935374),(401,8301976199303757439023),(403,7084369463005371957271),(404,8892357580805304238225),(405,8892357587952331268290),(408,8855450582408893153424),(409,123157785288762),(410,13577348635934797389872),(411,72544183090809514660061227),(413,21270102386405180730532719012201644094),(414,8634112177563386011744),(415,132506990485703),(417,38689869460746876731506730),(418,932341339932147846),(419,67707889363452889427296318),(422,100065759838347),(423,119860996235410),(424,133055135768722),(425,133055538421906),(427,508960090113040446),(430,113652751997893262736949304),(437,76473450479740094760296642),(439,846824135369716858559388114966),(440,819738703118917655),(441,138553498476633),(443,1139543212648112304),(445,72541969292404120854446136),(446,1860050425496748082),(447,1540279456911474758),(448,12617969311018801217558),(449,1540279456911474710),(450,7600743172038122463310),(451,1540279456911376406),(452,1540278906820018198),(461,8275540061166663158907882950869017),(463,103367622153040725921095702),(465,2434136767347830231678982132613144),(466,1008927827197239452),(467,132502963167313),(468,15034163352),(469,9335137998015282348226),(472,1504253408134668358),(473,1558296054712647754),(475,96720780868630680720359472),(483,30226576990133590396829762),(484,1139532215182966941),(485,8486322008206566809616),(487,16980336853),(488,8412710713539151020189),(489,139104395944141),(490,5608458770086332391440),(492,1094500066327388328),(493,9335106467319728660618),(495,139104530112669),(496,1094481374629716102),(498,108203325476538537428508710),(499,316947410253454002462005059606),(500,106393072887286451007135831),(501,1585333595798102089),(502,983056),(503,38688983890914605919617038),(504,2064609),(507,4464548965584940433470),(509,1585337444088905816),(510,1585337444088905808),(511,1585337444088873040),(512,1080943079768596527),(513,1080992017096761486),(518,916111901088998416896095567906),(519,194621209395299),(520,7121276478450589565085),(521,102816082616463),(522,1859767),(523,16242262243),(528,1085492319867273425),(529,7158178969948368552070),(530,8855473083357954695207),(531,5132046387855686584112353558151324),(534,114363102224523),(540,66193411427281365165916182),(541,1581110),(543,36574286124867380446683161),(544,103367400792108542871592982),(545,15975722575051408990230),(550,36573880323514957749043234),(551,1053939631262097546),(552,4021867640762111950914),(553,540489686490611746),(554,12618090910408166268950),(556,1585329197751664657),(557,76171219020333936612565192),(558,1020099166546597742856454520880),(565,576514084792107070),(570,1062978719373934731),(573,133055604973707),(574,500915750973232424705161973518060919259202),(575,8892371093803075444872),(577,626470808524578760987007107276),(578,4722645736836559159318),(579,131956898398262),(580,139104463184045),(583,38690090731581227435180057),(584,27717009470),(585,3547447),(589,12618090910408166268998),(590,1630361895557636173),(595,103371201222221288081719318),(603,11142297321521979711530),(605,203425893269605),(610,4722911482202137542712),(612,11437733460926311882774),(614,1094498968359362738),(616,12885418031),(617,13960339651),(618,13726043988680449474610),(622,138554908754132),(623,1085497268072161425),(624,28992077886),(631,38690090848694060878143535),(632,28186771518),(636,1139544312227045589),(641,27918336062),(643,28723642430),(644,28455206974),(645,4464621029226359275576),(647,76472675203001665288912952),(649,34155991687204314250936368),(650,123708951314577),(651,1751936541212688390),(652,1035941727305842822),(653,12550815787),(654,1058448728514674830),(655,2190765187496243285937433220562958),(656,26039058466),(657,27448344610),(658,105563317280823),(659,13892903047),(660,4464621029225822404656),(661,15101067328),(662,3547439),(663,3449191),(664,111225640025577860217970735),(665,3318031),(667,316949224343263281998092230681),(668,19797934114),(669,27717009467),(670,1585329197751664719),(671,1139543212648169648),(672,27112800290),(673,12550791341),(674,576514084523606078),(676,4722888963654916128830),(677,15839289450),(678,38689869460746876463071270),(679,1026942225639629000),(680,28724166703),(681,284757342233196325944519417870),(682,13960241230),(683,3219763),(684,5132048865549338369752181948137666),(685,76473487400253688703828142),(686,3579064705553996587022),(687,864771402401169472),(688,264948790447315183715521740814),(690,576514084792041534),(691,12550791307),(692,827014676003959742973000204302),(693,3187015),(694,80273610948709),(696,12322888959833724805134),(697,12483674158),(699,3547457),(700,66524816007216),(701,247613398103517356855681761286),(702,139104060448987),(703,544988887132012606),(704,1035908187906162790),(705,316949223642129366913835540497),(707,1612416766616289318),(708,31737992514565309171515426),(710,1504317179809054734),(711,103371422700243763445039126),(712,3481935),(713,3514703),(715,3383639),(717,11437499272096421175318),(719,3514711),(721,111829881547431942942285874),(723,576496490592534576),(724,540489686490685474),(725,3514715),(726,14697603155),(727,1080944184179867760),(729,120410483581067),(731,594280739692353531972369784879),(732,544988887400448062),(733,9335137998015148204232),(735,85771705991302),(738,445886602833879058),(739,4722645732437975711782),(740,1080969475833340048),(741,3481959),(744,139104597450987),(745,4722830383871055749134),(746,1612416766616289350),(748,188022327369750),(749,3481963),(750,1139543761330069661),(751,132506990485680),(753,80273610948728),(755,103372086810108639601950742),(756,13208413754460270772294),(757,106393072869272052497653852),(758,13355924648408021327914),(759,106394770212925612774916193),(760,91277847263391892178780174),(761,105565331505198),(762,7084387452663326171179),(764,1139543212648243401),(766,36574175471422335386845231),(768,1053922586415644778),(770,72543149920053637432442942),(771,15533000717282379751462),(772,4722875446807511941168),(774,15705358563),(775,7600743172037384085561),(776,3416427),(777,66196141685020810497679382),(778,1589833896957722674),(779,544997681681326127),(780,4169401058206027399182),(781,911181903773496907051444265040),(782,846820508149126327687409426454),(783,7674777889749484298379),(787,122408203798455938494070850),(798,12618117929805699014681),(807,684627416971264024),(819,4722911475605067776056),(821,22951780374),(827,1581176),(828,576496490189807633),(835,4169432588351825379376),(839,98967590600860),(846,9335137992516986142927),(847,1139544312226996437),(849,819735405792378934),(851,837749804301860922),(853,864771402066083904),(856,316944992623171196288982704190),(858,927821796849270862),(859,1491030),(860,12618009843414642122777),(862,981864992377716826),(864,8634112159971199967296),(865,792344193326277940935551074360),(867,9335079442970366541992),(868,927847088569040953),(870,100953940049995798590119950),(872,15435874328),(874,139104395993293),(876,138550546104488),(877,34155954870290006558629910),(878,1139513522142937256),(879,111225898279994890541080593),(881,1135033562148757543),(882,316946806011882599434980302862),(886,71032730672954528108724358),(887,544997681681326097),(891,626470808782878207966558142608),(899,1085494517749383337),(903,8264789916149141086255),(912,1139542661952921712),(914,12987642818569096142928),(922,93696215411453014768295958),(932,986402130733948992),(951,12987084341976249262157),(957,1139543212648333488),(966,927840490828922958),(973,13873086573693197549684),(975,12618117935304398225478),(976,91280799264862891749457934),(977,229),(980,995365892903338046),(984,1932092624492707862),(986,1932092074401251350),(989,837753097937174585),(993,842273744894345302),(1003,1053941280395296874),(1009,4722875425365827190831),(1011,114363102060679),(1027,4722888963653842223154),(1028,1085497266461343889),(1029,864786795631353905),(1030,129207314825423),(1031,196819561537603),(1032,196819561537571),(1033,38689611206323248063561770),(1034,38690090862199910749888537),(1035,3689592034413173293062),(1036,8634112156672665083962),(1037,3383655),(1038,1860035030454779926),(1039,1035951067181686880),(1040,2629935),(1041,1080987066072694873),(1042,3449209),(1043,139104395952301),(1044,108211921663782136115421254),(1045,129204361674891),(1046,3383599),(1047,105565331505215),(1048,13577312604388730871887),(1049,873801144329126022),(1050,59485062437019639940397353020015870024),(1051,1089987120515678387),(1052,316949224232465717916732997649),(1053,316949223900415307494430392345),(1054,7261357683982152167595585436925958),(1055,842274297670394003),(1056,1080969475899916345),(1057,8855446074954867212350),(1058,8855473062466563088465),(1059,71032730817082911062605962),(1060,9335142504363957051564),(1061,13892968471),(1062,12618009843415447429145),(1063,129205167079599),(1064,15839617219),(1066,1139540460647653546),(1067,120960977592459),(1068,133603213631658),(1069,67705159137225995358502959),(1070,1441214007528063023),(1071,109411734719758510718410799),(1072,70730204160225930347110542),(1073,886434588447054839993682411584),(1074,113647513365787751465025590),(1075,1020135437826175645975858102297),(1076,16376365212),(1077,113811266068646),(1078,579425459663898580503449682054),(1079,12618036865563303231567),(1080,1085491219147350155),(1081,11142315338119512449038),(1082,102266258858047),(1083,100066027642937),(1084,8412728724089973891266),(1085,8855473096552094556231),(1086,1139532216458084546),(1087,8965991420966902775942),(1088,11437526296992653131814),(1089,134706416476306),(1090,8855365002463449587776),(1091,995401077208334400),(1092,1139543212648366288),(1093,1139543212648317130),(1094,102265117949968),(1095,80273610948694),(1096,8855274878243026100282),(1097,1134987380043857966),(1098,102262702350425),(1099,3514721),(1100,2892097),(1101,3449143),(1102,5571493205101207019570),(1103,138548264124550),(1104,1008886590141939808),(1105,9335079445721964413122),(1106,9335133493863013327020),(1107,113813011087535),(1108,70730646931628243549544618),(1109,3481903),(1110,1843329),(1111,2072805),(1112,8264798949191549976654),(1113,1085491219147604166),(1114,70730646931619990299213838),(1115,886401642377635721902182555727),(1116,1085494517749522601),(1117,111225898279994890608189487),(1118,139100771770541),(1119,85772108505145),(1120,62265435742893121473282110),(1121,8634112154473641828406),(1122,3383607),(1123,4722911471756710117438),(1124,91277847448039477437923375),(1125,1932087675817869326),(1126,1139531664017686696),(1127,3449175),(1128,3088727),(1130,9335079443522806939842),(1131,4722803380417313882129),(1132,13893034119),(1133,932345737978658880),(1134,1008911881861857337),(1135,13892968598),(1136,797207507151339576),(1137,113811266068650),(1138,113811735502912),(1139,1080969475363045439),(1141,106394327572154627270574144),(1142,100615784161418),(1143,123707541102650),(1145,11745280139),(1146,8486511180284925698087),(1148,132504104665263),(1149,1094504467595583658),(1150,139103322202322),(1151,3383631),(1152,2892111),(1156,16107962497),(1160,126457260597382),(1162,450396249506594822),(1163,13208413754460270542886),(1164,7084333430913241235519),(1169,1085497268004847784),(1170,12282290318),(1173,3481969),(1175,13872496542762679066649),(1176,1080987070167130256),(1178,127007553347719),(1182,11806492703664302841873),(1183,8486186851289478258712),(1185,3449203),(1186,12550856851),(1187,7084382987553988771984),(1188,16308986039),(1189,8486484158686758821927),(1192,15772115083),(1193,1794243),(1197,1058466322915647686),(1199,1531955),(1201,450396248902615046),(1203,837748151007264784),(1204,8486322025257252348046),(1205,3416435),(1206,123151745228855),(1213,8633913992245169733770),(1214,38689574245281106435366974),(1216,12550594707),(1218,83567246254135),(1221,14698561629),(1222,8892357580805304344770),(1224,14161502355),(1225,1163287),(1226,13208332681418425950255),(1227,16242229475),(1229,72846488503903778604712080),(1232,1085497268072218825),(1233,139102919475357),(1234,11806461178466844139537),(1235,111225640025575111036100625),(1238,1139543212648317098),(1240,16980344949),(1241,1139544862318485724),(1243,107215269077047),(1244,13651108582383788974135),(1246,16979501149),(1249,96218677321870),(1252,1139539913509396685),(1254,109413622153383),(1256,100949475365906288218857546),(1258,139102986608851),(1259,139104530211029),(1260,596758433233301074223645048888),(1266,12215001142),(1267,13892763787),(1269,1228815),(1270,14765744211),(1273,936845487570288749),(1275,824254399454986286),(1276,120410080764051),(1279,2974039),(1281,129207382008015),(1283,113813011087375),(1284,132506990542953),(1287,16979435613),(1289,8855121769051915493463),(1291,16443408563),(1292,139104396075228),(1293,2064537),(1296,132506990739537),(1297,103367400792108542938767439),(1298,9298244509318174605513),(1301,73148646153823889913397452),(1302,11677728814),(1305,7084346957107501006992),(1307,626470506330048875623198916802),(1309,316947410474810426097557692478),(1310,8892393620597372199057),(1311,8412701699742960730254),(1312,139104463233197),(1314,8670987639222433071242),(1315,100065759207481),(1316,1026941125121343645),(1325,9298244509318241714379),(1328,129207314800733),(1332,15772115119),(1333,8265132242503218659472),(1336,10268860558),(1337,8486322025257252274310),(1340,1085463728604979342),(1341,114363102445743),(1342,15100985398),(1347,1040445325188653191),(1348,71032804599555056316268682),(1350,1049465169229701254),(1354,15975159617400802197518),(1355,873796744135131270),(1357,7158124910807975280774),(1358,13893132463),(1359,38688024552122086167093270),(1360,67707557569739948162424879),(1361,3800479675433942835218),(1365,11437499272096421175334),(1367,132504104665261),(1368,15033573472),(1371,14161174670),(1372,139102919409821),(1373,100615448510550),(1374,133055605457042),(1375,100065759912075),(1377,15033966688),(1378,810742502202146832),(1379,8855328947281171587153),(1386,126458401448070),(1387,1035911485299933273),(1388,111225898279992691517685777),(1390,819734301381173264),(1391,124806650757288),(1392,837768498281513018),(1393,123155772538969),(1394,873801141846098054),(1395,15975362285431414972430),(1397,8412557571359201657000),(1400,100065759404086),(1401,12886155328),(1402,864757655418904640),(1404,1094480267869478976),(1406,121510666330258),(1408,1139543212312354989),(1410,11678195775),(1412,72846340947976033335263408),(1415,12953534522),(1418,12953501750),(1420,1139543212648366256),(1423,96217066496016),(1424,1053962723422486666),(1425,138551351492671),(1426,7084360467906450227263),(1427,138550679429167),(1429,7600842267176534622342),(1430,981884786002575423),(1431,1008906383766847551),(1432,2064577),(1440,102816216899727),(1444,108202661326189092844003375),(1445,96768768532615),(1449,38689574240771459292577806),(1450,72846193360509896266252482),(1451,16308986037),(1453,13355929156955920621615),(1455,95667712892974),(1458,103367622207080622914215958),(1459,5608467799828595417175),(1461,123155503587415),(1465,132505044328583),(1466,15033630809),(1467,702645111263797335),(1469,96768768655499),(1470,105559626555456),(1471,128104850071694),(1475,873801143792361606),(1477,100949106403997718168330257),(1480,188431),(1482,13208386729564038815782),(1483,8670996655768946098318),(1485,12282126478),(1487,1135020365459497041),(1490,108202698242195238399959087),(1493,16175112368),(1497,16107708528),(1498,9335142504363957059761),(1503,113811735830675),(1505,1914089222441812010),(1506,7158160955548516860042),(1512,100615448510488),(1513,1026919682631098536),(1514,8486430115490425069607),(1517,8633913996085943459883),(1520,1035926881885814886),(1522,70729023428980979902242951),(1523,129205704016046),(1524,1597596),(1525,1035927977906790439),(1528,1080969473349263407),(1533,6125540270296251815459789973307426),(1534,13208337187768711438383),(1535,932341891634380939),(1538,13577312602188029632529),(1539,9335137998015349260457),(1540,96768768688143),(1541,139104396075125),(1544,8043428987816060264527),(1545,864786796167815192),(1546,76473450448206100000424093),(1547,7600923328665922953231),(1551,1134986275297042479),(1552,1523770),(1553,1693423836756484184),(1555,16107659376),(1557,8264983618766773469280),(1558,1134991228871524490),(1559,8929278094398576541834),(1560,113643491624268673533354039),(1561,13208332681419566997542),(1563,1053925883809448025),(1564,139104060399773),(1565,1080925488857841736),(1567,1026919682966642856),(1568,108203104088588605979025455),(1569,7158178974346951868550),(1571,11437733490063571353655),(1573,1053944575439527979),(1575,8855491099955487432747),(1576,85768417255511),(1579,981883686357368922),(1582,837753100084912186),(1585,138548666441817),(1591,76473450479738993033724076),(1596,1058470170803527819),(1601,13892763783),(1602,927820696128970767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af2179c8490435 0x14341ff436993f2 0xbc613182f0875b 0x7742b1859f070e) (w 0xfe6603821b0366 0x1b1a21ec4430b41 0x26f41f344438f52 0x1a64344850d0a6e)) (q (w 0xf9e060864b0182 0x2cbc4b6843d0bcd 0x35c0c786b707ce 0x2d5c02d8b750876) (w 0x74c0f6808e87cf 0xf9c10d821d06d2 0x7b6105818f16ae 0x141459782f10081))) (q (q (w 0xbf40fa812f07f2 0x22e422b8c070472 0x1adc0f686dd034e 0x10ec06b820b031e) (w 0x1512020cb750522 0x4be14788b905fa 0x4bc45784430435 0x198c328828f045a)) (q (w 0x1adc5ba80410132 0xa4406b820b031e 0xe5c3de40418876 0xe1c1c483410cc2) (w 0x1060678040825f 0x179a0d3c4590c45 0x1a520f6c6630132 0x225c0f68239834e)))) (q (q (q (w 0x2cb41a3428f8b3e 0xd04426864a85e3 0xbc602d86b705e2 0xd04330892f0f79) (w 0xf0427e84cf097e 0x69c2d8859705e2 0xa3c2fb860b031e 0x16c34a843b0196)) (q (w 0x1040678b751212 0x198a0d3c0d70d6e 0x69c3e68b2f091e 0x1adc060821b0366) (w 0x242421d80d7031e 0x13ea0c7c041019e 0xda41e7846d142e 0xbcc10e818f0436))) (q (q (w 0xa4427180410416 0x19dc18a4041818e 0x63c2868ac2831f 0xb2a0c7c8ad062a) (w 0xc8417b41a784c6 0x91445987588417 0x1044557428f8486 0xa4606b810101f6)) (q (w 0x1a22165c4b509d1 0x250c2064105820a 0xbde261805a85e3 0x63c3fb8b530f79) (w 0xd1e02f80ba862b 0x1d4c11289450e31 0x1ac03285e30cee 0xbf418489f28713))))) (q (q (q (q (w 0x1fdc3de83151026 0x86c0468b21031e 0x1240ba813d0f2e 0x178c53480710712) (w 0x17c323806500d6 0x11ec6174315843a 0xfe60c7860887cf 0x1ad2208c8630e9d)) (q (w 0x63c44e42eb85d6 0xf2c0268bd48877 0x110e47d805a887b 0x16a245c4e500b5) (w 0x136402d41c18382 0x130e25a84dc897f 0x105a263c87f00b5 0x63c11a4417896a))) (q (q (w 0x72e25a81ca846b 0xfea1ffc18f07fd 0x135c02d43fb831e 0x13660c784f489af) (w 0x13ca26dc18f09ed 0x12d41a844dd831e 0xd4e25a835286a3 0x16a1a5c34b00b5)) (q (w 0x63c25044cb8996 0x127e0c7849e8943 0x128a1fec18f07f9 0x12d444144a3831e) (w 0x139625a899689c7 0x1212235c18f08d5 0x63c2474485831e 0x13a627c805a891f)))) (q (q (q (w 0x1242279c9d700b5 0x63c2624491831e 0x13860c784e0898b 0x140a278c18f09e1) (w 0x63c28344f5831e 0x13e60c7850889ef 0x16a281c18f12f9 0x12d451545058d3e)) (q (w 0x14260c78a3a8a0f 0x1512286c18f0a75 0x63c54f4511831e 0x2c625a80b08a6f) (w 0x153229dc18f16a5 0x12d42444545831e 0x15260c785488913 0x16a2a6c18f15b1))) (q (q (w 0x63c2b2458595f2 0x162e25a8a408acb 0x20ea2d2c85900b5 0x12d412545b5831e) (w 0x175e25a8bb48497 0xd721f7c18f07dd 0x63c1a1435d831e 0x171e0c785c68687)) (q (w 0x24f22f3c18f1845 0x63c2e94609831e 0xfa60c783e88ba7 0xcea2f5c18f0bd5) (w 0x63c2f7433b831e 0x182e0c786668bdf 0x177223dc4b508f5 0x63c33c45dd896a)))))) (q (q (q (q (q (w 0xdbe25a836e8c8b 0x156a02bc18f00ad 0x63c309455b896a 0x2760c7809c8c27) (w 0x9ba0d7c4b5035d 0xf8402d426f831e 0xb5e0c782d687c3 0x16a1dbc18f076d)) (q (w 0xf6402d46519292 0x6f625a81bc87b3 0x23a330c18f0edd 0x12d4617408f896a) (w 0x120e25a84828ccf 0x15622d3c18f0b4d 0x2d5c02d4559896a 0x4b6096805a8cdf))) (q (q (w 0x362095c18f0255 0x63c40940d9831e 0x1160c780448cef 0xafa33cc18f0d61) (w 0x63c21c42bf831e 0x1a5e0c787248873 0xc3a114c4b50451 0x63c361430f896a)) (q (w 0x1ac60c788068d3f 0x1b92266c4cd00b5 0x12d455e46c3831e 0x1b3e0c788c08d8f) (w 0x16a302c18f0c09 0x63c41c40ff81fe 0x1b7e0c786de8dbb 0x2382372c18f1029)))) (q (q (q (w 0xf7c02d46f5831e 0xf7e0c7858280b7 0xb4a2c1c18f10b5 0x63c3f142d3831e) (w 0xdee0c7837a8e2f 0x13ba37bc4b50ded 0x12d425d44ef831e 0xe6e0c7839a8977)) (q (w 0x20da392c18f1175 0x63c46b472d896a 0x55e0c781568ea3 0x70a3b5c18f118d) (w 0x12d4179418f831e 0xbce25a83688387 0xf9a0f6c4b503d9 0x202c1624369896a))) (q (q (w 0xf9e56e862e858b 0x1c9425182d10b11 0x1f843be86d31256 0x19461542d1830e) (w 0x207c60244b580d6 0x1c9644d84f08b13 0x1f3a112c22500a9 0xc1c2b2476f98c6)) (q (w 0x1940a88a728ef3 0x1de439f4795800e 0x1ea652385a68ef3 0x19de33b8a0f0a05) (w 0x75e08081d702b5 0x1f2e27c840b1785 0x127a3e9c4491729 0x13e22d4c4a10b52))))) (q (q (q (q (w 0x310437e47dd9156 0x1bfa3efc7310e5e 0x17ec26a47e39882 0x1d2c3f1874c8fdb) (w 0x1ca41ab87228fc7 0x6d424247f58e66 0x1d3c336871503ee 0x20061ab87148ff7)) (q (w 0x33c401c0c90159 0x204e46784f0900f 0x2ae433d481588aa 0x20e62d883fe906f) (w 0x11aa26cc4cf09b1 0x15e43a2483b98a2 0x21241c8846a9093 0x60c0d08699044a))) (q (q (w 0x177c1e683d70782 0x235424681d50d6e 0x79a2efc9530206 0x177c27f41e78412) (w 0xcb451e45df891a 0x146e28d80d8865b 0x16c43a282bf0d6d 0x13fc1e083dd0922)) (q (w 0x21260ea8225091a 0x21240fc86f503cd 0x1ada0f3c2250b16 0xcb43cb8447174a) (w 0xcb60ea81a31012 0x191c0c288c90441 0x13c4296852f065a 0x1fdc3f78c1509c2)))) (q (q (q (w 0x1f84369877f0ea6 0x75458085f303ce 0x12342c5805b0206 0x79e2c58209044a) (w 0x15e43a287790c5d 0x2ff43a546f5844a 0x89427885790a5e 0x1bd44c684ab088e)) (q (w 0x13e237ac4090886 0x111c21887798b96 0x9bc3cb898d0956 0x1fbc3e6864717d6) (w 0x26b422184090dea 0x64461f82a90be6 0x152c0b181830346 0x8940f3845f0ef6))) (q (q (w 0x40c07d810103aa 0x13fc1ee83c100b6 0x16e148848d0b16 0x944257840507c5) (w 0xe9414284ae82c7 0x58c557820f01ba 0x40427f84fb06da 0x7540d0848d01f6)) (q (w 0x1d1206ec05b0bbe 0x3ee11285a71076 0x2ffa0b1c76b0d31 0xdd40ef4145828a) (w 0x17cc35b8493021a 0x140c58084e1098a 0x26dc14782090b02 0x5c3b0854b0efe))))))) (q (q (q (q (q (q (w 0x177c0ea800d0026 0xf042c580dd044a 0x123427d84cf09fe 0xcb432286468323) (w 0x13c429787530fde 0x305c45a41a1844a 0x282426e41a38e7e 0x89427888250342)) (q (w 0x268458085f3099e 0xdb40c8832b1146 0x123408184ff09f6 0x1492081c0dd03aa) (w 0x40e06e81030192 0x75446e883b0d6d 0x40c1e080dd044a 0x646246805b09fe))) (q (q (w 0x60c0c880fb0d6d 0x40c1f182d9095e 0x13fc27d83c106da 0x12342ef805b01ba) (w 0x66c3bd405b83aa 0x77408a81da81bb 0x594062880a81f7 0x4561a082748207)) (q (w 0x140a0c8c005105d 0x200438541a18682 0x20543df41e78e0a 0x83e339871b0132) (w 0x1a8a128c94309e1 0x227a137c0f9136e 0x4940c042759116 0xf5431c428580d6)))) (q (q (q (w 0xa460fe8644851f 0x1214193871705dd 0x10427385f285b3 0xcb60bc82d48657) (w 0x3ac4db860709e1 0x8721bac109044a 0x159c1ba832d865a 0xdd62738005024a)) (q (w 0x180435a81a10d79 0x86c0eb81bf0782 0x75e1a086768343 0x315c0e1c0330385) (w 0x1f5a1eac071082e 0xf7603884170386 0xf740eb81c30f19 0x5ec09e81a107aa))) (q (q (w 0x1ac03884171682 0x1adc2b38041044a 0x26441b441c389ce 0x159c03881c31642) (w 0x175c0cb800a8387 0xdc03141d7915e 0x199c0e981a109f6 0x105c05d82d50436)) (q (w 0x75c4528041044a 0x70c0bf81810ace 0x1adc1ba800514d2 0xa82031c04109ce) (w 0x9fc22284a9026e 0x2e1c05d4137926a 0x18c09b81a18112 0x29a420b81c302fe))))) (q (q (q (q (w 0xcac273800506ea 0x49409b40638082 0x1c40d04137950e 0x4de5348417026e) (w 0xeda0d0c0631661 0x286c32b866d0316 0x138424785770c92 0x89418a805f0066)) (q (w 0x6cc20b84e70d6e 0x1ecc184853a8067 0x1f5c5908bab0fb6 0x1cb45e9878d158a) (w 0x86c44981bf0066 0x53c2738005044a 0x684031813702f6 0x17c032806b0092))) (q (q (w 0x9ba019c4131682 0x3aa09bc0ad14e2 0x14744a8832d050a 0x77a075c14f052e) (w 0xcb408486a30e4a 0x2c8c05d8137012a 0x286c55f4125824a 0x30b2092c12511e6)) (q (w 0x257c242413794e2 0x2c8c09b80ad000a 0x2ec04a8181029a 0xdc07a4125824a) (w 0x53412180bb1302 0x4745bf89c3088a 0x3ac20b81250db2 0x3ae03181a10066)))) (q (q (q (w 0x47603186fb09ce 0xa1a092c8df00b9 0x128209bc1f90722 0x184a0d0c3110316) (w 0x1a8c3278abb0726 0x12404a82d7013e 0x27e0e48067005e 0x27c5f086c70411)) (q (w 0x2b841518601027e 0x3e407a80f1043e 0x22c454b80ed01ee 0xb7c03880670392) (w 0xed40458247005e 0x6bc1a9402f8f46 0x234426d409f8ca2 0x1c5a0e1c383035f))) (q (q (w 0x1d143e4866303fa 0x72606b809d0f9a 0xd40e9c7b509ed 0xdcc40241d785be) (w 0x1d143b5875284df 0xa16430818084ff 0xd8c1b280c310d1 0xa5e3d1824710f2)) (q (w 0x1f9c04580c90155 0x9a457e4297852e 0x9a604584070186 0x9a41b083510915) (w 0x1a6a134c2970116 0x1a6a14bc35309e6 0xa5e0618297079e 0x22c08b809f1575)))))) (q (q (q (q (q (w 0x91c14b88788543 0x48c00842978f46 0x9a2091c17f028a 0x238a0a2c08b052e) (w 0xd3a091c0710246 0x9a63d1824705ba 0x95c12d80810c3d 0x80404f812304d2)) (q (w 0x22c12380711536 0xd4a040c0a9028a 0x22c04fc48b10ae 0x1e8c123831906c6) (w 0x48c49882688247 0x1442091c1450116 0x22c5e888a10726 0xd415080a9028a))) (q (q (w 0x19c091426985be 0x122a091c2fd04d2 0xb762d9829786a6 0xbe218ac1230116) (w 0xc4400c8061005a 0x3d42d781ad04d2 0x20409183151142 0x35c0a2808b048e)) (q (w 0x178a016c0a9014a 0x2fc476408183fa 0x16842bb86090032 0xce404a82630702) (w 0xb7c01a834500ba 0x236c04082a10726 0x48e04580a917a2 0x48c14686450031)))) (q (q (q (w 0xb7c01a834500ba 0x2a45e888db0102 0x15dc30441238116 0xc941ff80190b7a) (w 0xe4c040812305fa 0xd145e888db00ba 0x2a404582df006a 0x29aa040c02d0542)) (q (w 0x16cc1a78afd06ce 0x26341b1809e8247 0x35c12380750246 0x20742d840758f46) (w 0xbf4192828f07fe 0x22c04a82dd0672 0xb415080a5028a 0x51403a409f8102))) (q (q (w 0x22c040802d014a 0xae414b402d813e 0xce404a81d680eb 0xbea040c2630542) (w 0x22c4450808100ea 0x22c16f80a9005a 0xacc1a7402d828a 0x204c1c1407584b6)) (q (w 0x25416f803516ea 0xb435b81450672 0xcd417081028103 0x16744d6892b0b5e) (w 0x178c1038383113e 0x11cc10484790b02 0x3d407c80f100ba 0xd4c1a280ed01ee))))) (q (q (q (q (w 0xb7c01a82b70576 0x22c19c8247012a 0x20435b80a3028a 0x23742c1409f805a) (w 0x17417e827f02c6 0xd41048969044e 0xb435b814505be 0x19c1a7825706a6)) (q (w 0x22c03a82c3008e 0x2f406280c7013e 0x2f42df402d8102 0x204051802d0572) (w 0x91c51f402d8116 0xeec01787a3005a 0x822017c02d028a 0xd3c12b891106a6))) (q (q (w 0xbe01b808b005e 0xb401780b905f5 0x138421e8a94805b 0x2c9c107402f8b8e) (w 0x2063d1887880eb 0x28da00ac7a30029 0x1e8c1e8409f8f46 0x3d63d18a3e8173)) (q (w 0x263207bc7a316a9 0x1e8c54440f98f46 0x48e3d1854e8207 0x2baa0a2c7a31611) (w 0x1e8c0f441ad8f46 0x5563d1815483af 0x29220f4c7a317a5 0x1e8c0b942078f46)))) (q (q (q (w 0x83e3d183d882e7 0x2a113c7a30651 0x1e8c2dd400b8f46 0x9a63d1855884b7) (w 0xa72147c7a30631 0x1e8c08c42978f46 0xa763d18b968233 0x80a09dc7a30275)) (q (w 0x1e8c15142038f46 0xa8e3d1836a8543 0x372159c7a30ef5 0x26439a40dd8f46) (w 0xc56020878085bb 0x8f42b9813f01b1 0xc6638f803b0482 0xdfc1c880c91585))) (q (q (w 0x9742fb86590b3e 0x1d6c0da877d0982 0x8fc120823b0412 0x3024174425d8e3e) (w 0x13dc06c8593027a 0x97618a825c8653 0x90411e823b0651 0xcae12e82250653)) (q (w 0x1cec196c5790ef9 0xcae195818304ba 0x164c17481670659 0x8f411d855101b2) (w 0x17cc112873b0482 0x1d5c12e832b03aa 0x1e0402d806282cf 0x1d8a031c1650412)))))))) (q (q (q (q (q (q (q (w 0xcae064877d0722 0x19ac1bf80990cb2 0x17cc2a8859f0eb6 0x75411f823b00c6) (w 0x212c18c406384ba 0x1a02196c16700c6 0x7dc264434f817a 0xd3c55f865912f6)) (q (w 0x17642d0849311be 0x117c0ea8071065a 0xc6412e82250e76 0x18e3ad816700c6) (w 0x7e411a81830565 0x8fc12089b882cf 0xc6643e8a1884bb 0x82412ec25104b9))) (q (q (w 0x1774340432d8076 0x8f411d80970ebe 0xcb438f82090eb6 0x3243b140978782) (w 0xd4e1cb83910cb2 0x165c4d9860309b1 0x7e41a9837f012e 0x8fc11d80410e76)) (q (w 0xcb438f875b0efa 0x18e3c080630ee2 0x60c0cd82350e75 0x136c17e84470962) (w 0x15dc2d8860307fe 0xe441bf85a10b2e 0x219a04bc23f0476 0x196439d863d0b2e)))) (q (q (q (w 0x1d8c0648321019e 0x1d6c11d877d012e 0x111c4448780812f 0x172c171842f05fa) (w 0x19ac196c59d0b22 0x1db4120823d0476 0x8ec196435380c6 0xdfa196c241047a)) (q (w 0x8ec11f832d0656 0x1d5c1a980990cb2 0x18c3b6875b012e 0xcae3bc8434812f) (w 0x1b84086823b0482 0x25e031876d012e 0x14bc21a81d90cd5 0x7e447c873a83b3))) (q (q (w 0x25e04b81f50efa 0x90411d81d909e1 0x5da0ecc0630eda 0x434195432d867e) (w 0x8ec04b86e10657 0x25e031876d0482 0x8b438f8a690dc1 0xca204bc0970076)) (q (w 0x66c18a871f0076 0x118a194c0970ee2 0x176c21782e30252 0x13c427c852f0b22) (w 0x894120823d0476 0x1dc4031876d0652 0x76411a4129812e 0x60c2708577119e))))) (q (q (q (q (w 0x14bc2178447095a 0x118c23c823b09e2 0x90401a84f90bb6 0x18c3b680970ee2) (w 0x1cea0ecc129047a 0x11e425681d90336 0x176c2178463088e 0xd427884f90a5e)) (q (w 0x90411e823b0252 0x18c3b680970ee2 0x1b84116832a812f 0x8ec031876d012e) (w 0x17a43be40638482 0x1b8411684f6812f 0x32432c41298b3e 0x4a43ad866b0132))) (q (q (w 0x8fc11d879e83b3 0x1d8c094877d0eb6 0x172c04b412983b2 0x237c04a85d90b3a) (w 0x1dd43b682410476 0x766094875b00c6 0x25a116c03b04b9 0x90411d84f10a5e)) (q (w 0x18c3ba876d0076 0x147414140978e3e 0xb8c0848049092e 0x176c217843505d2) (w 0x13c427c852f0b22 0x4a4120823d0476 0x1d5c03187750eda 0x892031c09703b2)))) (q (q (q (w 0x25c03181d9862a 0xec0ec871e80c7 0x213c28d8770812f 0x4a404b8241047a) (w 0x6cc12884c08253 0x25c11f82410252 0x25c116871e812f 0x1c02031c0630412)) (q (w 0x3da04bc0630916 0x3de12b83cd0bf2 0x4a603184e70e01 0x203a07bc0f70755) (w 0x167c297837f09d6 0x1df427b854909e2 0x1344094876d0eb6 0x8fc120823b0dc2))) (q (q (w 0x25c031870101ae 0x13c4297883c83b3 0x1ab43b382410476 0x7640b280630002) (w 0x151c2ab80e6845b 0x25ac21a84c10226 0xdfc2ce85990b96 0x1d6c1a78659072e)) (q (w 0x8ec3b6822d0076 0x8fc00180010482 0x1df40ec816500c6 0xc2a000c129012e) (w 0x89c25740038242 0x25e025873280c7 0x2ea073c10709b5 0x23fc41c405980b2)))))) (q (q (q (q (q (w 0xb6438a410785ca 0x1c52089c4d10e2e 0x4a63fe874f0af2 0x3c00480bf1655) (w 0x148c1cd41d9814e 0x1c5a116c001044f 0x23d211dc7930d92 0x112418281a501b6)) (q (w 0x2fac2bc87110a52 0x13e4455892b02de 0x1c5c056823b030e 0x36c38541a58462) (w 0x1c643888529060a 0x8f611880ad030e 0x36e11880db0159 0xc1414a835b05a1))) (q (q (w 0x185c06d88dd1086 0x6940268add047a 0x13dc44b84f90e2e 0x145a06dc2310476) (w 0x1cca027c001009e 0x5c409e8213042e 0x6cc0418521009e 0x109442081df03b6)) (q (w 0x36c3ec86cb0e2a 0x22ac278889b0476 0x1ffa027c23109f2 0x239a041c47909f6) (w 0x25e01d80d7012e 0xec58780411661 0x49e0938a1881b7 0xec0d2c0c30cf9)))) (q (q (q (w 0xc1c446867c842f 0x16c410b872907fe 0x1cbc01a8a230b2e 0x2cc39b42178076) (w 0xc1c316805f14f2 0xd42cb85b107fe 0x21d401d82250dfa 0x21d2118c0db00aa)) (q (w 0x8f606d8055068e 0x8f431689eb0ab9 0x1ca41188387012a 0xd401d872f04d6) (w 0x5020d2c03b034a 0xdfc34d82a90672 0x179447f859705c6 0x50601d8727006a))) (q (q (w 0x128423c857d0e71 0x62c397826b0282 0x1bf404b80350612 0x36c02a8727044a) (w 0x30c066862d0076 0x50601d8217034a 0x1ca430c8b910db5 0x9ac0d280970282)) (q (w 0x36c11286fd006a 0xcca0a0c03b0e5e 0x45c0a0803b11de 0x89401d86fd0916) (w 0xec37e84e701b6 0x194401dc0db044a 0x69623d80ba8283 0x167437485db0bd9))))) (q (q (q (q (w 0xe1c09e8149011e 0x1b9c01a8095057a 0x36c26886f30076 0x69403e86e88293) (w 0x9ac379840b0292 0xd406d84d10dce 0x1bac0648b5f02a6 0x1bc401d8007004a)) (q (w 0x50437c84e709ca 0x28b20a0c0db09a2 0x2ec31480490aba 0x1bc4373826b00b2) (w 0x24644fb84e7006a 0x36c2688b5f0282 0xda405d4141960a 0x1baa0a4c03505be))) (q (q (w 0x1be40398025019a 0x2400780a70176 0x134401a82df0282 0x1af20a0c4e701b6) (w 0x2d9c300814900fa 0x122c01a80c90dda 0x22842c0888f082a 0x23cc2738389004a)) (q (w 0x504035803b107e 0x27fc2f6407d8176 0x18043b0861d0816 0x2aec2c08b670cce) (w 0xaf409e814d0846 0x139c01a82df109e 0x25401d8141107e 0x7bc24580a50152)))) (q (q (q (w 0x108c10f407d80fa 0xec05d80a703ca 0x1344373822b0eba 0x1f0a0a0c0db00fa) (w 0x1b9c0a080650456 0x19606d803b09a2 0x1af40a0c2af0ac1 0x91c205826b1642)) (q (w 0xb7c07686010b02 0x52609e8065006a 0x25a0a0c1410069 0x154c17e83090962) (w 0x2bc01a8641186e 0x5020a9c06500fa 0x19413581530816 0x11240ab4153806a))) (q (q (w 0x36c02a80350316 0x11e417e851e80ab 0x15404b84ad0962 0x9ac3db86370816) (w 0x54e0a9803500ca 0x51601d81450969 0xe5c2e6859f10dd 0x1543208621116e)) (q (w 0xce41a48145012e 0xb7c13581531642 0x12403280af006a 0xe24012801700be) (w 0x4e411584d10066 0xec06d81cf002a 0xa7c3e2401580fa 0x5241c48025002a))))))) (q (q (q (q (q (q (w 0x134402481750066 0x50c115813d01b6 0x122c01d814f029a 0x1f40e7803a802b) (w 0x1f401d801502e6 0xce0f5807c802b 0x15437580cd0c51 0x36c26880350c32)) (q (w 0x25c58c86fa80ab 0x4d409c86f900aa 0xec03e814b164a 0x36c26886f104d6) (w 0x1ba202ac03500ca 0x102c0a0894506d2 0x12409e82df0de6 0x36c26880330ca2))) (q (q (w 0x194135803b002a 0xe5c37c4035806a 0x194378803500aa 0x12403e80af1826) (w 0x5406d84d10066 0x1f401d84e7039e 0xea00ac03b043a 0x1f400a81e30436)) (q (w 0x5606d82250322 0x15ea019c0bd07d1 0xe3415583b30762 0xd60008341072a) (w 0x38c0748c330d89 0x1561c883ac8077 0x19600a876b0f2d 0xffa03ec01509c1)))) (q (q (q (w 0x5428840978726 0x1a544d187fe815f 0x36a074c34b01b7 0x76434a408d811a) (w 0x2041fe87c8826b 0x23410d408185fa 0xdb439084c2811b 0x9e4040895a8273)) (q (w 0x81c34a4081802e 0xed41a483c10102 0x17c42e284c08103 0x13e427a88ab12d6) (w 0x3d402480810fe6 0x1fc00b8339076a 0x1740748733036a 0x20c23340f5802a))) (q (q (w 0x1740468c4f0272 0x13e42ed87f30552 0x541df80e9101a 0x14043ff40838772) (w 0x133c154846708f2 0xce407a86b10776 0x13e42d885db0106 0x6d43f98c4f0922)) (q (w 0x5402e80e90e66 0x20420486148107 0x280c40688470672 0x1ccc0da800f0106) (w 0x22c46f408181d2 0x2042e987ea8107 0x544c8808300ba 0x22e0248ab68103))))) (q (q (q (q (w 0x1743f987dd10e5 0x121c27240f5802a 0x2fc407a88470102 0x1ccc041805d001e) (w 0x5404580e91322 0x18455b40819766 0x4d4040c0db0102 0x1f2415280968107)) (q (w 0x20c1a386950186 0x16c404080a70f4e 0x19b404687330a1a 0xbbc3d3408181a2) (w 0x34400a80c10ff6 0x3a404687330102 0x7dc2d340818d2a 0x20e00a874f17e2))) (q (q (w 0x1ff2045c1f70c11 0x540ea842505ba 0x1e9c068866d024a 0x23600a84e10926) (w 0x17434a80c30391 0x240468715177e 0x236273801501a2 0x17405f80c10105)) (q (w 0x23438a869511be 0x20e00a80d10cda 0x8d402e818310d5 0x42405f86430116) (w 0x19b40fb81df0d2a 0x3043a7408d802a 0x15bc2708493011a 0x25405387150922)))) (q (q (q (w 0x1a5400a80d10106 0x30c11387c88107 0x34433687d90d96 0x20c3c980810f72) (w 0x20634a80150002 0x1e82041c0bf0d29 0x23600a84e10a5a 0x25e00a810d05b9)) (q (w 0x5b2068c01502dd 0x540b840db802a 0x3d600a823481d3 0x77a092c01503b9) (w 0x5422e4135802a 0x50600a81da8273 0x24520a2c01503c1 0x5423541498002))) (q (q (w 0x5b600a848482a7 0x12420b7c015091d 0x542624171802a 0x64600a84f082e7) (w 0x13da0d2c01509e9 0x5427c41c9802a 0x76600a89d8839f 0x11f20edc0010c4d)) (q (w 0x41e341dd8002 0x786000824c83bf 0x1720f1c0150a11 0x4551405d802a) (w 0x7ae000844c83cb 0x15220f7c0150a89 0x542b24207802a 0x87e00a85b4842f)))))) (q (q (q (q (q (w 0xfba112c00112c5 0x542bf4227802a 0x8d600a85b88463 0x114211ec0150685) (w 0x542e3423f8002 0x5a600a81688483 0xcea05ac0010169 0x142a126c001002a)) (q (w 0x545fd4251802a 0x97600a860a84af 0xd5a13cc0150a25 0x541434283802a) (w 0xa7e00a8528850f 0xeda155c0150a1d 0x541fb42d1802a 0xba600a85a685b3))) (q (q (w 0x4aa0c4c0150311 0x41d1412b802a 0x36600a80d88617 0x10e218ac0150cf1) (w 0x5434f4329802a 0xcee00a86c28657 0x210a1a1c0150d9d 0x543024347802a)) (q (w 0xd3e00a86dc8693 0x1c5a1a9c0150dc9 0x541bd4357802a 0xd9600a83f886c7) (w 0x4c21b3c0150ea1 0x412a4131802a 0x95600a843a8003 0xb120c7c015031d)))) (q (q (q (w 0x543b542c5802a 0x58e00a816286d7 0x1ea213fc01504fd 0x54017436d802a) (w 0x4de00a8136805f 0x1fd20e9c01503a5 0x543e54373802a 0x3ee00a80fa86eb)) (q (w 0xb720f3c01503cd 0x540b342dd802a 0xdee00a881482cf 0x8ea116c0150459) (w 0x54027423b802a 0x1f42498134802b 0x13e38a805d084a 0x2df21bfc3e100b9))) (q (q (w 0x2f94102438181ae 0x7b60f6879c870f 0xae44f3802d077d 0x41e02681068713) (w 0x36a1cdc97b00b9 0x73a1d1c185009a 0x1721d6cb950b96 0x12e43d843b194d2)) (q (w 0x2641a9816d0392 0xcc41a841fb83f6 0x19cc0fe88048663 0xe0c2d683fa86a3) (w 0x15bc2ba8597112e 0xe0e2fa874c86a7 0x227a1d9c4030889 0x124c03e43b580b6))))) (q (q (q (q (w 0xedc4c98144876f 0x11c21e3c1b50212 0x11144bd817f094a 0x914121824f0766) (w 0x82407680f1078e 0x9d2127c6a70d46 0xd9213ac0f1048a 0x1ad418486ab0316)) (q (w 0x1c432d8b1f018e 0x31c32d43b38132 0xedc2cd816f136e 0x16bc1d9877f036a) (w 0x56a1d9c4470d4e 0x11141d98275076a 0x90c078824f02f2 0x5720bcc1d501da))) (q (q (w 0x5e408b415d948a 0x3b412280f102ba 0x574273870282bb 0x8820aec20901da) (w 0x574108856d01c2 0x5e6065873c82bb 0x12b43bb424f830e 0x58412084470932)) (q (w 0x5642278375075a 0x434076813d0c02 0x1740ae85810d46 0xbac1278240875b) (w 0x17408682d700ba 0xb5a127c2750b5e 0x1a8c1d6824f140e 0x5742c08243027a)))) (q (q (q (w 0x90e076824500ba 0x1ddc31883250aa9 0x12406d8187030a 0xb7c0e788ab0112) (w 0x93e06b86ab00ba 0x61c0f085950625 0xb9c1d180db058e 0x22ac1c68395044e)) (q (w 0x1dfc13581e30b26 0x1af444781c9039e 0x91c2b683f3077e 0x78606b86ab048a) (w 0x2284113c0250efd 0x90c12786b503c2 0x3b40ae858100ba 0x264c0e941e1827a))) (q (q (w 0x1af4447826b0682 0x1ad40f08049077e 0x91c09e8243049e 0x5742c080ed048a) (w 0x1a8c09e82d683a7 0x5742c081d30916 0x12cc3bb41e180ba 0xc544e8844705fa)) (q (w 0x228444782af174a 0x91412383bf0d7a 0x73c2c985cb019a 0x5840f082eb0392) (w 0x1743008159089e 0x74c076848b0d46 0x58616f815d0b02 0x14b407480cd05d5))))))))) (q (q (q (q (q (q (q (q (w 0x223a121c10d0b9e 0x1e0c44585af07ca 0x43412280f10efe 0x1a8c16f81610486) (w 0x160402e81d30916 0x90e09e80ed02ba 0x1dfc2d784491061 0x20b43c185e51116)) (q (w 0x91407880e9049f 0x3c41274275821a 0x5ac0bc424f848a 0x914078888b0b5e) (w 0x9d4175824f113e 0x11c423c82431142 0x43409e82df02c2 0x3b4122848b0d46))) (q (q (w 0x5742c081d301e2 0x1240f0416180ba 0x3b40b087590112 0x3b454e87588113) (w 0x7401540898112 0x1dfc1cf839107d6 0x7242cf88970cc2 0x15b4070888f04d6)) (q (w 0x1af40ae85810112 0x7607681bb01da 0x720b0c47906e9 0x2fa200ec0ed12a6) (w 0x91c44f83bd07ae 0x7220bcc0ed048a 0xaa0e9c26b1196 0xe7c16383030136)))) (q (q (q (w 0x9ac0e985710722 0x122c351888f0efe 0x167c2c9856d01c2 0x1af400e85810392) (w 0x3b40ae808902f2 0x1b7c05f8630803b 0x222c42885af08f2 0x16fc44f824501e2)) (q (w 0xc5c3b982e10d56 0x73c2f285db003a 0x1604044813d02e2 0x3b40bc86bd02ba) (w 0x11d200ec0ed0376 0xa4c229402b82a2 0x195204dc5b10a7a 0x38639b8c5d087e))) (q (q (w 0x85a078c3c10555 0x164c17f82e50592 0x6a438341518392 0x26e04d84a282bb) (w 0x1f20c6c18d0af1 0x6a63e3872915ce 0x6ee0c184af17e1 0x9720e9c19d00b9)) (q (w 0x1a4a0f0c0af074e 0x840f742438182 0x150c02e401f803e 0x50e0a1805c8043) (w 0x172123c4090ba9 0x3c40a9424f909e 0x9d617e81d881e3 0x96a13ec27d08a9))))) (q (q (q (q (w 0x83c02e4293863a 0x4542b58000841f 0x2bc2cf849b0512 0xac2000c1c902a6) (w 0x78208ac38b071e 0x7423b42898306 0x178a00bc017048a 0x78c608401d8ace)) (q (w 0xac626782068557 0x932163c30d015d 0x12fc2e8424d8722 0xb8662881168593) (w 0x1fbc3fb83050629 0xb9e3cb87bd0ffa 0x1e5a031c19d00c5 0x3ea175c295057e))) (q (q (w 0x5f402e40fb8a72 0xbfe0d9814082fb 0x3a6074833701a1 0x6aa181c5e70fc1) (w 0x17440aa80b101fa 0x2c6240858b0566 0xc4409c41558efe 0xa1c39441398316)) (q (w 0xccc143c7370362 0xc4e182809a861b 0x195a12bc13f04ad 0x137c18c43158c7a) (w 0xc4e2f283128633 0x1ff2199c87d1405 0x63219bc2bf05d6 0x63638d86d70fca)))) (q (q (q (w 0x20c21bac9d50a0d 0x1cca1c6c41b083a 0x5ac365430d861a 0xdd41dc439581c6) (w 0xe640ee437587ae 0xc14141829507d6 0x1b1412b41dd871a 0x3ea12bc7e90fa2)) (q (w 0x1c440da81f90c2e 0x226c3f587d10d8a 0x1274139438d8322 0xdac11a8355073a) (w 0xb7c17e828f015e 0x11940dc80d884e7 0x17842ff84d50426 0x102c0c889430a46))) (q (q (w 0x1a4406a866881b3 0xcd416784a28373 0x19a4109c4490466 0x7f433686650c9a) (w 0xb3e06a8690851f 0x1a5433a868d0425 0xa3c16780d5066b 0x2dc07f40d588be)) (q (w 0x3fe1098356816f 0x9e2147c0f905f1 0x17fc1ae42cf8316 0xa6c0bb43558a46) (w 0x22220bbc4811112 0xaca123c127048e 0xa2c02e419d833a 0x18e031805c8517)))))) (q (q (q (q (q (w 0x82a14dca61057d 0xc7e190831f08b6 0x3e41e484d71365 0x51c0cb82ad06ee) (w 0x1ef207cc77f0592 0x1c8a0a3c7ef0882 0x57c15941979122 0x266a0afc9ad18de)) (q (w 0x26a156c4811392 0x12f204dc1710bca 0xe143cb42c99362 0xb1e1ce82c686bb) (w 0x5a0d7c1af0c79 0x4e124800d0026 0x924122888b0f05 0x9161e08216802f))) (q (q (w 0x4fc464807705ad 0x120417b84fa80ef 0x120419f895a8493 0xa9214bc2970666) (w 0xd2410b82d7818a 0xcfe1c882828667 0x12f21a4cc5d06e5 0x20d21b9c4091816)) (q (w 0x11241e283c3058e 0x1e1c3c987970816 0x644297878f0f16 0x16842498096858f) (w 0x8e45bb811686ef 0x32c06381c9112e 0x8e6060868b0182 0x92206ec0dd02bd)))) (q (q (q (w 0x2cc411c80dd09ca 0x13fc1d2813a870b 0x3742a58437052e 0xe14598845f0902) (w 0xdf209dc2390182 0x17ac07085b1036a 0x28642e883c1099e 0x32c06380dd0812)) (q (w 0x4ec11c83850412 0x66c47140dd9662 0x9b4144864681c3 0x2bc09f8077096e) (w 0x19f4348807d0a5a 0x445ba80e100ba 0x8e406e824300b6 0x2cc406080cb018e))) (q (q (w 0x2b8c1b3868480ef 0x31c03b80dd8c46 0x1a3a03bc0c10196 0xea4000847f020a) (w 0x24d445c803d022e 0xc0c05782fd09a6 0x16c21482df16ea 0x3040b886030196)) (q (w 0x8e403b8209018e 0x30406580c701ba 0xf656180c10d36 0x87a03bc39703f5) (w 0x53c02e40c18892 0x386090805c81bb 0x1ca035c06b00b9 0x5ec02e407382ca))))) (q (q (q (q (w 0x4860bf805c820b 0x6aa09dc16502b1 0x60402e414f82ca 0x5360a6805c82b3) (w 0x1720bdc19300b9 0x1c402e405f80be 0x5d60ba805c80e3 0x186a0bfc19500b9)) (q (w 0x5944a3418182ca 0x656453805c8327 0x1720cdc82b00b9 0x2a7402e41ab9386) (w 0x87e580805c83f7 0x17211ccb7b00b9 0x2f1402e424391be 0x75e0eb805c84db))) (q (q (w 0x172144cb4b00b9 0xa0402e430394f6 0xdf61c3805c8503 0x156a1c2c16517cd) (w 0x594150438782ca 0xe66479805c8543 0x57a050c0a100b9 0x594519415f82ca)) (q (w 0x1a60b28068873b 0x172047c165011d 0x1402e400b8016 0x12e025805c800b) (w 0x17203dc07b00b9 0x46402e422b8456 0x46e08d805c8233 0x172100c20100b9)))) (q (q (q (w 0x1d2402e406f80de 0xd8e0b28362873f 0x1721d2c1650ded 0x218402e43a79152) (w 0xb160b282c48753 0x172059c0b300b9 0x1e5402e43ad8846 0xd161a2805c8767)) (q (w 0x172075c0eb00b9 0xc02e4205840a 0x13e0b2804e8007 0x172015c02b00b9) (w 0x5940aa401d803a 0x2c60b280b082ab 0x1720b2c19d00b9 0x3e402e419d850a))) (q (q (w 0x3e6033823680bb 0x33c06b803d1629 0x2b1c41183fe807b 0x48401c80bd017e) (w 0x15bc2d880f50306 0x3d60ea82ca8073 0xba408481830241 0x8de03e84931556)) (q (w 0x8dc142c0bd1309 0x17c32343b580e2 0xede17482370316 0x90a1dec44b047d) (w 0x31431643c3812a 0x9361268740878b 0x1d3c01e874b0e8e 0x3d401e87530e8a))))))) (q (q (q (q (q (q (w 0x75409b86b6878f 0x1a5401c83448793 0x7e40b883c90102 0x7541d983c700e2) (w 0x5c43018354868b 0x1f2440f835583f2 0x3d41a286bf0f82 0x20c1b14345878e)) (q (w 0xd141e381f90c2e 0xf3e55c868a868b 0xf46174818b07d9 0xf564c280bd0d31) (w 0xd143fe83c707a2 0x221444a8044868b 0xf1e01e871d0e8a 0x18e21e4c3450792))) (q (q (w 0x6ba167c2a5059e 0x3143ce866316ea 0x207c3ce826b059e 0x7e41e487c50f12) (w 0x1a520d7c345078e 0x1ac3e481710072 0x6bc04085af0073 0xecc1a283c703f2)) (q (w 0xef436f41af83aa 0xd6c1f6818b0a9a 0x5c41a382170bca 0xc1401e875308be) (w 0x1fbc3fe87cd0f2e 0xf1a0d7c1af068a 0x6bc1a281d5002a 0x1d4c0ea8014859f)))) (q (q (q (w 0xd140d782cf007a 0xb3e0bb8302835f 0x6bc00984810446 0xc1c0cf853e8447) (w 0x1cfc1c8804505fa 0x67e01e871d0e8a 0x9d61c8827500a9 0xb8c15482491115)) (q (w 0x20a2124c6b704d6 0x7640ed84470b82 0x92417e83011112 0x1f143c4863904d6) (w 0x206c44b82750f82 0x5942b7857511fe 0x88c0cf81f902ce 0x6bc35b848108be))) (q (q (w 0x1a620b2c1d501ea 0x454171405d80ba 0x191c1838045042e 0x1f841d7850500c6) (w 0x1160e4859304d6 0xbdc17e82451365 0x14bc0228127048e 0x4c240845f0322)) (q (w 0x1fbc02e879704d6 0x1adc0b287370f9a 0x6bc02d80f503aa 0xbf402a8740808b) (w 0x14bc21884471112 0x10242a88191112e 0xf43a5810d02be 0x11401e87530e8a))))) (q (q (q (q (w 0x5c42b7405d835e 0x6bc02e806382ce 0x222418e83aa80bb 0x6442978431088e) (w 0x1ada08ac7ef0026 0x7540c8852f1692 0x1fbc5f581150f2e 0x57c20481d500ba)) (q (w 0xb62022c1af008a 0x26cc44483c105fa 0x5cc12e84cf088e 0x5dc17c405d8722) (w 0x1d5208ac32500c2 0x5de0228165807a 0x48408483c30269 0x15e403e81830926))) (q (q (w 0x67e038817703f2 0x76e03881fb0539 0x98c2e1840f1329 0x14bc17c85231556) (w 0x64419280610926 0x1914086864900fa 0x1ce436b87e50fe2 0x11422f819f03f2)) (q (w 0x1dba0cfc177035e 0x6341838231017a 0x12543cc869b03aa 0x1140bb819f035e) (w 0x1a6c05f8648831b 0x1140c68645033f 0x1143e7817703f2 0x9e2022c045100a)))) (q (q (q (w 0xc8416741778612 0x6be0668622831b 0x15e406186950316 0x88e022803d0a56) (w 0x16142748421048d 0x63439f80f5024e 0x12040b3874b01ee 0x6442b7852f0446)) (q (w 0x4c022803d02e2 0x4d41bc874081eb 0x245c03e849304ba 0x6442978449021a) (w 0x7543a5874f1006 0x3dc30b869481ef 0x27a07bc03d0186 0x1d2c274810d0b0e))) (q (q (w 0xe140b3840909ca 0x14bc07b848102be 0xf40b881910ade 0xc5204fc0f5008a) (w 0xfc402240f5838a 0x62c0bb409f813e 0x1ccc391862d0892 0x32432b40f78e5e)) (q (w 0x6361cb86b682ef 0x1a62111c42b0c79 0x27c02282458186 0x27e05e8656808b) (w 0x4d404c80c50ca9 0x62c090862d0212 0x1f424982e90306 0x9261198312848f)))))) (q (q (q (q (q (w 0x12f213cc0bd0cc5 0x14aa14ec41f0832 0x17c31642cf807a 0x91e17482470316) (w 0x8b216cc0c90cd9 0x6d40c88943053a 0xb8e3228648845b 0xbde01e830d0e39)) (q (w 0x1d0c000c3910001 0x8da180c7530e8a 0x12ec18083b510ee 0x11421481911286) (w 0x75435b82df007a 0x75417b81db00e2 0xd241a783c483b7 0xf438e8737050e))) (q (q (w 0x65e39481970e66 0xa0a04fc09f0cfd 0x1d143a7873f15ea 0x62c17442878ea6) (w 0x23743e4863905ef 0x1d3c19f873e861b 0xeda189c7530e8a 0xdac36987fd0492)) (q (w 0x1434189842900ca 0x1140ea81db032e 0xc4c1868249807a 0x76c152803d03aa) (w 0xd1a18ac0bf061b 0x8dc12483f503f2 0x16c402f868b066e 0x65c189850d061a)))) (q (q (q (w 0xc5401e81db03aa 0x1ada0cbc1d50d6e 0x6c438e81db848e 0x8de399803d03aa) (w 0x75435b816f02ed 0x3ea0bbc753036a 0x1f42498aab01c6 0x6d40c88943053a)) (q (w 0x7e4369840c81f7 0x6444a1829d01f6 0x8dc0bb8247836a 0xf4022842908be) (w 0x226413a4177832e 0x59a11bc6b7032f 0x8dc0b34197832e 0x1ce40ea82378902))) (q (q (w 0x1ca439b871d0362 0x9260bb803d03aa 0x1d540ea805d0d6d 0x9d405e80ac84eb) (w 0x1d1433f875303aa 0x91a13ac177007a 0x924022845f0852 0x19f4061824784ea)) (q (w 0x286413e88868493 0x75432b8327072e 0x9a61348a1884eb 0x15bc462859b0786) (w 0x324403827502ce 0x1a6c1f981d50d6e 0x5dc12382490186 0x91c0618699007a))))) (q (q (q (q (w 0x1cca00bc177002e 0x5c39b871d0c2e 0xa6c1804177807a 0x1d1c1c883130506) (w 0x91e3a787450ea6 0x1ada124c03d0cfd 0x75428685b1048e 0x5dc01e80450852)) (q (w 0xf45f88128848f 0x91c30b81d50106 0xbc40c84129802e 0x4a4123c6d30fc2) (w 0x6d4022842908be 0x19fc061812982ee 0x185c12f4275807a 0x91c13a8129002e))) (q (q (w 0x10a422f8177036a 0xadc3634129808a 0x250c1b9815e82ef 0x1c740da87550322) (w 0x91e0948017007a 0x6c439482370e71 0x8de01e81d50e6e 0x59c0cfc9a5033d)) (q (w 0x8dc286856f002e 0x20140aa8698846f 0xf4022823702ab 0x8de1238129002e) (w 0x1cdc12380630251 0xfc2031c23707e2 0x14342b7815502ce 0xf4022823700c6)))) (q (q (q (w 0x5e1238129002e 0xe92031c3250519 0x112094c321019a 0x127a00bc0170412) (w 0xf0c0a24045830e 0x5161c4839b0212 0x6d400b807d0926 0xdc436415580e2)) (q (w 0x8de1d383a90486 0x5c0ea807102aa 0x85c2d684c082ab 0x250c3a288850d82) (w 0x7743f442178322 0x1f1c3f987f70f22 0x7760b885e50b62 0x6444a189ed0981))) (q (q (w 0xe343f74247836a 0xf5c199868a84eb 0x9d420582470782 0x55410b81d503ba) (w 0xf400b8c21036a 0x6444a18228842f 0x4440428224848f 0x124c555859b01c6)) (q (w 0x250c0da829d00fa 0x99c0c740858322 0x13b40fb87bd0616 0xb1c29e8305010a) (w 0xd6414e81710b62 0x6444a184bd0982 0x694308849d036a 0x38e0ea82750816)))))))) (q (q (q (q (q (q (q (w 0x38e071813705cd 0x1ff43c983eb1875 0x16c4199849d01c6 0xd640d2861102e2) (w 0x9d420584bd0982 0x6d40c8894303aa 0x38c46e808481c7 0x77413a840b0982)) (q (w 0x6d40c8894303aa 0xf40aa8217048e 0x38e61081b5002e 0x44600b80710289) (w 0x5c42d8898b0529 0x250c20584c10672 0x1fc43cc81b50322 0x124c08887ff0ff2))) (q (q (w 0x5c07181b500fa 0x44607187cf1842 0x7540a2c071046d 0x19ca0c7c111002e) (w 0x1efc34d822d017a 0x4440c786d70f32 0x38c3e78c2101c6 0xce415884fc81c7)) (q (w 0x5c40c83cd11fa 0x7dc17b411181c6 0x63e06686550c5a 0x19a2088c1110e71) (w 0x1a4c20580fb03ee 0xb2436080c90186 0x6444a1803d079a 0x4440da80e3002e)))) (q (q (q (w 0x19cc0fb808483bb 0x6444a1840b0982 0x1fe43f880c9036a 0x77401e80e30eaa) (w 0x63a088c111002e 0x1ccc01e871d0192 0x5560aa818f81c6 0x6444a181b50451)) (q (w 0x5c061869283bb 0x13540fc808483ef 0x130414e80f30bf6 0x6d40c889430816) (w 0x1aec18b86b2810b 0x75413a808501ca 0x7740fb81a50c22 0x38c088818f02aa))) (q (q (w 0x1fb2042c03d002e 0x7c0a480f3036e 0x43422480e902d6 0x1f7c398871d0e66) (w 0x1a94395872f1032 0x1f429681d5007a 0x5c0c889430a5e 0x12645ad401f810a)) (q (w 0x1d3436087e31192 0x38e0ea874b0e9e 0x38c3f986170fed 0x6943088085003e) (w 0x1f429681910a5e 0x2aaa074c03d002e 0x3ce08688c90466 0x11e405a8c391295))))) (q (q (q (q (w 0x5ac2d485410216 0x1fac1c68691030e 0x3a409f839501e6 0x7c0da829d01c6) (w 0x5c42f281d5007a 0x14bc03e84930a5a 0x69430881911286 0x1c7205ac085002e)) (q (w 0x1f4296803d01c6 0x69430881910a5e 0x1fc2071c085002e 0x2d400f87f901e6) (w 0x14b4249808501c6 0x27a00fc01700fa 0x7543a986b702de 0x21601e871d036a))) (q (q (w 0x75401e81b103b5 0xf5204fc733010a 0x2d621480fb03f2 0x7e00f8085013e) (w 0xe5204fcc050c41 0x2f443b40e381ca 0x15bc0c3885d05a2 0x1002074c1d502e2)) (q (w 0x1a543fe8579017e 0x7e00f808501d2 0x134184846105c9 0xd52074c3a30dbe) (w 0x9343a940f38892 0xf43a3874b0e8a 0x18ec31280f281f7 0x42e2bc818b0c7e)))) (q (q (q (w 0x42a088c1d50d6d 0x42e00f81371562 0x2f41f6818b05a1 0x15bc0ea810b0d32) (w 0x7c07d811102e2 0xb341af81ea81f7 0x15461881730217 0x210435b822f057e)) (q (w 0x1fac3a787c90ffa 0x16c40ea80fb0d96 0x82401e81710c06 0x63412840fb803e) (w 0x1d2c0648657015a 0x1d3c0ea87530412 0x44601e80fb003e 0x1a44346867501e5))) (q (q (w 0x82412280c30d2a 0x7e07d801f0222 0x31410280ad188d 0x1c7400b81d503a6) (w 0x1cfa079c03d003e 0xe8404a83670486 0x92405e86570636 0x1f424980f30c5e)) (q (w 0x7c3a9805b03aa 0x1d1401e871d036a 0x88c09a40f3807a 0x2b432b832704ba) (w 0x724249859f15e6 0x1adc3a5839100fa 0x7543a280f30412 0xf4295803d0ea6)))))) (q (q (q (q (q (w 0x3ee01e8af281e7 0x7543a580970d6d 0x195c104807d0926 0x3cc3a9808501f6) (w 0x60c1024085807a 0x5c44085790212 0x1b4c06c87ee81e7 0x125407980d98fee)) (q (w 0x1f4249808500b6 0x250c14e81a50c22 0x5c61081b50322 0x308404280b5003e) (w 0xa3c16d850481e7 0x5641d389cd0606 0x7ec008817d0356 0x16c00b81d500e2))) (q (q (w 0x9e2008c01f0412 0xb7425882fd00aa 0x8141be8109151a 0x15e42d884930306) (w 0x16c00b817100fa 0x7c07986b70412 0x19c200bc08503aa 0x1e5c13586b9017a)) (q (w 0x5c2cf87cd0fde 0x75435b82090392 0x78200bc0f30022 0x15e40c1868b0722) (w 0x75435b81f9003e 0x5e04280170d32 0x324135863d0c95 0x1adc06186850d22)))) (q (q (q (w 0x82400881c90b3e 0x9140ea801701e6 0xe4435b4011802e 0x7e40ea801781e2) (w 0x2fc31c401f810a 0x440fc8645003e 0xe44078401f810a 0x7c00b868a81e7)) (q (w 0x5e04281f903aa 0x214142864507d9 0x5c34c80170022 0x7e1318062802f) (w 0x7e432280c3035d 0x460428011002e 0x460088245002d 0x440b240178e72))) (q (q (w 0x3ee00883f0810b 0x974118810b02a5 0x1a6c05e8c630f36 0x1f3c3f8880503f2) (w 0x5c430181d50dae 0x3ee07d80850022 0x822085c19f1009 0x3ec0428017016a)) (q (w 0x5c42b7810a802f 0x4604280170022 0x1400bc2010485 0x9cc18140858022) (w 0x10bc315802704c6 0x230c09c87d30892 0x1c2c38c87110e26 0xf437f870d0e2a))))) (q (q (q (q (w 0x64429781710022 0x2140fd81a50c22 0x65415c819c804f 0x10bc08482630736) (w 0xcf43e3881f0fa6 0x15c3e487c50f9a 0x14bc03880270516 0x12013c0850322)) (q (w 0x9c24580b58022 0x3ee27380b4804f 0x250c10a4027804e 0xd040d286110322) (w 0xe2413682428217 0x29f2088c1fb00e2 0x9e01381358022 0x7c40ac4017802e))) (q (q (w 0xa040238243026f 0x1c414581110a32 0x9a00bc017004e 0xcb200bc01709ce) (w 0xbe4154846308f2 0x1f1a013c3210416 0x1ca419e87af0216 0x45c28c82a9013a)) (q (w 0x444038810b8516 0x21c409b89e68293 0xc8410581330586 0x5c04281110292) (w 0x42a099c071016a 0x4cc042831f0222 0x122c03880b5002e 0x84a00bc0fb016a)))) (q (q (q (w 0x1c441ab81710bca 0x1a8438687150e32 0x5c01e80110dfe 0x2a402c408588be) (w 0x269c02b862f0217 0x1d3c3a587530e8a 0x3fc3e24133807a 0x5c42f287c90f82)) (q (w 0x4de03e852d01c6 0x4cc09b88d900ad 0x5c22f81710bca 0x2dd422c4133810a) (w 0x1a6405f8647017a 0x225c09987fd0f9a 0x2e6c35541338392 0x79209bc03d01f2))) (q (q (w 0x157c162814980fe 0x239409b804900c2 0xf43a3874f0e96 0x21403e852d05be) (w 0x84c1954137802e 0xb7c04485810b5e 0x38c0b885e50ade 0x55600b807d0a5a)) (q (w 0x30c06488bf06ad 0x55600b81550102 0x12ec0aa8b9b0bc5 0x250c27282a101f2) (w 0x21409b81330322 0x21446c801708be 0x20429881b881f3 0x4c23980ef08f2))))))) (q (q (q (w 0x13940fe8bd103e6 0x4f4068810903ea 0x178a009c52d01b6 0x4c3f087ef0292) (w 0x19c5f8836301a2 0x3e4024806d00c2 0x17942968133026e 0x21401e817100fa)) (q (w 0x122c0424013802e 0x4e402840138026 0x32443985330e16 0x43c056852d0a82) (w 0xd5c120817100fa 0x1c643888713030e 0x1a84386871517b6 0xb7c00886ff0dfa))) (q (q (w 0x1460098017007a 0x4fc11e82fd034d 0x1f1c0c3829f0bd2 0x1f243e687c5067a) (w 0x4c01e87450e52 0x21600b81910a5e 0x145417a82fd0301 0x8f420882a904c6)) (q (w 0x1d2c3a986c1027e 0xf438e874f0e9a 0x14bc0b885e50026 0x1fa207cc0170322) (w 0x17943ea87f301fe 0x1f429680e302e2 0x1c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,299616249887962151446268010574),(1,71032730817071915744944174),(2,12214255662),(5,810742502202130478),(8,1523767),(9,1080993118621917370),(10,8855473096556791996463),(11,13893058606),(12,657604719695413264),(13,45195780318025012126042923592379932686),(14,842253403660681262),(15,132505043869767),(16,12550774830),(18,1035928528602734689),(19,896341434709762798066277900386),(21,1062978719373680686),(22,14161666199),(23,69520835506133846121111594),(25,12987435653537066655831),(26,31608697296444705490859237808514012121835503763462),(28,72543813926270299070201902),(29,1612415116274950179),(30,1581242),(31,128102769434758),(32,16980123835),(34,13577312604388730609711),(37,1080966727187955758),(39,72544035498868365467181078),(40,1080990368299172022),(42,1585333595798167632),(43,1080990366688133217),(44,10067517575),(45,139104395567159),(46,76473450479681262699864120),(47,9731956782),(49,132505044304017),(50,927794855391395918),(52,8634112168221362970671),(53,9597673518),(55,932341891231440942),(56,13892706350),(57,7600707155339020124207),(58,623987672972300109040642089007),(59,544998782669348889),(60,1008923428546789520),(61,1085460428459401262),(62,432),(64,16107331696),(65,16107315312),(66,594280740356684065537981833312),(68,770195809891303502),(69,11806208971389616201745),(70,842270990007582734),(71,8634062609383940841519),(72,120409074098310),(73,4381525416582241217224683948228744),(75,93696215596118192817561625),(77,297139765346468063436345835554),(78,126456119214177),(79,911169813408356495400544772120),(80,873801144329093166),(86,105565331324985),(87,6510280784),(88,5132046387855723342476565143248943),(89,824250549150687278),(90,12483739694),(91,76473450479738443814740082),(92,995415927595483293),(96,36574175471421784959795225),(104,1360113478899384334),(106,911196413134222426337201102905),(107,1581239),(108,896339319089105543924800061499),(109,1360113478899417102),(110,129205167022126),(112,100616522227758),(113,72544183288998688415293487),(115,930967483681179397312951549986),(116,7464753769368126177029977337618449),(117,8523238035251232923694),(118,873792345753075846),(119,873796743799586950),(120,9334597490184165007416),(121,9334597490184097898552),(122,6937153599133706504407790154940471),(123,4868347819561014724207487513739320),(124,594280740393577553685400936512),(125,15503671342),(129,8670951612624236003466),(130,96768433111086),(131,29319698112943136233086993),(133,12282110087),(136,120410416275502),(137,4868253728863219482285842192810031),(138,9335137998015282405521),(139,1523798),(140,72844680538322124657705006),(141,10268762158),(142,1040434329803448366),(144,96768164479022),(145,121510599155912),(146,1396146674501828630),(147,9335137998015014060238),(148,626470506330017338878719844399),(149,463919145969901590),(150,1053962723153567858),(151,103371201042077302919839766),(152,9335043359741347110937),(154,15101018294),(156,15200662114420499423249),(157,1053936882281431087),(160,1396146674501828646),(161,102815948431406),(162,8634112174271025823790),(163,846820508149148860528953253910),(164,662085776783564839),(166,102815813951534),(167,7084346956007787855919),(168,53331616178190),(169,6510313560),(171,34155991682703462462791694),(172,93469629595694),(173,1053944578930204810),(174,1085494517749325969),(175,9335137998015013797935),(176,1067416340786896938),(177,85768417239120),(179,96723400707168341942870071),(180,3288653839),(182,30790016974870),(183,544983387359035417),(184,413),(185,66528238829624),(186,97318255845422),(187,1058466322848039027),(188,986382336437338246),(189,106114751733806),(191,97318121644078),(196,747788327911460538984306098190),(200,420),(201,7084382987553854324783),(203,42041724011791171932305881620011221047),(204,911194596387658596399815712833),(205,129203757473838),(208,13577312604388260847633),(209,579425459663894073053719035951),(210,416),(212,70730425426523139070091278),(214,842273747646120104),(221,8707800057076181770287),(222,129207314243699),(224,102816485367922),(225,36573843362474465589395478),(226,1035941176878358592),(227,1085491220020134095),(228,428),(229,819754100241612915),(230,56221839838157080735432850),(231,424),(232,8486367065649156202560),(233,132503030603822),(235,8892393593657189785646),(236,72846488431799447537066040),(239,3689767698990916796488),(240,8892123343589384847416),(241,4243215057748501389391),(242,463925740354986002),(243,8855446074959027961910),(244,98967590625448),(245,4464585000429071990818),(246,846818694760563553773871104055),(247,517972787932479526),(255,65974523314200),(257,3793263735438554786575352534868118),(259,63779392733266),(260,1892466),(261,1085491219147604110),(263,102815612420142),(265,7464226349789387355821756234801186),(271,1139543212312338478),(272,6711361570),(275,1035935128960942177),(277,12282028078),(280,66526963761232),(282,66526963794000),(284,96768164454446),(285,72543150100227308065923119),(286,517972787932512298),(287,490950639741468744),(289,13892763694),(290,1843320),(293,9335133493862543491187),(295,129205167079470),(296,544997684231733304),(297,6125867102185684126416274194628622),(298,83016886444082),(299,747786514374778815353394167855),(300,4543794599350173905208281385795720),(301,1139543212648177864),(302,66527433523256),(303,16107970672),(304,1139539913442287823),(306,8560329705973458714759),(308,76473450479738444620251251),(311,16913268825),(315,1139531665829879979),(316,123155839189016),(317,1053962723153895571),(319,1008911875486384192),(321,62128917250127),(323,1080987069697228864),(324,96767157788718),(328,544971292194054161),(329,1139543212648177871),(331,9335137998014544208066),(332,100954604024655380287668271),(337,9335137998014544289986),(338,1080987069696835665),(339,8486150848334338334799),(341,4421921855087796122036992874258511),(342,5132046387855539010158663564656784),(345,139104396075184),(350,102816619511959),(351,1585333595798208599),(352,873798944500596874),(357,15436529779),(359,15101018176),(360,1441251946517766192),(361,1585393527704830032),(362,12550561934),(363,1080987069696909393),(364,131956495745048),(368,102265051160665),(369,1134986275297099823),(372,4362534960),(373,12987435631543679942743),(375,8855256894083166822423),(377,120410080764019),(383,1396214294534086694),(384,4543799551107785152825337301286976),(391,916146359718113031114648567858),(393,8855446074959699042368),(395,109412029908202684592807978),(396,626470506366955876218364772497),(399,76171219020333937753448590),(401,8301976199303757439023),(403,7084369463005371957271),(404,986341650614378518),(408,72543851162083700652507251),(410,911196410219145904909558751289),(413,4169428079254035374094),(414,8634112177563386011744),(417,927827294809759832),(421,120410684416114),(422,100065759838347),(424,138548666179641),(425,11843796036972146515990),(427,62126769504303),(430,927825092095434830),(433,1080943079768653871),(434,62129386946608),(436,8634062628073961021555),(437,66526963753040),(438,100065759207472),(439,846820507706404471567714803734),(440,819738703118917655),(442,76473192153253373153615987),(443,103669853607938883508887577),(445,517963990832963606),(447,873801141040594990),(448,100611824230464),(449,8633941019883402027051),(451,76473450479738993033240623),(452,14698537099),(458,11142914320168420458531),(460,10067468334),(461,8633913987295756763182),(462,7084346955458032042031),(463,986402130733039662),(465,11142189240628413808657),(466,626470506329940769435496112175),(470,7158178967747667476526),(472,15772114990),(485,8486322008206566809616),(487,1139533865725542496),(489,139104395944141),(493,9335106467319728660618),(495,36573585072016539659739153),(499,864791193677406224),(501,1585333595798102089),(502,983056),(504,2064609),(511,193520556769360),(522,1859767),(531,5132046387855686584112353558151324),(534,114363102224523),(544,103367400792108542871592982),(577,626468390340871112955428175987),(580,139103992914035),(581,1499250),(585,3547447),(593,1657386792259289136),(595,103371201222221288081719318),(605,203424281813093),(611,7158178972145177116786),(613,14161436786),(614,1017928977057464434),(621,1693419987324829752),(625,134704335569011),(626,15436898419),(631,4464621025927287545903),(646,3383355),(652,1035941727305842822),(659,13892903047),(662,3547439),(663,3449191),(667,2398324453952576495638),(680,28724166703),(692,827014676003959742973000204302),(699,3547457),(700,66524816007216),(708,911193390413318028064933290001),(709,139104395567219),(710,1504317179809054734),(711,103371422700243763445039126),(712,3481935),(713,3514703),(719,3514711),(721,111829881547431942942285874),(722,102816619511922),(725,3514715),(727,1080944184179867760),(731,594280739692353531972369784879),(740,1080969475833340048),(741,3481959),(749,3481963),(756,13208413754460270772294),(757,12987435652987310841948),(759,12987642848257521090657),(766,36574175471422335386845231),(774,15705358563),(775,7600743172037384085561),(776,3416427),(779,544997681681326127),(782,846820508149126327687409426454),(798,12618117929805699014681),(802,35737886384145),(819,8634062628073960980595),(823,12550840434),(835,4169432588351825379376),(843,1585405617500856400),(846,9335137992516986142927),(851,837749804301860922),(859,1491030),(864,8634112159971199967296),(867,120410080428147),(868,927847088569040953),(870,100953940049995798590119950),(872,15435874328),(874,139104395993293),(881,1135033562148757543),(887,544997681681326097),(903,8264789916149141086255),(989,837753097937174585),(1001,108203325485551235583762470),(1011,114363102060679),(1032,196819561537571),(1035,3689592034413173293062),(1036,8634112156672665083962),(1039,1035951067181686880),(1040,2629935),(1041,1080987066072694873),(1043,139104395952301),(1049,873801144329126022),(1051,1139531115805458486),(1056,1080969475899916345),(1058,8855473062466563088465),(1066,1139540460647653546),(1071,109411734719758510718410799),(1074,113647513365787751465025590),(1081,11142315338119512449038),(1083,100066027642937),(1085,8855473096552094556231),(1099,3514721),(1109,3481903),(1115,886401642377635721902182555727),(1118,139100771770541),(1119,85772108505145),(1121,8634112154473641828406),(1122,3383607),(1126,1139531664017686696),(1127,3449175),(1132,13893034119),(1134,1008911881861857337),(1141,106394327572154627270574144),(1146,8486511180284925698087),(1150,139103322202322),(1152,2892111),(1163,13208413754460270542886),(1169,1085497268004847784),(1170,12282290318),(1173,3481969),(1183,8486186851289478258712),(1185,3449203),(1186,12550856851),(1189,8486484158686758821927),(1192,15772115083),(1203,837748151007264784),(1216,12550594707),(1224,14161502355),(1233,139102919475357),(1234,11806461178466844139537),(1238,1139543212648317098),(1241,1139544862318485724),(1266,12215001142),(1267,13892763787),(1289,8855121769051915493463),(1292,139104396075228),(1293,2064537),(1296,132506990739537),(1298,9298244509318174605513),(1325,9298244509318241714379),(1336,10268860558),(1342,15100985398),(1355,873796744135131270),(1360,67707557569739948162424879),(1372,139102919409821),(1375,100065759912075),(1386,126458401448070),(1387,1035911485299933273),(1391,124806650757288),(1394,873801141846098054),(1400,100065759404086),(1432,2064577),(1458,103367622207080622914215958),(1461,123155503587415),(1465,132505044328583),(1466,15033630809),(1477,100949106403997718168330257),(1487,1135020365459497041),(1517,8633913996085943459883),(1525,1035927977906790439),(1528,1080969473349263407),(1547,7600923328665922953231),(1551,1134986275297042479),(1555,16107659376),(1569,7158178974346951868550),(1573,1053944575439527979),(1596,1058470170803527819),(1601,13892763783),(1602,927820696128970767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32406688bf06c5 0x15c04280f90186 0x214122801700a2 0xe0a042c05100ae) (w 0x52435340f9807a 0x38c439872b0e5e 0x2fc406d8c4b01f2 0x12403080670312)) (q (w 0x14b4009803d010a 0x14446c801700fa 0x1912009c0510916 0x2fc05e862b015a) (w 0x19ec008803d0dfe 0x1d52028c0170022 0x1d14009848b0252 0x14401e801703a2))) (q (q (w 0x9c360848a810b 0x38e3a681a50c22 0x21cc0dd81610915 0x3e4071804900c2) (w 0xc8429680850e9a 0x1d2c0e8874500fa 0x4c00b803d0e3a 0xe1c3e7408580a2)) (q (w 0x27402840e389ca 0x1f3c20a815e81f3 0xf409483f081ff 0x4c07c80ff0916) (w 0x122a07cc01700a2 0x1cc402880271032 0x3243dd40278026 0x9c4b3864501ff)))) (q (q (q (w 0xb7c39b80250e52 0x3e40d28611010a 0x122a013c051002e 0x4fc28c82a9047a) (w 0x279a087c7c70f8a 0x1a741ed812f012a 0x98c08b8ad5038e 0x82c17c848b0192)) (q (w 0x4c0878321063e 0x9c04e81c90b3e 0x4e00b805101f2 0x188a087c70f0351) (w 0x36a099c1fd0c8a 0x4de6258647030a 0x30c09980c904a5 0x124030810f026e))) (q (q (w 0x14b4013809d0026 0x3e4042805100fa 0x23640284013802e 0x139c02840138026) (w 0x33431540138026 0xd6c0ef4017830a 0x1461c08282804f 0xf43a7873f0dfe)) (q (w 0x194a042c0130022 0x4e41d0862b018a 0x1c5438c817103ce 0x3e604280130022) (w 0xa9412880c50c1d 0x139c03283910f1e 0x3e408b80130f2e 0x8fc0d0410f810a))))) (q (q (q (q (w 0xe2c1c780c50c8e 0xc14141836b16ea 0x16c42f282eb021e 0x21408b801302e2) (w 0x1ac1cd410f88be 0x139c02b800701c2 0x7f4062866c8267 0x16bc1b58039054a)) (q (w 0x1ff404080b30336 0x3e408b8133021e 0x136a01cc0850026 0x3145b5866303fa) (w 0x1f342c4881f0c72 0x4438584e7010b 0x17943c4803d0e8a 0x1f2408b81710c06))) (q (q (w 0x1a1201cc0390026 0x14439f40b38026 0x14607c8013007a 0xe403282d70b6d) (w 0x19602881170026 0xa0c277839303fd 0x44032830506ae 0x14601c8051022e)) (q (w 0x61c27786d30135 0x1cc5384065860a 0x3e427380508137 0xdac04182a480a3) (w 0x14400987fd022e 0xd5c0fe827880a3 0x1d143e487cd0d16 0xe601e803900a2)))) (q (q (q (w 0x84c1744051826a 0x128c0b484328107 0xc2419d85e50b96 0x71428681cf0892) (w 0x1cfc3a587530c5e 0x45c009803d0e3a 0x1cdc07f80f681f3 0x197207bc0130072)) (q (w 0x27a07fc7970262 0x32407f84490262 0x4c4334409f879a 0x1a6c1e680c9013e) (w 0x45c01c80c30d32 0x3e407b850d0bca 0x27e01c80cd0026 0x20a07cc0cd01f1))) (q (q (w 0x172c22488111256 0x1fc00c4083839e 0x8c08480350336 0x9ac22081e3122e) (w 0x20c0c586330c6e 0x167c2c8845f0456 0x112440881c90b56 0x205a00cc1cf0b96)) (q (w 0x102c3e985e904e2 0x204400980110f22 0x8e0e785cb0892 0x6401188b70331) (w 0x172c49580130892 0x660668245039e 0x62c17481fd0da1 0x33400c87ef0c7e)))))) (q (q (q (q (q (w 0x1e1c1ae836e8033 0x51c56b861c8047 0x8e097802304d6 0x45c25d801901f1) (w 0xe404f81911286 0x8ac2d7401980a2 0x16ba01ac081037a 0x20411c812100d6)) (q (w 0xba40fa81cc8107 0x33404181830b92 0x20401e874f0072 0x294509812a8107) (w 0x7bc0848083012a 0x45c43d80350fe6 0x1fac009879300a2 0xb6201ac0190ffa))) (q (q (w 0x1ee408b81e3072e 0x1e4c3f587fd006a 0x6600980390032 0xd600980c30d09) (w 0x6600c848b00a1 0x18bc60b81c502ad 0x1d4c22480cd17e2 0xf43a7873f0e96)) (q (w 0x33401c40838026 0xd601a8038813f 0x30c34c88b70669 0x1fbc06a825681f3) (w 0xe4008803501f2 0x172c455850d0bca 0x2fc41748117039e 0x97c07b803d0032)))) (q (q (q (w 0xe400c8083013e 0x1a0a00cc0510916 0x139c00c40358186 0x139c02b401980a2) (w 0x194c1d081e08073 0xf43858719015a 0x482028c0190022 0x3140e98051124a)) (q (w 0xb02028c01900be 0x26b401582ad02ea 0x640098481024e 0x1e5c18383ec8057) (w 0x25405d806b004a 0x5c42d883ff0652 0x16c42f787ce80bf 0x286c0b880838026))) (q (q (w 0x14405a84e50056 0x1904183836a8057 0xd0a04fc7f70f22 0x2f4345801305c2) (w 0x17e009805e81ab 0x2dd402f83750d15 0x2d400c83d3022e 0x14401580d50026)) (q (w 0x1ac0ad815880bf 0x75a070c00701c2 0x118c0c1810508f2 0xc5c15782e9027a) (w 0x198c3d787c703fa 0x1e243e687c5067a 0x17c070809d0e8a 0x6401e821f01aa))))) (q (q (q (q (w 0x73c2ed8051016a 0x20a015c02b0026 0x1440b8802b1436 0xaa441b87088057) (w 0x1c4c5ed8469062e 0x176c38d83871186 0x443828711039e 0x14600984e50032)) (q (w 0x201402fc10b0049 0x356272801902be 0x139400c815f1435 0xaa414c40e18056) (w 0x3842f583c10776 0x164c44b87cf01aa 0x6401e815f0aa2 0xac028801309ca))) (q (q (w 0x1cdc3f080d881ab 0x176c00c849500be 0xf3c3e7405f839e 0x1f1c09f84690552) (w 0x73c2ed8729067a 0x6e00d823081b3 0xf43a98c85026d 0x2433340e18026)) (q (w 0x17c0708025000e 0x35403e852d01b2 0x9601580510026 0x146028810b0139) (w 0x38c19e885f0f8d 0x6439487890f5e 0x17e00981cf0bb6 0x640af80330105)))) (q (q (q (w 0x225c0b8811709ca 0x14401e80130aa2 0xf40d1408380be 0xa4431940d58026) (w 0xaac15340d98cba 0x38c05e80d881c7 0xe441b5834301aa 0x17c028808301c2)) (q (w 0x9408b807d0a5a 0x3ec012c0130056 0x139c00889e48057 0xfac0134051804a) (w 0x16c40a88231046a 0x18ac286804d060e 0x1c3438587050e32 0x139c00980110dfa))) (q (q (w 0x940158051075e 0xc1c0588568804f 0x1c6c05f862b009a 0x1c240e785910cf6) (w 0x4401e870b0e0a 0xac00c80250026 0x6601284e7004e 0x4c43254025859e)) (q (w 0x30c01283cd022e 0x30c34d80190192 0x91400c40258032 0x62012c025004f) (w 0xe5c0f1402b8186 0x2cc348864b0d12 0x6401580c9022e 0x6409a84e7004a))))))) (q (q (q (q (q (q (w 0x2d9432b4019804e 0xf7c00d40258e86 0x61418383a301a2 0x1c64386862b009a) (w 0x1f429681710a6a 0x1c1401e86ff017e 0x2d4008870b0026 0x4453e80110cf6)) (q (w 0x4c00c848a8027 0x1d9400682268027 0x139c00880130e06 0xd400980110e06) (w 0x46108800d8026 0x32009c3b10019 0x1040064019843a 0x9e09e80188037))) (q (q (w 0x32015c1bf0019 0x52c00640358382 0x10606e800c807b 0x32026c4c70019) (w 0x86c00640518432 0x20e0a1800c80bf 0x32059c14d0019 0x264400640b5928a)) (q (w 0x3564a8800c817f 0x32010c0210019 0x169400640d9835a 0x46008822081bb) (w 0x32050c0a10019 0x20cc00640e195ca 0x3de1bf800c81c7 0x3207cc20f0019)))) (q (q (q (w 0x93c00640fb98f2 0x41615e800c81ff 0x32084c8550019 0x9ec006404b8096) (w 0x43e4c0800c8217 0x3208bc66f0019 0xb5400641198232 0x4ae266800c8243)) (q (w 0x32097c8bd0019 0xbcc00641318406 0x246048800c8267 0x3209ac3ad0019) (w 0x47400640eb81d6 0xe001800c823b 0x3209bcc430019 0x309c006408d811a))) (q (q (w 0x3600e800c8273 0x7655c83d704ed 0x4d4026834b0255 0x45c0f4817b00de) (w 0xa037c0b30106 0x3fc06e811909ca 0x2405040038082 0x6400180b30cce)) (q (w 0x10606c805e8007 0x17a001c0030915 0x236404e40a18366 0x27e04f87a48167) (w 0x31e06380cb0bdd 0xb444d183530f9d 0x5fc0c18b7501be 0x13400582890236))))) (q (q (q (q (w 0xb41cf812b006a 0x90c010806f012a 0x1adc03883890032 0x2e16580130c1a) (w 0x1e5c39f86c901e5 0x2dd408d800c805b 0x5e4028400d8722 0x2ec1cc84cb00d6)) (q (w 0xca41e080950772 0x1adc096800d02a6 0x3600582cb0026 0x18f407b811b0cc5) (w 0xb2c35b8191119e 0x1e2413587cd0e16 0x1adc005800d0f8a 0x952005c013028a))) (q (q (w 0x46c05d80ad0142 0x3616580f700d6 0x3201ac0050036 0xd40b885b1018e) (w 0xd43e780050016 0x17943018084800b 0x5c406b87450f3a 0xc02580570f12)) (q (w 0xe002822b0222 0x2540528b7506f5 0x2cc3d7879d0486 0x8ac04e400b8916) (w 0x10bc2758206801b 0x102c2e5834103c6 0x1ebc3e381cf0916 0xd63ce87c504d6)))) (q (q (q (w 0x343e687890026 0xe00280030016 0x1d4a002c01d0031 0x1bbc310400b804a) (w 0xbbc04c83270ce2 0x180c35b82ef10ca 0x284092400d82e2 0x4c43287148027)) (q (w 0x180c06480ad001a 0x33403e81710926 0x1ea001c003019e 0xc07b80f900d6) (w 0x3d43a940038596 0x8ac05a8134801b 0x2b7a001c0190006 0x4e4d684810212))) (q (q (w 0xc04180eb0411 0x8408e401d8032 0xe00e848b0006 0x760e788ab01b5) (w 0x8607283950d51 0x92a012c12f0081 0x96097802501fa 0xd84154858d080d)) (q (w 0x23f41e684830d8e 0x1143ec40418daa 0x38a022c41b083a 0xaec07d404b8712) (w 0x35c0e88744809b 0x1a6034801880d7 0x62037c0270039 0x14c1a640718086)))))) (q (q (q (q (q (w 0x2a5c05d4053818a 0x7203dc00300e6 0x64090813d0092 0x17a042c1870107) (w 0x40409d407b80f6 0x2ce02f80190396 0x142063c0070012 0x2372044c08901de)) (q (w 0x10a411d835700ca 0x31441140cb802a 0xfac1748bf101ce 0x32c3e488410ffa) (w 0xa1c00a823b0852 0x5c430181c9112e 0xc03e852d0042 0x3c062809a802b))) (q (q (w 0x195c06288ea8043 0x1bfc0e48077112e 0x1d143a986b70722 0x22404280808137) (w 0x2f443b82e8810b 0x279c0298abf17e2 0xb7c001809b010a 0xca42534085802a)) (q (w 0x26e0e4859f0e8a 0x2b404d80a10225 0x25405186b716d6 0xc00a80851906) (w 0x2160de80e2802b 0xc4c141804b0601 0x1d4c3a084290722 0x1d1c3a7806b0e8a)))) (q (q (q (w 0x24400a406b802a 0x1e1c00087848137 0x15c21480650f2e 0x1160b885e5008a) (w 0x3a433180c50c71 0x1e243e687c703fa 0x179407180d5008a 0x5c41ab85930a5a)) (q (w 0x5400181c900fa 0x1f22022c09b00d6 0xe600a80450072 0x2bc17e842d0031) (w 0x2540528b750b1e 0x7242cf80e313ce 0xe600a80390096 0x1645f8804900dd))) (q (q (w 0xc01c80a90176 0x3540704015802a 0x2ec01980aa8073 0x64070804300a6) (w 0x10e35b81c9112e 0x1e243a283a30c71 0x384021813d00a6 0x1f429680030032)) (q (w 0x11609d80188087 0x54c1e080bf0771 0xc021802116ea 0x17405886988097) (w 0x1adc056804b00ea 0x10c010801516ea 0x574466404b8006 0x1ec17e83c1104e))))) (q (q (q (q (w 0x2bc0a9807500be 0x1adc007804b0216 0x10c010801516ea 0x198a025c2cb0006) (w 0x12c3e6870b00ee 0xc02180210d6e 0xcbc08f82648043 0xc641d2814f0952)) (q (w 0x5400182b30596 0x11b423782b5007a 0xf600480190d8e 0x31404a8b750651) (w 0x41a021c6b700b2 0x9bc3cc8649173e 0x1b1c15480430097 0x84001803d0012))) (q (q (w 0x10dc51081628087 0xc09384810162 0x2dd403a4053802a 0x31401940578d6e) (w 0x139202bc6b700ae 0x1adc02b812700a6 0xc02181c9112e 0x1c00180b3002a)) (q (w 0x1f3a021c0210012 0xf60108043007a 0x18e40628b7503d9 0x1f42cf852d0746) (w 0x6409e803d0392 0x1c2c3a287890006 0x1c00480b30086 0x24a010c0030042)))) (q (q (q (w 0x11cc098819300f2 0xacc1d280df082a 0x1424082a30912 0x12c002c0150006) (w 0x2ec15480290062 0x2405480590d8e 0x8400181bd01c6 0xce01985ee807b)) (q (w 0x10e01084e70139 0x1eb2025c415024d 0x72444b804b0066 0xf402180a900b2) (w 0x1f3a019c021002a 0x2ec0148031000a 0x21400480a900b2 0x1f3a002c0210066))) (q (q (w 0x5401980050096 0x1c33340058042 0x1408580210122 0xc603880ba8053) (w 0x1e24019c0350f99 0x18d201ac4e7013a 0xc1c31f86370b46 0x6444a1830f013e)) (q (w 0x250c18786cd0066 0x1240e481910b26 0x16402f80bb0366 0xa427380350152) (w 0xe92002c021000a 0x43c05d80610526 0x5400280390006 0xa660f80828043)))))))) (q (q (q (q (q (q (w 0x43c05d80610eaa 0x1401c80210006 0x1c2c04586628043 0x96c34b86490eaa) (w 0x72403e88970aee 0xdc3f3806305fa 0x845b98c830146 0x8600a80050006)) (q (w 0x18ac1e582ff0119 0x1f424981850466 0xd654b805e8067 0x1c2c3e68aa10af1) (w 0x10b417e816304fe 0xd455f8019017a 0xd635b80050006 0xd44f3858b0089))) (q (q (w 0x8400a80050006 0x2e41068258807b 0x289422b803f0246 0xee417682cb14b6) (w 0x2fc0158087077e 0x5400180b300be 0x1844f3803d0042 0x5600280350176)) (q (w 0xb7c21480290601 0x2014c0bb00c2 0x23744a58beb03ca 0x1d5401982e901a2) (w 0x12ec044807f0052 0x2ec0248061002a 0x250c01e803513ce 0x1adc03e81910a5a)))) (q (q (q (w 0x31c00282df0006 0x38a000c0030042 0x29c070401593ce 0x146402381048043) (w 0x84014c06709ce 0x400a8001000a 0x1400088d9000a 0x1608583688003)) (q (w 0x4ca00ac01b1661 0x540004021856e 0xae03880b28003 0x482019c0cd0001) (w 0xe406a803300e6 0x1cc05d40358006 0xfe03b8752807b 0xd5c005c3270015))) (q (q (w 0xc05681290102 0x7242cf800104c2 0xb8c00540438d6e 0x840e4859f015a) (w 0x406680030086 0x8601a80390d6e 0x38c02684e709c9 0x72010c0350042)) (q (w 0x2ea01ac36d182e 0xc01080ab0056 0xe6066803c8057 0xac007803300f5) (w 0x4dc07680508067 0x1040d1403d8066 0x7242c9873f182e 0x23c08280ba8083))))) (q (q (q (q (w 0x197a002c12f000a 0x10e3d586350522 0x10c01180950061 0x942738041000a) (w 0x33400181c90b3e 0xd4417140058002 0xf406680050eaa 0xc00080210066)) (q (w 0x3c0538038800b 0x40018033000a 0x18840b78646800b 0x2b400586450c56) (w 0x1adc06681c90b3e 0x2fc47e805f0366 0x2e01580010006 0xb8c37f803f0cad))) (q (q (w 0x40668003015a 0x279a005c00b0d6e 0x2c05a80e10052 0x20841d14005800a) (w 0x1e6438d86490116 0xd2005c7550ce6 0x6409e826917e2 0x2c0018001019a)) (q (w 0x4f400080cd0006 0xe5c0e1400b8032 0x1ee43fe866d0682 0xb2c222844706ca) (w 0xbf4190832308de 0x25401b87e705f6 0x1b42938c8302ee 0x400180190016)))) (q (q (q (w 0x2b435b80050012 0x3e06682e28017 0x1c001800b0165 0xcc2005c0050012) (w 0x23f41e684e31366 0x7409e81028033 0x12400c804b17e2 0x24003869b0176)) (q (w 0x2a40618c83019a 0xc00080050016 0x6609780448013 0x643aa8351001d) (w 0x14003800b0012 0x2002c0010006 0x2002c0050192 0x122c000c005019e))) (q (q (w 0x1d2c1bb800c800b 0x410440078cae 0x1d4c10480068013 0x1bfc00180010d6e) (w 0x7ac3f84007800a 0x1e64166835f0076 0xdac0b9825d057e 0x5c42d888050f9e)) (q (w 0x23d2005c1910a5e 0x5b40a0837101e6 0x1f4249805f0366 0x3600180010412) (w 0x400682090015 0x824079800a801b 0x2dd4006870b0e32 0x1c00080ad0d6e)))))) (q (q (q (q (q (w 0xd5c177804e800f 0x248c066839c8017 0x120405b805b0026 0x4e2006c0010006) (w 0x26449f400f86ae 0x17c0d9816d0282 0x19ec03e84930006 0x82405686b70186)) (q (w 0x1600280070002 0x1d2c3a9810d0181 0x1adc32b86ff0e9e 0x24000848b0006) (w 0x1adc02e8744800f 0x1d4c0568007001a 0x424586ff0012 0x6602d80688027))) (q (q (w 0x240018013000e 0x4002848b0dfe 0x61429b40078eaa 0xb4a009cbeb0c8e) (w 0xbf44628897012e 0x59c0ec856f0aea 0x1adc24080990026 0x19c40cb86628027)) (q (w 0x120435b8b750026 0x2b40018115001a 0x1c000848b0012 0x2b4001800f000a) (w 0x3600380010916 0xbf419083df0e15 0x454240862b03b2 0x1c6457885fd0e2a)))) (q (q (q (w 0xc00686530e22 0x142458009015a 0x1ada006c0070002 0x2405680030016) (w 0x2e00380010916 0x3400280190005 0x1c2a006c00b0012 0x2bc417480f1002e)) (q (w 0x2b4001800d0e32 0x3600380010916 0x167c324801f0c79 0x25c29b8563030a) (w 0x19cc37188050132 0x2400186b70fe2 0x1c00080050916 0x122c38d800b001a))) (q (q (w 0x1600a800d0002 0x1f32003c3910bf9 0x1e22005c7c90c2e 0x314002400d805a) (w 0x4e05e8004801f 0x15dc38889a50c7d 0x15434385bd0892 0x1a00ac6990722)) (q (w 0x2114188864707ce 0x1c2a003cbf1002a 0x19fc35b80070016 0x24001800f0026) (w 0x12003c0130d2a 0x240402a400b9436 0x1cfc3a983071716 0x563a2874b0c5e))))) (q (q (q (w 0x8cc31c80f30c8d 0x73c455802f0746 0x5400680270006 0x24001800f0d6e) (w 0x109c50c400d8016 0x340048013052e 0x6433d400f800e 0x24009800f0006)) (q (w 0x3240058007001a 0x6000848b000a 0x14069869b0036 0xe35780018002) (w 0x42000c7690001 0x10006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h80 h95 h107 h123 h124 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4165 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1421,(R Z2461 u16 16),Z3854⟩,⟨(R u13 (R u1 Z417 1) 13),(R Z1794 u107 107),Z2781,(R Z3947 u14 14)⟩,⟨(R u82 Z910 82),Z2015,(R (R Z3229 u94 94) u128 128),Z4036⟩,⟨(R (R Z1181 u95 95) u119 119),Z2192,Z3639,(R Z4101 u62 62)⟩⟩,⟨⟨(R u1 Z101 1),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨Z541,(R u98 Z1837 98),(R Z2883 u55 55),Z3983⟩,⟨Z960,Z2045,Z3327,Z4052⟩,⟨Z1223,Z2242,Z3724,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1669 1) 34),(R u123 Z2635 123),Z3913⟩,⟨(R u80 (R u79 Z806 79) 80),Z1901,(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨(R (R Z1044 u5 5) u22 22),Z2076,Z3495,(R Z4068 u107 107)⟩,⟨Z1268,Z2329,Z3773,Z4133⟩⟩,⟨⟨(R u79 Z335 79),(R u98 (R Z1745 u66 66) 98),Z2710,Z3930⟩,⟨Z830,Z1959,(R Z3015 u124 124),Z4020⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3575,Z4084⟩,⟨(R Z1367 u59 59),Z2375,Z3817,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1432,Z2488,Z3862⟩,⟨(R u65 Z446 65),(R u34 Z1800 34),Z2788,(R Z3951 u14 14)⟩,⟨Z917,Z2021,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4040⟩,⟨Z1192,(R Z2196 u59 59),Z3661,Z4105⟩⟩,⟨⟨(R u65 Z115 65),(R u63 Z1566 63),Z2594,Z3900⟩,⟨(R u79 Z555 79),Z1852,Z2904,Z3987⟩,⟨Z966,Z2053,Z3335,Z4056⟩,⟨Z1227,(R (R Z2272 u107 107) u124 124),Z3737,(R Z4121 u107 107)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1695 65) 98),Z2652,(R Z3917 u62 62)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1910 34),(R u123 Z2952 123),Z4008⟩,⟨Z1057,Z2097,Z3517,Z4072⟩,⟨Z1282,Z2356,Z3787,Z4137⟩⟩,⟨⟨Z342,Z1754,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),(R (R u123 (R Z3068 u107 107) 123) u124 124),Z4024⟩,⟨Z1135,(R u98 Z2154 98),Z3601,Z4089⟩,⟨(R u123 Z1376 123),(R u63 Z2388 63),Z3829,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1447,Z2525,Z3875⟩,⟨Z488,(R u34 Z1811 34),Z2804,(R Z3955 u14 14)⟩,⟨Z937,Z2031,(R u63 Z3272 63),Z4044⟩,⟨Z1212,Z2229,Z3684,Z4109⟩⟩,⟨⟨(R u65 Z126 65),Z1606,(R (R Z2616 u55 55) u59 59),Z3905⟩,⟨(R u80 Z603 80),(R Z1877 u5 5),(R (R Z2910 u119 119) u128 128),Z3992⟩,⟨(R u82 Z999 82),Z2060,Z3357,Z4060⟩,⟨Z1234,(R u13 Z2283 13),Z3758,Z4125⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u98 Z1731 98),(R Z2670 u20 20),Z3922⟩,⟨(R u80 Z814 80),(R u34 Z1922 34),Z2968,Z4012⟩,⟨Z1065,(R Z2114 u107 107),Z3540,Z4076⟩,⟨(R u82 Z1322 82),Z2362,Z3794,Z4141⟩⟩,⟨⟨(R u79 Z346 79),Z1766,(R (R Z2747 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R Z3092 u59 59),Z4028⟩,⟨(R Z1155 u55 55),Z2166,Z3616,Z4093⟩,⟨(R u123 Z1387 123),(R u63 Z2399 63),Z3833,(R Z4157 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨Z522,(R u98 Z1827 98),Z2872,(R (R Z3959 u14 14) u124 124)⟩,⟨Z948,Z2041,Z3318,(R Z4048 u124 124)⟩,⟨Z1216,Z2235,Z3718,(R Z4113 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u123 Z2628 123),Z3909⟩,⟨(R u80 (R u79 Z755 79) 80),Z1893,Z2922,(R Z3996 u107 107)⟩,⟨(R u82 Z1011 82),Z2064,Z3488,(R Z4064 u62 62)⟩,⟨(R Z1256 u26 26),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3762,Z4129⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1737 98),Z2692,Z3926⟩,⟨(R u80 Z819 80),(R u98 Z1942 98),Z2998,(R Z4016 u62 62)⟩,⟨Z1072,(R u34 Z2125 34),Z3560,Z4080⟩,⟨Z1349,Z2367,Z3805,Z4145⟩⟩,⟨⟨(R Z378 u16 16),Z1778,Z2753,(R Z3943 u14 14)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R Z4032 u124 124)⟩,⟨Z1167,Z2179,Z3620,Z4097⟩,⟨Z1401,(R Z2457 u16 16),Z3842,(R Z4161 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4166 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1423,(R u80 Z2474 80),Z3858⟩,⟨(R u1 Z420 1),Z1795,Z2782,(R Z3948 u14 14)⟩,⟨(R u82 Z912 82),Z2016,(R u63 Z3235 63),Z4037⟩,⟨Z1182,(R Z2193 u59 59),Z3641,(R Z4102 u62 62)⟩⟩,⟨⟨(R u1 Z102 1),(R u63 Z1557 63),(R u98 (R u82 Z2583 82) 98),(R Z3896 u14 14)⟩,⟨(R u79 Z543 79),(R u98 Z1839 98),(R Z2884 u55 55),Z3984⟩,⟨Z961,Z2046,Z3328,Z4053⟩,⟨Z1224,Z2247,Z3726,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1689 65) 98),(R u123 Z2640 123),Z3914⟩,⟨(R u80 (R u79 Z807 79) 80),Z1903,(R u123 Z2940 123),Z4003⟩,⟨Z1051,Z2077,Z3496,Z4069⟩,⟨Z1273,Z2330,Z3774,Z4134⟩⟩,⟨⟨Z336,Z1746,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u55 55),(R u127 (R u123 Z3055 123) 127),Z4021⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3578,Z4085⟩,⟨Z1369,Z2377,Z3823,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1437,Z2499,Z3863⟩,⟨(R u65 Z447 65),(R u34 Z1801 34),Z2793,(R Z3952 u14 14)⟩,⟨Z934,Z2025,(R u63 Z3269 63),Z4041⟩,⟨Z1202,Z2224,Z3680,Z4106⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1568 63),Z2604,Z3901⟩,⟨(R Z562 u107 107),Z1854,(R (R Z2906 u119 119) u128 128),Z3988⟩,⟨Z967,Z2054,Z3337,Z4057⟩,⟨Z1229,(R (R Z2273 u107 107) u124 124),Z3739,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z307,(R u34 Z1723 34),Z2653,(R Z3918 u14 14)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1911 34),(R u123 Z2954 123),Z4009⟩,⟨Z1058,Z2109,Z3536,Z4073⟩,⟨Z1285,Z2357,Z3789,Z4138⟩⟩,⟨⟨(R u79 Z343 79),Z1763,Z2732,Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3085,Z4025⟩,⟨(R Z1151 u55 55),(R u98 Z2157 98),Z3606,Z4090⟩,⟨(R u123 Z1377 123),(R u63 Z2390 63),Z3830,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u30 Z1452 30),Z2537,Z3880⟩,⟨(R Z510 u66 66),(R u34 Z1813 34),Z2805,(R Z3956 u14 14)⟩,⟨(R Z938 u20 20),Z2037,(R u63 Z3273 63),Z4045⟩,⟨Z1213,Z2230,Z3686,Z4110⟩⟩,⟨⟨(R u65 Z127 65),(R u30 Z1617 30),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z615,Z1880,(R Z2911 u128 128),Z3993⟩,⟨(R u82 Z1000 82),Z2061,Z3388,Z4061⟩,⟨Z1235,(R Z2297 u61 61),Z3759,Z4126⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1732 98),(R Z2671 u20 20),Z3923⟩,⟨(R u80 Z815 80),(R u98 Z1932 98),(R (R Z2990 u26 26) u62 62),(R Z4013 u124 124)⟩,⟨Z1069,(R Z2116 u107 107),Z3543,(R Z4077 u124 124)⟩,⟨(R u82 Z1323 82),Z2363,Z3800,Z4142⟩⟩,⟨⟨Z349,Z1768,(R (R Z2748 u119 119) u125 125),(R Z3939 u62 62)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z2005 u111 111) u119 119),(R Z3093 u59 59),Z4029⟩,⟨Z1156,Z2171,Z3617,Z4094⟩,⟨(R Z1388 u95 95),Z2435,Z3835,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨Z532,(R u98 Z1828 98),Z2878,(R (R Z3960 u14 14) u62 62)⟩,⟨Z949,Z2042,Z3320,(R Z4049 u62 62)⟩,⟨Z1217,Z2236,Z3719,(R Z4114 u107 107)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u34 (R u1 Z1663 1) 34),(R u123 Z2629 123),Z3910⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z1894,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1012 82),Z2065,Z3489,Z4065⟩,⟨Z1262,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3763,Z4130⟩⟩,⟨⟨Z332,(R u98 Z1739 98),(R Z2697 u124 124),Z3927⟩,⟨(R u80 Z821 80),(R u98 Z1943 98),Z3010,Z4017⟩,⟨Z1074,(R u34 Z2128 34),Z3561,(R Z4081 u107 107)⟩,⟨(R Z1363 u59 59),Z2369,Z3806,Z4146⟩⟩,⟨⟨(R u80 Z399 80),Z1779,Z2756,(R Z3944 u14 14)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4033 u62 62)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2181,Z3632,Z4098⟩,⟨Z1404,(R Z2458 u16 16),Z3847,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z4167 u62 62) u124 124),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1425,(R u80 Z2476 80),Z3860⟩,⟨(R u1 Z421 1),(R Z1796 u107 107),Z2783,(R Z3949 u14 14)⟩,⟨(R u82 Z914 82),Z2019,(R u63 Z3236 63),Z4038⟩,⟨Z1190,(R Z2194 u59 59),Z3642,(R Z4103 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u63 Z1560 63),(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R u79 Z544 79),(R u98 Z1841 98),Z2898,Z3985⟩,⟨Z962,Z2047,Z3331,(R Z4054 u107 107)⟩,⟨Z1225,Z2262,Z3733,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1692 65) 98),(R Z2643 u119 119),Z3915⟩,⟨(R u80 (R u79 Z808 79) 80),Z1904,(R u123 Z2941 123),Z4005⟩,⟨Z1052,Z2080,Z3498,Z4070⟩,⟨Z1274,Z2331,Z3784,Z4135⟩⟩,⟨⟨(R u79 Z340 79),Z1751,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),(R u127 (R u123 Z3057 123) 127),Z4022⟩,⟨Z1129,(R u98 Z2151 98),Z3579,Z4086⟩,⟨Z1370,Z2381,Z3826,(R Z4151 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1442 u124 124),Z2511,Z3866⟩,⟨(R u65 Z452 65),(R u34 Z1802 34),Z2794,(R Z3953 u14 14)⟩,⟨Z935,Z2028,(R u63 Z3270 63),Z4042⟩,⟨(R (R Z1205 u20 20) u22 22),Z2226,Z3682,Z4107⟩⟩,⟨⟨(R u65 Z118 65),(R u63 Z1571 63),Z2610,Z3902⟩,⟨Z565,Z1855,(R (R Z2907 u119 119) u128 128),Z3989⟩,⟨(R u82 Z997 82),Z2056,Z3339,Z4058⟩,⟨Z1230,(R (R Z2274 u107 107) u124 124),Z3745,(R (R Z4123 u62 62) u107 107)⟩⟩,⟨⟨Z310,(R u34 (R Z1729 u2 2) 34),Z2655,Z3920⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1916 34),(R Z2963 u125 125),Z4010⟩,⟨Z1063,(R Z2111 u107 107),Z3538,Z4074⟩,⟨Z1286,Z2358,Z3791,(R Z4139 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z1764,Z2736,Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,Z3087,Z4026⟩,⟨(R Z1153 u55 55),(R u98 Z2160 98),Z3613,Z4091⟩,⟨Z1381,(R u63 Z2394 63),Z3831,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u13 Z1464 13),Z2538,Z3881⟩,⟨Z512,(R u34 Z1814 34),Z2859,(R Z3957 u14 14)⟩,⟨(R Z940 u20 20),Z2039,(R u63 Z3274 63),Z4046⟩,⟨Z1214,Z2231,Z3690,Z4111⟩⟩,⟨⟨(R u65 Z128 65),(R Z1631 u16 16),(R (R Z2620 u55 55) u59 59),(R Z3907 u107 107)⟩,⟨(R u13 Z637 13),Z1886,Z2912,Z3994⟩,⟨(R u82 Z1007 82),Z2062,Z3392,Z4062⟩,⟨Z1248,Z2307,Z3760,Z4127⟩⟩,⟨⟨Z329,(R u98 Z1735 98),Z2679,Z3924⟩,⟨(R u80 Z816 80),(R u98 Z1936 98),(R (R Z2991 u26 26) u62 62),(R Z4014 u124 124)⟩,⟨Z1070,Z2117,Z3546,(R Z4078 u62 62)⟩,⟨Z1341,Z2364,Z3801,Z4143⟩⟩,⟨⟨Z353,Z1769,(R (R Z2750 u119 119) u125 125),(R Z3941 u14 14)⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),(R Z3094 u59 59),Z4030⟩,⟨Z1158,Z2174,Z3618,Z4095⟩,⟨Z1394,Z2446,Z3837,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨(R Z533 u15 15),(R u98 Z1829 98),(R Z2880 u55 55),Z3981⟩,⟨Z950,Z2043,Z3322,Z4050⟩,⟨Z1218,Z2240,Z3721,(R Z4115 u107 107)⟩⟩,⟨⟨(R Z188 u66 66),(R u34 (R u1 Z1666 1) 34),Z2630,Z3911⟩,⟨(R u80 (R u79 Z804 79) 80),Z1898,(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨Z1023,Z2067,Z3491,Z4066⟩,⟨Z1264,(R (R Z2327 u77 77) u125 125),Z3764,(R Z4131 u124 124)⟩⟩,⟨⟨Z333,(R u98 Z1740 98),(R Z2699 u124 124),Z3928⟩,⟨(R u80 Z822 80),(R u98 Z1948 98),(R Z3012 u124 124),Z4018⟩,⟨Z1075,(R u34 Z2131 34),Z3572,(R Z4082 u107 107)⟩,⟨(R Z1364 u59 59),Z2371,Z3808,Z4147⟩⟩,⟨⟨(R Z402 u70 70),Z1782,(R (R Z2778 u22 22) u62 62),(R Z3945 u14 14)⟩,⟨(R u82 Z907 82),Z2011,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4034⟩,⟨(R (R Z1179 u95 95) u119 119),Z2183,Z3633,(R Z4099 u124 124)⟩,⟨Z1413,(R Z2459 u16 16),Z3848,(R Z4163 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,(R (R Z2482 u111 111) u128 128),Z3861⟩,⟨(R u65 Z440 65),Z1799,Z2787,(R (R Z3950 u14 14) u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2020,(R u63 Z3246 63),(R Z4039 u107 107)⟩,⟨Z1191,(R Z2195 u59 59),Z3644,Z4104⟩⟩,⟨⟨(R u1 Z104 1),(R u63 Z1562 63),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u79 Z550 79),Z1850,Z2901,Z3986⟩,⟨Z964,Z2051,Z3333,Z4055⟩,⟨Z1226,Z2267,Z3735,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),Z2647,(R Z3916 u124 124)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1906 34),(R u123 Z2942 123),Z4006⟩,⟨Z1053,Z2096,Z3500,Z4071⟩,⟨Z1280,(R (R Z2354 u14 14) u62 62),Z3786,Z4136⟩⟩,⟨⟨(R u79 Z341 79),Z1752,(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),(R u127 (R u123 Z3062 123) 127),(R Z4023 u107 107)⟩,⟨Z1132,(R u98 Z2152 98),Z3582,Z4087⟩,⟨(R u123 Z1371 123),(R u63 Z2385 63),Z3828,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1444 u124 124),Z2513,Z3868⟩,⟨(R Z455 u77 77),(R u34 Z1810 34),Z2802,(R Z3954 u14 14)⟩,⟨Z936,Z2029,(R u63 Z3271 63),Z4043⟩,⟨Z1210,Z2228,Z3683,Z4108⟩⟩,⟨⟨(R u65 Z125 65),(R Z1574 u15 15),(R (R Z2615 u55 55) u59 59),Z3903⟩,⟨(R u80 Z597 80),Z1866,(R (R Z2909 u119 119) u128 128),Z3990⟩,⟨(R u82 Z998 82),Z2059,Z3341,Z4059⟩,⟨Z1231,Z2276,Z3756,Z4124⟩⟩,⟨⟨Z319,(R u98 Z1730 98),Z2664,Z3921⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1917 34),Z2965,Z4011⟩,⟨Z1064,(R Z2112 u107 107),Z3539,Z4075⟩,⟨(R u82 Z1316 82),Z2361,Z3792,(R Z4140 u62 62)⟩⟩,⟨⟨Z345,Z1765,Z2745,Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,Z3091,Z4027⟩,⟨(R Z1154 u55 55),(R u98 Z2163 98),Z3614,Z4092⟩,⟨(R u123 Z1383 123),(R u63 Z2396 63),Z3832,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2539,Z3882⟩,⟨Z516,(R u98 Z1826 98),Z2871,(R Z3958 u14 14)⟩,⟨(R Z941 u20 20),Z2040,Z3317,Z4047⟩,⟨Z1215,Z2233,Z3716,(R Z4112 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u80 Z1649 80),(R u123 Z2622 123),Z3908⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1892,Z2920,(R Z3995 u107 107)⟩,⟨(R u82 Z1009 82),Z2063,Z3422,(R Z4063 u124 124)⟩,⟨Z1251,(R (R Z2323 u111 111) u125 125),Z3761,Z4128⟩⟩,⟨⟨Z330,(R u98 Z1736 98),Z2680,Z3925⟩,⟨(R u80 Z817 80),(R u98 Z1937 98),Z2997,(R Z4015 u62 62)⟩,⟨Z1071,(R u34 Z2122 34),Z3555,Z4079⟩,⟨Z1344,Z2365,Z3803,Z4144⟩⟩,⟨⟨Z363,Z1770,(R (R Z2752 u119 119) u125 125),(R Z3942 u14 14)⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R Z3096 u59 59),Z4031⟩,⟨Z1161,Z2177,Z3619,Z4096⟩,⟨Z1400,Z2456,Z3840,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨(R u79 Z539 79),(R u98 Z1836 98),(R Z2881 u55 55),Z3982⟩,⟨Z953,Z2044,Z3325,Z4051⟩,⟨Z1222,Z2241,Z3722,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1668 1) 34),(R u123 Z2634 123),Z3912⟩,⟨(R u80 (R u79 Z805 79) 80),Z1900,(R (R Z2935 u59 59) u61 61),Z3999⟩,⟨Z1038,Z2070,Z3493,Z4067⟩,⟨Z1267,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3765,(R Z4132 u62 62)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1742 98),Z2700,(R Z3929 u107 107)⟩,⟨(R u80 Z829 80),Z1958,(R Z3013 u124 124),Z4019⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3574,Z4083⟩,⟨(R Z1366 u59 59),Z2374,Z3813,Z4148⟩⟩,⟨⟨Z406,Z1791,(R (R Z2779 u22 22) u62 62),(R Z3946 u14 14)⟩,⟨(R u82 Z909 82),Z2013,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4035⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3635,(R Z4100 u124 124)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z2460 u16 16),Z3849,(R Z4164 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
